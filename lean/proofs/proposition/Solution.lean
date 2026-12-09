-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import Mathlib.Data.List.Basic
import D5.S1.Words.ChauveZhangUnaryNeighborhoodRefutation

open D5.S1.Words.ChauveZhangUnaryNeighborhoodRefutation
  (Column Alignment topRow bottomRow cost dlev condensed neighborhood claimCondensed resultCondensed)

private def toTargetColumn {α : Type} : Column α → ChauveZhang.AlignmentColumn α
  | .both x y => .both x y
  | .top x => .top x
  | .bottom y => .bottom y

private theorem toTargetColumn_surjective {α : Type} :
    Function.Surjective (toTargetColumn (α := α)) := by
  intro column
  cases column with
  | both x y => exact ⟨.both x y, rfl⟩
  | top x => exact ⟨.top x, rfl⟩
  | bottom y => exact ⟨.bottom y, rfl⟩

private theorem alignmentMap_preserves {α : Type} [DecidableEq α] (A : Alignment α) :
    ChauveZhang.topWord (A.map toTargetColumn) = topRow A ∧
    ChauveZhang.bottomWord (A.map toTargetColumn) = bottomRow A ∧
    ChauveZhang.alignmentCost (A.map toTargetColumn) = cost A := by
  induction A with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons column rest ih =>
      obtain ⟨htop, hbottom, hcost⟩ := ih
      cases column <;> simp [toTargetColumn, ChauveZhang.topWord, ChauveZhang.bottomWord,
        ChauveZhang.alignmentCost, topRow, bottomRow, cost, htop, hbottom, hcost]

private theorem editDistance_eq_source {α : Type} [DecidableEq α] (x w : List α) :
    ChauveZhang.editDistance x w = dlev x w := by
  unfold ChauveZhang.editDistance dlev
  apply congrArg (fun costs : Set ℕ => sInf costs)
  apply Set.ext
  intro c
  change (∃ A : List (ChauveZhang.AlignmentColumn α),
      ChauveZhang.topWord A = x ∧ ChauveZhang.bottomWord A = w ∧ ChauveZhang.alignmentCost A = c) ↔
    (∃ A : Alignment α, topRow A = x ∧ bottomRow A = w ∧ cost A = c)
  constructor
  · rintro ⟨A, htop, hbottom, hcost⟩
    obtain ⟨B, rfl⟩ := toTargetColumn_surjective.list_map A
    obtain ⟨etop, ebottom, ecost⟩ := alignmentMap_preserves B
    exact ⟨B, etop.symm.trans htop, ebottom.symm.trans hbottom, ecost.symm.trans hcost⟩
  · rintro ⟨A, htop, hbottom, hcost⟩
    obtain ⟨etop, ebottom, ecost⟩ := alignmentMap_preserves A
    exact ⟨A.map toTargetColumn, etop.trans htop, ebottom.trans hbottom, ecost.trans hcost⟩

private theorem condensedNeighborhood_eq_source {α : Type} [DecidableEq α] (w : List α) (d : ℕ) :
    ChauveZhang.condensedNeighborhood w d = condensed w d := by
  ext x
  simp only [ChauveZhang.condensedNeighborhood, ChauveZhang.neighborhood,
    condensed, neighborhood, Set.mem_ofPred_eq, editDistance_eq_source]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  refine resultCondensed ?_
  unfold claimCondensed
  intro α fintype decEq n d a w hw
  simpa only [condensedNeighborhood_eq_source] using h α n d a w hw
