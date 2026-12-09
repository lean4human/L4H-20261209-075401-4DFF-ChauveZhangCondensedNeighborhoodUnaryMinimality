import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-- A column of a two-row alignment. Gaps cannot occupy both rows. -/
inductive ChauveZhang.AlignmentColumn (α : Type)
  | both (x y : α)
  | top (x : α)
  | bottom (y : α)

/-- The first row of the alignment with its gaps removed. -/
def ChauveZhang.topWord {α : Type} : List (ChauveZhang.AlignmentColumn α) → List α
  | [] => []
  | .both x _ :: rest => x :: ChauveZhang.topWord rest
  | .top x :: rest => x :: ChauveZhang.topWord rest
  | .bottom _ :: rest => ChauveZhang.topWord rest

/-- The second row of the alignment with its gaps removed. -/
def ChauveZhang.bottomWord {α : Type} : List (ChauveZhang.AlignmentColumn α) → List α
  | [] => []
  | .both _ y :: rest => y :: ChauveZhang.bottomWord rest
  | .top _ :: rest => ChauveZhang.bottomWord rest
  | .bottom y :: rest => y :: ChauveZhang.bottomWord rest

/-- Each gap or unequal pair contributes one to the alignment cost. -/
def ChauveZhang.alignmentCost {α : Type} [DecidableEq α] :
    List (ChauveZhang.AlignmentColumn α) → ℕ
  | [] => 0
  | .both x y :: rest => (if x = y then 0 else 1) + ChauveZhang.alignmentCost rest
  | .top _ :: rest => 1 + ChauveZhang.alignmentCost rest
  | .bottom _ :: rest => 1 + ChauveZhang.alignmentCost rest

/-- The minimum alignment cost characterization of Levenshtein distance in Section 2. -/
noncomputable def ChauveZhang.editDistance {α : Type} [DecidableEq α] (x w : List α) : ℕ :=
  sInf {c : ℕ | ∃ A : List (ChauveZhang.AlignmentColumn α),
    ChauveZhang.topWord A = x ∧ ChauveZhang.bottomWord A = w ∧ ChauveZhang.alignmentCost A = c}

/-- Equation (2.1). -/
def ChauveZhang.neighborhood {α : Type} [DecidableEq α] (w : List α) (d : ℕ) : Set (List α) :=
  {x | ChauveZhang.editDistance x w ≤ d}

/-- Equation (2.2). Retain the words with no proper prefix in the neighborhood. -/
def ChauveZhang.condensedNeighborhood {α : Type} [DecidableEq α] (w : List α) (d : ℕ) :
    Set (List α) :=
  {x ∈ ChauveZhang.neighborhood w d |
    ∀ y, y <+: x → y ≠ x → y ∉ ChauveZhang.neighborhood w d}

/-- Chauve and Zhang's question about condensed neighborhoods in Section 6. -/
def wishpool_target_prop : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (n d : ℕ) (a : α) (w : List α),
    w.length = n →
      (ChauveZhang.condensedNeighborhood (List.replicate n a) d).ncard ≤
        (ChauveZhang.condensedNeighborhood w d).ncard
