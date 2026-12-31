module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Binary balance via integer weights

A finite set of events carries keys and ranks. Select **one side per rank** so
events assigned left and right approximately balance each key. This is for a
bin-placement step in EF Assembly. Only finite identities; no computational interpretation.

Keep integer weights per key and side. The fee is floor(weight/M), truncated
to a fixed range. Choose the cheaper side; increase each winning weight by
fee+1 and decrease losing weights by fee (all events with the current rank
simultaneously). We define this triangular system using its unique solution,
to later allow a trivalent trace construction.

See `Potential` for the bound `Balance.balance` on discrepancies.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly

structure Balance (I : Type) where
  rank : I → ℕ
  key : I → ℕ
  M : ℕ

namespace Balance

variable {I : Type} (p : Balance I)

def cap (I : Type) : ℕ := 4 * (Nat.card I + 1)

abbrev Moves (I : Type) := I → Bool → ℕ × ℕ

/-- Weight at key k before rank r, according to proposed moves. -/
def weight (x : Moves I) (r k : ℕ) (s : Bool) : ℕ :=
  (1 + ∑ᶠ i, if p.key i = k ∧ p.rank i < r then (x i s).1 else 0) -
    (∑ᶠ i, if p.key i = k ∧ p.rank i < r then (x i s).2 else 0)

def fee (x : Moves I) (r k : ℕ) (s : Bool) : ℕ :=
  min (p.weight x r k s / p.M) (cap I)

def charge (x : Moves I) (r : ℕ) (s : Bool) : ℕ :=
  ∑ᶠ i, if p.rank i = r then p.fee x (p.rank i) (p.key i) s else 0

def prefer (x : Moves I) (r : ℕ) : Bool :=
  decide (p.charge x r true ≤ p.charge x r false)

def rule (x : Moves I) : Moves I :=
  fun i s =>
    let f := p.fee x (p.rank i) (p.key i) s
    if p.prefer x (p.rank i) = s then (f + 1, 0) else (0, f)

lemma rule_bound (x : Moves I) (i : I) (s : Bool) :
    (p.rule x i s).1 ≤ cap I + 1 ∧ (p.rule x i s).2 ≤ cap I + 1 := by
  simp only [rule, fee]; split <;> simp

/-- Canonical moves. -/
def solve : Moves I :=
  (measure p.rank).wf.fix fun i ih =>
    p.rule (fun j => if h : p.rank j < p.rank i then ih j h else fun _ => (0, 0)) i

/-- Our choice of side per rank. -/
def favor : ℕ → Bool := p.prefer p.solve

private lemma rule_congr {x y : Moves I} {i : I}
    (h : ∀ j, p.rank j < p.rank i → x j = y j) :
    p.rule x i = p.rule y i := by
  have hw k s : p.weight x (p.rank i) k s = p.weight y (p.rank i) k s := by
    unfold weight
    refine congrArg₂ (· - ·) (congrArg (1 + ·) (finsum_congr fun j => ?_)) (finsum_congr fun j => ?_)
    all_goals split
    all_goals first | rfl | rename_i hj; rw [h j hj.2]
  have hf k s : p.fee x (p.rank i) k s = p.fee y (p.rank i) k s := by
    unfold fee; rw [hw]
  have hc s : p.charge x (p.rank i) s = p.charge y (p.rank i) s := by
    apply finsum_congr
    intro j
    split
    · rename_i h'; rw [h', hf]
    · rfl
  funext s
  have hp : p.prefer x (p.rank i) = p.prefer y (p.rank i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [prefer, decide_eq_true_eq, hc]
  simp only [rule, hf, hp]

lemma solve_eq : p.solve = p.rule p.solve := by
  funext i
  unfold solve
  rw [WellFounded.fix_eq]
  apply p.rule_congr
  intro j h
  exact dite_eq_left h

lemma eq_solve_iff (x : Moves I) : x = p.solve ↔ x = p.rule x := by
  refine ⟨fun h => h ▸ p.solve_eq, fun hx => ?_⟩
  funext i
  induction i using (measure p.rank).wf.induction with
  | h i ih =>
    rw [hx, p.solve_eq]
    exact p.rule_congr ih

end Balance
end OAI.Geometry.Langlands.EF.Assembly
