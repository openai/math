module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACOrdinary

/-!
# Joint lengths by actual counts

An additional result to read the ordinary laws of `Theorem`. Applies
whenever we have an ultrafilter-independent maximum rate `x`, in
particular to the conclusion of `Laws.lengths`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open Filter Ordinary

namespace Tally

variable {I D : Type} {s : I → Slot} (F : FieldOfWork) (G : Bases s) (p : Pole)

/-- The set bounded at p: exact bounds, no errors. -/
def box (n : ℕ) : Set (Frame s G n → Qbar) :=
  {a | ∀ m, a m ∈ F.K ∧ ∀ v : Place Qbar,
    v.val (a m) ≤ Real.exp (n.factorial * p.val (.inl v))}

open Classical in
/-- Test on this set. In flag addition we demand actual
decompositions, but give tolerance δ in the threshold. -/
def passes (δ : ℝ) (n : ℕ) : Expr (Marker s) → ℝ → (Frame s G n → Qbar) → Prop
  | .atom (.inl d), t, a => a ∈ box F G (p - t⁺ • d.val) n
  | .atom (.inr ⟨i,x⟩), t, a =>
    ∀ m, (s i).P.Vanishes (G i) x ⌊n.factorial * t⌋₊
      (fun g => a (Function.update m i g))
  | .const c, t, a => t ≤ c ∨ a = 0
  | .shift e c, t, a => passes δ n e (t-c) a
  | .scale e c _, t, a => passes δ n e (t/c) a
  | .inf e f, t, a => passes δ n e t a ∧ passes δ n f t a
  | .add e f, t, a =>
    ∀ r s, r+s < t-δ → ∃ b ∈ box F G p n, ∃ c ∈ box F G p n,
      b+c = a ∧ passes δ n e r b ∧ passes δ n f s c

variable (c : D → Condition s)

def sections (δ : ℝ) (n : ℕ) : Set (Frame s G n → Qbar) :=
  {a ∈ box F G p n | ∀ i, a ∈ box F G (c i).p.val n ∧
    passes F G (c i).p.val δ n (c i).e (c i).t a}

def value (δ : ℝ) (n : ℕ) : ℝ :=
  Real.log (sections F G p c δ n).ncard /
    (n.factorial * (Nat.card (Frame s G n) : ℝ) * degree F)

end Tally

/-- Then x is given by actual counts, in an iterated approximation:
use any sufficiently small positive tolerance, then sufficiently large n.
If the tests don't use flag addition, tolerance is irrelevant, so just
take the limit. -/
def TallyTheorem : Prop :=
  ∀ {I D : Type} [Finite I] [Finite D] {s : I → Slot}
    (F : FieldOfWork) (G : Bases s) (p : Pole) (c : D → Condition s)
    (x : ℝ), 0 ≤ x →
    (∀ u : Ultrafilter ℕ, u.toFilter ≤ atTop →
      IsGreatest (rates u F G p c) (ENNReal.ofReal x)) →
    (∀ δ n, (Tally.sections F G p c δ n).Finite ∧ 0 ∈ Tally.sections F G p c δ n) ∧
    ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧
      ∀ δ ∈ Set.Ioc 0 h, ∀ᶠ n in atTop, |Tally.value F G p c δ n - x| < ε

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
