module

public import OAI.NumberTheory.Langlands.Achievement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym
public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.Pull
public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriAPI

/-!
# Production of seeds by touching coupons
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Separation Tensor

variable {L m : ℕ} {F B : Type} [Field F] (S : Sheet F) {s : Assay F B}

/-- Small coupon, whose touch under grade dominance gives movements for a prescribed gate set `g`,
inside any subsystem containing the small pages. -/
def SeedSupply (M : Fabric s.C) [QLinear M.C] (p : B → ℕ+) (b : B)
    (γ H c ε : ℝ) (g : Finset (MatIso (Words L m) (Words L m))) : Prop :=
  ∃ (A : Row s.C) (x : s.Page p A), A.Same (s.bath b) ∧ x.Small ∧
    ∀ h : S.Sym s p, h.Dominates (s.bath b).grade → h.val x = S.vol x →
    ∀ (r : h.volume.Realization) (T : LMS M.C) (e : T.Embedding (M.pull r.S)),
    (∀ (D : Row M.C) (y : s.Page p (M.drop D)), y.Small → ∃ t : T D, M.view (e t) = r.point y) →
    Achievement T γ H c ε g

class SeedAPI : Prop where
  supply :
    ∃ γ : ℝ, 0 < γ ∧ ∃ H : ℝ, 0 < H ∧ ∃ c : ℝ, 0 < c ∧
    ∀ m : ℕ, 0 < m → ∀ (t : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ L in atTop,
    ∀ (g : Finset (MatIso (Words L m) (Words L m))), g.card ≤ t →
    ∀ {F B : Type} [Field F] [NumberField F] (S : Sheet F)
      (P : Price ℂ F), P.MetricLaw .trivial → (∀ K, S.raw K = Raw.ofPrice P) →
    ∀ (s : Assay F B) (M : Fabric s.C) [QLinear M.C] (p : B → ℕ+) (b : B),
    M.State (s.bath b) → (p b).val = Fintype.card (Words L m) →
    SeedSupply S M p b γ H c ε g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
