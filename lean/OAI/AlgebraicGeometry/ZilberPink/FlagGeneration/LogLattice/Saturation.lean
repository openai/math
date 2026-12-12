module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Germs

/-!
# A saturation test on matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

variable {A S n : Type} [CommRing A] [CommRing S] [DecidableEq n] [Fintype n]

/-- No simultaneous defect over the smaller ring. -/
def Sat (p : A →+* ℂ) (g : A[X]) (F : ℂ → Matrix n n ℂ) : Prop :=
  ∀ T : Matrix n n A[X],
    (∀ c, ev p c g = 0 → F c * T.map (ev p c) = 0) →
    ∀ c, ev p c g = 0 → T.map (ev p c) = 0

omit [DecidableEq n] in
lemma Sat.reflect {p : S →+* ℂ} (φ : A →+* S) {g : A[X]} {F : ℂ → Matrix n n ℂ}
    (h : Sat p (g.map φ) F) :
    Sat (p.comp φ) g F := by
  intro T k
  specialize h (T.map (mapRingHom φ))
  simp_rw [ev_map, mat_ev_map] at h
  exact h k

lemma Sat.of_unit {p : A →+* ℂ} {g : A[X]} {F : ℂ → Matrix n n ℂ}
    (h : ∀ c, ev p c g = 0 → IsUnit (F c)) : Sat p g F := fun _ k c hc =>
  (h c hc).mul_right_inj.mp ((k c hc).trans (mul_zero _).symm)
