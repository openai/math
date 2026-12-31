module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCDynamics
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCFrame

/-!
# Cyclotomic frames for ℚp representations

Statement of the fixed-annulus input replacing use of Cherbonnier-Colmez in
the P7 argument.

We parameterize by the circle map; closure theorem specializes to the
canonical `BdRPlus.ofCircle`.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF
open scoped Analysis.Langlands.MNA

variable [PeriodRings] [Theory] {p : ℕ} [Fact p.Prime]

/-- Map an annulus function to truncated periods. -/
def Band.truncate (b : Band p)
    (ofCircle : Bt p (Cp p) .unit →ₐ[ℚ_[p]] BdRPlus p)
    (J : ℕ) : b.R →ₐ[ℚ_[p]] Trunc p J :=
  (Trunc.proj p J).comp (ofCircle.comp b.center)

/-- Compatibility on jets: the coefficient is given in the frame by
applying binomial operators to the standard basis. -/
def Compatible (ofCircle : Bt p (Cp p) .unit →ₐ[ℚ_[p]] BdRPlus p)
    {b : Band p} {d : Type} [Fintype d] [DecidableEq d]
    (F : Frame b d) (D : Dynamics p d) : Prop :=
  ∀ J n, (F.U n).map (b.truncate ofCircle J) =
    F.B.map (b.truncate ofCircle J) * (D.coeff J n).map (Jet.val D.K J)

variable (p) in
/-- Cyclotomic frame input to P7. -/
structure API (ofCircle : Bt p (Cp p) .unit →ₐ[ℚ_[p]] BdRPlus p) : Prop where
  boundary (b : Band p) : Boundary b
  exists_frame (b : Band p) {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
      (ρ : Gp p →* Matrix d d ℚ_[p]) (hc : Continuous ρ) (hint : ∀ g, ‖ρ g‖ ≤ 1) :
    ∃ (F : Frame b d) (D : Dynamics p d),
      Matching ρ F ∧ Criterion ρ D ∧ Compatible ofCircle F D

end OAI.ArithmeticGeometry.Langlands.Sen.CC
