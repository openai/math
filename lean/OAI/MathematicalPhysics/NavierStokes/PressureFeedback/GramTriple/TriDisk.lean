module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.ConormalBounds.Extras

/-! # Triple operations for analytically varying frames -/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback.GramTriple

open Analysis.AsymptoticField PlaneKinematics Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

lemma disc_push {P : 𝓡 → GramTriple} (d : Disc P) {F} (f : Disc F) :
    Disc (fun z => (P z).push (F z)) :=
  ((f.mulVec d.fst.fst).prodMk (f.mulVec d.fst.snd)).prodMk (f.mulVec d.snd)

lemma disc_axial {P : 𝓡 → GramTriple} (d : Disc P)
    (i : Disc (fun z => (P z).D⁻¹)) {x} (dx : Disc x) :
    Disc (fun z => (P z).axial (x z)) := by
  simp only [GramTriple.axial, div_eq_mul_inv, ← GramTriple.D_sq, ← inv_pow]
  exact (d.snd.dot dx).mul (i.pow 2)

/-- Plane shape coordinates stay analytic as long as the two
Gram denominators stay in fixed valuation classes. -/
lemma disc_shape {r : 𝓡 → GramTriple} (dr : Disc r) (valid : (r 0).Valid)
    (D : ∀ z, ‖z‖ < 1 → ‖(r z).D‖ = ‖(r 0).D‖)
    (Q : ∀ z, ‖z‖ < 1 → ‖(r z).shape.Q‖ = ‖(r 0).shape.Q‖) :
    Disc fun z => (r z).shape := by
  have d : Disc fun z => (r z).d := dr.snd
  have b (z) (hz : ‖z‖ < 1) : ‖(r z).d ⬝ᵥ (r z).d‖ ≤ ‖(r 0).d ⬝ᵥ (r 0).d‖ := by
    rw [← GramTriple.D_sq, ← GramTriple.D_sq, norm_pow, norm_pow, D z hz]
  have rt : Disc (fun z => (r z).D) := Disc.csqrt (d.dot d) valid.dd_pos b
  have i := rt.inv_of_norm_le fun z hz => (D z hz).le
  have proj {v : 𝓡 → AsymptoticVector3} (hv : Disc v) : Disc fun z => (r z).proj (v z) :=
    hv.sub ((disc_axial dr i hv).smul d)
  have X : Disc fun z => (r z).X := proj dr.fst.fst
  have xx : Disc fun z => (r z).xx⁻¹ :=
    (X.dot X).inv_of_norm_le fun z hz => by
      have h : ‖(r z).xx⁻¹‖ = ‖(r 0).xx⁻¹‖ := Q z hz
      rw [norm_inv, norm_inv] at h
      exact (inv_injective h).le
  exact (xx.prodMk (xx.mul (X.dot (proj dr.fst.snd)))).prodMk rt

end PressureFeedback.GramTriple

end

end OAI.MathematicalPhysics.NavierStokes
