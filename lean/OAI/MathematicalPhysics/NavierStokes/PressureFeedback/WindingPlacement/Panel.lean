module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.LaunchDerivative
import OAI.Analysis.AsymptoticField.SpacetimeFrames

/-!
# Panel normalizations

Frame prices from a wide panel controlling a motion; basic properties
of such a motion (`Pane`).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open MovingDomain
open Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

theorem panel_mono [Params] {h v h' v'} (h₁ : h ≤ h') (v₁ : v ≤ v') :
    panel h v ⊆ panel h' v' :=
  Set.prod_mono .rfl (window_mono h₁ v₁)

variable {Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {p : 𝓡 × AsymptoticVector3} {A d c : ℝ}

/-- Frame jet whenever the directions cover the corresponding spatial window. -/
theorem window_bar {Q} (f : JetBound Q Y p A) (hd : 0 < d) (hc : 0 < c)
    (sub : ∀ v ∈ window (d/c) ((d^2)⁻¹/c), (0, v) ∈ Q) :
    JetBound Q (fun x => Geo.bar d (frame Y x)) p (c*A) := by
  rw [mul_comm, ← div_inv_eq_mul]
  refine Geo.jet_frame_mul f (inv_pos.mpr hc) _ fun i => ?_
  rw [Prod.smul_mk, smul_zero]
  refine sub _ (window_smul (a := d) (b := (d^2)⁻¹) ?_ ?_ ?_)
  · have v (j) : ‖(asymptoticUnitVec i : AsymptoticVector3) j‖ ≤ 1 :=
      (norm_le_pi_norm ..).trans (by rw [asymptoticUnitVec, Pi.norm_single, norm_one])
    constructor
    · rw [norm_asymptoticVector2, max_le_iff, Geo.scale]
      simpa [Matrix.mulVec_diagonal, hd] using And.intro
        (mul_le_of_le_one_right hd.le (v 0)) (mul_le_of_le_one_right hd.le (v 1))
    · simpa [Geo.scale, Matrix.mulVec_diagonal, hd] using
        mul_le_of_le_one_right (show 0 ≤ (d^2)⁻¹ by positivity) (v 2)
  all_goals rw [Geo.norm_rod (inv_pos.mpr hc), div_eq_inv_mul]

section
variable [a : Params]

theorem panel_bar {H V} (f : JetBound (panel H V) Y p A) (hd : 0 < d) (hc : 0 < c)
    (h : d/c ≤ H) (v : (d^2)⁻¹/c ≤ V) :
    JetBound (panel H V) (fun x => Geo.bar d (frame Y x)) p (c*A) :=
  window_bar f hd hc fun _ m =>
    ⟨by simpa using (Real.exp_pos _).le, window_mono h v m⟩

theorem Clarity.bar [LaunchLabels.Address] {S t}
    (w : Clarity d S t) {x} (hx : x ∈ LaunchLabels.Address.disk) :
    JetBound (widePanel d) (fun y => Geo.bar d (frame (Function.uncurry S) y))
      (t, x) (Real.exp (a.S 225)) := by
  rw [← mul_one (Real.exp _)]
  exact panel_bar (w.jet hx) (lt_of_lt_of_le zero_lt_one w.depth) (Real.exp_pos _)
    (by rw [div_eq_mul_inv, ← Real.exp_neg])
    (by rw [div_eq_mul_inv, ← Real.exp_neg])

end

/-! ## Pane to motion -/
namespace Pane

open LaunchLabels (Address)
open Set
variable [Params] [LaunchLabels.Address]
variable {F : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {D : 𝓡 → ℝ}
  {U : Set 𝓡} {cmd : 𝓡 → Col (VJet 2)} (f : Pane D U F cmd)

include f

lemma move (op : OpenRep (U ×ˢ Address.disk)) :
    Move (U ×ˢ Address.disk) (Function.uncurry F) where
  op := op
  reg := f.reg
  inj _ _ x _ y := (f.at' x.1).inj x.2 y.2
  vol _ x := (f.at' x.1).det x.2
  det _ x := ne_zero_of_eq_one ((f.at' x.1).det x.2)

lemma incident (t) (ht : t ∈ U) (x) (hx : x ∈ Address.disk) :
    MovingDomain.dot (Function.uncurry F) (t, x) = VJet.ceval (cmd t) (F t x) :=
  ((f.at' ht).jet hx).reg.hasDerivAt_dot.unique (f.ode ht hx)

lemma nocurl [HarmCol] (op : OpenRep Address.disk) (y) (hy : y ∈ U ×ˢ Address.disk) :
    curlY (Function.uncurry F) (MovingDomain.dot (Function.uncurry F)) y = 0 := by
  obtain ⟨t, x⟩ := y
  let H := VJet.ceval (cmd t)
  have ev : EqOn (freeze (MovingDomain.dot (Function.uncurry F)) t) (H ∘ F t) Address.disk :=
    fun z hz => incident f t hy.1 z hz
  have q := f.at' hy.1
  have r : RegularAt (F t) x := (q.jet hy.2).reg.freeze
  change curlAt (F t) (freeze _ t) x = 0
  rw [curlAt_congr .rfl (ev.eventuallyEq_of_mem (op.isOpen.mem_nhds hy.2))]
  exact (curlAt_comp (Y := id) r (ne_zero_of_eq_one (q.det hy.2)) .id
    (VJet.cjet_ceval ..).reg).trans (curlAt_id.trans (VJet.ccurl_ceval _ _))

end Pane
end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
