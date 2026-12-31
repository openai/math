module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Local eligibility for launching

At points safe and sufficiently clear we have a patch free of
metric/coupler interference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch

set_option autoImplicit false
public section
noncomputable section
open scoped Dominance Price
open Filter Topology ER
open Ep (K)

theorem wave_congr (k : Shape) (s : Frozen) {x : X 4} {g g' : TenF}
    (h : g =ᶠ[𝓝 x] g') :
    k.wave s g x = k.wave s g' x := by
  have hi : s.input g x = s.input g' x := Frozen.input_congr_at h rfl
  cases k
  · exact congrArg Inp.cCoeff hi
  · exact congrArg Inp.xCoeff hi
  · exact congrArg Inp.eCoeff hi

variable [Epoch] {R : Region} {c : Clock} {k : Shape}
    {y : ℋ (X 4)} {C : ℋ (Coupler k)}

theorem patch_safe (hc : c.Good R) (hy : Ev (R.safeAt c.δ y))
    {z : ℋ (X 4)} (hz : Ev (dist z y ≤ 2 * √c.d)) :
    Ev (R.safeAt (0.25*c.δ) z) := by
  evt [hy, hz, hc.spare_sqrt 10] with hy hz hr
  exact hy.shift (by price!)

private theorem micro (hc : c.Good R) :
    Ev (Ep.shutter ^ (0.8 : ℝ) ≤ √c.d) := by
  have hd : 0 < Ep.dr := Epoch.tiny_pos _
  unfold Clock.d
  dominance only [hc.sub, hd, Ep.a_pos]

theorem patch_away (hc : c.Good R) (ha : Ev (Away R.rulings (3 * √c.d) y))
    {z : ℋ (X 4)} (hz : Ev (dist z y ≤ 2 * √c.d)) :
    Ev (Away R.rulings (Ep.shutter ^ (0.8 : ℝ)) z) := by
  evt [ha, hz, micro hc] with ha hz hm
  intro l hl t ht
  rw [dist_comm] at hz
  price! [dist_triangle y z (l.pt t), ha l hl t ht]

theorem patch_host (hc : c.Good R) (hy : Ev (R.safeAt c.δ y))
    (ha : Ev (Away R.rulings (3 * √c.d) y)) :
    Ev (∀ z, dist z y ≤ 2 * √c.d → R.actual z = R.host z) := by
  exact Ev.forall_imp.mpr fun _ hz =>
    hc.scope.away (patch_safe hc hy hz) (patch_away hc ha hz)

theorem eligible (hc : c.Good R) (hC : Coupler.Good R C) (hy : Ev (R.safeAt c.δ y))
    (ha : Ev (Away R.rulings (3 * √c.d) y))
    (z : ℋ (X 4)) (hz : Ev (dist z y ≤ √c.d)) :
    Ev (C.op R z = C.back R z) ∧ K.Tame z R.mesh 0 C.host := by
  have hz' : Ev (dist z y ≤ 2 * √c.d) := by
    evt [hz]
    price!
  have m : Margin (0.25*c.δ) := hc.scope.margin.mul (by norm_num) (by norm_num)
  have s := patch_safe hc hy hz'
  constructor
  · have he := hC.away _ m z s (patch_away hc ha hz')
    evt [he, hz, patch_host hc hy ha] with he hz hg
    refine Prod.ext (wave_congr k R.frozen ?_) he
    have hd : 0 < √c.d := Real.sqrt_pos.mpr c.pos
    have hm : z ∈ Metric.ball y (2 * √c.d) := by price! only [hd, hz]
    exact mem_of_superset (Metric.isOpen_ball.mem_nhds hm) fun x hx => hg x (le_of_lt hx)
  · have ht := (hC.tame _ m z s).1
    exact ⟨ht.smooth, ht.sym.cost (fun _ => by dominance only [R.mesh_pos])⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch
