module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet

/-!
# The cylinder and fixed zooms

Changing units is a translation on the cylinder. Basic coordinate
identities and scaling of weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false
@[expose] public section
noncomputable section

open AP SmoothBranching.Ultra
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- From cylinder at zoom `r` to cylinder at original scale. -/
def tick (r : ℝ) (p : Pt) : Pt :=
  ((Real.log r + p.t, p.x), p.q)

/-- From AP at zoom `r` to cylinder at original scale. -/
def place (r : ℝ) (p : AP.Pt) : Pt := tick r (fromAP p)

lemma tick_one (p : Pt) : tick 1 p = p :=
  Prod.ext (Prod.ext (by simp [tick]) rfl) rfl

lemma tick_sub (r : ℝ) (p q : Pt) : tick r p - tick r q = p - q :=
  Prod.ext (Prod.ext (add_sub_add_left_eq_sub ..) rfl) rfl

lemma tick_jet {k : ℕ} {p : Hy AP.Pt} (r : Hy ℝ) {g : Hy (AP.Pt → Pt)}
    (h : JetAt .base k 1 g p) :
    JetAt .base k 1 (fun q => tick r (g q) - tick r (g p)) p :=
  (AuxJet.centered h).congr (.of_forall (.of_forall fun _ => tick_sub ..))

lemma tick_ap {r : ℝ} (hr : 0 < r) (p : Pt) : (tick r p).ap = p.ap.zoom r := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change Real.exp (Real.log r + p.t) = _
    rw [Real.exp_add, Real.exp_log hr]; rfl
  · change p.x * Real.exp (-(Real.log r + p.t)) = r⁻¹ * (p.x * Real.exp (-p.t))
    rw [neg_add, Real.exp_add, Real.exp_neg (x := Real.log r), Real.exp_log hr, mul_left_comm]

lemma place_ap {r : ℝ} {p : AP.Pt} (hr : 0 < r) (hp : 0 < p.v) :
    (place r p).ap = p.zoom r := by
  rw [place, tick_ap hr, ap_fromAP hp]

lemma place_v {r : ℝ} {p : AP.Pt} (hr : 0 < r) (hp : 0 < p.v) :
    Real.exp (place r p).t = r * p.v :=
  congrArg AP.Pt.v (place_ap hr hp)

lemma cyl_place {r : ℝ} {p : AP.Pt} (s : Raw) (hr : 0 < r) (hp : 0 < p.v) :
    (cyl s (place r p)).zoom p.v⁻¹ = (s (p.zoom r)).zoom r := by
  rw [cyl, ← State.zoom_mul, place_ap hr hp, place_v hr hp, mul_left_comm,
    inv_mul_cancel₀ hp.ne', mul_one]

lemma rpow_bound {r : Hy ℝ} {a b : ℝ} (hr : Ev (1 ≤ r)) (h : a ≤ b) :
    r ^ a ≲ r ^ b :=
  .of_le (hr.mono fun hi => Real.rpow_nonneg (zero_le_one.trans hi) _)
    (hr.mono fun hi => Real.rpow_le_rpow_of_exponent_le hi h)

lemma sigma_decay {r t : Hy ℝ} {t₀ β : ℝ} {j : ℕ}
    (hr : Ev (1 ≤ r)) (ht : Near (𝓝 t₀) t) (h : -(j : ℝ) / 16 ≤ β) :
    σ (Real.log r + t) ^ j ≲ r ^ β := by
  have hc : ContinuousAt (fun t => σ t ^ j) t₀ :=
    (continuousAt_id.neg.div_const _).rexp.pow _
  have b := (rpow_bound hr h).mul (AuxJet.near_real (ht.map_nhds hc))
  simp only [mul_one] at b
  refine Bound.trans (.of_ev_eq ?_) b
  filter_upwards [hr] with _ hr
  rw [σ, σ, Real.rpow_def_of_pos (zero_lt_one.trans_le hr),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
