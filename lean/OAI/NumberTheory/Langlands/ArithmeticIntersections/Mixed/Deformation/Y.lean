module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Deforms
public import OAI.NumberTheory.Langlands.Cyc.Evaluate
import OAI.NumberTheory.Langlands.Cyc.Near
import OAI.NumberTheory.Langlands.BLine.HarmMax

/-!
# Reading disk deformation laws in mixed:deform notation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Deformation

open Cyc Filter Topology

variable [LMS.RevalueAPI.{0}] {B : Base} {s : Spindle B.R} {M : Marking B}
  {w : ℝ} {p : Nat.Primes} {e : (B.prime p).Eval} {m : SoloLeg}
  (D : Deformation s M w p e m) {z y : K p} {t : ℝ}

/-- The point in evaluated coordinates. -/
def Ypt (z : K p) (t : ℝ) : e.system ((s.X w).row D.pos) :=
  e.pt (D.Y z t)

lemma Ypt_bounds (ht : 0 ≤ t) : 0 ≤ D.Ypt z t ∧ D.Ypt z t ≤ shift 0 t := by
  unfold Ypt
  rw [← e.pt_scalarLat, ← e.pt_zero]
  exact ⟨e.pt_mono (D.window _ _ ht).1, e.pt_mono (D.window _ _ ht).2⟩

lemma Ypt_value (hz : Disk z) (ht : 0 ≤ t) :
    (s.X w).rank * rk (D.Ypt z t) = t * m.ℓ * (m.a - m.b/2) := by
  rw [Ypt, e.rank_pt, D.value hz ht,
    show ((s.X w).row D.pos).dim = (s.X w).rank from rfl, mul_div_cancel₀ _ D.pos.ne']
  ring

/-- Agreement using any lower bound on the natural-log valuation of the geometric
sum in the untilt. (Thus also at valuation infinity.) -/
lemma Ypt_agreement (hz : Disk z) (hy : Disk y) (ht : 0 ≤ t) {q : ℝ}
    (hq : ‖ev hy (geom z)‖ ≤ Real.exp (-q)) (h : t < m.b * Real.exp m.x * q) :
    D.Ypt z t = D.Ypt y t := by
  rw [norm_ev_geom, ← contact_iff_norm hz hy] at hq
  exact D.agreement hz hy ht hq h

lemma Ypt_constant (hb : 0 < m.b) {f : K p → K p} {g : K p → ℝ}
    (hz : Disk (f z)) (hf : ContinuousAt f z) (hg : BLine.HarmAt (BLine.pt z) g)
    (ht : 0 ≤ g z) :
    ∀ᶠ z' in 𝓝 z, D.Ypt (f z') (g z') = D.Ypt (f z) (g z) := by
  obtain ⟨q,hq⟩ := exists_gt (g z / (m.b * Real.exp m.x))
  rw [div_lt_iff₀' (mul_pos hb (Real.exp_pos _))] at hq
  filter_upwards [hf.eventually (hz.eventually_contact q),
    hf.norm.eventually (gt_mem_nhds hz), hg.constant_pt] with y hc hy hg'
  rw [hg']
  exact D.agreement hy hz ht hc hq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Deformation
