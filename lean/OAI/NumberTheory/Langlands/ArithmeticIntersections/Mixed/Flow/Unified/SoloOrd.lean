module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unity
import OAI.NumberTheory.Langlands.Alt
import OAI.NumberTheory.Langlands.Cyc.Near
import OAI.NumberTheory.Langlands.BLine.HarmMax

/-! Even ordinary equalities in cyclotomic disk deformation. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unified

open Arith Cyc _root_.MeasureTheory Filter Topology

variable [LMS.RevalueAPI.{0}]

private lemma eval_separate {R : Arith} {v : R.Place} (A : Row R.B) {x y : v.Lat A.bdl}
    (he : ∀ e : v.Eval, e.pt (A := A) x = e.pt (A := A) y) : x = y := by
  have h {a b : v.Lat A.bdl} (g : ∀ e : v.Eval, e.pt (A := A) a = e.pt (A := A) b) :
      a ≤ b := by
    apply inf_eq_left.mp
    apply eq_of_le_of_rk_ge inf_le_left
    rw [← Place.integral_value, ← Place.integral_value]
    apply le_of_eq
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    suffices e.value a / A.dim = e.value (a ⊓ b) / A.dim by
      exact (div_left_inj' A.dim_ne_zero).mp this
    rw [← e.rank_pt, ← e.rank_pt, e.pt_inf, g, inf_idem]
  exact le_antisymm (h he) (h fun e => (he e).symm)

variable {B : Base} {s : Spindle B.R} {d : Flow B s} {M : Marking B}
  {w : ℝ} {p : Nat.Primes} {m : SoloLeg}
  (h : d.Unified M) (hf : m.Fits p w)
  {z y : K p} {t : ℝ}
include h hf

lemma pos : 0 < (s.X w).rank := by
  obtain ⟨D,-⟩ := h w p (Classical.arbitrary _) m hf
  exact D.pos

lemma window (ht : 0 ≤ t) :
    0 ≤ d.soloY w p m z t ∧ d.soloY w p m z t ≤ (B.prime p).scalarLat (s.X w) t := by
  obtain ⟨D,e⟩ := h w p (Classical.arbitrary _) m hf
  rw [← e]
  exact D.window _ _ ht

lemma value (hz : Disk z) (ht : 0 ≤ t) :
    rk (d.soloY w p m z t) = t * ((m.a - m.b/2) * m.ℓ) := by
  have E (e : (B.prime p).Eval) : e.value (d.soloY w p m z t) = t * ((m.a - m.b/2) * m.ℓ) := by
    obtain ⟨D,r⟩ := h w p e m hf
    rw [← r]
    exact D.value hz ht
  simp_rw [← Place.integral_value, E]
  simp

lemma sample (k : ℤ) (ht : 0 ≤ t) :
    d.soloY w p m (base p k) t = (m.ramp s p w k).lat (B.prime p) t := by
  apply eval_separate ((s.X w).row (h.pos hf))
  intro e
  obtain ⟨D,r⟩ := h w p e m hf
  rw [← r]
  exact D.sample k ht

lemma sample_alt {ε : O p} (he : IsPrimitiveRoot (Tilt.sharp ε.val) p) (k : ℤ) (ht : 0 ≤ t) :
    d.soloY w p m (step k (ε.val - 1)) t = (m.ramp s p w k).lat (B.prime p) t := by
  apply eval_separate ((s.X w).row (h.pos hf))
  intro e
  obtain ⟨D,r⟩ := h w p e m hf
  rw [← r]
  exact D.sample_alt hf he k ht

lemma agreement (hz : Disk z) (hy : Disk y) (ht : 0 ≤ t) {q : ℝ}
    (hc : Contact q z y) (hq : t < m.b * Real.exp m.x * q) :
    d.soloY w p m z t = d.soloY w p m y t := by
  apply eval_separate ((s.X w).row (h.pos hf))
  intro e
  obtain ⟨D,r⟩ := h w p e m hf
  rw [← r]
  exact D.agreement hz hy ht hc hq

lemma constant {f : K p → K p} {g : K p → ℝ}
    (hz : Disk (f z)) (hc : ContinuousAt f z) (hg : BLine.HarmAt (BLine.pt z) g)
    (ht : 0 ≤ g z) :
    ∀ᶠ z' in 𝓝 z, d.soloY w p m (f z') (g z') = d.soloY w p m (f z) (g z) := by
  obtain ⟨q,hq⟩ := exists_gt (g z / (m.b * Real.exp m.x))
  rw [div_lt_iff₀' (mul_pos hf.pos (Real.exp_pos _))] at hq
  filter_upwards [hc.eventually (hz.eventually_contact q),
    hc.norm.eventually (gt_mem_nhds hz), hg.constant_pt] with y hy hd he
  rw [he]
  exact h.agreement hf hd hz ht hy hq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.Unified
