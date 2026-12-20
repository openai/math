module

public import OAI.NumberTheory.HeckeWeil.AR.Sun

/-!
# Interval projections and reflection of tightness

Clipping to an interval is metric projection. Thus tightness is detected by
norms of clips; thus it is reflected by monotone axial solar maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter Set
open scoped Topology

variable {X : Type*} [WBT X]

lemma projects_Icc (x : X) {a b : X} (h : a ≤ b) :
    Projects (Icc a b) x (x ⊓ b ⊔ a) := by
  refine ⟨⟨le_sup_right, sup_le inf_le_right h⟩, ?_⟩
  intro z hz
  have hi := (projects_inf x b).sq_le hz.2
  have hj := (projects_sup (x ⊓ b) a).sq_le hz.1
  have hc := cross_nonneg (show x ⊓ b ≤ x from inf_le_left)
    (show x ⊓ b ≤ x ⊓ b ⊔ a from le_sup_left)
  rw [cross, dist_self] at hc
  linarith

lemma projects_clip (x : X) {a b : ℝ} (h : a ≤ b) :
    Projects {y | InCap a b y} x (clip x a b) :=
  projects_Icc x (anchor_mono h)

lemma tight_iff_size (x : X) : Tight x ↔
    Tendsto (fun t => size (clip x (-t) t)) atTop (𝓝 (size x)) := by
  refine ⟨fun h => h.tendsto_clip.size, fun h => ?_⟩
  apply isClosed_tight.mem_of_tendsto (f := fun t => clip x (-t) t) (b := atTop) _ (.of_forall
    fun t => (capped_clip ..).tight)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), (h.pow 2).eventually_const_lt
    (sub_lt_self _ (sq_pos_of_pos hε))] with t ht ht'
  have hg := (projects_clip x ((neg_nonpos.mpr ht).trans ht)).sq_le
    (show InCap (-t) t (0 : X) from ⟨anchor_nonpos (neg_nonpos.mpr ht), anchor_nonneg ht⟩)
  rw [dist_origin, dist_origin] at hg
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

variable {C : Type*} [WBTCone C] {f : C → X}

lemma AxialSolar.tight_iff (hf : AxialSolar f) (hm : Monotone f)
    (x : C) : Tight (f x) ↔ Tight x := by
  simp only [tight_iff_size, ← hf.map_clip hm, hf.size]

end OAI.NumberTheory.HeckeWeil.AR
