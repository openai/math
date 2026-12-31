module

public import OAI.NumberTheory.Langlands.BT.LimitComplete
public import OAI.Geometry.Langlands.BTCone.ConeDefs
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
import OAI.NumberTheory.Langlands.BT.Limit.Rep.LimitAnchor
import OAI.NumberTheory.Langlands.ResidualBasic
import OAI.NumberTheory.Langlands.UltraCAT0
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Geodesics and Busemann functions in tight limits

* Weak representatives respect interpolation, by the residual pseudometric.
* Busemann against strong ray passes, even on weak representatives.
* Cone structure passes.
-/

public section
namespace OAI.NumberTheory.Langlands.BT.Limit

open Geometry.Langlands

open _root_.Filter Topology

variable {ι : Type*} {u : Ultrafilter ι}
    {X : ι → Type*} [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)] [∀ i, BTMetric (X i)]
    {Y : Type*} [Zero Y] [MetricSpace Y]
    [Lattice Y] [Ranked Y] [BT Y] [BTMetric Y]
    {L : Limit u X Y} {x y : ∀ i, X i} {p q : Y}

theorem Rep.tendsto_pairing (hx : L.Rep x p) (hy : L.Strong y q) :
    Tendsto (fun i => pairing (x i) (y i)) u (𝓝 (pairing p q)) := by
  have h0 := Strong.zero L
  simp_rw [pairing, add_sub_right_comm]
  exact ((hx.anchored h0 hy).add ((hy.tendsto_dist h0).pow 2)).div_const _

section
variable [∀ i, CAT0 (X i)] [CAT0 Y]

protected theorem Rep.interp (hx : L.Rep x p) (hy : L.Rep y q) (t : ℝ) :
    L.Rep (fun i => interp (x i) (y i) t) (interp p q t) := by
  have ha := UltraLimit.represents_mk x (bounded_iff.mp hx.bounded)
  have hb := UltraLimit.represents_mk y (bounded_iff.mp hy.bounded)
  rw [hx.unique (L.rep_projection ha), hy.unique (L.rep_projection hb),
    ← L.hasResidual_projection.map_interp]
  exact L.rep_projection (ha.interp hb tendsto_const_nhds)

private theorem dist_interp_aux {Z : Type*} [MetricSpace Z] [CAT0 Z] (a b : Z) (t : ℝ) :
    dist a (interp a b t) = max 0 (min t 1) * dist a b := by
  rw [dist_comm, ← interp_clamp, dist_interp_left _ _ (le_max_left ..)
    (max_le zero_le_one (min_le_right ..))]

protected theorem Strong.interp (hx : L.Strong x p) (hy : L.Strong y q) (t : ℝ) :
    L.Strong (fun i => interp (x i) (y i) t) (interp p q t) := by
  rw [hx.iff_tendsto_dist (hx.rep.interp hy.rep t)]
  simp_rw [dist_interp_aux]
  exact (hx.tendsto_dist hy).const_mul _

private theorem error {Z : Type*} [MetricSpace Z] [Zero Z] [CAT0 Z]
    (ξ : Tits Z) (z : Z) {t : ℝ} (ht : 0 < t) :
    dist (ξ.busemann 0 z) (-pairing z (ξ.ray 0 t) / t) ≤ dist z 0 ^ 2 / (2 * t) := by
  have heq : -pairing z (ξ.ray 0 t) / t = ξ.Q 0 z t - dist z 0 ^ 2 / (2*t) := by
    rw [pairing, Tits.Q, ξ.dist_ray_base _ ht.le]; ring
  have h := ξ.Q_le 0 z ht
  rw [dist_comm] at h
  rw [Real.dist_eq, heq, abs_of_nonneg (by linarith)]
  linarith [ξ.busemann_le_Q 0 z ht]

omit [∀ i, BTMetric (X i)] [BTMetric Y] in
theorem Rep.tendsto_busemann_of_pairing (hx : L.Rep x p) {ξ : ∀ i, Tits (X i)} {η : Tits Y}
    (h : ∀ t, 0 < t → Tendsto (fun i => pairing (x i) ((ξ i).ray 0 t)) u
      (𝓝 (pairing p (η.ray 0 t)))) :
    Tendsto (fun i => (ξ i).busemann 0 (x i)) u (𝓝 (η.busemann 0 p)) := by
  obtain ⟨C, hC⟩ := hx.bounded
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl (a : ℝ) : Tendsto (fun t : ℝ => a ^ 2 / (2*t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  obtain ⟨t, ht, he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((hl C).add (hl (dist p 0))).eventually (gt_mem_nhds (show 0+0 < ε/2 by linarith)))).exists
  have hp := (h t ht).neg.div_const t
  filter_upwards [hC, Metric.tendsto_nhds.mp hp (ε/2) (half_pos hε)] with i hi hpi
  refine lt_of_le_of_lt (dist_triangle4 _ (- pairing (x i) ((ξ i).ray 0 t)/t)
    (- pairing p (η.ray 0 t)/t) _) ?_
  rw [dist_comm _ (η.busemann 0 p)]
  refine lt_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add_of_le_of_lt ((error _ _ ht).trans (show _ ≤ C ^ 2 / (2*t) by gcongr)) hpi)
    (error _ _ ht)) ?_
  change _ + _ < _ at he
  linarith

theorem Rep.tendsto_busemann (hx : L.Rep x p) {ξ : ∀ i, Tits (X i)} {η : Tits Y}
    (h : ∀ t, 0 < t → L.Strong (fun i => (ξ i).ray 0 t) (η.ray 0 t)) :
    Tendsto (fun i => (ξ i).busemann 0 (x i)) u (𝓝 (η.busemann 0 p)) :=
  hx.tendsto_busemann_of_pairing fun t ht => hx.tendsto_pairing (h t ht)

theorem Strong.tendsto_busemann (hx : L.Strong x p) {ξ : ∀ i, Tits (X i)} {η : Tits Y}
    (h : ∀ t, 0 < t → L.Rep (fun i => (ξ i).ray 0 t) (η.ray 0 t)) :
    Tendsto (fun i => (ξ i).busemann 0 (x i)) u (𝓝 (η.busemann 0 p)) := by
  apply hx.rep.tendsto_busemann_of_pairing
  intro t ht
  rw [pairing_comm]
  exact ((h t ht).tendsto_pairing hx).congr fun _ => pairing_comm ..

end

section
variable [∀ i, CAT0Cone (X i)] [CAT0 Y]

private theorem radial (hx : L.Rep x p) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q, IsRadialPoint p r q ∧ L.Rep (fun i => dilate r (x i)) q := by
  rcases le_total r 1 with k | k
  · simp_rw [← interp_zero_left _ hr k]
    refine ⟨_, ?_, L.rep_zero.interp hx r⟩
    rw [IsRadialPoint, dist_interp_left _ _ hr k, dist_interp_right _ _ hr k, dist_comm 0,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr k)]
    exact ⟨rfl, rfl⟩
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one k
  have hb : Bounded u (fun i => dilate r (x i)) := by
    obtain ⟨C, hC⟩ := hx.bounded
    exact ⟨r*C, hC.mono fun i hi => (dist_dilate_zero _ hr).le.trans
      (mul_le_mul_of_nonneg_left hi hr)⟩
  obtain ⟨q, hq⟩ := (L.rep_iff _).mpr hb
  refine ⟨q, ?_, hq⟩
  have h₁ : 0 ≤ r⁻¹ := by positivity
  have h₂ : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ k
  have g := L.rep_zero.interp hq r⁻¹
  simp_rw [interp_zero_left (dilate ..) h₁ h₂, dilate_dilate _ h₁ hr,
    inv_mul_cancel₀ hr'.ne', one_dilate] at g
  rw [IsRadialPoint, hx.unique g, dist_comm q (interp ..), dist_interp_left _ _ h₁ h₂,
    dist_interp_right _ _ h₁ h₂, dist_comm 0, abs_of_nonneg (sub_nonneg.mpr k)]
  constructor <;> field_simp

theorem cone [CompleteSpace (Full u X)] (L : Limit u X Y) : CAT0Cone Y where
  similar p q t h k := by
    obtain ⟨x, hx⟩ := L.strong_surj p
    obtain ⟨y, hy⟩ := L.strong_surj q
    have hz := Strong.zero L
    refine tendsto_nhds_unique ((hz.interp hx t).tendsto_dist (hz.interp hy t))
      (((hx.tendsto_dist hy).const_mul t).congr fun i => ?_)
    exact (CAT0Cone.similar _ _ _ h k).symm
  radial p _ hr := by
    obtain ⟨_, hx⟩ := L.surj p
    obtain ⟨_, g, _⟩ := radial hx hr
    exact ⟨_, g⟩

end

section
variable [∀ i, CAT0Cone (X i)] [CAT0Cone Y]

protected theorem Rep.dilate (hx : L.Rep x p) (t : ℝ) :
    L.Rep (fun i => dilate t (x i)) (dilate t p) := by
  obtain ⟨_, g, h⟩ := radial hx (le_max_right t 0)
  simpa only [g.eq (le_max_right ..), dilate_clamp] using h

protected theorem Strong.dilate (hx : L.Strong x p) (t : ℝ) :
    L.Strong (fun i => dilate t (x i)) (dilate t p) := by
  rw [(hx.rep.dilate t).strong_iff]
  simp_rw [← dilate_clamp t, dist_dilate_zero _ (le_max_right ..)]
  exact (hx.tendsto_dist (Strong.zero L)).const_mul _

end

theorem btc [CompleteSpace (Full u X)] [∀ i, BTCone (X i)] [CAT0 Y]
    (L : Limit u X Y) : BTCone Y := by
  have := L.cone
  refine ⟨?_⟩
  intro r p q hpq
  obtain ⟨x, hx⟩ := L.surj p
  obtain ⟨y, hy⟩ := L.surj q
  have h := L.rep_sup hx hy
  rw [sup_eq_right.mpr hpq] at h
  rw [← sup_eq_right]
  refine (L.rep_sup (hx.dilate r) (h.dilate r)).unique
    ((h.dilate r).congr (Eventually.of_forall fun i => ?_))
  exact (sup_eq_right.mpr (BTCone.dilate_mono r le_sup_left)).symm

end OAI.NumberTheory.Langlands.BT.Limit
