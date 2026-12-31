module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic
public import OAI.Analysis.Calculus.RightDerivative.Calculus
public import OAI.Analysis.Calculus.JetBounds.Taylor
public import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Ripple

open Set VortexLayer _root_.MeasureTheory
open scoped ContDiff Topology FastVector

variable {d : Rigging} {r : Ripple} {t : ℝ} {x y : R3}

namespace Weaves

/-- Displacement (or displacement derivative) as time integral. -/
def accum (v : ℝ → R3 → R2) (t : ℝ) (x : R3) :=
  ∫ s in release..t, v s x

variable {v : ℝ → R3 → R2} (w : Weaves d v)
include w

lemma continuous_time (hx : x ∈ d.U.dom) :
    ContinuousOn (fun t => v t x) (Icc release d.g) :=
  w.reg.continuousOn.comp (f := fun t => (t, x))
    (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, hx⟩

lemma reg_accum (h : d.OK) : SpatialContDiffOn ∞ (accum v) (Icc release d.g ×ˢ d.U.dom) := by
  rw [← uIcc_of_le h.rg]
  apply SpatialContDiffOn.primitive _ le_rfl h.chartU.chart.dom_open left_mem_uIcc
  rw [uIcc_of_le h.rg]
  exact w.reg

lemma dt_accum (h : d.OK) (hx : x ∈ d.U.dom) :
    HasDerivR (fun t => accum v t x) (fun t => v t x) (Icc release d.g) := by
  have c := w.continuous_time hx
  exact (continuousOnR_of_continuousOn c).hasDerivR_integral (c.intervalIntegrable_of_Icc h.rg)

omit w in
lemma short {f : ℝ → R2} {A : ℝ} (h : d.OK) (ht : t ∈ Icc release d.g)
    (hf : ∀ s ∈ Icc release d.g, ‖f s‖ ≤ A) :
    ‖∫ s in release..t, f s‖ ≤ A := by
  have hn : 0 ≤ A := (norm_nonneg _).trans (hf t ht)
  have hu : t ≤ 0.30 := ht.2.trans (h.gf.trans h.plan.timeline.2.2.2)
  have k : uIoc release t ⊆ Icc release d.g := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => hf s (k hs))).trans
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact mul_le_of_le_one_right hn (by unfold release; linarith)

lemma accum_size (h : d.OK) (ht : t ∈ Icc release d.g) (hx : x ∈ d.U.dom) :
    ‖accum v t x‖ ≤ d.p.tierBudget 113000 * d.p.r :=
  short h ht fun _ hs => w.size _ hs _ hx

/-- Only horizontal variation contributes after subtracting pure shear. -/
lemma deriv_shear (ht : t ∈ Icc release d.g) (hx : x ∈ d.U.dom) (s : ℝ) (u : R3) :
    ‖fderiv ℝ (v t) x (vertScale s u) - u 2 • (s • partialDeriv 2 (v t) x)‖ ≤
      d.p.V ^ (-0.5 : ℝ) * ‖hor u‖ := by
  rw [vertScale_apply, ← zero_add (s * u 2), put_add_right, map_add, map_smul]
  change ‖_ + _ • partialDeriv 2 (v t) x - _‖ ≤ _
  rw [smul_smul, mul_comm s, add_sub_cancel_right]
  simpa using w.horiz _ ht _ hx (put (hor u) 0) (by simp)

/-- Anisotropic gap bound for the wave. -/
def gap (d : Rigging) (u : R3) :=
  d.p.V ^ (-0.5 : ℝ) * ‖hor u‖ + |u 2| * (d.Q * (d.p.tierBudget 113000 * d.p.r))

attribute [trop_rule] gap.eq_1

lemma deriv_le (h : d.OK) (ht : t ∈ Icc release d.g) (hx : x ∈ d.U.dom) (u : R3) :
    ‖fderiv ℝ (v t) x u‖ ≤ gap d u := by
  have h₁ := w.deriv_shear ht hx 1 u
  rw [vertScale_one, one_apply_eq_self, one_smul] at h₁
  apply (norm_le_norm_sub_add _ (u 2 • partialDeriv 2 (v t) x)).trans
  refine add_le_add h₁ ?_
  have hQ : 0 < d.Q := by payfund [h.q, h.pitch]
  have h₂ := w.vertical _ ht _ hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQ.le)] at h₂
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  exact (inv_mul_le_iff₀ hQ).mp h₂

lemma lip (h : d.OK) (ht : t ∈ Icc release d.g) (hs : segment ℝ x y ⊆ d.U.dom) :
    ‖v t y - v t x‖ ≤ gap d (y - x) :=
  norm_sub_along_segment (fun _ hz => w.reg.diff (by simp) ⟨ht, hs hz⟩)
    fun _ hz => w.deriv_le h ht (hs hz) _

lemma accum_lip (h : d.OK) (ht : t ∈ Icc release d.g)
    (hs : segment ℝ x y ⊆ d.U.dom) :
    ‖accum v t y - accum v t x‖ ≤ gap d (y - x) := by
  have hi {z} (hz : z ∈ segment ℝ x y) : IntervalIntegrable (fun s => v s z) volume release t :=
    ((w.continuous_time (hs hz)).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  rw [accum, accum, ← intervalIntegral.integral_sub (hi (right_mem_segment ..))
    (hi (left_mem_segment ..))]
  exact short h ht fun _ hu => w.lip h hu hs

lemma accum_deriv (h : d.OK) (hx : x ∈ d.U.dom) (u : R3) :
    fderiv ℝ (accum v d.g) x u =
      ∫ s in release..d.g, fderiv ℝ (v s) x u := by
  have hv : SpatialContDiffOn ∞ v (uIcc release d.g ×ˢ d.U.dom) := by
    rw [uIcc_of_le h.rg]
    exact w.reg
  unfold accum
  rw [(SpatialContDiffOn.hasFDerivAt_interval hv
    (by simp) (h.chartU.chart.dom_open.mem_nhds hx)).fderiv]
  apply ContinuousLinearMap.intervalIntegral_apply
  exact ((hv.continuousOn_fderiv (by simp)).comp (f := fun t => (t, x))
    (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hx⟩)).intervalIntegrable

end Weaves

namespace GoodArea
variable (w : r.GoodArea d)
include w

lemma dt_B (h : d.OK) (hx : x ∈ d.U.dom) :
    HasDerivR (fun t => r.B d t x) (fun t => r.v d t x) (Icc release d.g) :=
  w.v.dt_accum h hx

lemma dt_Bp (h : d.OK) (hx : x ∈ d.U.dom) :
    HasDerivR (fun t => r.Bp d t x) (fun t => r.vp d t x) (Icc release d.g) :=
  w.vp.dt_accum h hx

lemma size_B (h : d.OK) (ht : t ∈ Icc release d.g) (hx : x ∈ d.U.dom) :
    ‖r.B d t x‖ ≤ d.p.tierBudget 113000 * d.p.r :=
  w.v.accum_size h ht hx

lemma size_Bp (h : d.OK) (ht : t ∈ Icc release d.g) (hx : x ∈ d.U.dom) :
    ‖r.Bp d t x‖ ≤ d.p.tierBudget 113000 * d.p.r :=
  w.vp.accum_size h ht hx

lemma reg_B (h : d.OK) (hx : x ∈ d.U.dom) : ContDiffAt ℝ ∞ (r.B d d.g) x :=
  (w.v.reg_accum h).smooth ⟨right_mem_Icc.mpr h.rg, hx⟩

lemma reg_Bp (h : d.OK) (hx : x ∈ d.U.dom) : ContDiffAt ℝ ∞ (r.Bp d d.g) x :=
  (w.vp.reg_accum h).smooth ⟨right_mem_Icc.mpr h.rg, hx⟩

/-- Differentiate final displacement with respect to flat z (`s = Q z`). -/
lemma axial (h : d.OK) (hx : x ∈ d.U.dom) :
    fderiv ℝ (r.B d d.g) x ez = d.Q • r.Bp d d.g x := by
  have hQ : 0 < d.Q := by payfund [h.pitch, h.q]
  change fderiv ℝ (Weaves.accum (r.v d) d.g) x ez = _
  rw [w.v.accum_deriv h hx, Bp, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun _ _ => (smul_inv_smul₀ hQ.ne' _).symm

lemma continuous_area (h : d.OK) : ContinuousOn (r.area d) d.U.dom := by
  intro x hx
  have h₁ := (w.reg_B h hx).continuousAt
  have h₂ := (w.reg_Bp h hx).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold Ripple.area
  fun_prop

omit w in
private lemma osc {B C : R3 → R2} {H δ : ℝ}
    (b : ‖B x‖ ≤ H) (c : ‖C y‖ ≤ H) (b' : ‖B y - B x‖ ≤ δ) (c' : ‖C y - C x‖ ≤ δ)
    (i j : Fin 2) :
    |B y i * C y j - B x i * C x j| ≤ δ * H + H * δ := by
  rw [show B y i * C y j - _ = (B y i - B x i) * C y j + B x i * (C y j - C x j) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul ((PiLp.norm_apply_le _ i).trans b') ((PiLp.norm_apply_le _ j).trans c)
      (abs_nonneg _) ((norm_nonneg _).trans b'))
    (mul_le_mul ((PiLp.norm_apply_le _ i).trans b) ((PiLp.norm_apply_le _ j).trans c')
      (abs_nonneg _) ((norm_nonneg _).trans b))

lemma osc_area (h : d.OK) (hs : segment ℝ x y ⊆ d.U.dom) :
    |r.area d y - r.area d x| ≤ d.p.tierBudget 113100 * d.p.r * Weaves.gap d (y - x) := by
  have hg := right_mem_Icc.mpr h.rg
  have hx := hs (left_mem_segment ..)
  have hy := hs (right_mem_segment ..)
  have hb := osc (w.size_B h hg hx) (w.size_Bp h hg hy)
    (w.v.accum_lip h hg hs) (w.vp.accum_lip h hg hs)
  rw [Ripple.area, Ripple.area, ← sub_div, sub_sub_sub_comm, abs_div,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hn : 0 ≤ Weaves.gap d (y - x) := (norm_nonneg _).trans (w.v.accum_lip h hg hs)
  exact (div_le_iff₀ (zero_lt_two : (0 : ℝ) < 2)).mpr
    ((abs_sub ..).trans ((add_le_add (hb 0 1) (hb 1 0)).trans (by payfund [hn])))

lemma size_area (h : d.OK) (hx : x ∈ d.U.dom) :
    |r.area d x| ≤ d.p.tierBudget 113100 * d.p.r ^ 2 := by
  have hg := right_mem_Icc.mpr h.rg
  have b i : |r.B d d.g x i| ≤ d.p.tierBudget 113000 * d.p.r :=
    (PiLp.norm_apply_le _ i).trans (w.size_B h hg hx)
  have c i : |r.Bp d d.g x i| ≤ d.p.tierBudget 113000 * d.p.r :=
    (PiLp.norm_apply_le _ i).trans (w.size_Bp h hg hx)
  rw [Ripple.area, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
    div_le_iff₀ zero_lt_two]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul]
  payfund [b 0, b 1, c 0, c 1]

end GoodArea

lemma descends_v (r : Ripple) (h : d.OK) (ht : t ∈ Icc release d.g) :
    d.U.Descends (r.v d t) := by
  have ht' := Icc_subset_Icc le_rfl h.gs ht
  have hc := h.chartU.chart.toIsChart
  intro x y hx hy he
  rw [v, v, hc.descends_L ht' hx hy he, hc.descends_F ht' hx hy he]

lemma descends_vp (r : Ripple) (h : d.OK) (ht : t ∈ Icc release d.g) :
    d.U.Descends (r.vp d t) := by
  intro x y hx hy he
  rw [vp, vp, partialDeriv, partialDeriv, (r.descends_v h ht).fderiv h.chartU.chart.dom_open hx hy he]

lemma descends_area (r : Ripple) (h : d.OK) :
    d.U.Descends (r.area d) := by
  intro x y hx hy he
  have hb : r.B d d.g y = r.B d d.g x := intervalIntegral.integral_congr
    fun _ ht => r.descends_v h (uIcc_of_le h.rg ▸ ht) hx hy he
  have hc : r.Bp d d.g y = r.Bp d d.g x := intervalIntegral.integral_congr
    fun _ ht => r.descends_vp h (uIcc_of_le h.rg ▸ ht) hx hy he
  rw [area, area, hb, hc]

end VorticityPreparation.LayerGeneration.Ripple

/-! ## Summing and comparing interval tests -/

namespace VorticityPreparation.LayerGeneration.Area

open Set

variable {a b l B C : ℝ} {f g : ℝ → R3}

lemma recentre {s : ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : a ≤ s) (hb : s ≤ b) {X Y : ℝ}
    (h₁ : ‖∫ t in a..s, f t‖ ≤ X) (h₂ : ‖∫ t in s..b, f t‖ ≤ Y) :
    ‖∫ t in a..b, f t‖ ≤ X + Y := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc le_rfl hb)).intervalIntegrable_of_Icc ha)
    ((hf.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hb)]
  exact (norm_add_le ..).trans (add_le_add h₁ h₂)

/-- Starting at the left endpoint, advance by full steps through
`G`, each with proportional cost. Possibly a short final step
with a fee. -/
lemma concat (hl : 0 < l) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (G : ℝ → Prop) (hga : G a)
    (hs : ∀ s, a ≤ s → G s → ∀ u ∈ Icc 0 l, s + u ≤ b →
      ‖∫ t in s..(s + u), f t‖ ≤ B * u + C ∧
      (u = l → G (s + u) ∧ ‖∫ t in s..(s + u), f t‖ ≤ B * u)) :
    ‖∫ t in a..b, f t‖ ≤ B * (b - a) + C := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / l)
  have small (s : ℝ) (ha : a ≤ s) (hb : s ≤ b) (hg : G s) (h : b - s ≤ l) :
      ‖∫ t in s..b, f t‖ ≤ B * (b - s) + C := by
    simpa using (hs s ha hg (b - s) ⟨sub_nonneg.mpr hb, h⟩ (by simp)).1
  suffices ∀ s, a ≤ s → s ≤ b → G s → b - s ≤ n * l → ‖∫ t in s..b, f t‖ ≤ B * (b - s) + C from
    this a le_rfl hab hga ((div_lt_iff₀ hl).mp hn).le
  clear hn
  induction n with
  | zero => exact fun s ha hb hg h => small s ha hb hg (h.trans (by simpa using hl.le))
  | succ n ih =>
    intro s ha hb hg h
    rcases le_total (b - s) l with t | t
    · exact small s ha hb hg t
    have p : s ≤ s + l := le_add_of_nonneg_right hl.le
    have q : s + l ≤ b := le_sub_iff_add_le'.mp t
    obtain ⟨ng, head⟩ := (hs s ha hg l ⟨hl.le, le_rfl⟩ q).2 rfl
    have tail := ih _ (ha.trans p) q ng (by push_cast at h; linarith only [h])
    exact (recentre (hf.mono (Icc_subset_Icc ha le_rfl)) p q head tail).trans
      (le_of_eq (by ring))

lemma compare_cell (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (near : ∀ t ∈ Icc a b, ‖f t - g t‖ ≤ B) :
    ‖∫ t in a..b, f t‖ ≤ B * (b - a) + ‖∫ t in a..b, g t‖ := by
  apply (norm_le_norm_sub_add ..).trans
  refine add_le_add ?_ le_rfl
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab)
    (hg.intervalIntegrable_of_Icc hab)]
  have hs : uIoc a b ⊆ Icc a b := uIoc_of_le hab ▸ Ioc_subset_Icc_self
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t h => near t (hs h))).trans
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]

end VorticityPreparation.LayerGeneration.Area

/-! ## Horizontal and vertical transfers -/

namespace VorticityPreparation.LayerGeneration.Area

open VortexLayer

lemma stretch_mvt {d A : ℝ} {f : R3 → R3} {x y : R3} (hd : d ≠ 0)
    (h : ∀ z ∈ segment ℝ x y, DJetAt 1 d f z A) :
    ‖f y - f x‖ ≤ A * ‖vertScale d⁻¹ (y - x)‖ := by
  have j : JetBoundOn 1 1 1 (fun z => f (vertScale d z)) (vertScale d ⁻¹' segment ℝ x y) A :=
    fun z hz => by simpa using (DJetAt.center (x := 0) (y := z) (h _ (by simpa using hz)))
  rw [map_sub]
  have p z (hz : z ∈ segment ℝ x y) : vertScale d⁻¹ z ∈ vertScale d ⁻¹' segment ℝ x y := by
    simpa [vertScale_cancel_inv hd]
  simpa only [vertScale_cancel_inv hd] using j.norm_sub_le_unit le_rfl
    ((convex_segment ..).linear_preimage (vertScale d).toLinearMap)
    (p y (right_mem_segment ..)) (p x (left_mem_segment ..))

end VorticityPreparation.LayerGeneration.Area

end

end OAI.MathematicalPhysics.NavierStokes
