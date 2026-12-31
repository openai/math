module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
import OAI.Analysis.Calculus.JointSpatial.TimeDependence
import OAI.Analysis.Calculus.JointSpatial.ParametricInverse
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.VectorCalculus.Adjugate
import OAI.Analysis.Calculus.JetBounds.Inverse


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.VortexLayer

variable {c : Chart} {I : Set ℝ}

theorem IsChart.dt_fderiv (hc : IsChart c I) (hI : Convex ℝ I)
    {H : ℝ → R3 → R3} (hH : SpatialContDiffOn 1 H (I ×ˢ univ))
    (hm : ∀ t ∈ I, ∀ x ∈ c.dom,
      HasDerivWithinAt (fun s => c.F s x) (H t (c.F t x)) I t)
    {t x} (ht : t ∈ I) (hx : x ∈ c.dom) :
    HasDerivWithinAt (fun s => fderiv ℝ (c.F s) x)
      ((fderiv ℝ (H t) (c.F t x)).comp (fderiv ℝ (c.F t) x)) I t := by
  have hf := hc.smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
  rw [← fderiv_comp x (hH.diff le_rfl ⟨ht, trivial⟩) (hc.diff ht hx)]
  exact time_deriv_fderiv hf (hH.comp hf (fun _ h => ⟨h.1, trivial⟩)) le_rfl
    hI.ordConnected hc.dom_open (fun _ hz _ hs => hm _ hs _ hz) hx ht

/-! ## Extension by zero -/

namespace Chart

/-- Supported relative to the domain of the chart. -/
def Supported (c : Chart) {E : Type*} [Zero E] (S : Set R3) (f : R3 → E) : Prop :=
  ∀ x ∈ c.dom, x ∉ S → f x = 0

lemma push_zero {c : Chart} {S} {E : Type*} [Zero E] {f : R3 → E} {L t y}
    (hs : c.Supported S f) (hy : y ∉ c.inside L t S) :
    c.push L t f y = 0 := by
  unfold push
  split
  · next h =>
      exact hs _ h.choose_spec.1 fun hm => hy ⟨_, hm, h.choose_spec⟩
  · rfl

end Chart

namespace ChartFits

variable {L : ℝ} (hc : ChartFits c I L)
include hc

theorem mem_box_F {t x} (ht : t ∈ I) (hx : x ∈ c.dom) : c.F t x ∈ perBox L := by
  apply ball_subset_perBox
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt (hc.small t ht x hx) (by linarith [hc.pos])

theorem labelAt_of_mem {t x y} (ht : t ∈ I) (hy : y ∈ perBox L) :
    c.LabelAt L t y x ↔ x ∈ c.dom ∧ y = c.F t x := by
  constructor
  · rintro ⟨hx, j, rfl⟩
    have h0 : c.F t x + perShift L 0 ∈ perBox L := by
      rw [perShift_zero, add_zero]
      exact mem_box_F hc ht hx
    have := (existsUnique_shift_mem_perBox hc.pos (c.F t x)).unique hy h0
    rw [this, perShift_zero, add_zero]
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact Chart.labelAt_self L t hx

theorem rel_of_labelAt {t x x' y} (ht : t ∈ I)
    (hx : c.LabelAt L t y x) (hx' : c.LabelAt L t y x') : c.Rel x x' := by
  obtain ⟨j, hj⟩ := exists_shift_mem_perBox hc.pos y
  apply (hc.eqv _ ht _ hx.1 _ hx'.1).mp
  exact ((labelAt_of_mem hc ht hj).mp (hx.shift j)).2.symm.trans
    ((labelAt_of_mem hc ht hj).mp (hx'.shift j)).2

theorem push_labelAt {t} (ht : t ∈ I) {E : Type*} [Zero E] {f : R3 → E}
    (hd : c.Descends f) {x y} (hx : c.LabelAt L t y x) :
    c.push L t f y = f x := by
  have h : ∃ z, c.LabelAt L t y z := ⟨x, hx⟩
  rw [Chart.push, dite_eq_left h]
  exact hd hx.1 h.choose_spec.1 (rel_of_labelAt hc ht hx h.choose_spec)

theorem per_push {t} (ht : t ∈ I) {E : Type*} [Zero E] {f : R3 → E}
    (hd : c.Descends f) : IsPer L (c.push L t f) := by
  rw [isPer_iff]
  intro z j
  by_cases h : ∃ x, c.LabelAt L t z x
  · obtain ⟨_, hx⟩ := h
    rw [push_labelAt hc ht hd (hx.shift j), push_labelAt hc ht hd hx]
  · have h' : ¬∃ x, c.LabelAt L t (z + perShift L j) x := by
      rintro ⟨x, hx⟩
      have hs := hx.shift (-j)
      rw [perShift_neg, add_neg_cancel_right] at hs
      exact h ⟨x, hs⟩
    rw [Chart.push, dite_eq_right h', Chart.push, dite_eq_right h]

omit hc in
private theorem continuous_dist : Continuous (fun q : R3 × R3 => perDist L q.1 q.2) := by
  have h := (continuous_perDist L (0 : R3)).comp (continuous_snd.sub continuous_fst)
  apply h.congr
  intro q
  change perDist L 0 (q.2 - q.1) = _
  rw [← perDist_add_right L 0 _ q.1, zero_add, sub_add_cancel]

theorem outside {S} (hS : c.Interior S) {t y} (ht : t ∈ I) (hy : y ∉ c.inside L t S) :
    ∀ᶠ p in 𝓝[I ×ˢ univ] (t, y), p.2 ∉ c.inside L p.1 S := by
  obtain ⟨K, hs, hK, hrep⟩ := hc.compact_rep hS
  have hf : ContinuousOn (fun q : (ℝ × R3) × R3 => c.F q.1.1 q.2) ((I ×ˢ univ) ×ˢ K) :=
    hc.smooth.continuousOn.comp (f := fun q : (ℝ × R3) × R3 => (q.1.1, q.2))
      (continuous_fst.fst.prodMk continuous_snd).continuousOn
      (fun _ h => ⟨h.1.1, hS.subset (hs h.2)⟩)
  have hd : ContinuousOn (fun q : (ℝ × R3) × R3 => perDist L (c.F q.1.1 q.2) q.1.2)
      ((I ×ˢ univ) ×ˢ K) :=
    (continuous_dist (L := L)).comp_continuousOn
      (f := fun q : (ℝ × R3) × R3 => (c.F q.1.1 q.2, q.1.2))
      (hf.prodMk continuous_fst.snd.continuousOn)
  have he := hK.eventually_forall_of_forall_eventually (x₀ := (t, y))
      (P := fun p z => (p, z) ∈ (I ×ˢ univ) ×ˢ K → perDist L (c.F p.1 z) p.2 ≠ 0) (by
    intro z hz
    apply eventually_nhdsWithin_iff.mp
    have h0 : perDist L (c.F t z) y ≠ 0 := by
      intro hh
      obtain ⟨j, hj⟩ := (perDist_eq_zero hc.pos).mp hh
      exact hy ⟨z, hs hz, hS.subset (hs hz), j, hj.symm⟩
    exact (hd ((t, y), z) ⟨⟨ht, trivial⟩, hz⟩).eventually_ne h0)
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with p hp he'
  rintro ⟨x, hx, hxd, j, hj⟩
  obtain ⟨z, hz, hr⟩ := hrep x hx
  apply he' z hz ⟨hp, hz⟩
  rw [← (hc.eqv p.1 hp.1 x hxd z (hS.subset (hs hz))).mpr hr]
  exact (perDist_eq_zero hc.pos).mpr ⟨j, hj.symm⟩

section
variable {t : ℝ} {E : Type*} [Zero E] {S : Set R3} {y : R3}

lemma push_F (ht : t ∈ I) {f : R3 → E} (hd : c.Descends f)
    {x} (hx : x ∈ c.dom) : c.push L t f (c.F t x) = f x :=
  hc.push_labelAt ht hd (Chart.labelAt_self L t hx)

/-- Vanishing on a spacetime neighborhood away from the image. -/
lemma push_outside (hS : c.Interior S)
    {f : ℝ → R3 → E} (hs : ∀ t ∈ I, c.Supported S (f t))
    (ht : t ∈ I) (hy : y ∉ c.inside L t S) :
    ∀ᶠ p in 𝓝[I ×ˢ univ] (t, y), c.push L p.1 (f p.1) p.2 = 0 := by
  filter_upwards [hc.outside hS ht hy, self_mem_nhdsWithin] with p hp hm
  exact Chart.push_zero (hs _ hm.1) hp

lemma push_outside_space (hS : c.Interior S)
    {f : R3 → E} (hs : c.Supported S f)
    (ht : t ∈ I) (hy : y ∉ c.inside L t S) :
    c.push L t f =ᶠ[𝓝 y] 0 := by
  have h : Tendsto (fun z => (t, z)) (𝓝 y) (𝓝[I ×ˢ univ] (t, y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      Eventually.of_forall fun _ => ⟨ht, trivial⟩⟩
  exact h.eventually (hc.push_outside hS (f := fun _ => f) (fun _ _ => hs) ht hy)

lemma push_outside_time (hS : c.Interior S)
    {f : ℝ → R3 → E} (hs : ∀ t ∈ I, c.Supported S (f t))
    (ht : t ∈ I) (hy : y ∉ c.inside L t S) :
    (fun s => c.push L s (f s) y) =ᶠ[𝓝[I] t] 0 := by
  have h : Tendsto (fun s => (s, y)) (𝓝[I] t) (𝓝[I ×ˢ univ] (t, y)) :=
    (continuousWithinAt_id.prodMk continuousWithinAt_const).tendsto_nhdsWithin
      (fun _ hm => ⟨hm, trivial⟩)
  exact h.eventually (hc.push_outside hS hs ht hy)

end

theorem cx_push {S} (hS : c.Interior S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → R3 → E} {k : ℕ∞ω} (hk : k ≤ ∞)
    (hf : SpatialContDiffOn k f (I ×ˢ c.dom))
    (hd : ∀ t ∈ I, c.Descends (f t))
    (hs : ∀ t ∈ I, c.Supported S (f t)) :
    SpatialContDiffOn k (fun t => c.push L t (f t)) (I ×ˢ univ) := by
  apply cxOn_of_nhds
  rintro ⟨t, y⟩ ⟨ht, -⟩
  by_cases hy : y ∈ c.inside L t S
  · obtain ⟨x, -, hx, j, rfl⟩ := hy
    have hi : (fderiv ℝ (fun z => c.F t z + perShift L j) x).IsInvertible := by
      rw [fderiv_add_const]
      exact hc.inv_fderiv ht hx
    obtain ⟨J, hJ, hJI, U, hy, ho, g, hg, -, hr⟩ :=
      (hc.smooth.add (cxOn_const (perShift L j))).exists_localInverse
        (by simp) le_rfl ht (hc.dom_open.mem_nhds hx) hi
    refine ⟨J ×ˢ U, ?_, ?_⟩
    · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod hJ (ho.mem_nhds hy)
    · apply (hf.comp (hg.of_le hk) (fun _ h => ⟨hJI h.1, (hr _ h.1 _ h.2).1⟩)).congr
      rintro s z ⟨hs, hz⟩
      filter_upwards [ho.mem_nhds hz] with w hw
      obtain ⟨hw, hw'⟩ := hr s hs w hw
      exact push_labelAt hc (hJI hs) (hd _ (hJI hs)) ⟨hw, j, hw'.symm⟩
  · refine ⟨{p | p.1 ∈ I ∧ p.2 ∉ c.inside L p.1 S}, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, outside hc hS ht hy] with p hp hp'
      exact ⟨hp.1, hp'⟩
    · apply (cxOn_const 0).congr
      rintro s z ⟨hs', hz⟩
      exact hc.push_outside_space hS (hs _ hs') hs' hz

end ChartFits

/-! ## Axes units and jet estimates -/

namespace IsChart

variable (hc : IsChart c I)
include hc

theorem eventually_dom {x} (t : ℝ) (hx : x ∈ c.dom) :
    ∀ᶠ z in 𝓝 0, x + c.ax t z ∈ c.dom := by
  apply (continuousAt_const (y := x) |>.add (c.ax t).continuous.continuousAt).eventually
  rw [Pi.add_apply, map_zero, add_zero]
  exact hc.dom_open.mem_nhds hx

theorem fderiv_axis {t} (ht : t ∈ I) (x z : R3) :
    fderiv ℝ (fun y => c.F t (x + c.ax t y)) z = c.L t (x + c.ax t z) :=
  fderiv_on_axis (hc.inv_ax ht) _ _ _

theorem fderiv_axis_zero {t} (ht : t ∈ I) (x) :
    fderiv ℝ (fun y => c.F t (x + c.ax t y)) 0 = c.L t x := by
  rw [hc.fderiv_axis ht, map_zero, add_zero]

end IsChart

namespace ChartBound

variable {K : ℝ} (hc : ChartBound c I K)
include hc

theorem K_pos : 0 < K := lt_of_lt_of_le zero_lt_one hc.one

theorem norm_L {t x} (ht : t ∈ I) (hx : x ∈ c.dom) : ‖c.L t x‖ ≤ K ^ 2 := by
  have h := (hc.gev t ht x hx 1).fderiv_le (inv_pos.mpr (K_pos hc)) le_rfl
  rwa [hc.fderiv_axis_zero ht, div_inv_eq_mul, ← sq] at h

theorem norm_inverse_L {t x} (ht : t ∈ I) (hx : x ∈ c.dom) :
    ‖(c.L t x).inverse‖ ≤ 10 * K ^ 4 := by
  rw [inverse_eq_adjug_of_det (hc.det_L ht hx), show K ^ 4 = (K ^ 2) ^ 2 by ring]
  exact (norm_adjug₃_le _).trans (by gcongr; norm_num; exact hc.norm_L ht hx)

theorem jet_L {t x} (ht : t ∈ I) (hx : x ∈ c.dom) (k) :
    JetBoundAt k 2 ((4 * K)⁻¹) (fun z => c.L t (x + c.ax t z)) 0 (4 * K ^ 2) := by
  have h := (hc.gev t ht x hx (k + 1)).fderiv_shrink (inv_pos.mpr (K_pos hc))
    (t := 1 / 2) (by norm_num) (by norm_num)
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), Real.rpow_two, Real.rpow_two,
    show ((1 : ℝ) - 1 / 2) ^ 2 * K⁻¹ = (4 * K)⁻¹ by ring,
    show K / ((1 / 2) ^ 2 * K⁻¹) = 4 * K ^ 2 by
      rw [div_eq_mul_inv, mul_inv, inv_inv]; ring] at h
  rwa [funext (hc.fderiv_axis ht x)] at h

theorem jet_inverse_L {t x} (ht : t ∈ I) (hx : x ∈ c.dom) (k) :
    JetBoundAt k 2 ((4 * K)⁻¹) (fun z => (c.L t (x + c.ax t z)).inverse) 0 (160 * K ^ 4) := by
  refine (((hc.jet_L ht hx k).adjug3.weaken ?_).congr ?_)
  · rw [show 3 * (4 * K ^ 2) ^ 2 = 48 * K ^ 4 by ring]
    gcongr
    norm_num
  · exact (hc.eventually_dom t hx).mono fun _ hz =>
      inverse_eq_adjug_of_det (hc.det_L ht hz)

omit hc in
/-- Jet radius bookkeeping for inversion in axes units. -/
private theorem radius {r : ℝ} (hK : 1 ≤ K) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ s, 0 < s ∧ s ≤ r ∧ s ≤ K⁻¹ ∧ 4 * (10 * K ^ 4) * K * s ≤ (K⁻¹) ^ 2 ∧
      2 * (10 * K ^ 4) * (r / (800 * K ^ 11)) ≤ s := by
  have h : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have h40 (n : ℕ) : 1 ≤ 40 * K ^ n := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ hK)
  refine ⟨r / (40 * K ^ 7), by positivity,
    div_le_self hr.le (h40 _), ?_, ?_, ?_⟩
  · field_simp
    exact hr'.trans (h40 6)
  · field_simp
    linarith only [hr']
  · apply le_of_eq
    field_simp
    norm_num

/-- Read a physical jet from its pullback to the flat chart. -/
theorem jet_physical {t x} (ht : t ∈ I) (hx : x ∈ c.dom)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : R3 → E} {σ r : ℝ} (hσ : 2 ≤ σ) (hr : 0 < r) (hr' : r ≤ 1)
    {k A} (hf : JetBoundAt k σ r (fun z => v (c.F t (x + c.ax t z))) 0 A) :
    JetBoundAt k σ (r / (800 * K ^ 11)) v (c.F t x) A := by
  obtain ⟨s, hs, hsr, hsK, hsmall, hρ⟩ := radius hc.one hr hr'
  have h := (hc.gev t ht x hx (k + 1)).mono le_rfl hσ le_rfl
  suffices JetBoundAt k σ (r / (800 * K ^ 11)) v (c.F t (x + c.ax t 0)) A by simpa
  apply JetBoundAt.left_shrink
    (by simp) (Nat.le_succ _) h _ _ hs hsK hsmall hρ (hf.shrink hsr) (g := v)
  · rw [hc.fderiv_axis_zero ht]
    exact hc.inv_L ht hx
  · rw [hc.fderiv_axis_zero ht]
    exact hc.norm_inverse_L ht hx

end ChartBound

theorem ChartFits.jet_push {L} (hc : ChartFits c I L)
    {K} (hb : ChartBound c I K) {t} (ht : t ∈ I)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hd : c.Descends f)
    {x y} (hx : c.LabelAt L t y x)
    {σ r : ℝ} (hσ : 2 ≤ σ) (hr : 0 < r) (hr' : r ≤ 1)
    {k A} (hf : JetBoundAt k σ r (fun z => f (x + c.ax t z)) 0 A) :
    JetBoundAt k σ (r / (800 * K ^ 11)) (c.push L t f) y A := by
  obtain ⟨hx, j, hj⟩ := hx
  have h : JetBoundAt k σ (r / (800 * K ^ 11)) (c.push L t f) (perShift L (-j) + y) A := by
    rw [add_comm, hj, perShift_neg, add_neg_cancel_right]
    apply hb.jet_physical ht hx hσ hr hr'
    exact hf.congr ((hc.eventually_dom t hx).mono fun _ hz =>
      hc.push_labelAt ht hd (Chart.labelAt_self L t hz))
  apply h.shift.congr
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [add_comm, (hc.per_push ht hd).perShift]

/-! ## Pulling back and passing to finer offsets -/

variable {K t : ℝ} {x : R3}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ} {σ r d A : ℝ}

lemma Chart.vertScale_eq_ax (hR : 0 < c.R t) (d) (y) :
    vertScale d y =
      c.ax t (((c.R t)⁻¹ • vertScale ((c.R t) ^ 3 * d)) y) := by
  rw [Chart.ax, smul_apply, smul_apply, map_smul,
    smul_inv_smul₀ hR.ne', vertScale_comp_apply,
    inv_mul_cancel_left₀ (pow_ne_zero _ hR.ne')]

/-- From axes to unit horizontal offsets. -/
lemma Chart.jet_vertScale (hR : 0 < c.R t)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ ((c.R t) ^ 3)⁻¹)
    {f : R3 → E} (hf : JetBoundAt k σ r (fun y => f (x + c.ax t y)) 0 A) :
    JetBoundAt k σ (r * c.R t) (fun y => f (x + vertScale d y)) 0 A := by
  let M := (c.R t)⁻¹ • vertScale ((c.R t) ^ 3 * d)
  have hm : ‖M‖ ≤ (c.R t)⁻¹ := by
    dsimp only [M]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    apply mul_le_of_le_one_right (by positivity)
    refine (norm_vertScale_le _).trans (max_le le_rfl ?_)
    rw [abs_of_nonneg (by positivity)]
    exact (le_inv_mul_iff₀ (pow_pos hR 3)).mp (by rwa [mul_one])
  have hm' : ‖M‖ * (r * c.R t) ≤ r :=
    (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by field_simp))
  have h0 : JetBoundAt k σ r (fun y => f (x + c.ax t y)) (M 0) A := by rwa [map_zero]
  refine (h0.precomp M hm').congr (Eventually.of_forall ?_)
  intro y
  dsimp only
  rw [Chart.vertScale_eq_ax hR]

lemma ChartBound.hjet_axis (hc : ChartBound c I K)
    (ht : t ∈ I) (hx : x ∈ c.dom)
    (hσ : 2 ≤ σ) (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℕ) :
    jetSeminorm k σ (r / K ^ 2) (fun y => c.F t (x + c.ax t y)) 0 ≤ r := by
  have hK := lt_of_lt_of_le zero_lt_one hc.one
  have ha : 0 ≤ r / K := by positivity
  have ha' : r / K ≤ 1 := (div_le_one hK).mpr (hr'.trans hc.one)
  rw [show r / K ^ 2 = (r / K) * K⁻¹ by ring]
  have hf := ((hc.gev t ht x hx k).mono le_rfl hσ le_rfl).hle
  apply (jetSeminorm_shrink ha ha').trans
  apply (mul_le_mul_of_nonneg_left hf ha).trans
  exact le_of_eq (div_mul_cancel₀ _ hK.ne')

lemma ChartBound.jet_pull (hc : ChartBound c I K)
    (ht : t ∈ I) (hx : x ∈ c.dom)
    (hσ : 2 ≤ σ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {v : R3 → E} (hv : JetBoundAt k σ r v (c.F t x) A) :
    JetBoundAt k σ (r / K ^ 2) (fun y => v (c.F t (x + c.ax t y))) 0 A := by
  refine JetBoundAt.comp' ?_ (hc.gev t ht x hx k).smooth (hc.hjet_axis ht hx hσ hr hr' k)
  simpa using hv

lemma ChartBound.jet_pull_vertScale (hc : ChartBound c I K)
    (ht : t ∈ I) (hx : x ∈ c.dom)
    (hσ : 2 ≤ σ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ ((c.R t) ^ 3)⁻¹)
    {v : R3 → E} (hv : JetBoundAt k σ r v (c.F t x) A) :
    JetBoundAt k σ (r * c.R t / K ^ 2) (fun y => v (c.F t (x + vertScale d y))) 0 A := by
  rw [mul_div_right_comm]
  exact Chart.jet_vertScale (f := fun z => v (c.F t z)) (hc.R_pos ht) (by positivity)
    hd hd' (hc.jet_pull ht hx hσ hr hr' hv)

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
