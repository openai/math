module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Contours
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


namespace Interpolation

open Filter Topology Metric Set Complex

/-! ## Analyticity of a contour integral -/

lemma compact_boundary (a b c d : ℝ) : IsCompact (rectBoundary a b c d) :=
  (isCompact_uIcc.reProdIm ((finite_singleton _).insert _).isCompact).union
    (((finite_singleton _).insert _).isCompact.reProdIm isCompact_uIcc)

open MeasureTheory in
theorem analyticAt_rect {F : ℂ → ℂ → ℂ}
    {z : ℂ} {a b c d K : ℝ} {S : Set ℂ} (hab : a ≤ b) (hcd : c ≤ d) (hz : S ∈ 𝓝 z)
    (ha : ∀ w ∈ rectBoundary a b c d, AnalyticOnNhd ℂ (F · w) S)
    (hc : ∀ u ∈ S, ContinuousOn (F u) (rectBoundary a b c d))
    (hb : ∀ u ∈ S, ∀ w ∈ rectBoundary a b c d, ‖F u w‖ ≤ K) :
    AnalyticAt ℂ (fun u => rectIntegral a b c d (F u)) z := by
  have aux {p : ℝ → ℂ} {i j : ℝ} (h : i ≤ j) (hp : Continuous p)
      (hm : MapsTo p (uIcc i j) (rectBoundary a b c d)) :
      AnalyticAt ℂ (fun u => ∫ x in i..j, F u (p x)) z := by
    have hmem : ∀ᵐ x ∂(volume.restrict (Ioc i j)), p x ∈ rectBoundary a b c d := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hm (Icc_subset_uIcc (Ioc_subset_Icc_self hx))
    simp only [intervalIntegral.integral_of_le h]
    refine HolomorphicIntegralAt.analyticAt
      ⟨S,hz,fun u hu => ?_, hmem.mono fun x hx => ha _ hx, _, integrable_const K,
        hmem.mono fun x hx u hu => hb u hu _ hx⟩
    exact (((hc _ hu).comp hp.continuousOn hm).mono
      (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).aestronglyMeasurable measurableSet_Ioc
  have hor y (hy : y = c ∨ y = d) := aux (p := fun x => x + I*y)
    hab (by fun_prop) (fun _ hx => mem_rectBoundary_horiz hx hy)
  have vert x (hx : x = a ∨ x = b) := analyticAt_const (v := I) |>.mul
    (aux (p := fun y => x + I*y) hcd (by fun_prop) (fun _ hy => mem_rectBoundary_vert hx hy))
  exact (((hor c (.inl rfl)).sub (hor d (.inr rfl))).add (vert b (.inr rfl))).sub (vert a (.inl rfl))

theorem analyticAt_rect' {F : ℂ → ℂ → ℂ}
    {z : ℂ} {a b c d : ℝ} {S : Set ℂ} (hab : a ≤ b) (hcd : c ≤ d) (hz : S ∈ 𝓝 z)
    (ha : ∀ w ∈ rectBoundary a b c d, AnalyticOnNhd ℂ (F · w) S)
    (hc : ContinuousOn (fun p => F p.1 p.2) (S ×ˢ rectBoundary a b c d)) :
    AnalyticAt ℂ (fun u => rectIntegral a b c d (F u)) z := by
  obtain ⟨ε,hε,hs⟩ := nhds_basis_closedBall.mem_iff.mp hz
  obtain ⟨K,hK⟩ := ((isCompact_closedBall z ε).prod (compact_boundary a b c d))
    |>.exists_bound_of_continuousOn (hc.mono (Set.prod_mono hs Set.Subset.rfl))
  exact analyticAt_rect hab hcd (closedBall_mem_nhds _ hε)
    (fun w hw => (ha w hw).mono hs)
    (fun u hu => hc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hw => ⟨hs hu,hw⟩))
    (fun u hu w hw => hK (u,w) ⟨hu,hw⟩)

/-! ## Bounds on the divided difference -/

def strip (b : ℝ) := {z : ℂ | |z.re| < b}

lemma strip_open (b : ℝ) : IsOpen (strip b) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

lemma strip_convex (b : ℝ) : Convex ℝ (strip b) := by
  have he : strip b = Complex.reCLM ⁻¹' Set.Ioo (-b) b :=
    Set.ext (fun x => (show |x.re| < b ↔ _ from abs_lt))
  rw [he]
  exact (convex_Ioo ..).linear_preimage _

lemma dsym (f : ℂ → ℂ) (z w : ℂ) : dslope f z w = dslope f w z := by
  by_cases h : z = w
  · rw [h]
  · rw [dslope_of_ne f h, dslope_of_ne f (Ne.symm h), slope_comm]

variable {a b D : ℝ} {m : ℝ → ℕ} {M : ℕ}

namespace Blaschke

variable (hm : LogSparse m D) (hb : 0 < b) {z w : ℂ}
include hm hb

lemma ana (hz : z ∈ strip (b+1)) : AnalyticAt ℂ (blaschke m b) z :=
  analytic hm hb.le ((show |z.re| < b+1 from hz).trans (by linarith))

lemma ana_dslope (hz : z ∈ strip (b+1)) (hw : w ∈ strip (b+1)) :
    AnalyticAt ℂ (dslope (blaschke m b) z) w :=
  ((Complex.differentiableOn_dslope ((strip_open _).mem_nhds hz)).mpr
    (fun _ hw => (ana hm hb hw).differentiableAt.differentiableWithinAt))
    |>.analyticAt ((strip_open _).mem_nhds hw)

lemma norm_deriv (hz : z ∈ strip (b+1)) :
    ‖deriv (blaschke m b) z‖ ≤ 1 := by
  change |z.re| < b+1 at hz
  have hs (x : ℂ) (hx : x ∈ closedBall z 1) : |x.re| < b+2 := by
    have := Complex.abs_re_le_norm (x-z)
    rw [Complex.sub_re, ← dist_eq_norm] at this
    linarith [mem_closedBall.mp hx, abs_sub_abs_le_abs_sub x.re z.re]

  have ha : DifferentiableOn ℂ (blaschke m b) (closedBall z 1) := fun x hx =>
    (analytic hm hb.le (hs x hx)).differentiableAt.differentiableWithinAt
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (ha.diffContOnCl_ball Set.Subset.rfl)
    (fun x hx => norm_le hm hb.le (hs x (sphere_subset_closedBall hx)).le)

lemma norm_dslope (hz : z ∈ strip (b+1)) (hw : w ∈ strip (b+1)) :
    ‖dslope (blaschke m b) z w‖ ≤ 1 := by
  rcases eq_or_ne w z with rfl|h
  · rw [dslope_same]
    exact norm_deriv hm hb hz
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  rw [mul_comm, ← norm_smul, sub_smul_dslope]
  exact (strip_convex _).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => (ana hm hb hx).differentiableAt) (fun _ hx => norm_deriv hm hb hx) hz hw

end Blaschke

/-! ## The integral -/

namespace Boxes

variable (c : Boxes a b m M) (n : ℤ) {w z : ℂ}

@[expose] public def box : Set ℂ := Icc (-(a/2)) (a/2) ×ℂ Icc (c.h n) (c.h (n+1))
@[expose] public def edge : Set ℂ := rectBoundary (-(a/2)) (a/2) (c.h n) (c.h (n+1))
@[expose] public def inside : Set ℂ := Ioo (-(a/2)) (a/2) ×ℂ Ioo (c.h n) (c.h (n+1))

include c in
lemma lr : -(a/2) ≤ a/2 := by linarith [c.pos]
lemma bt : c.h n ≤ c.h (n+1) := by
  have := (c.bound (n+1)).1
  push_cast at this
  linarith [(c.bound n).2]

lemma edge_subset : c.edge n ⊆ c.box n := rectBoundary_subset c.lr (c.bt n)

public lemma re_box (hw : w ∈ c.box n) : |w.re| ≤ a/2 := abs_le.mpr hw.1

lemma inside_iy {y : ℝ} : iy y ∈ c.inside n ↔ y ∈ Ioo (c.h n) (c.h (n+1)) := by
  simp [inside, mem_reProdIm, half_pos c.pos]

public lemma unique_inside (y : ℝ) (hy : m y ≠ 0) : ∃! n, iy y ∈ c.inside n := by
  simp_rw [inside_iy]
  exact c.unique y hy

public lemma re_edge (hw : w ∈ c.edge n) : |w.re| ≤ a/2 :=
  c.re_box n (c.edge_subset n hw)

public lemma im_edge (hw : w ∈ c.edge n) : |w.im - n| ≤ 2 := by
  have := (c.bound (n+1)).2
  push_cast at this
  obtain ⟨h₁,h₂⟩ := (c.edge_subset n hw).2
  exact abs_le.mpr ⟨by linarith [(c.bound n).1], by linarith⟩

include c in
public lemma b_pos : 0 < b := c.pos.trans_le c.le

lemma strip_edge (hw : w ∈ c.edge n) : w ∈ strip (b+1) := by
  exact (c.re_edge n hw).trans_lt (by linarith [c.le,c.pos])

lemma b_ne (hw : w ∈ c.edge n) : blaschke m b w ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (c.lower n w hw))

def gauss (F : ℂ → ℂ) (z w : ℂ) := Complex.exp ((w-z)^2) * F w

def kernel (B F : ℂ → ℂ) (z w : ℂ) :=
  dslope B z w * gauss F z w / B w

def remainder (B F : ℂ → ℂ) (z w : ℂ) :=
  (w-z)⁻¹ * gauss F z w / B w

lemma kernel_id (B F : ℂ → ℂ) (h : w ≠ z) (hb : B w ≠ 0) :
    kernel B F z w = (w-z)⁻¹ * gauss F z w - B z * remainder B F z w := by
  rw [kernel, dslope_of_ne _ h, slope_def_field, remainder]
  have := sub_ne_zero.mpr h
  field_simp

open scoped Real

def circ (f : ℂ → ℂ) :=
  (2 * ↑π * Complex.I)⁻¹ * rectIntegral (-(a/2)) (a/2) (c.h n) (c.h (n+1)) f

/-- The divided-difference interpolation transform, with Gaussian. -/
public def cluster (F : ℂ → ℂ) (z : ℂ) :=
  c.circ n (kernel (blaschke m b) F z)

def rem (F : ℂ → ℂ) (z : ℂ) :=
  c.circ n (remainder (blaschke m b) F z)

@[expose] public def gaussianCost (b : ℝ) := Real.exp ((2*(b+1))^2 + 4)

public lemma gaussianCost_pos : 0 < gaussianCost b := Real.exp_pos _

variable {F : ℂ → ℂ} {L : ℝ}
variable (hm : LogSparse m D)

lemma norm_gaussian (hz : z ∈ strip (b+1)) (hw : w ∈ c.edge n) :
    ‖Complex.exp ((w-z)^2)‖ ≤
      gaussianCost b * Real.exp (-((z.im - n)^2)/2) := by
  rw [Complex.norm_exp, gaussianCost, ← Real.exp_add, Real.exp_le_exp, sq,
    Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have h₁ : (w.re-z.re)*(w.re-z.re) ≤ (2*(b+1))^2 := by
    obtain ⟨hw₁,hw₂⟩ := abs_lt.mp (show |w.re| < b+1 from c.strip_edge n hw)
    obtain ⟨hz₁,hz₂⟩ := abs_lt.mp (show |z.re| < b+1 from hz)
    rw [← sq]
    exact sq_le_sq' (by linarith) (by linarith)
  have h₂ : (w.im - n)^2 ≤ 4 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (c.im_edge n hw)
    nlinarith
  linarith [sq_nonneg ((w.im - n)+(w.im-z.im))]

include hm

lemma norm_kernel (hz : z ∈ strip (b+1)) (hw : w ∈ c.edge n) (hL : ‖F w‖ ≤ L) :
    ‖kernel (blaschke m b) F z w‖ ≤
      gaussianCost b * W n ^ M * L * Real.exp (-((z.im - n)^2)/2) := by
  rw [kernel, gauss, norm_div, norm_mul, norm_mul, div_eq_mul_inv]

  have hi : ‖blaschke m b w‖⁻¹ ≤ W n ^ M :=
    (inv_le_comm₀ (norm_pos_iff.mpr (c.b_ne n hw)) (by positivity)).mpr (c.lower n w hw)
  have hL' := (norm_nonneg _).trans hL
  have hpos := gaussianCost_pos (b := b)
  exact (mul_le_mul
    (mul_le_mul (Blaschke.norm_dslope hm c.b_pos hz (c.strip_edge n hw))
      (mul_le_mul (c.norm_gaussian n hz hw) hL (by positivity) (by positivity))
      (by positivity) (by positivity)) hi (by positivity) (by positivity)).trans_eq (by ring)

@[expose] public def clusterCost (b : ℝ) := gaussianCost b * (2 * (|b| + 2))
omit hm in
public lemma clusterCost_pos : 0 < clusterCost b :=
  mul_pos gaussianCost_pos (by positivity)

public lemma norm_cluster (hz : |z.re| ≤ b)
    (hL : ∀ w ∈ c.edge n, ‖F w‖ ≤ L) :
    ‖c.cluster n F z‖ ≤
      clusterCost b * W n ^ M * L * Real.exp (-((z.im - n)^2)/2) := by
  have hz' : z ∈ strip (b+1) := hz.trans_lt (by linarith)
  have hw : (c.edge n).Nonempty :=
    ⟨_, mem_rectBoundary_horiz left_mem_uIcc (.inl rfl)⟩
  have hL' := (norm_nonneg _).trans (hL hw.choose hw.choose_spec)
  have hpos := gaussianCost_pos (b := b)
  rw [cluster, circ, norm_mul]
  have ht := (c.bound (n+1)).2
  push_cast at ht
  have hp : 2 * (|(a/2)-(-(a/2))| + |c.h (n+1)-c.h n|) ≤ 2 * (|b| + 2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr c.lr), abs_of_nonneg (sub_nonneg.mpr (c.bt n)),
      abs_of_pos c.b_pos]
    linarith [(c.bound n).1, c.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    ((norm_rectIntegral_le (fun w hw => c.norm_kernel n hm hz' hw (hL w hw))).trans
      ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by unfold clusterCost; ring)))
  rw [norm_inv, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num only [norm_ofNat, mul_one]
  exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])

lemma b_cont : ContinuousOn (blaschke m b) (c.edge n) :=
  fun _ hw => (Blaschke.ana hm c.b_pos (c.strip_edge n hw)).continuousAt.continuousWithinAt

omit hm in
lemma edge_cont (hf : AnalyticOnNhd ℂ F (c.box n)) : ContinuousOn F (c.edge n) :=
  hf.continuousOn.mono (c.edge_subset n)

public lemma cluster_analytic (hf : AnalyticOnNhd ℂ F (c.box n)) (hz : |z.re| < b+1) :
    AnalyticAt ℂ (c.cluster n F) z := by
  have hz' : z ∈ strip (b+1) := hz
  obtain ⟨L,hL⟩ := (compact_boundary ..).exists_bound_of_continuousOn (c.edge_cont n hf)
  unfold cluster circ
  refine analyticAt_const.mul (analyticAt_rect (K := gaussianCost b * W n ^ M * L)
    c.lr (c.bt n) ((strip_open _).mem_nhds hz') ?_ ?_ ?_)
  · intro w hw z hz
    simp only [kernel, dsym _ _ w, gauss]
    exact ((Blaschke.ana_dslope hm c.b_pos (c.strip_edge n hw) hz).mul
      (((analyticAt_const.sub analyticAt_id).pow _).cexp.mul analyticAt_const))
        |>.div analyticAt_const (c.b_ne n hw)
  · intro z hz
    have hs : ContinuousOn (dslope (blaschke m b) z) (c.edge n) :=
      fun _ hw => (Blaschke.ana_dslope hm c.b_pos hz
        (c.strip_edge n hw)).continuousAt.continuousWithinAt
    exact (hs.mul (((continuousOn_id.sub continuousOn_const).pow _).cexp.mul
      (c.edge_cont n hf))).div (c.b_cont n hm) (fun _ hw => c.b_ne n hw)

  · intro z hz w hw
    have hL' := (norm_nonneg _).trans (hL w hw)
    have hpos := gaussianCost_pos (b := b)
    exact (c.norm_kernel n hm hz hw (hL w hw)).trans (mul_le_of_le_one_right
      (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))

lemma rem_analytic (hf : AnalyticOnNhd ℂ F (c.box n)) (hz : z ∉ c.edge n) :
    AnalyticAt ℂ (c.rem n F) z := by
  have ho : IsOpen (c.edge n)ᶜ := (compact_boundary ..).isClosed.isOpen_compl
  have hne {z w} (hz : z ∈ (c.edge n)ᶜ) (hw : w ∈ c.edge n) : w-z ≠ 0 :=
    sub_ne_zero.mpr (by rintro rfl; exact hz hw)
  unfold rem circ
  refine analyticAt_const.mul (analyticAt_rect' c.lr (c.bt n) (ho.mem_nhds hz) ?_ ?_)
  · intro w hw z hz
    exact (((analyticAt_const.sub analyticAt_id).inv (hne hz hw)).mul
      (((analyticAt_const.sub analyticAt_id).pow _).cexp.mul analyticAt_const))
        |>.div analyticAt_const (c.b_ne n hw)
  · exact (((continuousOn_snd.sub continuousOn_fst).inv₀ (fun _ h => hne h.1 h.2)).mul
      (((continuousOn_snd.sub continuousOn_fst).pow _).cexp.mul
        ((c.edge_cont n hf).comp continuousOn_snd (fun _ h => h.2)))).div
      ((c.b_cont n hm).comp continuousOn_snd (fun _ h => h.2))
      (fun _ h => c.b_ne n h.2)

lemma split (hf : AnalyticOnNhd ℂ F (c.box n)) (hz : z ∉ c.edge n) :
    c.cluster n F z = c.circ n (fun w => (w-z)⁻¹ * gauss F z w) -
      blaschke m b z * c.rem n F z := by
  have hne {w} (hw : w ∈ c.edge n) : w ≠ z := by rintro rfl; exact hz hw
  have h₁ : ContinuousOn (fun w => (w-z)⁻¹ * gauss F z w) (c.edge n) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (fun _ hw => sub_ne_zero.mpr (hne hw))).mul
      (((continuousOn_id.sub continuousOn_const).pow _).cexp.mul (c.edge_cont n hf))
  have h₂ : ContinuousOn (fun w => -blaschke m b z * remainder (blaschke m b) F z w)
      (c.edge n) :=
    continuousOn_const.mul (h₁.div (c.b_cont n hm) (fun _ hw => c.b_ne n hw))
  unfold cluster rem circ
  have e : EqOn (kernel (blaschke m b) F z)
      (fun w => (w-z)⁻¹ * gauss F z w + -blaschke m b z * remainder (blaschke m b) F z w)
      (c.edge n) := by
    intro w hw
    dsimp
    rw [kernel_id _ _ (hne hw) (c.b_ne n hw), neg_mul, sub_eq_add_neg]
  rw [rectIntegral_congr e, rectIntegral_add h₁ h₂, rectIntegral_const_mul (-_)]
  ring

omit hm in
lemma gauss_diff (hf : AnalyticOnNhd ℂ F (c.box n)) (z : ℂ) :
    DifferentiableOn ℂ (gauss F z) (c.box n) :=
  ((differentiableOn_id.sub_const _).pow _).cexp.mul hf.differentiableOn

lemma inside_eq (hf : AnalyticOnNhd ℂ F (c.box n)) (hz : z ∈ c.inside n) :
    c.cluster n F z = F z - blaschke m b z * c.rem n F z := by
  rw [c.split n hm hf (notMem_rectBoundary hz.1 hz.2)]
  congr 1
  have e := rectIntegral_cauchy hz.1 hz.2 (c.gauss_diff n hf z)
  simp_rw [div_eq_inv_mul (_ : ℂ)] at e
  rw [circ, e, inv_mul_cancel_left₀
    (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)]
  simp [gauss]

lemma outside_eq (hf : AnalyticOnNhd ℂ F (c.box n)) (hz : z ∉ c.box n) :
    c.cluster n F z = -(blaschke m b z * c.rem n F z) := by
  rw [c.split n hm hf (fun h => hz (c.edge_subset n h))]
  have hd : DifferentiableOn ℂ (fun w => (w-z)⁻¹ * gauss F z w) (c.box n) :=
    ((differentiableOn_id.sub_const _).inv (fun _ hw => sub_ne_zero.mpr (by
      rintro rfl; exact hz hw))).mul (c.gauss_diff n hf z)
  rw [circ, rectIntegral_zero, mul_zero, zero_sub]
  rw [uIcc_of_le c.lr, uIcc_of_le (c.bt n)]
  exact hd

lemma order_rem (hf : AnalyticOnNhd ℂ F (c.box n)) {y : ℝ} (hy : iy y ∉ c.edge n) :
    m y ≤ analyticOrderAt (blaschke m b * (-c.rem n F)) (iy y) := by
  rw [analyticOrderAt_mul
    (Blaschke.analytic hm c.b_pos.le (by rw [iy_re,abs_zero]; linarith [c.b_pos]))
    ((c.rem_analytic n hm hf hy).neg)]
  exact le_add_right (Blaschke.order hm c.b_pos.le y).ge

/-- The error, near any node interior to this contour, has a zero at the node
of at least its prescribed multiplicity. -/
public lemma cluster_inside (hf : AnalyticOnNhd ℂ F (c.box n)) {y : ℝ} (hy : iy y ∈ c.inside n) :
    m y ≤ analyticOrderAt (c.cluster n F - F) (iy y) := by
  have he : c.cluster n F - F =ᶠ[𝓝 (iy y)] blaschke m b * (-c.rem n F) := by
    have ho : IsOpen (c.inside n) := isOpen_Ioo.reProdIm isOpen_Ioo
    filter_upwards [ho.mem_nhds hy] with z hz
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, c.inside_eq n hm hf hz]
    ring
  rw [analyticOrderAt_congr he]
  exact c.order_rem n hm hf (notMem_rectBoundary hy.1 hy.2)

/-- At any node not interior to this contour, the interpolation transform itself
has a zero of the prescribed order or higher. -/
public lemma cluster_outside (hf : AnalyticOnNhd ℂ F (c.box n)) {y : ℝ} (hy : iy y ∉ c.inside n) :
    m y ≤ analyticOrderAt (c.cluster n F) (iy y) := by
  by_cases h : m y = 0
  · simp [h]
  have hne : iy y ∉ c.edge n := fun h' => c.b_ne n h' (Blaschke.zero hm c.b_pos.le h)

  have hd : iy y ∉ c.box n := by
    intro h'
    obtain ⟨hl,hr⟩ : y ∈ Icc (c.h n) (c.h (n+1)) := by simpa using h'.2
    have he (j : ℤ) : y ≠ c.h j := by rintro rfl; exact h (c.free j)
    exact hy ((c.inside_iy n).mpr ⟨hl.lt_of_ne (he _).symm, hr.lt_of_ne (he _)⟩)
  have he : c.cluster n F =ᶠ[𝓝 (iy y)] blaschke m b * (-c.rem n F) := by
    have hc : IsClosed (c.box n) := isClosed_Icc.reProdIm isClosed_Icc
    filter_upwards [hc.isOpen_compl.mem_nhds hd] with z hz
    rw [c.outside_eq n hm hf hz, Pi.mul_apply, Pi.neg_apply, mul_neg]
  rw [analyticOrderAt_congr he]
  exact c.order_rem n hm hf hne

end Boxes
end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
