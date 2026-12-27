module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.HeatCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Geometry

/-! # Pseudohyperbolic disks and couplings

* `pane` is an étale coordinate; its hyperbolic area density.
* `pane_cosh`: cosh identity between a fixed observer and opposite points of a disk.
* `pane_couple`: coupling of two disks via rotation with distortion 1 + O(r²).

The last two estimates are crucial for uniform bounds in the proximal
approximation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

open UpperHalfPlane
open scoped ComplexConjugate

/-- Tiny positive radius. -/
def Tiny (r : ℝ) : Prop := r ∈ Ioc 0 (1/1000000)

variable {r : ℝ} {z : ℂ}

lemma tiny_often : ∀ᶠ r in 𝓝[>] (0:ℝ), Tiny r :=
  Ioc_mem_nhdsGT (by norm_num)

lemma Tiny.pos (hr : Tiny r) : 0 < r := hr.1

lemma Tiny.half (hr : Tiny r) : r < 1/2 :=
  hr.2.trans_lt (by norm_num)

lemma Tiny.one (hr : Tiny r) : r < 1 := hr.half.trans (by norm_num)

/-- Disk-to-half-plane Möbius coordinate. -/
def mob (p : ℍ) (z : ℂ) : ℂ :=
  (p - conj (p : ℂ) * z)/(1-z)

def unmob (p q : ℍ) : ℂ :=
  ((q:ℂ) - p) / ((q:ℂ) - conj (p:ℂ))

lemma mob_denom (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr (by rintro rfl; simp at hz)

lemma unmob_denom (p q : ℍ) : (q:ℂ) - conj (p:ℂ) ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  have he := congrArg Complex.im h
  rw [Complex.conj_im] at he
  change q.im = -p.im at he
  linarith [q.im_pos,p.im_pos]

lemma unmob_norm (p q : ℍ) : ‖unmob p q‖ = Real.tanh (dist q p / 2) := by
  rw [unmob,norm_div,tanh_half_dist, dist_eq_norm, dist_eq_norm]

lemma unmob_lt (p q : ℍ) : ‖unmob p q‖ < 1 := (unmob_norm p q).trans_lt (Real.tanh_lt_one _)

lemma mob_im (p : ℍ) (z : ℂ) :
    (mob p z).im = p.im * (1 - ‖z‖^2) / ‖1-z‖^2 := by
  rw [mob,Complex.div_im, ← sub_div, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  congr 1
  simp [Complex.normSq_apply]
  ring

lemma mob_pos (p : ℍ) (hz : ‖z‖ < 1) : 0 < (mob p z).im := by
  rw [mob_im]
  have := p.im_pos
  have := mob_denom hz
  have := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide : (2:ℕ) ≠ 0))
  positivity

lemma unmob_eq (p q : ℍ) (hz : ‖z‖ < 1) : unmob p q = z ↔ mob p z = q := by
  rw [unmob,mob, div_eq_iff (unmob_denom p q), div_eq_iff (mob_denom hz)]
  constructor <;> intro h <;> linear_combination -h

lemma pane_mob (p : ℍ) (hz : ‖(r:ℂ)*z‖ < 1) :
    pane r p z = chart (mob p (r*z)) := by
  rw [pane]
  congr 1
  rw [mob]
  have := mob_denom hz
  field_simp
  have he := Complex.re_add_im (p:ℂ)
  have he' := Complex.sub_conj (p:ℂ)
  change (p.re:ℂ) + p.im * Complex.I = p at he
  change _ = ((2*p.im:ℝ):ℂ) * Complex.I at he'
  push_cast at he'
  linear_combination (1 - (r:ℂ)*z) * he - ((r:ℂ)*z) * he'

lemma coe_pane (p : ℍ) (hz : ‖(r:ℂ)*z‖ < 1) :
    (pane r p z : ℂ) = mob p (r*z) := by rw [pane_mob p hz, coe_chart_apply (mob_pos p hz)]

@[simp] lemma pane_zero (r : ℝ) (p : ℍ) : pane r p 0 = p :=
  UpperHalfPlane.ext (by rw [coe_pane p (by simp)]; simp [mob])

def paneDom (r : ℝ) : Set ℂ := {z | ‖(r:ℂ)*z‖ < 1}

lemma open_paneDom : IsOpen (paneDom r) :=
  isOpen_lt ((continuous_const.mul continuous_id).norm) continuous_const

lemma hol_pane (p : ℍ) : HolOn (pane r p) (paneDom r) := by
  have hm : HolOn (fun z ↦ chart (mob p (r*z))) (paneDom r) := by
    intro z hz
    exact (chart.holAt (chart_mem.mpr (mob_pos p hz))).comp (f:=fun z ↦ mob p (r*z))
      ((holAt_const.sub (holAt_const.mul (holAt_const.mul holAt_id))).div
        (holAt_const.sub (holAt_const.mul holAt_id)) (mob_denom hz))
  exact hm.congr open_paneDom (fun _ hz ↦ pane_mob p hz)

namespace Tiny

variable (hr : Tiny r)
include hr

lemma coe_ne : (r:ℂ) ≠ 0 := by exact_mod_cast hr.pos.ne'

def patch (hr : Tiny r) (p : ℍ) : Chart ℍ :=
  Patch.mkMaps (pane r p) (fun q ↦ unmob p q / r) (paneDom r) univ
    open_paneDom isOpen_univ (hol_pane p)
    (fun q _ ↦
      let h := chart.symm.holAt (show q ∈ chart.target from trivial)
      ((h.sub holAt_const).div (h.sub holAt_const) (unmob_denom p q)).div holAt_const hr.coe_ne)
    (fun _ _ ↦ trivial) (fun q _ ↦ by
      change ‖(r:ℂ)*_‖ < 1
      rw [mul_div_cancel₀ _ hr.coe_ne]; exact unmob_lt ..)
    (by
      constructor
      · intro z hz
        rw [div_eq_iff hr.coe_ne, mul_comm z, unmob_eq _ _ hz, coe_pane p hz]
      · intro q _
        apply UpperHalfPlane.ext
        rw [coe_pane, mul_div_cancel₀ _ hr.coe_ne, ← unmob_eq _ _ (unmob_lt p q)]
        rw [mul_div_cancel₀ _ hr.coe_ne]
        exact unmob_lt ..)

@[simp] lemma patch_source (p) : (hr.patch p).source = paneDom r := rfl
@[simp] lemma patch_target (p) : (hr.patch p).target = univ := rfl
@[simp] lemma patch_fun (p) : (hr.patch p : ℂ → ℍ) = pane r p := rfl

lemma rz_norm (z : ℂ) : ‖(r:ℂ)*z‖ = r * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.pos.le]

lemma rz_le (hz : z ∈ W.disk) : ‖(r:ℂ)*z‖ ≤ r := by
  rw [hr.rz_norm]
  exact mul_le_of_le_one_right hr.pos.le (mem_closedBall_zero_iff.mp hz)

lemma dom : W.disk ⊆ paneDom r := fun _ hz ↦ (hr.rz_le hz).trans_lt hr.one

lemma patch_mem (p) : W.disk ⊆ (hr.patch p).source := hr.dom

lemma hol (p : ℍ) : HolOn (pane r p) W.disk :=
  (hol_pane p).mono hr.dom

lemma cont (p : ℍ) : ContinuousOn (pane r p) W.edge :=
  (hr.hol p).continuousOn.mono sphere_subset_closedBall

lemma lip (p : ℍ) : ∃ C, LipschitzOnWith C (pane r p) W.disk :=
  lipschitz_compact (isCompact_closedBall _ _) (fun z hz ↦ GoodMetric.of_chart (hr.patch p) z (hr.dom hz))

lemma inv_norm (p q) :
    ‖(hr.patch p).symm q‖ = Real.tanh (dist q p / 2) / r := by
  change ‖unmob p q / r‖ = _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.pos.le, unmob_norm]

end Tiny

def jac (r : ℝ) (z : ℂ) : ℝ := 4 * r ^ 2 / (1 - ‖(r:ℂ)*z‖^2)^2

lemma jac_nonneg (r : ℝ) (z : ℂ) : 0 ≤ jac r z := by unfold jac; positivity

lemma jac_pos (hr : Tiny r) (hz : z ∈ paneDom r) : 0 < jac r z := by
  have : 0 < 1 - ‖(r:ℂ)*z‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))
  have := hr.pos
  unfold jac; positivity

lemma deriv_pane (p : ℍ) (hz : z ∈ paneDom r) :
    deriv (UpperHalfPlane.coe ∘ pane r p) z =
      ((p:ℂ) - conj (p:ℂ)) * r / (1-r*z)^2 := by
  have he : UpperHalfPlane.coe ∘ pane r p =ᶠ[𝓝 z] (fun z ↦ mob p (r*z)) :=
    mem_of_superset (open_paneDom.mem_nhds hz) fun _ hw ↦ coe_pane p hw
  rw [he.deriv_eq]
  unfold mob
  have hd := (hasDerivAt_id' z).const_mul (r:ℂ)
  rw [((hd.const_mul (conj (p:ℂ))).const_sub (p:ℂ) |>.fun_div
    (hd.const_sub 1) (mob_denom hz)).deriv]
  ring

lemma im_pane (p : ℍ) (hz : z ∈ paneDom r) :
    (pane r p z).im = p.im * (1 - ‖(r:ℂ)*z‖^2) / ‖1-(r:ℂ)*z‖^2 := by
  change Complex.im _ = _
  rw [coe_pane p hz, mob_im]

lemma norm_sub_conj (p : ℍ) : ‖(p:ℂ) - conj (p:ℂ)‖ = 2*p.im := by
  rw [Complex.sub_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (show 0 ≤ 2*(p:ℂ).im from mul_nonneg (by norm_num) p.im_pos.le), Complex.norm_I, mul_one]; rfl

lemma jac_pane (hr : Tiny r) (p : ℍ) (hz : z ∈ paneDom r) :
    ‖deriv (UpperHalfPlane.coe ∘ pane r p) z‖ ^ 2 / (pane r p z).im ^ 2 = jac r z := by
  rw [deriv_pane p hz, norm_div, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.pos.le, im_pane p hz, norm_sub_conj, jac]
  have := mob_denom hz
  have := p.im_pos
  field_simp
  ring

lemma lintegral_pane (hr : Tiny r) (p : ℍ) {s : Set ℂ} (hs : MeasurableSet s)
    (hp : s ⊆ paneDom r) (F : ℍ → ℝ≥0∞) :
    ∫⁻ z in pane r p '' s, F z =
      ∫⁻ z in s, ENNReal.ofReal (jac r z) * F (pane r p z) := by
  refine (lintegral_patch (hr.patch p) hs hp F).trans ?_
  simp only [Tiny.patch_fun]
  exact setLIntegral_congr_fun hs (fun z hz ↦ by rw [jac_pane hr p (hp hz)])

private lemma conj_sq (p q : ℍ) :
    ‖(q:ℂ) - conj (p:ℂ)‖^2 = ‖(p:ℂ) - q‖^2 + 4*p.im*q.im := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  change (_ - _) * _ + (q.im - -p.im) * (q.im - -p.im) =
    _ + (p.im-q.im) * (p.im-q.im) + _
  ring

private lemma pane_cosh_point (p q : ℍ) (hz : z ∈ paneDom r) :
    Real.cosh (dist (pane r p z) q) =
      1 + ‖((p:ℂ)-q) + ((q:ℂ)-conj (p:ℂ)) * (r*z)‖^2 /
        (2 * p.im * q.im * (1 - ‖(r:ℂ)*z‖^2)) := by
  have := mob_denom hz
  have he : (pane r p z : ℂ) - q =
      (((p:ℂ)-q) + ((q:ℂ)-conj (p:ℂ)) * (r*z))/(1-r*z) := by
    rw [coe_pane p hz, mob]
    field_simp; ring
  rw [cosh_dist,dist_eq_norm,he,norm_div, im_pane p hz]
  field_simp

def stretch (r : ℝ) := (1+r^2)/(1-r^2)

lemma pane_cosh (hr : Tiny r) (p q : ℍ) (hz : z ∈ W.edge) :
    Real.cosh (dist (pane r p z) q) + Real.cosh (dist (pane r p (-z)) q) =
      2 * stretch r * Real.cosh (dist p q) := by
  have hz' := hr.dom (sphere_subset_closedBall hz)
  have hneg : -z ∈ paneDom r := by simpa [paneDom] using hz'
  rw [pane_cosh_point p q hz', pane_cosh_point p q hneg, mul_neg, mul_neg, ← sub_eq_add_neg,
    norm_neg, add_add_add_comm, ← add_div, parallelogram_law_with_norm ℝ, norm_mul, mul_pow,
    conj_sq, hr.rz_norm, mem_sphere_zero_iff_norm.mp hz, mul_one,
    stretch, cosh_dist, dist_eq_norm]
  have := p.im_pos
  have := q.im_pos
  have : 0 < 1 - r^2 := sub_pos.mpr (pow_lt_one₀ hr.pos.le hr.one (by decide))
  field_simp; ring

lemma Tiny.stretch_bounds (hr : Tiny r) :
    stretch r ∈ Icc (1:ℝ) (1 + 4*r^2) := by
  have hsq : r^2 < 1/2 := by nlinarith [hr.pos, hr.half]
  have h : 0 < 1 - r^2 := by linarith
  exact ⟨(le_div_iff₀ h).mpr (by nlinarith),
    (div_le_iff₀ h).mpr (by nlinarith [sq_nonneg r])⟩

lemma pane_move (hr : Tiny r) (p : ℍ) (hz : z ∈ W.disk) :
    dist (pane r p z) p ≤ 4 * r := by
  let d := dist (pane r p z) p
  have hc : Real.cosh d ≤ 1 + 4*r^2 := by
    rw [pane_cosh_point p p (hr.dom hz), sub_self, zero_add, norm_mul, norm_sub_conj]
    simp only [add_le_add_iff_left]
    have hs : ‖(r:ℂ)*z‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (hr.rz_le hz) _
    have hs' : 1/2 < 1 - ‖(r:ℂ)*z‖^2 := by nlinarith [hr.pos,hr.half]
    have := p.im_pos
    have : 0 < 1 - ‖(r:ℂ)*z‖^2 := by linarith
    field_simp
    nlinarith [sq_nonneg r]
  rw [← mul_div_cancel₀ d (show (2:ℝ) ≠ 0 by norm_num),
    Real.cosh_two_mul, Real.cosh_sq] at hc
  have hd := Real.self_le_sinh_iff.mpr (by unfold d; positivity : 0 ≤ d/2)
  change d ≤ 4*r
  nlinarith [hr.pos]

private lemma sinh_stretch {x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) :
    t * Real.sinh x ≤ Real.sinh (t*x) := by
  rcases hx.eq_or_lt with rfl|hx'
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx'
    Real.continuous_sinh.continuousOn (fun x _ ↦ Real.hasDerivAt_sinh x)
  rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx'.ne'] at he
  have hcx : Real.cosh c ≤ Real.cosh x := Real.cosh_le_cosh.mpr (by
    rw [abs_of_pos hc.1,abs_of_pos hx']; exact hc.2.le)
  rw [show t*x = x+(t-1)*x by ring, Real.sinh_add]
  have h1 : Real.sinh x ≤ Real.sinh x * Real.cosh ((t-1)*x) :=
    le_mul_of_one_le_right (Real.sinh_nonneg_iff.mpr hx) (Real.one_le_cosh _)
  have hx2 := mul_nonneg (sub_nonneg.mpr ht) hx
  have h2 : (t-1)*Real.sinh x ≤ Real.cosh x * Real.sinh ((t-1)*x) := by
    rw [← he, mul_left_comm]
    exact mul_le_mul hcx (Real.self_le_sinh_iff.mpr hx2) hx2 (Real.cosh_pos _).le
  linarith

private lemma mob_pair (p q : ℍ) (v u : ℂ)
    (hv : ‖v‖ < 1) (hu : ‖u‖ = 1)
    (he : u * ((p:ℂ) - conj (q:ℂ)) = (q:ℂ) - conj (p:ℂ)) :
    dist (mob p v) (mob q (v*u)) ≤
      dist (p:ℂ) q * (1 + ‖v‖^2) / (‖1-v‖ * ‖1-v*u‖) := by
  rw [dist_eq_norm, dist_eq_norm, mob, mob,
    div_sub_div _ _ (mob_denom hv) (mob_denom (by simpa [hu] : ‖v*u‖ < 1)),
    norm_div, norm_mul]
  have he' :
      ((p:ℂ) - conj (p:ℂ)*v) * (1-v*u) - ((q:ℂ) - conj (q:ℂ)*(v*u)) * (1-v) =
        ((p:ℂ)-q) + (conj ((p:ℂ)-q)) * v^2 * u := by
    rw [map_sub]
    linear_combination -v * he
  rw [mul_comm (1-v), he']
  apply div_le_div_of_nonneg_right ((norm_add_le ..).trans ?_) (by positivity)
  rw [norm_mul, norm_mul, norm_pow, hu, mul_one, Complex.norm_conj, mul_add, mul_one]

lemma pane_couple (hr : Tiny r) (p q : ℍ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ W.edge,
      dist (pane r p z) (pane r q (z*u)) ≤ stretch r * dist p q := by
  let u := ((q:ℂ)-conj (p:ℂ)) / ((p:ℂ)-conj (q:ℂ))
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (unmob_denom q p)),
      ← Complex.norm_conj, map_sub, starRingEnd_self_apply, norm_sub_rev]
  refine ⟨u,hu,fun z hz ↦ ?_⟩
  let v := (r:ℂ)*z
  have hv : ‖v‖ = r := by rw [hr.rz_norm, mem_sphere_zero_iff_norm.mp hz, mul_one]
  have hv' := hv.trans_lt hr.one
  have hw : ‖(r:ℂ)*(z*u)‖ = r := by rw [← mul_assoc, norm_mul, hu, mul_one, hv]
  have hw' := hw.trans_lt hr.one
  have hpair := mob_pair p q v u hv' hu (div_mul_cancel₀ _ (unmob_denom q p))
  rw [hv] at hpair
  have hp := p.im_pos
  have hq := q.im_pos
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
  rw [← Real.sinh_le_sinh, mul_div_assoc]
  apply le_trans _ (sinh_stretch (by positivity) hr.stretch_bounds.1)
  rw [sinh_half_dist, sinh_half_dist, coe_pane p hv', coe_pane q hw', ← mul_assoc (r:ℂ)]
  apply (div_le_div_of_nonneg_right hpair (by positivity)).trans
  have hi :
      (pane r p z).im * (pane r q (z*u)).im =
        p.im*q.im * ((1-r^2)/(‖1-v‖*‖1-v*u‖))^2 := by
    rw [im_pane p hv',im_pane q hw',hv,hw,← mul_assoc (r:ℂ)]
    unfold v; ring
  rw [← mul_assoc] at hw'
  have := mob_denom hv'
  have : 1 - v*u ≠ 0 := mob_denom hw'
  have : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.pos.le hr.one (by decide))
  rw [hi,Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), stretch]
  exact le_of_eq (by field_simp)

end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
