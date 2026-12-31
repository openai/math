module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.AngularAPI
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Pole subtraction for the matrix wave inverse

Solution operator at unit frequency for Xh2.2. Provider: `Pole.theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio.Pole

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra _root_.Filter _root_.Set MeasureTheory Micro Zoom Cyl EAlg
open Complex (I)
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "H" => Ten ℝ
local notation "C" => Ten ℂ

/-!
## Residue multiplier and pole subtraction
-/

section

def bump (y : Y) : ℝ := χ ((20:ℝ) • y) / 100
def root (y : Y) := √(rad y^2 + bump y)

lemma bump_cd : ContDiff ℝ ∞ bump :=
  (χ_cd.comp (by fun_prop)).div_const _

lemma bump_range (y : Y) : bump y ∈ Icc 0 (1/100) := by
  obtain ⟨h, h'⟩ := χ_range ((20:ℝ) • y)
  unfold bump
  constructor <;> linarith

lemma bump_high {y : Y} (h : 1/10 ≤ rad y) : bump y = 0 := by
  rw [bump, χ_high (by rw [rad_smul]; norm_num; linarith), zero_div]

lemma arg_pos (y : Y) : 0 < rad y^2 + bump y := by
  by_cases h : rad y ≤ 1/20
  · rw [bump, χ_low (by rw [rad_smul]; norm_num; linarith)]
    positivity
  · push Not at h
    nlinarith [(bump_range y).1]

lemma rad_sq_cd : ContDiff ℝ ∞ (fun y : Y => rad y ^ 2) := by
  simp_rw [rad_sq]; unfold dotProduct; fun_prop

lemma root_cd : ContDiff ℝ ∞ root :=
  (rad_sq_cd.add bump_cd).sqrt (fun y => (arg_pos y).ne')

lemma root_pos (y : Y) : 0 < root y := Real.sqrt_pos.mpr (arg_pos y)
lemma root_neg (y : Y) : root (-y) = root y := by simp [root, bump, χ_neg]
lemma root_sq (y : Y) : root y^2 = rad y^2 + bump y := Real.sq_sqrt (arg_pos y).le

def side (q : X) : Y := -sp q
def surf (y : Y) : X := tx (root y) (-y)
def dif (q : X) := q 0 - root (side q)

lemma side_cd : ContDiff ℝ ∞ side := (contDiff_pi.mpr (fun i : Fin 3 => contDiff_apply ℝ ℝ i.succ)).neg
lemma dif_cd : ContDiff ℝ ∞ dif := (by fun_prop : ContDiff ℝ ∞ (fun q : X => q 0)).sub
  (root_cd.comp side_cd)
lemma surf_cd : ContDiff ℝ ∞ surf := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · exact root_cd
  exact (contDiff_apply ℝ ℝ _).neg

lemma side_surf (y : Y) : side (surf y) = y := by simp [side, surf]
lemma side_neg (q : X) : side (-q) = -side q := rfl
lemma dif_surf (y : Y) : dif (surf y) = 0 := by rw [dif, side_surf]; exact sub_self _

lemma rad_sum (q : X) : rad q^2 = q 0 ^ 2 + rad (side q)^2 := by
  nth_rw 1 [← tx_sp q]
  rw [rad_tx, Real.sq_sqrt (by positivity), side, rad_neg]

def rim := {y : Y | rad y ∈ Icc (1/5) 2}

lemma rim_compact : IsCompact rim := by
  refine (isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) ?_
  intro y h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans h.2

lemma zero_not_rim : (0 : Y) ∉ rim := by norm_num [rim]

lemma surf_rim {y : Y} (h : surf y ∈ ringBand) : y ∈ rim := by
  have e := rad_sum (surf y)
  rw [side_surf, show surf y 0 = root y from rfl, root_sq] at e
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := bump_range y
  constructor <;> nlinarith [rad_nonneg y]

lemma surf_eq {y : Y} (h : y ∈ rim) : surf y = Profile.freq y := by
  rw [surf, root, bump_high (by linarith [h.1]), add_zero, Real.sqrt_sq (rad_nonneg _)]
  rfl

/-! ### Matrix residue factor -/

def poly (q : X) := rad (side q)^2 - q 0 ^ 2

lemma poly_cd : ContDiff ℝ ∞ poly := (rad_sq_cd.comp side_cd).sub (by fun_prop)

lemma quad_mink (q : X) : quadChar (mink + 0) q = poly q := by
  rw [add_zero, quadChar, mat_mink, inv_eta]
  have : eta 4 *ᵥ q = tx (-(q 0)) (sp q) := by
    funext i
    rw [eta_mulVec_apply]
    cases i using Fin.cases
    · rfl
    · simp [sp]
  rw [this]
  nth_rw 1 [← tx_sp q]
  rw [tx_dot, poly, side, rad_neg, rad_sq]
  ring

lemma high_null {q : X} (h : q ∈ ringBand) (hp : poly q = 0) : 1/10 < rad (side q) := by
  unfold poly at hp
  nlinarith [rad_nonneg (side q), rad_sum q, h.1]

/-- Frequency splitting weight, vanishing on the negative sheet. -/
def window (q : X) := ψ q * (q 0 + root (side q)) / root (side q)
def extra (q : X) := bump (side q) / poly q
def weight (q : X) := -(ψ q * (1 + extra q) / root (side q))
/-- Symbol numerator; `factor_id` for the key identities. -/
def factor (q : X) := act (weight q • res 0 q)

lemma root_comp_cd : ContDiff ℝ ∞ (fun q => root (side q)) := root_cd.comp side_cd

lemma window_cd : ContDiff ℝ ∞ window :=
  (ψ_cd.mul ((contDiff_apply ℝ ℝ 0).add root_comp_cd)).div root_comp_cd
    (fun _ => (root_pos _).ne')

lemma extra_cd {q : X} (h : q ∈ ringBand) : ContDiffAt ℝ ∞ extra q := by
  by_cases hp : poly q = 0
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [(continuous_rad.comp side_cd.continuous).continuousAt.eventually
      (lt_mem_nhds (high_null h hp))] with x hx
    rw [extra, bump_high hx.le, zero_div]
  · exact (bump_cd.comp side_cd).contDiffAt.div poly_cd.contDiffAt hp

lemma window_symm (q : X) : window q + window (-q) = 2 * ψ q := by
  simp only [window, ψ_neg, side_neg, root_neg, Pi.neg_apply]
  field_simp [(root_pos _).ne']
  ring

lemma ψ_off {q : X} (h : q ∉ ringBand) : ψ q = 0 :=
  not_not.mp (fun g => h (ψ_support g))

lemma window_off {q : X} (h : q ∉ ringBand) : window q = 0 := by
  simp [window, ψ_off h]

lemma factor_off {q : X} (h : q ∉ ringBand) : factor q = 0 := by
  simp [factor, weight, ψ_off h]

lemma ring_ne {q : X} (h : q ∈ ringBand) : q ≠ 0 := by
  rintro rfl
  norm_num [ringBand] at h

lemma factor_cd : ContDiff ℝ ∞ factor := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases h : q ∈ ringBand
  · have w : ContDiffAt ℝ ∞ weight q := ((ψ_cd.contDiffAt.mul
      (contDiffAt_const.add (extra_cd h))).div root_comp_cd.contDiffAt (root_pos _).ne').neg
    exact act.contDiff.comp_contDiffAt _ (w.smul
      (res_cd contDiffAt_const contDiffAt_id det_mink_add_zero (ring_ne h)))
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [ring_compact.isClosed.isOpen_compl.mem_nhds h] with x hx using factor_off hx

lemma weight_poly {q : X} (h : q ∈ ringBand) :
    weight q * poly q = dif q * window q := by
  have e : extra q * poly q = bump (side q) := by
    by_cases hp : poly q = 0
    · rw [hp, mul_zero, bump_high (high_null h hp).le]
    exact div_mul_cancel₀ _ hp
  unfold dif window weight
  have p : poly q = _ := show poly q = rad (side q)^2 - q 0^2 from rfl
  linear_combination (ψ q / root (side q)) * (root_sq (side q)) -
    (ψ q / root (side q)) * e - (ψ q / root (side q)) * p

lemma factor_id (q : X) (v : C) :
    lamp q (factor q v) = dif q • window q • v ∧
    factor q (lamp q v) = dif q • window q • v := by
  by_cases h : q ∈ ringBand
  · simp only [lamp, factor, ← act_mul, Matrix.smul_mul, Matrix.mul_smul,
      Λ_res det_mink_add_zero (ring_ne h), res_Λ det_mink_add_zero (ring_ne h),
      quad_mink, smul_smul, weight_poly h]
    simp only [map_smul, smul_apply, act_one, and_self]
  · simp [factor_off h, window_off h]

/-! ### Pole input -/

structure Ink (g : X → C) : Prop where
  cd : ContDiff ℝ ∞ g
  off {q} : q ∉ ringBand → g q = 0

def paint (g : X → C) (q : X) := factor q (g q)

section
variable {g : X → C}

def rest := ContinuousLinearMap.restrictScalarsL ℂ C C ℝ ℝ

lemma paint_ink (hg : ContDiff ℝ ∞ g) : Ink (paint g) := by
  refine ⟨(rest.contDiff.comp factor_cd).clm_apply hg, ?_⟩
  intro q h
  simp [paint, factor_off h]

lemma window_ink (hg : ContDiff ℝ ∞ g) : Ink (fun q => window q • g q) := by
  refine ⟨window_cd.smul hg, ?_⟩
  intro q h
  simp [window_off h]

lemma Ink.smul {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hg : Ink g) :
    Ink (fun q => f q • g q) := by
  refine ⟨hf.smul hg.cd, ?_⟩
  intro q h
  simp [hg.off h]

lemma Ink.cs (hg : Ink g) : HasCompactSupport g :=
  .of_support_subset_isCompact ring_compact fun _ h => not_not.mp fun hh => h (hg.off hh)

lemma Ink.integrable (hg : Ink g) : Integrable g :=
  hg.cd.continuous.integrable_of_hasCompactSupport hg.cs

lemma Ink.surf_off (hg : Ink g) {y : Y} (hy : y ∉ rim) : g (surf y) = 0 :=
  hg.off (fun h => hy (surf_rim h))

end

lemma paint_live {J : Type} [TopologicalSpace J]
    {K : Hy (Set J)} {g : Hy (J → X → C)} (hg : Live K g) :
    Live K (fun t => paint (g t)) := by
  have L : Live K (fun _ q => rest (factor q)) :=
    Live.fixed (.of_forall (rest.contDiff.comp factor_cd))
  exact fun _ ht _ hx => (L ht hx).clm_apply (hg ht hx)

lemma paint_box {β : Budget} {A : Hy ℝ} {g : Hy (X → C)}
    (hg : ∀ q : Hy X, Ev (q ∈ ringBand) → AllJetAt β A g q) :
    Boxed β A (paint g) := by
  apply boxed ring_compact
  · exact .of_forall fun [_] {_} h => not_not.mp fun h' => h (by simp [paint, factor_off h'])
  intro q h
  exact ((AllJetAt.of_compact ring_compact (fun _ _ => factor_cd.contDiffAt) h).bilinear
    rest (hg q h)).mono (by ugrow [])

/-! ### Smooth division -/

def eTime : X := Pi.single 0 1

def widen (y : Y) (t : ℝ) : X := surf y + t • eTime

lemma widen_cd : ContDiff ℝ ∞ (Function.uncurry widen) :=
  (surf_cd.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)

lemma widen_tx (y : Y) (t : ℝ) : widen y t = tx (root y + t) (-y) := by
  funext i
  cases i using Fin.cases <;> simp [widen, surf, eTime]

lemma side_widen (y : Y) (t : ℝ) : side (widen y t) = y := by simp [side, widen_tx]

lemma dif_widen (y : Y) (t : ℝ) : dif (widen y t) = t := by simp [dif, side_widen]; simp [widen_tx]

lemma widen_dif (q : X) : widen (side q) (dif q) = q := by simp [widen_tx, dif, side]

lemma dif_dense : Dense {q : X | dif q ≠ 0} := by
  intro q
  let g := widen (side q)
  have : Continuous g := by unfold g widen; fun_prop
  rw [← widen_dif q]
  apply MapsTo.closure (s := {t : ℝ | t ≠ 0}) _ this
  · exact dense_compl_singleton _ _
  · intro t h; simpa [g, dif_widen] using h

def gate (t : ℝ) := Real.smoothTransition (2-t^2)
lemma gate_cd : ContDiff ℝ ∞ gate := Real.smoothTransition.contDiff.comp (by fun_prop)
lemma gate_zero : gate 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
lemma gate_supp : Function.support gate ⊆ Icc (-2) 2 := by
  intro t h
  have : 0 < 2 - t^2 := lt_of_not_ge fun le => h (Real.smoothTransition.zero_of_nonpos le)
  constructor <;> nlinarith

def tube := Function.uncurry widen '' (rim ×ˢ Icc (-2) 2)
def box := ringBand ∪ tube

lemma tube_compact : IsCompact tube :=
  (rim_compact.prod isCompact_Icc).image widen_cd.continuous

lemma box_compact : IsCompact box := ring_compact.union tube_compact

/-- Extend residue to tube with gate. -/
def film (g : X → C) (q : X) := gate (dif q) • g (surf (side q))
def lineX (p : X × ℝ) := widen (side p.1) (p.2 * dif p.1)

lemma line_cd : ContDiff ℝ ∞ lineX := by
  unfold lineX widen
  exact (surf_cd.comp (side_cd.comp contDiff_fst)).add
    ((contDiff_snd.mul (dif_cd.comp contDiff_fst)).smul contDiff_const)

def route (g : X → C) (p : X × ℝ) := pd 0 (g - film g) (lineX p)

def slice (g : X → C) (q : X) := ∫ t in (0:ℝ)..1, route g (q, t)

section
variable {g : X → C}

lemma film_surf (y : Y) : film g (surf y) = g (surf y) := by
  rw [film, side_surf, dif_surf, gate_zero, one_smul]

lemma film_cd (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (film g) :=
  (gate_cd.comp dif_cd).smul (hg.comp (surf_cd.comp side_cd))

lemma Ink.film_supp (hg : Ink g) : Function.support (film g) ⊆ tube := by
  intro q h
  change gate _ • _ ≠ 0 at h
  exact ⟨(side q, dif q), ⟨not_not.mp fun hx => h (by rw [hg.surf_off hx, smul_zero]),
    gate_supp (fun e => h (by rw [e, zero_smul]))⟩, widen_dif q⟩

lemma route_cd (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (route g) := by
  have : ContDiff ℝ ∞ (g - film g) := hg.sub (film_cd hg)
  exact (this.pd 0 le_rfl).comp line_cd

lemma slice_cd (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (slice g) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    ContDiffAt.integral contDiffAt_const contDiffAt_const (fun _ _ =>
      (route_cd hg).contDiffAt) (by simp)

/-- Exact division. -/
lemma split (hg : ContDiff ℝ ∞ g) (q : X) :
    dif q • slice g q = g q - film g q := by
  let f := g - film g
  have hf : ContDiff ℝ ∞ f := hg.sub (film_cd hg)
  rw [slice, ← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f (lineX (q, t)))]
  · simp [f, lineX, widen_dif, show ∀ y, widen y 0 = surf y by simp [widen], film_surf]
  · intro t _
    have hd : HasDerivAt (fun t => lineX (q, t)) (dif q • eTime) t := by
      simpa [lineX, widen] using ((((hasDerivAt_id' t).mul_const (dif q)).smul_const eTime).const_add
        (surf (side q)))
    have h := ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ hd
    rw [map_smul] at h
    exact h
  · apply Continuous.intervalIntegrable
    have : Continuous (fun t => route g (q, t)) :=
      (route_cd hg).continuous.comp (continuous_const.prodMk continuous_id)
    exact (continuous_const (y := dif q)).smul this

lemma dif_cancel {f g : X → C} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q, dif q • f q = dif q • g q) : f = g := by
  funext q
  exact closure_minimal (fun x hx => smul_right_injective _ hx (h x)) (isClosed_eq hf hg)
    (dif_dense q)

lemma Ink.slice_supp (hg : Ink g) : Function.support (slice g) ⊆ box := by
  intro q h
  have d : {x | slice g x = 0} ∪ box = univ := by
    refine eq_univ_of_forall fun q' => closure_minimal ?_
      ((isClosed_eq (slice_cd hg.cd).continuous continuous_const).union box_compact.isClosed)
      (dif_dense q')
    intro x hx
    by_cases b : x ∈ box
    · exact .inr b
    have e : film g x = 0 := not_not.mp (fun h => b (.inr (hg.film_supp h)))
    left
    exact smul_right_injective _ hx (by
      beta_reduce
      rw [split hg.cd, e, hg.off (fun h => b (.inl h)), sub_zero, smul_zero])
  have : q ∈ {x | slice g x = 0} ∪ box := by rw [d]; trivial
  exact Or.resolve_left this h

lemma Ink.slice_cs (hg : Ink g) : HasCompactSupport (slice g) :=
  .of_support_subset_isCompact box_compact hg.slice_supp

lemma Ink.slice_integrable (hg : Ink g) : Integrable (slice g) :=
  (slice_cd hg.cd).continuous.integrable_of_hasCompactSupport hg.slice_cs

end

lemma slice_live {J : Type} [TopologicalSpace J] {K : Hy (Set J)}
    {g : Hy (J → X → C)} (hg : Live K g) : Live K (fun t => slice (g t)) := by
  have hf : Live K (fun t => g t - film (g t)) :=
    hg.sub ((Live.fixed (.of_forall (gate_cd.comp dif_cd))).smul
      (hg.pre (.of_forall (surf_cd.comp side_cd))))
  have h : Live K (fun t => pd 0 (g t - film (g t))) :=
    fun _ ht _ hx => (hf.deriv ht hx).clm_apply (Arrives.constant _)
  have hr : Live K (fun t => route (g t)) := h.pre (.of_forall line_cd)
  apply streams_iff.mpr
  intro n
  filter_upwards [streams_iff.mp hr n] with i h t ht x
  exact TendsCAt.integral_unit (fun _ _ => h t ht _) (by simp)

lemma film_box {β : Budget} {A : Hy ℝ} {g : Hy (X → C)} (hi : Ev (Ink g))
    (hg : Boxed β A g) : Boxed β A (film g) := by
  apply boxed tube_compact (hi.mono fun h => h.film_supp)
  intro q h
  exact ((AllJetAt.of_compact tube_compact (fun _ _ => (gate_cd.comp dif_cd).contDiffAt) h).smul
    ((AllJetAt.of_compact tube_compact (fun _ _ => (surf_cd.comp side_cd).contDiffAt) h).comp_left
      (hg.jet _))).mono (by ugrow [])

lemma slice_box {β : Budget} {A : Hy ℝ} {g : Hy (X → C)} (hi : Ev (Ink g))
    (hg : Boxed β A g) : Boxed β A (slice g) := by
  apply boxed box_compact (hi.mono fun h => h.slice_supp)
  intro q h
  unfold slice
  simp only [ intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine (AllJetAt.setIntegral_compact (A := A) (.of_forall (fun [_] => isCompact_Icc)) ?_).mono (by ugrow [])
  intro t ht
  exact (AllJetAt.of_compact (box_compact.prod isCompact_Icc)
      (fun _ _ => line_cd.contDiffAt) (h.and ht)).comp_left
    (((hg.jet _).sub ((film_box hi hg).jet _)).pd 0)

/-! ### Algebra of pole subtraction -/

section

variable {ι : Type} [Fintype ι]

lemma Lsmul (L : C →L[ℂ] C) (c : ℝ) (v : C) : L (c • v) = c • L v := map_smul (rest L) _ _

lemma bound_zero_trace {g : ι → X → C} {f : X → C} {L : ι → C →L[ℂ] C}
    (h : ∀ q, ∑ i, L i (g i q) = dif q • f q) (y : Y) :
    ∑ i, L i (g i (surf y)) = 0 := by
  rw [h, dif_surf, zero_smul]

/-- Apply a linear combination using the known trace and divisibility;
`sing_trace` will deduce its counterpart for the pole operator. -/
lemma slice_trace {g : ι → X → C} (hg : ∀ i, Ink (g i)) {f : X → C}
    (hf : Ink f) {L : ι → C →L[ℂ] C}
    (h : ∀ q, ∑ i, L i (g i q) = dif q • f q) :
    (fun q => ∑ i, L i (slice (g i) q)) = f := by
  apply dif_cancel _ hf.cd.continuous
  swap
  · exact continuous_finsetSum _ fun i _ => (L i).continuous.comp (slice_cd (hg i).cd).continuous
  intro q
  rw [Finset.smul_sum]
  simp_rw [← Lsmul, split (hg _).cd]
  simp_rw [film, map_sub, Lsmul]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, bound_zero_trace h, smul_zero, sub_zero, h]

end

def tone (i : Fin 4) (q : X) : ℂ := I * q i

lemma tone_cd (i : Fin 4) : ContDiff ℝ ∞ (tone i) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (by fun_prop))

def beep (i : Fin 4) (g : X → C) (q : X) := tone i q • g q

lemma Ink.beep {g} (hg : Ink g) (i : Fin 4) : Ink (beep i g) :=
  hg.smul (tone_cd i)

def osc (i : Fin 4) : ℂ := I * eTime i

lemma tone_eq (i : Fin 4) (q : X) :
    tone i (surf (side q)) = tone i q - dif q * osc i := by
  have : surf (side q) i + dif q * eTime i = q i := congrFun (widen_dif q) i
  unfold tone osc
  rw [← this, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma slice_beep {g} (hg : Ink g) (i : Fin 4) :
    slice (beep i g) = fun q => beep i (slice g) q + osc i • film g q := by
  apply dif_cancel (slice_cd (hg.beep i).cd).continuous
  · exact (((tone_cd i).continuous.smul (slice_cd hg.cd).continuous).add
      ((continuous_const (y := osc i)).smul (film_cd hg.cd).continuous))
  intro q
  rw [split (hg.beep i).cd, smul_add, beep, beep, smul_comm (dif q) (tone i q), split hg.cd,
    film, beep, tone_eq]
  rw [smul_comm (gate _), ← film, sub_smul, mul_smul, Complex.coe_smul, smul_sub]
  abel

/-! ### Inverse Fourier transform -/

lemma integral_widen {f : X → C} (hf : Integrable f) :
    ∫ q, f q = ∫ y : Y, ∫ t, f (widen y t) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3+1) => ℝ) 0).symm
  have hp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove _ _).symm _
  rw [← hp.integral_comp e.measurableEmbedding f,
      integral_prod_symm (fun x => f (e x)) ((hp.integrable_comp hf.aestronglyMeasurable).mpr hf)]
  conv_lhs => rw [← integral_neg_eq_self]
  congr 1; funext y
  rw [← integral_add_left_eq_self _ (root y)]
  congr 1; funext t
  rw [widen_tx]
  change f (Fin.insertNth (α := fun _ => ℝ) 0 _ _) = _
  simp [tx]

def dial (t : ℝ) : ℂ := ∫ x : ℝ, cis (x*t) * (gate x : ℂ)

def volumeK := ((2 * Real.pi) ^ Fintype.card (Fin 4))⁻¹

/-- Inverse transform along the surface. -/
def sheet (a : Y → C) (z : X) := volumeK • ∫ y, cis (surf y ⬝ᵥ z) • a y

lemma Ink.film_integrable {g} (hg : Ink g) : Integrable (film g) :=
  (film_cd hg.cd).continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact tube_compact hg.film_supp)

lemma ift_film {g} (hg : Ink g) (z : X) :
    ift (film g) z = dial (z 0) • sheet (fun y => g (surf y)) z := by
  rw [sheet, smul_comm (dial _), ift, integral_widen (integrable_ift_integrand hg.film_integrable z)]
  conv_rhs => rw [← MeasureTheory.integral_smul]
  congr 2
  funext y
  rw [dial, ← integral_smul_const]
  congr 1; funext t
  have e : widen y t ⬝ᵥ z = t * z 0 + surf y ⬝ᵥ z := by
    simp [widen, eTime, add_dotProduct, smul_dotProduct, add_comm]
  rw [film, dif_widen, side_widen, e, cis_add, mul_smul, mul_smul, Complex.coe_smul,
      smul_comm (gate _)]

lemma ift_slice_beep {g} (hg : Ink g) (i : Fin 4) (z : X) :
    ift (slice (beep i g)) z =
      pd i (ift (slice g)) z + (osc i * dial (z 0)) • sheet (fun y => g (surf y)) z := by
  have h : Integrable (beep i (slice g)) :=
    ((tone_cd i).continuous.smul (slice_cd hg.cd).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_left hg.slice_cs)
  have h' : Integrable (fun q => osc i • film g q) := hg.film_integrable.smul (osc i)
  rw [slice_beep hg, ift_add h h', ift_smul, ift_film hg,
      pd_ift (slice_cd hg.cd).continuous hg.slice_cs, mul_smul]
  rfl

lemma ift_slice_trace {ι : Type} [Fintype ι] {g : ι → X → C} (hg : ∀ i, Ink (g i))
    {f : X → C} (hf : Ink f) {L : ι → C →L[ℂ] C}
    (h : ∀ q, ∑ i, L i (g i q) = dif q • f q) (z : X) :
    ∑ i, L i (ift (slice (g i)) z) = ift f z := by
  unfold ift
  have hi i := integrable_ift_integrand (hg i).slice_integrable z
  simp_rw [Lsmul, ← Finset.smul_sum, ← (L _).integral_comp_comm (hi _)]
  rw [← integral_finsetSum _ (fun i _ => (L i).integrable_comp (hi i))]
  rw [← slice_trace hg hf h]
  simp only [map_smul, Finset.smul_sum]

end

/-!
## Pole operator

Provider of `RadioTheory` (unit frequency inversion). Using the data
above, set
```
sing = ift(slice) + J sheet(*) + jump sheet(m*)
```
where `sheet` is Fourier synthesis on the pole, and
`J' = i dial` supplies the gate term. The derivative intertwines
with Fourier multiplication. The choice of primitive is shifted
using the selector `m` on the future side. Thus in either half,
`sing` is rapidly decreasing + sheet restricted by that selector;
`AngularTheory` gives its estimates.

-/

/-! ### Primitive of `i dial` -/

open scoped SchwartzMap FourierTransform

def buzz (t : ℝ) := I * dial t

lemma buzz_eq : ∃ f : 𝓢(ℝ, ℂ), buzz = f := by
  let u := Units.mk0 (-2 * Real.pi) (by have := Real.pi_pos; apply mul_ne_zero; norm_num; positivity)
  let L : ℝ ≃L[ℝ] ℝ := u⁻¹ • ContinuousLinearEquiv.refl ℝ ℝ
  have hc : HasCompactSupport (fun x => (gate x : ℂ)) :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc gate_supp).comp_left
      (g := Complex.ofReal) Complex.ofReal_zero
  let h := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp gate_cd)
  refine ⟨I • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L (𝓕 h), ?_⟩
  funext t
  change I * dial t = I * 𝓕 h (L t)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold dial
  congr 1
  congr 1
  funext x
  have eq : -2 * Real.pi * inner ℝ x (L t) = x*t := by
    change -2 * Real.pi * inner ℝ x ((-2 * Real.pi)⁻¹ * t) = _
    rw [Real.inner_apply]
    have := Real.pi_pos
    field_simp
  rw [eq, mul_comm _ I]
  rfl

lemma buzz_cd : ContDiff ℝ ∞ buzz := by
  obtain ⟨f, h⟩ := buzz_eq
  exact h ▸ f.smooth _

lemma buzz_int : Integrable buzz := by
  obtain ⟨f, h⟩ := buzz_eq
  rw [h]
  exact f.integrable

def jump : ℂ := ∫ t, buzz t

def offset : Half → ℂ
  | .past => 0
  | .future => jump

/-- Primitive vanishing at the specified end. -/
def tail (h : Half) (t : ℝ) := (∫ x in Iic t, buzz x) - offset h

lemma tail_has (h : Half) (t : ℝ) : HasDerivAt (tail h) (buzz t) t := by
  have eq : tail h = fun t => (∫ x in (0:ℝ)..t, buzz x) + tail h 0 := by
    funext t
    unfold tail
    rw [← intervalIntegral.integral_Iic_sub_Iic buzz_int.integrableOn buzz_int.integrableOn]
    abel
  rw [eq]
  have hc := buzz_cd.continuous
  exact (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

lemma tail_deriv (h : Half) : deriv (tail h) = buzz := funext fun t => (tail_has h t).deriv

lemma tail_cd (h : Half) : ContDiff ℝ ∞ (tail h) :=
  contDiff_infty_iff_deriv.mpr ⟨fun t => (tail_has h t).differentiableAt,
    by rw [tail_deriv]; exact buzz_cd⟩

lemma tail_bound (k : ℕ) : ∃ B, ∀ (h : Half) t, 0 ≤ h.sign*t → ‖t‖^k * ‖tail h t‖ ≤ B := by
  have hi : Integrable fun x => ‖x‖^k * ‖buzz x‖ := by
    obtain ⟨f, h⟩ := buzz_eq
    rw [h]
    exact f.integrable_pow_mul _ _
  refine ⟨∫ x, ‖x‖^k * ‖buzz x‖, ?_⟩
  intro h t ht
  obtain ⟨s, hm, hs, he⟩ : ∃ s : Set ℝ, MeasurableSet s ∧ (∀ x ∈ s, ‖t‖ ≤ ‖x‖) ∧
      ‖tail h t‖ = ‖∫ x in s, buzz x‖ := by
    cases h
    · refine ⟨Iic t, measurableSet_Iic, fun x hx => ?_, by simp [tail, offset]⟩
      change x ≤ t at hx
      change 0 ≤ -1*t at ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      grind
    · refine ⟨(Iic t)ᶜ, measurableSet_Iic.compl, fun x hx => ?_, ?_⟩
      · change ¬x ≤ t at hx
        change 0 ≤ 1*t at ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        grind
      · rw [tail, offset, jump, setIntegral_compl measurableSet_Iic buzz_int, norm_sub_rev]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := s) hi (.of_forall (fun x => by
    dsimp; positivity)))
  exact setIntegral_mono_on ((buzz_int.norm.const_mul (‖t‖^k)).integrableOn) hi.integrableOn hm
    fun x hx => by gcongr; exact hs x hx

lemma tail_iter (k n : ℕ) : ∃ B, ∀ (h : Half) t, 0 ≤ h.sign*t →
    ‖t‖^k * ‖iteratedFDeriv ℝ n (tail h) t‖ ≤ B := by
  cases n with
  | zero => simpa using tail_bound k
  | succ n =>
    obtain ⟨f, h⟩ := buzz_eq
    obtain ⟨B, -, hb⟩ := f.decay k n
    refine ⟨B, fun ht t _ => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', tail_deriv,
      h, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb _

def wt (t : ℝ) := max 1 ‖t‖

lemma wt_pos (t : ℝ) : 0 < wt t := zero_lt_one.trans_le (le_max_left ..)

lemma tail_jet {β : Budget} {h : Hy Half} {t : Hy ℝ} (ht : Ev (0 ≤ h.sign*t)) (k : ℕ) :
    AllJetAt β (1 / wt t ^ k) (tail h) t := by
  intro j
  refine JetAt.of_iter (.of_forall (((tail_cd _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)) ?_
  intro n hn
  obtain ⟨m, hm⟩ := std_zero_iff.mp (Ultra.Std.of_mem_finite (.const _)
    (.of_forall (finite_Iic j)) hn)
  obtain ⟨B, hb⟩ := tail_iter 0 m
  obtain ⟨D, hd⟩ := tail_iter k m
  have he : wt t ^ k * ‖iteratedFDeriv ℝ n (tail h) t‖ ≲[β] 1 := by
    refine (Budget.Bound.of_le (y := max B D) (.of_forall
      (mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _))) ?_).trans (by ugrow [])
    filter_upwards [ht, hm] with i hti hi
    rw [hi, wt]
    rcases le_total 1 ‖t‖ with g | g
    · rw [max_eq_right g]; exact le_max_of_le_right (hd _ _ hti)
    · rw [max_eq_left g]
      apply le_max_of_le_left
      simpa using hb _ _ hti
  have hp : Ev (0 < wt t ^ k) := .of_forall (pow_pos (wt_pos _) _)
  ugrow [he, hp]

/-! ### Sheet contributions -/

def normal (y : Y) := (root y)⁻¹ • y

lemma normal_cd : ContDiff ℝ ∞ normal :=
  (root_cd.inv (fun y => (root_pos y).ne')).smul contDiff_id

lemma normal_eq {y : Y} (hy : y ∈ rim) : normal y = dir y := by
  have h := congrFun (surf_eq hy) 0
  change root y = rad y at h
  rw [normal, h]; rfl

def atten (m : Selector) (h : Half) (y : Y) := m h (normal y)

lemma atten_cd {m : Selector} (hm : Switch m) (h : Half) :
    ContDiff ℝ ∞ (atten m h) := (hm.cd _).comp normal_cd

def reel (z : X) (y : Y) := cis (surf y ⬝ᵥ z)

lemma reel_cd : ContDiff ℝ ∞ (Function.uncurry reel) := by
  unfold reel Function.uncurry
  apply cis_cd.comp
  have hs := surf_cd
  unfold dotProduct
  fun_prop

def amp (g : X → C) (w : Y → ℝ) (y : Y) := w y • g (surf y)

def bin (g : X → C) (w : Y → ℝ) (z : X) (y : Y) := reel z y • amp g w y

def echo (g : X → C) (w : Y → ℝ) := sheet (amp g w)

lemma echo_one (g : X → C) : echo g 1 = sheet (fun y => g (surf y)) := by
  unfold echo amp; simp

section

variable {g : X → C} {w : Y → ℝ}

lemma bin_cd (hg : Ink g) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (Function.uncurry (bin g w)) :=
  reel_cd.smul ((hw.smul (hg.cd.comp surf_cd)).comp contDiff_snd)

lemma bin_off (hg : Ink g) (z : X) {y : Y} (hy : y ∉ rim) :
    bin g w z y = 0 := by simp [bin, amp, hg.surf_off hy]

lemma bin_int (hg : Ink g) (hw : ContDiff ℝ ∞ w) (z : X) :
    Integrable (bin g w z) :=
  ((bin_cd hg hw).continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact rim_compact fun _ h => by_contra fun hy => h (bin_off hg z hy))

lemma echo_eq (g w) : echo g w = fun z => volumeK • ∫ y, bin g w z y := rfl

lemma echo_set (hg : Ink g) (w : Y → ℝ) :
    echo g w = fun z => volumeK • ∫ y in rim, bin g w z y := by
  rw [echo_eq]
  funext z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => bin_off hg z)]

lemma echo_cd (hg : Ink g) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (echo g w) := by
  rw [echo_set hg]
  apply contDiff_const.fun_smul
  rw [contDiff_iff_contDiffAt]
  exact fun z => contDiffAt_setIntegral_compact rim_compact
    (fun _ _ => (bin_cd hg hw).contDiffAt) (by simp)

lemma pd_mul {f : X → ℂ} {z : X} {i : Fin 4} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    pd i (fun x => f x • g x) z = f z • pd i g z + pd i f z • g z := by
  unfold pd
  rw [fderiv_fun_smul hf hg]; rfl

lemma pd_echo (hg : Ink g) (hw : ContDiff ℝ ∞ w) (i : Fin 4) (z : X) :
    pd i (echo g w) z = echo (beep i g) w z := by
  rw [echo_set hg, echo_set (hg.beep i), pd_fun_const_smul,
    pd_setIntegral_compact rim_compact
      (fun _ _ => (bin_cd hg hw).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  congr 1
  congr 1
  funext y
  have hd : DifferentiableAt ℝ (fun z => reel z y) z :=
    (reel_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) z
  unfold bin
  rw [pd_mul hd (differentiableAt_const _), pd_const, smul_zero, zero_add]
  unfold reel amp beep tone
  rw [pd_cis_dot, smul_comm (w y), smul_smul (cis _) _, mul_comm (cis _)]

end

lemma echo_part {m : Selector} (hm : Switch m) {g : X → C} (hg : Ink g) (z : X) :
    echo g (atten m .past) z + echo g (atten m .future) z = echo g 1 z := by
  rw [echo_eq, echo_eq, echo_eq, ← smul_add,
    ← integral_add (bin_int hg (atten_cd hm _) _) (bin_int hg (atten_cd hm _) _)]
  congr 1
  congr 1
  funext y
  by_cases hy : y ∈ rim
  · unfold bin amp atten
    rw [normal_eq hy, ← smul_add, ← add_smul, hm.partition]
    · rfl
    · exact rad_dir (by rintro rfl; exact zero_not_rim hy)
  · simp [bin_off hg z hy]

lemma echo_trace {ι : Type} [Fintype ι] {g : ι → X → C} (hg : ∀ i, Ink (g i))
    {w : Y → ℝ} (hw : ContDiff ℝ ∞ w)
    {f : X → C} {L : ι → C →L[ℂ] C}
    (h : ∀ q, ∑ i, L i (g i q) = dif q • f q) (z : X) :
    ∑ i, L i (echo (g i) w z) = 0 := by
  simp_rw [echo_eq, Lsmul, ← ContinuousLinearMap.integral_comp_comm _
    (bin_int (hg _) hw z)]
  rw [← Finset.smul_sum, ← integral_finsetSum _ (fun i _ =>
    (L i).integrable_comp (bin_int (hg i) hw z))]
  simp [bin, amp, ← Finset.smul_sum, bound_zero_trace h]

lemma echo_live {J : Type} [TopologicalSpace J] [FirstCountableTopology J]
    {K : Hy (Set J)} (hK : Ev (IsCompact K)) {g : Hy (J → X → C)} {w : Hy (J → Y → ℝ)}
    (hg : Live K g) (hi : Ev (∀ t ∈ K, Ink (g t))) (hw : Live K w) :
    Live K (fun t => echo (g t) (w t)) := by
  have hb : Live K (fun t => Function.uncurry (bin (g t) (w t))) :=
    (Live.fixed (.of_forall reel_cd)).csmul
      ((hw.smul (hg.pre (.of_forall surf_cd))).pre (.of_forall contDiff_snd))
  exact (Live.constant _).smul
    (streams_integral (s := rim) (μ := volume) hK hb (.of_forall (fun [_] => rim_compact))
      (hi.mono fun h t ht z _ hn => by_contra fun hy => hn (bin_off (h t ht) z hy)))

/-! ### The solution -/

def back (h : Half) (z : X) := tail h (z 0)

lemma back_cd (h : Half) : ContDiff ℝ ∞ (back h) :=
  (tail_cd h).comp (by fun_prop)

lemma pd_back (h : Half) (z : X) (i : Fin 4) :
    pd i (back h) z = osc i * dial (z 0) := by
  let t : X →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd := ((tail_has h (z 0)).hasFDerivAt.comp z t.hasFDerivAt)
  change HasFDerivAt (back h) _ z at hd
  rw [pd, hd.fderiv]
  change ((Pi.single i 1 : X) 0) • buzz (z 0) = _
  by_cases hi : i = 0
  · simp [buzz, osc, eTime, hi]
  · simp [osc, eTime, hi, Ne.symm hi]

/-- Pole synthesis with radiation selected by `m`; `sing_eq` permits
working at either end. -/
def sing (m : Selector) (g : X → C) (z : X) :=
  ift (slice g) z + back .future z • echo g 1 z +
    jump • echo g (atten m .future) z

section

variable {m : Selector} {g : X → C}

lemma sing_cd (hm : Switch m) (hg : Ink g) : ContDiff ℝ ∞ (sing m g) :=
  ((contDiff_ift (slice_cd hg.cd).continuous hg.slice_cs).add
    ((back_cd _).smul (echo_cd hg contDiff_const))).add
      (contDiff_const.fun_smul (echo_cd hg (atten_cd hm _)))

def skip : Half → ℂ
  | .future => jump
  | .past => -jump

lemma sing_eq (hm : Switch m) (hg : Ink g) (h : Half) :
    sing m g = fun z =>
      ift (slice g) z + back h z • echo g 1 z +
        skip h • echo g (atten m h) z := by
  cases h
  · funext z
    rw [sing, skip, ← echo_part hm hg]
    simp only [back, tail, offset, sub_zero, smul_add, sub_smul, neg_smul]
    abel
  · rfl

lemma pd_sing (hm : Switch m) (hg : Ink g) (i : Fin 4) :
    pd i (sing m g) = sing m (beep i g) := by
  funext z
  have h1 := (contDiff_ift (slice_cd hg.cd).continuous hg.slice_cs).differentiable (by simp) z
  have h2 := (back_cd .future).differentiable (by simp) z
  have hw : ContDiff ℝ ∞ (1 : Y → ℝ) := contDiff_const
  have h3 := (echo_cd hg hw).differentiable (by simp) z
  have ha := atten_cd hm .future
  have h4 := (echo_cd hg ha).differentiable (by simp) z
  unfold sing
  rw [pd_fun_add (h1.fun_add (h2.fun_smul h3))
    ((differentiableAt_const jump).fun_smul h4), pd_fun_add h1 (h2.fun_smul h3),
    pd_mul h2 h3, pd_mul (differentiableAt_const _) h4, pd_const, zero_smul, add_zero,
    pd_back, pd_echo hg hw, pd_echo hg ha, ift_slice_beep hg, ← echo_one]
  abel

lemma sing_trace (hm : Switch m) {ι : Type} [Fintype ι] {g : ι → X → C}
    (hg : ∀ i, Ink (g i)) {f : X → C} (hf : Ink f) {L : ι → C →L[ℂ] C}
    (h : ∀ q, ∑ i, L i (g i q) = dif q • f q) (z : X) :
    ∑ i, L i (sing m (g i) z) = ift f z := by
  simp only [sing, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [ift_slice_trace hg hf h, echo_trace (w := 1) hg contDiff_const h,
    echo_trace hg (atten_cd hm _) h]
  simp

lemma PC_sing (hm : Switch m) (hg : ContDiff ℝ ∞ g) (z : X) :
    PC (sing m (paint g)) z = ift (fun q => window q • g q) z := by
  have hi := paint_ink hg
  let L := fun i : Fin 4 × Fin 4 => -act (flatCoeff i.1 i.2)
  have h (q : X) :
      ∑ i, L i (beep i.1 (beep i.2 (paint g)) q) = dif q • window q • g q := by
    simp only [Fintype.sum_prod_type, L, neg_apply, Finset.sum_neg_distrib,
      beep, tone]
    rw [← lamp_eq]
    exact (factor_id q _).1
  have hh := sing_trace hm (fun i : Fin 4 × Fin 4 => (hi.beep i.2).beep i.1)
    (window_ink hg) h z
  simpa only [Fintype.sum_prod_type, L, neg_apply, Finset.sum_neg_distrib,
    PC, pd_sing hm hi, pd_sing hm (hi.beep _)] using hh

def perform (m : Selector) (g : X → C) (z : X) := re (sing m (paint g) z)

lemma image (hm : Switch m) (hg : ContDiff ℝ ∞ g) (hp : Paired g) (z : X) :
    flatP (perform m g) z = re (ift (fun q => ψ q • g q) z) := by
  unfold perform
  rw [← re_PC, PC_sing hm hg]
  · exact re_ift_split hp window_symm (window_ink hg).integrable _
  · exact (sing_cd hm (paint_ink hg)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma changePerform {n : Selector} (hm : Switch m) (hn : Switch n) (z : X) :
    ∃ r : Receiver, Tuned r ∧
      (∀ y, r y ≠ 0 → ∃ h, m h (dir y) ≠ n h (dir y)) ∧
      ∀ g : X → C, ContDiff ℝ ∞ g → perform m g z - perform n g z = re (hear r g) := by
  let w y := atten m .future y - atten n .future y
  let r y := jump • volumeK • reel z y • w y • factor (surf y)
  have hs : Function.support r ⊆ rim := by
    intro y hy
    apply surf_rim
    by_contra h
    exact hy (by simp [r, factor_off h])
  have hsub := closure_minimal hs rim_compact.isClosed
  refine ⟨r, ⟨.of_support_subset_isCompact rim_compact hs, ?_,
    fun h => zero_not_rim (hsub h), ?_⟩, ?_, ?_⟩
  · have hw : ContDiff ℝ ∞ w := (atten_cd hm _).sub (atten_cd hn _)
    have hc : ContDiff ℝ ∞ (reel z) := by
      have hk : ContDiff ℝ ∞ (fun y : Y => (z, y)) := by fun_prop
      have hh := reel_cd.comp hk
      exact hh
    exact contDiff_const.fun_smul (contDiff_const.fun_smul (hc.fun_smul
      (hw.fun_smul (factor_cd.comp surf_cd))))
  · intro y v
    by_cases h : r y = 0
    · simp [h]
    rw [← surf_eq (hs h)]
    simp [r, (factor_id _ _).2, dif_surf]
  · intro y h
    exact ⟨.future, fun he => h (by simp [r, w, atten, normal_eq (hs h), he])⟩
  · intro g hg
    have hi := paint_ink hg
    unfold perform sing hear
    rw [← map_sub, add_sub_add_left_eq_sub, ← smul_sub, echo_eq, echo_eq, ← smul_sub,
      ← integral_sub (bin_int hi (atten_cd hm _) _) (bin_int hi (atten_cd hn _) _),
      ← integral_smul, ← integral_smul]
    congr 1
    congr 1
    funext y
    by_cases hy : y ∈ rim
    · rw [← surf_eq hy]
      simp [bin, amp, r, w, paint, sub_smul, smul_sub]
    · have hz : r y = 0 := by_contra fun h => hy (hs h)
      simp [bin_off hi z hy, hz]

end

lemma perform_live {J : Type} [TopologicalSpace J] [FirstCountableTopology J]
    {K : Hy (Set J)} (hK : Ev (IsCompact K))
    {m : Hy (J → Selector)} (hm : Ev (∀ t ∈ K, Switch (m t)))
    (hloc : Ev (∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, m s = m t))
    {g : Hy (J → X → C)} (hg : Live K g)
    (hc : Ev (∀ t ∈ K, ContDiff ℝ ∞ (g t))) :
    Live K (fun t => perform (m t) (g t)) := by
  have hw : Live K (fun t => atten (m t) .future) := by
    apply streams_iff.mpr
    intro n
    filter_upwards [hm, hloc] with i h l
    intro t ht y
    refine (((atten_cd (h _ ht) _).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)).tendsCAt).congr ?_ .rfl
    exact (tendsto_fst.eventually (l _ ht)).mono fun p e => by rw [e]
  have hi := hc.mono (fun h t ht => paint_ink (h t ht))
  have p := paint_live hg
  have hs := (slice_live p).ift (s := box) hK (.of_forall (fun [_] => box_compact))
    (hi.mono fun h t ht => (h t ht).slice_supp)
  have be := (Live.fixed (.of_forall (back_cd .future))).csmul
    (echo_live hK p hi (Live.constant 1))
  exact ((hs.add be).add ((Live.constant jump).csmul (echo_live hK p hi hw))).map re

/-! ### Estimates -/

lemma jet_sub_center {β : Budget} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Hy E) : AllJetAt β 1 (fun y => y - x) x := by
  simpa only [sub_eq_add_neg, add_comm] using
    AllJetAt.comp_add_left (b := β) (x := x) (-x)
      (AllJetAt.id (by simp; ugrow []))

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {r A : Hy ℝ} {z : Hy X} {w : Hy Y}
  {f : Hy (Y → E)}

lemma free_test {y : Hy Y} (hf : AllJetAt β A f y) :
    Free.test β r A (fun y _ => f y) z y :=
  hf.comp_centered (x := (y, (0:X))) (f := Prod.fst) (jet_sub_center _).fst

lemma free_quiet {δ : Hy ℝ} (hd : 1 ≲[β] δ)
    (hs : Ev (0 < δ ∧ ∀ y, f y ≠ 0 → δ ≤ rad (dir y - w))) :
    Free.Quiet β r (fun y _ => f y) z w := by
  intro y hy he
  apply free_test
  apply AllJetAt.zero.congr
  have h' : rad (dir y - w) ≺[β] δ := by ugrow [hd, he]
  filter_upwards [hs, hy.2.nz (.of_forall one_ne_zero), h'.strict.lt] with i h n e
  have h0 : y ≠ 0 := fun hw => n (by rw [hw]; simp)
  have hc : ContinuousAt (fun y => rad (dir y - w)) y :=
    continuous_rad.continuousAt.comp
      ((contDiffAt_dir (k := 1) h0).continuousAt.sub continuousAt_const)
  rw [abs_of_pos h.1] at e
  exact (hc.eventually (gt_mem_nhds ((le_abs_self _).trans_lt e))).mono fun v hv =>
    by_contra fun hne => (h.2 v hne).not_gt hv

end

lemma amp_supp {g} (hg : Ink g) (w : Y → ℝ) :
    Function.support (amp g w) ⊆ rim := by
  intro y h
  by_contra hy
  exact h (by simp [amp, hg.surf_off hy])

lemma echo_free {g} (hg : Ink g) (w : Y → ℝ) :
    echo g w = fun z => volumeK • Free.wave 1 (fun y _ => amp g w y) z := by
  funext z
  unfold echo sheet Free.wave
  congr 1
  congr 1
  funext y
  by_cases h : amp g w y = 0
  · simp [h]
  · rw [surf_eq (amp_supp hg w h), div_one]; rfl

section

variable {β : Budget} {A : Hy ℝ} {z : Hy X} {h : Hy Half}
  {g : Hy (X → C)} {w : Hy (Y → ℝ)} {m : Hy Selector}

structure Signal (β : Budget) (A : Hy ℝ) (g : Hy (X → C)) : Prop where
  ink : Ev (Ink g)
  box : Boxed β A g

def Level (β : Budget) (w : Hy (Y → ℝ)) :=
  ∀ y : Hy Y, Ev (y ∈ rim) → AllJetAt β 1 w y

lemma level_one : Level β 1 := fun _ _ => AllJetAt.const (by ugrow [])

lemma level_atten [Zoom] (hb : subp ≤ β) (hm : Selects m) (h : Hy Half) :
    Level β (atten m h) := by
  intro y hy
  exact (AllJetAt.of_compact rim_compact (fun _ _ => normal_cd.contDiffAt) hy).comp_left
    ((hm.jet _ _).mono_budget hb)

lemma amp_symbol (hg : Signal β A g) (hw : Level β w) :
    Free.Symbol β 1 A (fun y _ => amp g w y) z := by
  have hs := hg.ink.mono (fun h => amp_supp h w)
  constructor
  · refine ⟨5, by ugrow [], hs.mono fun h => ⟨by norm_num,
      .of_forall fun _ y hy => ?_⟩⟩
    have h' : rad y ∈ Icc (1/5) 2 := h hy
    exact ⟨by simpa using h'.1, h'.2.trans (by norm_num)⟩
  · have hb : Boxed β A (amp g w) := by
      apply boxed rim_compact hs
      intro y hy
      have ht := (AllJetAt.of_compact rim_compact (fun _ _ => surf_cd.contDiffAt) hy).comp_left
        (hg.box.jet _)
      exact ((hw y hy).smul ht).mono (by ugrow [])
    exact fun y => free_test (hb.jet y)

lemma amp_quiet [Zoom] (hb : subp ≤ β) (hg : Signal β A g)
    (hc : Clear (Function.support (m h)) (bearing h z)) :
    Free.Quiet β 1 (fun y _ => amp g (atten m h) y) z (bearing h z) := by
  obtain ⟨δ, hd, he⟩ := hc
  apply free_quiet (hd.mono hb)
  filter_upwards [hg.ink, he] with i gi he
  refine ⟨he.1, fun y hy => ?_⟩
  have hr := amp_supp gi _ hy
  have hn : y ≠ 0 := fun e => zero_not_rim (e ▸ hr)
  rw [← rad_neg, neg_sub]
  apply he.2 _ _ (rad_dir hn)
  exact fun e => hy (by simp [amp, atten, normal_eq hr, e])

lemma one_pos' : Ev ((0:ℝ)<1) := .of_forall zero_lt_one

variable [AngularTheory]

lemma echo_thin (hg : Signal β A g) (hw : Level β w) (k : ℕ) :
    Thin β 1 (A / R 1 z / d 1 z^k) (echo g w) z := by
  have ht := (AngularTheory.free one_pos' (amp_symbol (z := z) hg hw)).thin k
  simp only [div_pow, one_pow] at ht
  refine ((ht.const_smul (a := volumeK) (W₁ := 1) (by ugrow [])).mono (by ugrow [])).congr ?_
  exact hg.ink.mono fun hi => .of_forall (congrFun (echo_free hi w))

lemma echo_reg [Zoom] (hb : subp ≤ β) (hg : Signal β A g) (hm : Selects m)
    (hz : Ev (OnCone h 1 z)) (hc : Clear (Function.support (m h)) (bearing h z)) :
    Reg β 1 (A / R 1 z) (echo g (atten m h)) z := by
  have ht := (AngularTheory.free one_pos' (amp_symbol hg (level_atten hb hm h))).quiet hz
    (amp_quiet hb hg hc) 1
  simp only [pow_one] at ht
  refine ((ht.const_smul (a := volumeK) (W₁ := 1) (by ugrow [])).mono (by ugrow [])).congr ?_
  exact hg.ink.mono fun hi => .of_forall (congrFun (echo_free hi _))

omit [AngularTheory] in
lemma weight_good (z : Hy X) : R 1 z ≲[β] wt (z 0) * d 1 z := by
  have h : Ev (R 1 z ^ 2 = 1 + 2 * z 0 ^ 2 - Q z ∧ |Q z| ≤ d 1 z * R 1 z ∧
      |z 0| ≤ wt (z 0) ∧ 1 ≤ wt (z 0)) := by
    apply Ev.of_forall
    intro
    rw [R_sq, rad_sq']
    exact ⟨by rw [Q]; ring, Q_le_d zero_lt_one _, le_max_right .., le_max_left ..⟩
  ugrow [h, sizes one_pos' z]

/-- Error term from the primitive minus its constant limit, rapid
through jets at any direction. Thus regular by `promote'`. -/
lemma echo_back_jet (hg : Signal β A g) (ht : Ev (0 ≤ h.sign * z 0)) (k : ℕ) :
    AllJetAt β (A / R 1 z / R 1 z^k)
      (fun x => back h x • echo g 1 x) z := by
  have te := echo_thin (z := z) hg level_one k
  have ej := roundAt_one.mp ((te.small one_pos').shrink (positive_d one_pos' z)
    (by ugrow [sizes one_pos' z]))
  have bj : AllJetAt β (1 / wt (z 0)^k) (back h) z :=
    (tail_jet ht k).comp_centered (f := fun x : X => x 0) ((jet_sub_center z).apply 0)
  refine (bj.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) ej).mono ?_
  have hr := (weight_good (β := β) z).pow k
  simp only [mul_pow] at hr
  have hp : Ev (0 < R 1 z^k) := (positive_R one_pos' z).mono fun hz => pow_pos hz _
  ugrow [hr, hp]

lemma echo_back_reg (hg : Signal β A g) (ht : Ev (0 ≤ h.sign * z 0)) :
    Reg β 1 (A / R 1 z) (fun x => back h x • echo g 1 x) z := by
  refine promote' (positive_R one_pos' z) (echo_back_jet hg ht) ?_
  intro _ _ hr _ hj
  exact (roundAt_one.mpr hj).shrink one_pos' hr

omit [AngularTheory] in
lemma brk_eq (z : X) : brk z = R 1 z := by
  unfold R soft brk
  rw [rad_sq, dotProduct]
  simp [sq]

omit [AngularTheory] in
lemma slice_reg (hg : Signal β A g) :
    Reg β 1 (A / R 1 z) (ift (slice g)) z := by
  have e : ∀ z, brk ((disk (R 1 z) z).go 0) = R 1 z := fun z => by
    rw [Eye.center, brk_eq]; rfl
  have hp := (reg_id β one_pos' z).jet
  have hj := (slice_box hg.ink hg.box).ift_plot (p := (disk (R 1 z) z).go) (x := 0)
    (by simpa only [e] using hp) 1
  simp only [e, pow_one] at hj
  exact hj

omit [AngularTheory] in
lemma seen_skip {f : Hy (X → C)} {e : Hy Eye}
    (hf : Seen β e A f) (h : Hy Half) :
    Seen β e A (fun x => skip h • f x) := by
  have h' : Ev (‖skip h‖ = ‖jump‖) := .of_forall (by intro; cases h <;> simp [skip])
  exact ((Seen.const (show ‖skip h‖ ≲[β] 1 from by ugrow [h'])).bilinear
    (ContinuousLinearMap.lsmul ℝ ℂ) hf).mono (by ugrow [])

lemma covers [Zoom] (hb : subp ≤ β) (hg : Signal β A g) (hm : Selects m) (z : Hy X) :
    Covers β m 1 (A / R 1 z) (sing m g) z := by
  have ht : Thin β 1 (A / R 1 z) (sing m g) z := by
    let h : Hy Half := (exists_half z).choose
    have hs : Ev (0 ≤ h.sign * z 0) := .of_forall (exists_half z).choose_spec
    have h1 := Reg.thin ((slice_reg hg).add (echo_back_reg hg hs)) one_pos'
    have h2 := seen_skip (echo_thin (z := z) hg (level_atten hb hm h) 0) h
    simp only [pow_zero, div_one] at h2
    refine (h1.add h2).congr ?_
    filter_upwards [switch hm, hg.ink] with i m g using .of_forall (congrFun (sing_eq m g h))
  refine ⟨ht, ?_⟩
  rintro ⟨h, hs, hc⟩
  by_cases hz : Ev (OnCone h 1 z)
  · refine (((slice_reg hg).add (echo_back_reg hg hs)).add
      (seen_skip (echo_reg hb hg hm hz hc) h)).congr ?_
    filter_upwards [switch hm, hg.ink] with i m g using .of_forall (congrFun (sing_eq m g h))
  · apply ht.reg_off one_pos'
    filter_upwards [hs, ev_not.mpr hz] with i s n
    exact fun k t => n (time_unique t.time s ▸ t)

end

def radio [AngularTheory] : RadioOp where
  play := perform
  smooth hm _ hg := re.contDiff.comp (sing_cd hm (paint_ink hg))
  image hm _ hg := image hm hg
  changePlay := changePerform
  streams := perform_live
  estimate hb _ hm _ hg _ ha z := by
    have hc := covers hb ⟨hg.mono paint_ink, paint_box ha⟩ hm z
    exact ⟨hc.thin.map re, fun h => (hc.reg h).map re⟩

lemma theory [AngularTheory] : RadioTheory := ⟨⟨radio⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Pulse.Radio.Pole.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio.Pole
