module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab.Pair

/-!
# Synthesis: making spectral profiles from desired screen data

For design in this proof we only ever need *one* polarization in
the Householder-transported frame, i.e. a scalar `Sheet`. We don't
absorb Plancherel's factor into the amplitude, so the axial
`Profile.slice` of the result is 2π times `green`.

We also show that designs on disjoint `k` bands, even with continuously
varying mixing coefficients, combine without interference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg _root_.Filter _root_.Set MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

sb_fix_matrix

open scoped ComplexConjugate Real

open _root_.Matrix

def rankOne (v : V 4) := vecMulVec v v

lemma rankOne_symm (v) : (rankOne v).IsSymm := by simp [Matrix.IsSymm, rankOne]

def polarize (O : Mat 3 3) : Ten ℝ :=
  ten (rankOne (across O 0) - rankOne (across O 1))

lemma mat_polarize (O) :
    mat (polarize O) = rankOne (across O 0) - rankOne (across O 1) :=
  mat_ten_of_isSymm ((rankOne_symm _).sub (rankOne_symm _))

variable {O : Mat 3 3}

lemma dot_across (h : Ortho O) (i j) :
    across O i ⬝ᵥ across O j = if i = j then 1 else 0 := by
  simp only [across, basisVec, Pulse.tx_dot, h.dot, single_dotProduct]
  simp [Pi.single_apply]

lemma polarize_tt (h : Ortho O) : Pulse.TT (normal O) (polarize O) := by
  have e i : across O i ⬝ᵥ Pulse.e₀ = 0 := by
    simp [across, basisVec, Pulse.e₀, Pulse.tx_dot]
  have n i : across O i ⬝ᵥ tx 0 (normal O) = 0 := by
    simp only [across, basisVec, Pulse.tx_dot, normal, h.dot, single_dotProduct]
    simp [axis]
  constructor
  · simp [mat_polarize, rankOne, sub_mulVec, vecMulVec_mulVec, e]
  · simp [mat_polarize, rankOne, sub_mulVec, vecMulVec_mulVec, n]
  · simp [mat_polarize, rankOne, trace_vecMulVec, dot_across h]

lemma polarize_eval (h : Ortho O) (i j : Fin 2) :
    eval (across O i) (across O j) (Tiny.lift (polarize O)) =
      if i = j then (if i = 0 then 1 else -1) else 0 := by
  apply Complex.ext
  · rw [eval_re]
    change bil (mat (polarize O)) _ _ = _
    simp only [mat_polarize, bil, rankOne, sub_mulVec, dotProduct_sub, vecMulVec_mulVec,
      dotProduct_smul, dot_across h]
    fin_cases i <;> fin_cases j <;> simp
  · rw [eval_im, show im (Tiny.lift _) = 0 from rfl]; split_ifs <;> simp [bil]

lemma cd_polarize : ContDiff ℝ ∞ polarize := by
  have h i : ContDiff ℝ ∞ (fun O => across O i) :=
    contDiff_const.tx (contDiff_id.matrix_mulVec contDiff_const)
  have a : ContDiff ℝ ∞ rankOne := by
    change ContDiff ℝ ∞ (fun v : V 4 => fun i j => v i * v j)
    fun_prop
  exact ten.contDiff.comp ((a.comp (h 0)).sub (a.comp (h 1)))

lemma norm_polarize (h : Ortho O) : ‖Tiny.lift (polarize O)‖ ≤ 2 := by
  have a i j : ‖across O i j‖ ≤ 1 := (norm_le_pi_norm _ _).trans
    ((norm_le_rad _).trans_eq (h.rad_across i))
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro p
  induction p using ix_induction with
  | _ i j =>
    change ‖((mat (polarize O) i j:ℝ):ℂ)‖ ≤ 2
    simp only [Complex.norm_real, mat_polarize, Matrix.sub_apply, rankOne, vecMulVec_apply]
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_mul, show (2:ℝ) = 1*1+1*1 by norm_num]
    gcongr <;> apply a

/-- Scalar screen synthesis. -/
def beam (b : Sheet) : Profile := fun ξ =>
  b (kappa 1 ξ) (perp 1 ξ) • Tiny.lift (polarize (turnTo 1 ξ))

structure Pass (b : Sheet) : Prop where
  cd : ContDiff ℝ ∞ (Function.uncurry b)
  box : ∃ δ > 0, ∃ M, ∀ k y, b k y ≠ 0 → k ∈ Icc δ M ∧ rad y ≤ M

variable {b : Sheet} {ξ : V 3}

lemma beam_nonzero (h : beam b ξ ≠ 0) : b (kappa 1 ξ) (perp 1 ξ) ≠ 0 :=
  fun e => h (by simp [beam, e])

lemma Pass.pos (h : Pass b) {k y} (hne : b k y ≠ 0) : 0 < k := by
  obtain ⟨_, hδ, _, hm⟩ := h.box
  exact hδ.trans_le (hm _ _ hne).1.1

lemma Pass.off (h : Pass b) {k} (hk : k ≤ 0) (y) : b k y = 0 :=
  not_ne_iff.mp fun e => hk.not_gt (h.pos e)

lemma Pass.band (h : Pass b) : ∃ A > 0, Band (beam b) A := by
  obtain ⟨δ, hδ, M, hm⟩ := h.box
  have hd : 0 < (δ/2)⁻¹ := by positivity
  refine ⟨max ((δ/2)⁻¹) (M^2/(2*δ)+M/2), hd.trans_le (le_max_left ..), fun ξ hn => ?_⟩
  have ⟨⟨hk, hk'⟩, hy⟩ := hm _ _ (beam_nonzero hn)
  have hp := hδ.trans_le hk
  have e := Ortho.one.rad_mode hp (perp 1 ξ)
  rw [Ortho.one.mode_kappa hp, slow] at e
  rw [e]
  refine ⟨(inv_anti₀ hd (le_max_left ..)).trans ?_, le_max_of_le_right ?_⟩
  · rw [inv_inv]
    exact (by gcongr : δ/2 ≤ kappa 1 ξ/2).trans (le_add_of_nonneg_left (by positivity))
  · have := rad_nonneg (perp 1 ξ)
    gcongr

lemma cd_turn (ho : Ortho O) (hk : 0 < kappa O ξ) :
    ContDiffAt ℝ ∞ (turnTo O) ξ := by
  have hg : ContDiffAt ℝ ∞ (gap O) ξ := contDiffAt_const.sub
    (contDiffAt_dir (rad_pos_iff.mp (rad_pos_of_kappa hk)))
  exact ((cd_house (ho.gap_ne hk)).comp ξ hg).matrix_mul contDiffAt_const

lemma Pass.smooth (h : Pass b) : ContDiff ℝ ∞ (beam b) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases le_or_gt (kappa 1 ξ) 0 with hk|hk
  · obtain ⟨δ, hδ, _, hm⟩ := h.box
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_kappa 1).continuousAt.eventually
      (gt_mem_nhds (hk.trans_lt hδ))] with ξ hξ
    exact not_ne_iff.mp fun e => hξ.not_ge (hm _ _ (beam_nonzero e)).1.1
  have u : ContDiffAt ℝ ∞ (kappa 1) ξ :=
    (contDiffAt_rad (rad_pos_iff.mp (rad_pos_of_kappa hk))).sub
      (contDiffAt_const.dotProduct contDiffAt_id)
  have v : ContDiff ℝ ∞ (perp 1) :=
    (contDiff_const.matrix_mulVec contDiff_id).sp.neg
  have w : ContDiff ℝ ∞ Tiny.lift :=
    contDiff_pi.mpr fun _ => Complex.ofRealCLM.contDiff.comp (contDiff_apply ..)
  exact (h.cd.contDiffAt.comp ξ (u.prodMk v.contDiffAt)).smul
    ((w.comp cd_polarize).contDiffAt.comp ξ (cd_turn Ortho.one hk))

lemma Pass.good (h : Pass b) : Good (beam b) := by
  have t {ξ} (hne : beam b ξ ≠ 0) : Pulse.TT (dir ξ) (polarize (turnTo 1 ξ)) := by
    have hk := h.pos (beam_nonzero hne)
    rw [← Ortho.one.normal_turn hk]
    exact polarize_tt (Ortho.one.turn hk)
  refine ⟨h.smooth, h.band, fun ξ => ?_, fun ξ => ?_⟩
  · by_cases e : beam b ξ = 0
    · rw [e, re_zero]; exact .zero
    rw [beam, Tiny.re_lift]
    exact (t e).smul _
  · by_cases e : beam b ξ = 0
    · rw [e, im_zero]; exact .zero
    rw [beam, Tiny.im_lift]
    exact (t e).smul _

lemma Pass.norm_le (h : Pass b) (ξ) : ‖beam b ξ‖ ≤ 2 * ‖b (kappa 1 ξ) (perp 1 ξ)‖ := by
  by_cases e : beam b ξ = 0
  · rw [e, norm_zero]; positivity
  rw [beam, norm_smul, mul_comm 2]
  gcongr
  exact norm_polarize (Ortho.one.turn (h.pos (beam_nonzero e)))

lemma Pass.screen_eq (h : Pass b) (i j) :
    screen (beam b) 1 i j = if i = j then (if i = 0 then b else -b) else 0 := by
  funext k y
  rcases le_or_gt k 0 with hk|hk
  · rw [screen_off hk]; split_ifs <;> simp [h.off hk]
  have hp := Ortho.one.kappa_mode hk y
  have ht := Ortho.one.turn (ξ := mode 1 k y) (by rwa [hp])
  simp only [screen, ite_eq_left hk, beam, hp, Ortho.one.perp_mode, map_smul, polarize_eval ht]
  split_ifs <;> simp

lemma Pass.valid (h : Pass b) : Valid (·⁻¹) b := by
  simpa only [h.screen_eq, ite_true] using valid_screen h.good Ortho.one 0 0

lemma slice_eq {p : Profile} (hp : Good p) : slice p = plane p 1 := by
  have e := phi_plane hp Ortho.one
  rw [normal_one] at e
  funext y
  simp only [slice, e, project_one]

lemma green_zero (r x) : green r 0 x = 0 := by simp [green, osc, density, product]

lemma green_neg (r b x) : green r (-b) x = green r b x := by
  have e : density (-b) = density b := by ext; simp [density, product]
  rw [green, green, e]

lemma Pass.slice_beam (h : Pass b) :
    slice (beam b) = fun x => 2 * π * green (·⁻¹) b x := by
  rw [slice_eq h.good]
  funext x
  simp [plane, h.screen_eq, Fin.sum_univ_two, green_zero, green_neg]
  ring

lemma Pass.support (h : Pass b) {s}
    (hs : ∀ k y, b k y ≠ 0 → dir (mode 1 k y) ∈ s) :
    Support (beam b) s := by
  intro ξ hn
  have hb := beam_nonzero hn
  rw [← Ortho.one.mode_kappa (h.pos hb)]
  exact hs _ _ hb

/-! ## Independent k bands -/

section Mix

variable {J : Type*} [Fintype J]

lemma green_superpose {b : Sheet} {B : J → Sheet} {c : J → ℝ}
    (hv : ∀ j, Valid (·⁻¹) (B j))
    (he : ∀ v, product b v = ∑ j, c j * product (B j) v) (x) :
    green (·⁻¹) b x = ∑ j, c j * green (·⁻¹) (B j) x := by
  let m v := cis (pitch (·⁻¹) v ⬝ᵥ x) - 1
  have e : (∫ v, m v • density b v) = ∑ j, (c j:ℂ) * ∫ v, m v • density (B j) v := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ => ((hv j).integrable x).const_mul _)]
    apply integral_congr_ae (.of_forall ?_)
    intro v
    simp only [smul_eq_mul, density, he, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (congrArg Complex.re e).trans (by simp [green, osc, m])

lemma Pass.sum {B : J → Sheet} (h : ∀ j, Pass (B j)) (c : J → ℝ) :
    Pass (fun k y => ∑ j, c j • B j k y) where
  cd := ContDiff.sum fun j _ => (contDiff_const (c := c j)).smul (h j).cd
  box := by
    choose δ hd M hm using fun j => (h j).box
    obtain ⟨A, hA⟩ := (Set.finite_range M).bddAbove
    obtain ⟨d, h0, h1⟩ : ∃ d > 0, ∀ j, d ≤ δ j := by
      cases isEmpty_or_nonempty J
      · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
      · obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
        exact ⟨_, hd j, fun i => hj i (Finset.mem_univ _)⟩
    refine ⟨d, h0, A, fun k y hn => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, B j k y ≠ 0 := by
      by_contra! he
      exact hn (by simp [he])
    have ⟨r, t⟩ := hm j _ _ hj
    exact ⟨Icc_subset_Icc (h1 _) (hA (mem_range_self _)) r, t.trans (hA (mem_range_self _))⟩

/-- Profile realized by mixing pulses. Weight coefficients
nonnegative (on energy densities). -/
def mix (B : J → Sheet) (c : J → ℝ) : Profile :=
  ∑ j, √(c j) • beam (B j)

variable {B : J → Sheet} {c : J → ℝ}

lemma family_mix (h : ∀ j, Pass (B j)) {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → J → ℝ} (hf : ContinuousOn f s) :
    Family (fun x => mix B (f x)) s :=
  Family.sum fun j _ => (h j).good.family.smul (continuousOn_pi.mp hf j).sqrt

lemma support_mix {s} (h : ∀ j, Support (beam (B j)) s) : Support (mix B c) s :=
  Support.sum fun j _ => (h j).smul _

def Separate (B : J → Sheet) :=
  ∀ i j k y z, B i k y ≠ 0 → B j k z ≠ 0 → i = j

lemma mix_beam : mix B c = beam (fun k y => ∑ j, √(c j) • B j k y) := by
  funext ξ
  simp only [mix, beam, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_assoc]

lemma slice_mix (h : ∀ j, Pass (B j)) (hs : Separate B) (hc : ∀ j, 0 ≤ c j) :
    slice (mix B c) = ∑ j, c j • slice (beam (B j)) := by
  let a : Sheet := fun k y => ∑ j, √(c j) • B j k y
  have ha : Pass a := Pass.sum h _
  have he : mix B c = beam a := mix_beam
  have hp v : product a v = ∑ j, c j * product (B j) v := by
    simp only [product, a, map_sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)]
    · intro j _ hji
      by_cases e : B i v.1 v.2.2 = 0
      · simp [e]
      have ez : B j v.1 (v.2.2-v.2.1) = 0 := not_ne_iff.mp fun n => hji (hs _ _ _ _ _ n e)
      simp [ez]
  rw [he, ha.slice_beam]
  funext x
  simp only [green_superpose (fun j => (h j).valid) hp, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [(h j).slice_beam, mul_left_comm]

end Mix

/-! ## Quarter-turn symmetry -/

open Pulse (turn turn4)

def quarter (y : V 2) : V 2 := ![-y 1, y 0]

lemma rad_quarter (y) : rad (quarter y) = rad y := by
  refine (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp ?_
  simp [rad_sq, dotProduct, Fin.sum_univ_two, quarter, add_comm]

lemma ortho_turn : Ortho turn := Pulse.turn_orth

lemma polarize_rotate (ξ) :
    Pulse.action turn4 *ᵥ polarize (turnTo 1 (turn *ᵥ ξ)) = -polarize (turnTo 1 ξ) := by
  have g : gap 1 (turn *ᵥ ξ) = turn *ᵥ gap 1 ξ := by
    simp only [gap, dir, mulVec_sub, mulVec_smul, ortho_turn.rad_act, normal_one,
      show turn *ᵥ axis = axis from Pulse.turn_axis]
  let O := turnTo 1 ξ
  let P := turnTo 1 (turn *ᵥ ξ)
  have e (x) : P *ᵥ turn *ᵥ x = turn *ᵥ O *ᵥ x := by
    simp only [O, P, turnTo, Matrix.mul_one, g, house_act, ortho_turn.dot,
      mulVec_sub, mulVec_smul]
  have e1 : turn4 *ᵥ across O 0 = across P 1 := by
    unfold across basisVec
    rw [Pulse.turn4_tx, ← e]
    have : turn *ᵥ Pi.single (Fin.succ 0) 1 = Pi.single (Fin.succ 1) 1 := by
      rw [Pulse.turn_apply]; funext i; fin_cases i <;> simp
    rw [this]
  have e2 : turn4 *ᵥ across O 1 = -across P 0 := by
    unfold across basisVec
    rw [Pulse.turn4_tx, ← e]
    have : turn *ᵥ Pi.single (Fin.succ 1) 1 = -Pi.single (Fin.succ 0) 1 := by
      rw [Pulse.turn_apply]; funext i; fin_cases i <;> simp
    rw [this, mulVec_neg, ← tx_neg, neg_zero]
  have h4 : Ortho turn4 := Pulse.turn4_orth
  change Pulse.action turn4 *ᵥ polarize P = _
  rw [Pulse.action_mulVec, mat_polarize]
  unfold polarize rankOne
  rw [sub_pull, pull_vecMulVec, pull_vecMulVec, ← e1, ← neg_eq_iff_eq_neg.mpr e2,
    mulVec_neg, h4.inv, h4.inv, neg_vecMulVec, vecMulVec_neg, neg_neg,
    ← map_neg, neg_sub]

lemma quarter_beam (h : ∀ k y, b k (quarter y) = -b k y) :
    Quarter (beam b) := by
  have ek ξ : kappa 1 (turn *ᵥ ξ) = kappa 1 ξ := by
    have e := ortho_turn.dot axis ξ
    rw [show turn *ᵥ axis = axis from Pulse.turn_axis] at e
    simp [kappa, normal_one, ortho_turn.rad_act, e]
  have ey ξ : perp 1 (turn *ᵥ ξ) = quarter (perp 1 ξ) := by
    simp only [perp, transpose_one, one_mulVec, quarter, Pulse.turn_apply]
    funext i; fin_cases i <;> rfl
  constructor <;> intro ξ
  · simp only [beam, Tiny.re_lift, mulVec_smul, ek, ey, h, polarize_rotate, Complex.neg_re]
    rw [neg_smul, smul_neg, neg_neg]
  · simp only [beam, Tiny.im_lift, mulVec_smul, ek, ey, h, polarize_rotate, Complex.neg_im]
    rw [neg_smul, smul_neg, neg_neg]

/-! ## Lens criterion

A pulse with nonnegative real amplitude and `rad y ≤ k` automatically
has its whole Hessian controlled by its negative at the origin.
This applies also to mixtures, and gives the axial bound there.
-/

open scoped ComplexOrder

structure Aperture (b : Sheet) : Prop where
  nonneg : ∀ k y, 0 ≤ b k y
  slope : ∀ k y, b k y ≠ 0 → rad y ≤ k

lemma Aperture.density_nonneg (h : Aperture b) (v) : 0 ≤ density b v :=
  div_nonneg (mul_nonneg (h.nonneg ..) (by
    simpa [Complex.nonneg_iff, eq_comm (a := (0:ℝ))] using h.nonneg v.1 (v.2.2-v.2.1)))
    (pow_nonneg (by simpa using rad_nonneg _) _)

lemma Aperture.axial (h : Aperture b) (hb : Pass b)
    (v) (hd : density b v ≠ 0) :
    (pitch (·⁻¹) v 0)^2 ≤ rad v.2.1 ^ 2 := by
  obtain ⟨k, ζ, y⟩ := v
  have hn : b k y ≠ 0 := fun e => hd (by simp [density, product, e])
  have hn' : b k (y-ζ) ≠ 0 := fun e => hd (by simp [density, product, e])
  have hk := hb.pos hn
  rw [pitch, tx_zero, sq_le_sq, abs_mul, abs_inv, abs_of_pos hk, abs_of_nonneg (rad_nonneg _),
    ← div_eq_inv_mul, div_le_iff₀ hk]
  exact (bounds_beat ζ y).2.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [h.slope _ _ hn, h.slope _ _ hn']) (rad_nonneg _))

lemma Aperture.grad (h : Aperture b) (hb : Pass b) :
    fderiv ℝ (green (·⁻¹) b) 0 = 0 := by
  ext v
  rw [show green _ b = fun z => Complex.reCLM (osc 1 (pitch (·⁻¹)) (density b) z) from rfl,
    hb.valid.fderiv_clm]
  have t := ((hb.valid.mark v).from_re 0)
  simp only [dotProduct_zero, cis_zero, one_mul] at t
  rw [Complex.reCLM_apply, t.value]
  refine (integral_re t.integrable).symm.trans ?_
  apply (integral_congr_ae (g := fun _ => 0) (.of_forall ?_)).trans (integral_zero _ _)
  intro x
  change (Complex.I * ↑(pitch (·⁻¹) x ⬝ᵥ v) * density b x).re = _
  simp [← (Complex.nonneg_iff.mp (h.density_nonneg x)).2]

def pullWeight (b : Sheet) (z v : V 3) (x : Trio) :=
  (cis (pitch (·⁻¹) x ⬝ᵥ z)).re * (pitch (·⁻¹) x ⬝ᵥ v)^2 * (density b x).re

lemma Aperture.weight (h : Aperture b) (hb : Pass b) (z v) :
    Integrable (pullWeight b z v) ∧
    -d2 (green (·⁻¹) b) z v v = ∫ x, pullWeight b z v x := by
  let f x := cis (pitch (·⁻¹) x ⬝ᵥ z) *
    (Moments.phase (pitch (·⁻¹) x) v * (Moments.phase (pitch (·⁻¹) x) v * density b x))
  have e : pullWeight b z v = fun x => -(f x).re := by
    funext x
    have a : Moments.phase (pitch (·⁻¹) x) v =
        Complex.I * ↑(pitch (·⁻¹) x ⬝ᵥ v) := rfl
    simp [pullWeight, f, a, ← (Complex.nonneg_iff.mp (h.density_nonneg x)).2]
    ring
  have t : From (d2 (green (·⁻¹) b) z v v) f := hb.valid.from_second z v v
  rw [e, t.value, integral_neg, neg_inj]
  exact ⟨t.integrable.re.neg, (integral_re t.integrable).symm⟩

lemma Aperture.bound (h : Aperture b) (hb : Pass b) (z v) :
    |d2 (green (·⁻¹) b) z v v| ≤ -d2 (green (·⁻¹) b) 0 v v := by
  rw [← abs_neg, (h.weight hb z v).2, (h.weight hb 0 v).2]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.weight hb 0 v).1 (.of_forall fun x => ?_))
  have hd := (Complex.nonneg_iff.mp (h.density_nonneg x)).1
  rw [pullWeight, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (pitch (·⁻¹) x ⬝ᵥ v)),
    abs_of_nonneg hd, pullWeight, dotProduct_zero, cis_zero, Complex.one_re]
  gcongr
  exact (Complex.abs_re_le_norm _).trans_eq (norm_cis _)

def side (i : Fin 2) : V 3 := tx 0 (Pi.single i 1)

lemma Aperture.trace (h : Aperture b) (hb : Pass b) :
    -d2 (green (·⁻¹) b) 0 axis axis ≤
      ∑ i, -d2 (green (·⁻¹) b) 0 (side i) (side i) := by
  simp_rw [fun v => (h.weight hb 0 v).2]
  have hi v := (h.weight hb 0 v).1
  rw [← integral_finsetSum _ (fun _ _ => hi _)]
  refine integral_mono (hi _) (integrable_finsetSum _ (fun _ _ => hi _)) fun x => ?_
  simp only [pullWeight, dotProduct_zero, cis_zero, Complex.one_re, one_mul, ← Finset.sum_mul]
  by_cases hd : density b x = 0
  · simp [hd]
  simp only [axis, side, tx_single_succ, dotProduct_single, mul_one]
  apply mul_le_mul_of_nonneg_right _ (Complex.nonneg_iff.mp (h.density_nonneg x)).1
  exact (h.axial hb x hd).trans (by rw [rad_sq]; exact Finset.sum_le_sum fun _ _ => by rw [sq]; exact le_rfl)

lemma d2_mul {F : V 3 → ℝ} (h : ContDiff ℝ ∞ F) (c : ℝ) (z v w) :
    d2 (fun x => c * F x) z v w = c * d2 F z v w := by
  have d : ContDiff ℝ 1 (fderiv ℝ F) := h.fderiv_right (by decide)
  have t : fderiv ℝ (fun x => c * F x) = c • fderiv ℝ F :=
    funext fun _ => fderiv_const_mul (h.differentiable (by simp) _) _
  rw [d2, t, fderiv_const_smul (d.differentiable one_ne_zero _)]
  rfl

lemma Aperture.focus (h : Aperture b) (hb : Pass b) (D : Mat 2 2)
    (ht : ∀ x y, d2 (slice (beam b)) 0 (tx 0 x) (tx 0 y) = -bil D x y) :
    Focus (slice (beam b)) D := by
  have hc := hb.valid.smooth
  have e : D.trace = ∑ i, -d2 (slice (beam b)) 0 (side i) (side i) :=
    Finset.sum_congr rfl fun _ _ => by rw [side, ht, neg_neg, bil_single]; rfl
  refine ⟨?_, ht, ?_, fun z v => ?_⟩
  · rw [hb.slice_beam, fderiv_const_mul (hc.differentiable (by simp) _), h.grad hb, smul_zero]
  · rw [e]
    simp only [hb.slice_beam, d2_mul hc, ← mul_neg, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.trace hb) (by positivity)
  · rw [hb.slice_beam, d2_mul hc, d2_mul hc, abs_mul, abs_of_nonneg (show 0 ≤ 2 * π by positivity),
      ← mul_neg]
    exact mul_le_mul_of_nonneg_left (h.bound hb z v) (by positivity)

lemma focus_mix {J : Type*} [Fintype J] {B : J → Sheet} {c : J → ℝ}
    (ha : ∀ j, Aperture (B j)) (hb : ∀ j, Pass (B j)) (D : Mat 2 2)
    (ht : ∀ x y, d2 (slice (mix B c)) 0 (tx 0 x) (tx 0 y) = -bil D x y) :
    Focus (slice (mix B c)) D := by
  rw [mix_beam] at *
  refine Aperture.focus ?_ (Pass.sum hb _) _ ht
  constructor
  · exact fun k y => Finset.sum_nonneg fun j _ =>
      by rw [Complex.real_smul]; exact mul_nonneg (by positivity) ((ha j).nonneg ..)
  · intro k y hn
    by_contra! h
    apply hn
    exact Finset.sum_eq_zero fun j _ => by
      have e : B j k y = 0 := not_ne_iff.mp fun n => h.not_ge ((ha j).slope k y n)
      rw [e, smul_zero]

/-! ## Slope geometry and a scalar band window -/

def aim (s : V 2) := dir (mode 1 1 s)

lemma dir_mode {k : ℝ} (hk : 0 < k) (y) :
    dir (mode 1 k y) = aim (k⁻¹ • y) := by
  rw [aim, ← dir_smul (inv_pos.mpr hk) (mode 1 k y), mode, mode,
    one_mulVec, one_mulVec, ← tx_smul, smul_neg]
  rw [slow, slow, rad_smul, abs_of_pos (inv_pos.mpr hk)]
  congr 2
  field_simp

lemma continuous_aim : Continuous aim := by
  have h : Continuous (mode 1 1) :=
    continuous_const.matrix_mulVec ((((continuous_rad.pow 2).div_const _).sub
      continuous_const).tx continuous_id.neg)
  apply continuous_iff_continuousAt.mpr
  intro s
  have hs : mode 1 1 s ≠ 0 := rad_pos_iff.mp
    (rad_pos_of_kappa (O := 1) (by rw [Ortho.one.kappa_mode one_pos]; exact one_pos))
  exact (contDiffAt_dir (k := ∞) hs).continuousAt.comp h.continuousAt

lemma aim_zero : aim 0 = -axis := by
  rw [aim, dir, Ortho.one.rad_mode one_pos, mode, one_mulVec, axis, ← tx_single_zero,
    ← tx_smul, ← tx_neg]
  norm_num [slow, smul_eq_mul]

lemma backward {s} (ha : aim s 0 < 0) : rad s < 1 := by
  rw [aim, dir, Ortho.one.rad_mode one_pos, mode, one_mulVec, Pi.smul_apply, tx_zero,
    smul_eq_mul] at ha
  have h := slow_nonneg one_pos s
  have hn := neg_of_mul_neg_right ha (by positivity)
  unfold slow at hn
  nlinarith

lemma aim_patch {S : Set (V 3)} {w} (hu : rad w = 1) (hs : w ∈ interior S) :
    ∃ s, aim s ∈ interior S := by
  have hw : w ≠ 0 := rad_pos_iff.mp (by rw [hu]; exact one_pos)
  have hd : dir ⁻¹' interior S ∈ 𝓝 w :=
    (contDiffAt_dir (k := ∞) hw).continuousAt
      (isOpen_interior.mem_nhds (by simpa [dir, hu] using hs))
  obtain ⟨ξ, hξ, hk⟩ := mem_closure_iff_nhds.mp
    (Measure.dense_of_ae Ortho.one.kappa_pos_ae w) _ hd
  change dir ξ ∈ interior S at hξ
  rw [← Ortho.one.mode_kappa hk, dir_mode hk] at hξ
  exact ⟨_, hξ⟩

def shutter : ContDiffBump (1/2:ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

lemma shutter_mem {k} (hk : shutter k ≠ 0) : k ∈ Icc 0 1 := by
  change k ∈ Function.support shutter at hk
  rw [shutter.support_eq, Metric.mem_ball, Real.dist_eq] at hk
  change |_ - _| < 1/4 at hk
  constructor <;> linarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]

def exposure := ∫ t, shutter t ^ 2

lemma shutter_compact : HasCompactSupport (fun t => shutter t ^ 2) :=
  shutter.hasCompactSupport.comp_left (g := fun x => x^2) (by norm_num)

lemma exposure_pos : 0 < exposure :=
  (shutter.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    shutter_compact (fun _ => sq_nonneg _) (x := 1/2)
      (by rw [shutter.one_of_mem_closedBall (Metric.mem_closedBall_self (by show 0 ≤ (1:ℝ)/8; positivity))]; simp)

lemma integrable_shutter : Integrable (fun t => shutter t ^ 2) :=
  (shutter.continuous.pow 2).integrable_of_hasCompactSupport
    shutter_compact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab
