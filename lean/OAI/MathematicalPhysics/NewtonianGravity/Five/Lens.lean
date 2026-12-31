module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Observable

noncomputable section

open MeasureTheory Filter SchwartzMap LineDeriv
open scoped Topology ComplexConjugate InnerProductSpace Laplacian ContDiff

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Five.FastWave

set_option maxSynthPendingDepth 3

public section

/-! ## Window and profiles -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Lens

@[expose] def delta (h : ℝ) : ℝ := h ^ (1 / 3 : ℝ)

lemma delta_pos {h : ℝ} (hh : 0 < h) : 0 < delta h := Real.rpow_pos_of_pos hh _

lemma delta_tendsto : Tendsto delta (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < (1 / 3 : ℝ) := by positivity
  unfold delta
  simpa only [id_eq, Real.zero_rpow hp.ne'] using
    ((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr hp.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma delta_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), delta h ∈ Set.Ioc 0 c := by
  filter_upwards [self_mem_nhdsWithin, delta_tendsto.eventually (eventually_le_nhds hc)]
    with h hh hu
  exact ⟨delta_pos hh, hu⟩

lemma delta_cube {h : ℝ} (hh : 0 < h) : delta h ^ 3 = h := by
  rw [delta, ← Real.rpow_mul_natCast hh.le]
  norm_num

@[expose] def radius (h t : ℝ) : ℝ :=
  delta h * (1 + t)

@[expose] def chirp (s : Side) (h t : ℝ) (y : E) : ℂ :=
  cisH h (s.time 1 * ‖y‖ ^ 2 / (2 * (1 + t)))

lemma chirp_mem (s : Side) (h t : ℝ) : MemLp (chirp (E := E) s h t) ⊤ :=
  memLp_top_of_bound (((continuous_cisH _).comp <|
    (continuous_const.mul (continuous_norm.pow 2)).div_const _).aestronglyMeasurable) 1
    (.of_forall fun _ => (norm_cisH _ _).le)

@[expose] def window (s : Side) (h t : ℝ) (v : Wave E) : Wave E :=
  mult (chirp s h t) (dilate (radius h t) v)

lemma norm_window (s : Side) (h t : ℝ) (v : Wave E) :
    ‖window s h t v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), window,
    norm_mult_sq (chirp_mem _ _ _)]
  simp only [chirp, norm_cisH, one_pow, one_mul, ← Wave.norm_sq,
    LinearIsometryEquiv.norm_map]

variable (E) in
/-- Any compact profile in the unit ball; no normalization needed. -/
@[expose] def Profile := {f : 𝓢(E, ℂ) // ∀ x, 1 < ‖x‖ → f x = 0}

variable (E) in
private lemma exists_profile :
    ∃ f : 𝓢(E, ℂ), ‖f.toLp 2 volume‖ = 1 ∧ ∀ x, 1 < ‖x‖ → f x = 0 := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, one_half_pos, one_half_lt_one⟩
  let g : 𝓢(E, ℂ) := (b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have gb : ∀ x, g x = (b x : ℂ) := fun _ => rfl
  have hg : g ≠ 0 := by
    have hb := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    intro h
    have : g 0 = 1 := (gb 0).trans <| by rw [hb, Complex.ofReal_one]
    rw [h] at this
    exact zero_ne_one this
  let L : 𝓢(E, ℂ) →L[ℝ] Wave E := toLpCLM (E := E) ℝ ℂ 2 volume
  have hinj : Function.Injective L := injective_toLp (E := E) (F := ℂ) 2 volume
  have hnon : ‖L g‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff L hinj).mpr hg)
  refine ⟨‖L g‖⁻¹ • g, ?_, fun x hx => ?_⟩
  · change ‖L (_ • g)‖ = 1
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnon]
  · have hb := b.zero_of_le_dist (x := x) (by rw [dist_zero_right]; exact hx.le)
    rw [smul_apply, gb, hb, Complex.ofReal_zero, smul_zero]

variable (E) in
/-- A fixed profile of unit L² norm supported in the unit ball. -/
def basic : Profile E := ⟨(exists_profile E).choose, (exists_profile E).choose_spec.2⟩

lemma norm_basic : ‖(basic E).val.toLp 2 volume‖ = 1 := (exists_profile E).choose_spec.1

@[expose] def Profile.win (f : Profile E) (s : Side) (h t : ℝ) : Wave E :=
  window s h t (f.val.toLp 2 volume)

lemma Profile.norm_win (f : Profile E) (s : Side) (h t : ℝ) :
    ‖f.win s h t‖ = ‖f.val.toLp 2 volume‖ := norm_window s h t _

lemma window_rep_eq (s : Side) {h t : ℝ} (hr : 0 < radius h t) (f : 𝓢(E, ℂ)) :
    window s h t (f.toLp 2 volume) =ᵐ[volume] fun y => chirp s h t y *
      (dilateScale E (radius h t) * f ((radius h t)⁻¹ • y)) := by
  refine (mult_ae (chirp_mem s h t) _).trans ?_
  filter_upwards [dilate_rep hr _ (f.coeFn_toLp 2 volume)] with y hy
  rw [hy]

omit [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
lemma Profile.tsupp (f : Profile E) : tsupport f.val ⊆ Metric.closedBall (0 : E) 1 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hy (f.property y h)

lemma Profile.compact (f : Profile E) : HasCompactSupport f.val :=
  (isCompact_closedBall (0 : E) 1).of_isClosed_subset (isClosed_tsupport _) f.tsupp

/-- Profile for residual of free transport. -/
@[expose] def Profile.err (f : Profile E) (s : Side) : Profile E :=
  ⟨(-(s.time 1 : ℂ) * Complex.I) • Δ f.val, by
    intro y hy
    rw [smul_apply, laplacian_eq_sum (stdOrthonormalBasis ℝ E), sum_apply]
    refine (congrArg (_ • ·) (Finset.sum_eq_zero fun i _ => not_ne_iff.mp fun hn => ?_)).trans
      (smul_zero _)
    have hr := f.tsupp (tsupport_lineDerivOp_subset _ f.val (tsupport_lineDerivOp_subset _ _
      (subset_tsupport _ hn)))
    rw [Metric.mem_closedBall, dist_zero_right] at hr
    exact hy.not_ge hr⟩

end Lens

open Lens

/-- The lens window. -/
def lensWin (s : Side) (h t : ℝ) : Wave E := (basic E).win s h t

lemma Lens.basic_win (s : Side) (h t : ℝ) :
    (basic E).win s h t = lensWin s h t := by rfl

lemma norm_lensWin (s : Side) (h t : ℝ) : ‖lensWin (E := E) s h t‖ = 1 :=
  ((basic E).norm_win s h t).trans norm_basic

/-- Auxiliary measurement (lens window instead of Gaussian). -/
@[expose] def lensLaw (s : Side) (h t : ℝ) : State E → ProbabilityMeasure (E × E) :=
  packetLaw h (lensWin s h t) (norm_lensWin s h t)

/-- Push phase probability through a reading after spatial rescaling. -/
@[expose] def K.scaleRead {Y : Type} [UniformSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (r : E × E → Y) (_hr : UniformContinuous r) (a : ℝ)
    (μ : ProbabilityMeasure (E × E)) : ProbabilityMeasure Y :=
  μ.map (r ∘ fun x => (a⁻¹ • x.1, x.2))

end OAI.MathematicalPhysics.NewtonianGravity.Five

end

/-! ## Free lens calculus -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Lens

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private structure Frame (E : Type) where
  s : Side
  h : ℝ
  X : E
  b : E

public lemma radius_pos {h t : ℝ} (hh : 0 < h) (ht : 0 < 1 + t) : 0 < radius h t :=
  mul_pos (delta_pos hh) ht

private def H (s : Side) (h : ℝ) : ℂ :=
  (s.time 1 : ℂ) * (Complex.I * h / 2)

private def nu (s : Side) (h t : ℝ) : ℂ :=
  ((s.time 1 : ℂ) * Complex.I * (h : ℂ)⁻¹) * ((1 + t)⁻¹ : ℝ)

variable (p : Frame E) {t : ℝ}
local notation "ν" => nu p.s p.h
local notation "a" => radius p.h

private def weight (t : ℝ) (v : E) : ℂ :=
  Complex.exp (ν t * ↑(‖v‖ ^ 2) / 2) * dilateScale E (a t)

private def shape (t : ℝ) (f : 𝓢(E, ℂ)) (y : E) : ℂ :=
  weight p t (y - p.X) * f ((a t)⁻¹ • (y - p.X) - p.b)

private lemma shape_eq (t : ℝ) (f : 𝓢(E, ℂ)) (y : E) :
    shape p t f y = (chirp p.s p.h t (y - p.X) * dilateScale E (a t)) *
      f ((a t)⁻¹ • (y - p.X) - p.b) := by
  unfold shape weight chirp cisH nu
  refine congrArg (· * _) (congrArg (· * _) (congrArg Complex.exp ?_))
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

private lemma smooth_shape (hh : 0 < p.h) (ht : 0 < 1 + t) (f : 𝓢(E, ℂ)) (y : E) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => shape p z.1 f z.2) (t, y) := by
  have cast {g : ℝ × E → ℝ} (hg : ContDiffAt ℝ ∞ g (t, y)) :
      ContDiffAt ℝ ∞ (fun z => (g z : ℂ)) (t, y) :=
    Complex.ofRealCLM.contDiff.comp_contDiffAt _ hg
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × E => 1 + z.1) (t, y) :=
    contDiffAt_const.add contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × E => z.2 - p.X) (t, y) :=
    contDiffAt_snd.sub contDiffAt_const
  have ha : ContDiffAt ℝ ∞ (fun z : ℝ × E => a z.1) (t, y) := contDiffAt_const.mul hs
  have hn : ContDiffAt ℝ ∞ (fun z : ℝ × E => ν z.1) (t, y) :=
    contDiffAt_const.mul (cast (hs.fun_inv ht.ne'))
  have ha' := (radius_pos hh ht).ne'
  unfold shape weight dilateScale
  refine ContDiffAt.mul (ContDiffAt.mul
    ((hn.mul (cast (hv.norm_sq ℝ))).div_const 2).cexp
    (cast (ha.rpow contDiffAt_const ha'))) ?_
  exact (f.smooth _).comp_contDiffAt _ (((ha.fun_inv ha').smul hv).sub contDiffAt_const)

private lemma compact_shape (hh : 0 < p.h)
    {J : Set ℝ} (hJ : IsCompact J) (hJ' : ∀ t ∈ J, 0 < 1 + t)
    {f : 𝓢(E, ℂ)} (hf : HasCompactSupport f) :
    ∃ K, IsCompact K ∧ ∀ t ∈ J, Function.support (shape p t f) ⊆ K := by
  have hc : Continuous (fun z : ℝ × E => (a z.1) • (z.2 + p.b) + p.X) := by
    unfold radius
    exact ((continuous_const.mul (continuous_const.add continuous_fst)).smul
      (continuous_snd.add continuous_const)).add continuous_const
  refine ⟨_, (hJ.prod hf).image hc, ?_⟩
  intro t ht y hy
  have hne := right_ne_zero_of_mul (show shape p t f y ≠ 0 from hy)
  refine ⟨(t, (a t)⁻¹ • (y - p.X) - p.b), ⟨ht, subset_tsupport _ hne⟩, ?_⟩
  dsimp only
  rw [sub_add_cancel, smul_inv_smul₀ (radius_pos hh (hJ' t ht)).ne', sub_add_cancel]

private lemma shape_schwartz (hh : 0 < p.h) (ht : 0 < 1 + t)
    {f : 𝓢(E, ℂ)} (hf : HasCompactSupport f) :
    ∃ g : 𝓢(E, ℂ), HasCompactSupport g ∧ (g : E → ℂ) = shape p t f := by
  have hs : ContDiff ℝ ∞ (shape p t f) := contDiff_iff_contDiffAt.mpr fun y =>
    (smooth_shape p hh ht f y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨K, hK, hk⟩ := compact_shape p hh (isCompact_singleton (x := t))
    (fun _ h => h.symm ▸ ht) hf
  have hc := HasCompactSupport.of_support_subset_isCompact hK (hk t rfl)
  exact ⟨hc.toSchwartzMap hs, hc, rfl⟩

/-- Chain rule in weighted profile form, shared by the space and time derivatives. -/
private lemma profile_chain {w : ℝ → ℂ} {α : ℂ} {z : ℝ → E} {e : E} {c : ℝ}
    (hw : HasDerivAt w (α * w t) t) (hz : HasDerivAt z (c • e) t)
    (f : 𝓢(E, ℂ)) :
    HasDerivAt (fun u => w u * f (z u))
      (α * (w t * f (z t)) + c * (w t * ∂_{e} f (z t))) t := by
  refine (hw.fun_mul (f.differentiableAt.hasFDerivAt.comp_hasDerivAt t hz)).congr_deriv ?_
  rw [mul_assoc, Function.comp_apply, map_smul, lineDerivOp_apply_eq_fderiv,
    Complex.real_smul, mul_left_comm (w t)]

section Space

private lemma spatial (t : ℝ) {y : ℝ → E} {e : E} {r : ℝ} (hy : HasDerivAt y e r)
    (f : 𝓢(E, ℂ)) :
    HasDerivAt (fun u => shape p t f (y u))
      (ν t * ⟪y r - p.X, e⟫_ℝ * shape p t f (y r) +
        ↑((a t)⁻¹) * shape p t (∂_{e} f) (y r)) r := by
  have hv := hy.sub_const p.X
  unfold shape
  refine profile_chain ?_ ((hv.fun_const_smul _).sub_const _) _
  unfold weight
  refine (((hv.norm_sq.ofReal_comp.const_mul _).div_const _).cexp.mul_const _).congr_deriv ?_
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_assoc _ (2 * _),
    mul_div_cancel_left₀ _ two_ne_zero, mul_comm (Complex.exp _), mul_assoc]

private lemma by_path {g : 𝓢(E, ℂ)} {k D : E → ℂ} {e : E} (hg : (g : E → ℂ) = k)
    (hd : ∀ y : ℝ → E, HasDerivAt y e 0 → HasDerivAt (fun u => k (y u)) (D (y 0)) 0)
    (y : E) : ∂_{e} g y = D y := by
  rw [lineDerivOp_apply, hg]
  apply HasLineDerivAt.lineDeriv
  have hy : HasDerivAt (fun r : ℝ => y + r • e) e 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y).congr_deriv (one_smul _ _)
  unfold HasLineDerivAt
  simpa only [zero_smul, add_zero] using hd _ hy

private lemma shape_line {f g : 𝓢(E, ℂ)} (hg : (g : E → ℂ) = shape p t f) (e : E) :
    ∀ y, ∂_{e} g y =
      ν t * ⟪y - p.X, e⟫_ℝ * shape p t f y +
      ↑((a t)⁻¹) * shape p t (∂_{e} f) y :=
  by_path hg (fun _ hy => spatial p t hy f)

private lemma second {f g : 𝓢(E, ℂ)} (hg : (g : E → ℂ) = shape p t f)
    (e : E) (he : ‖e‖ = 1) :
    ∀ y, ∂_{e} (∂_{e} g) y =
      ν t * ((1 + ν t * ↑(⟪y - p.X, e⟫_ℝ ^ 2)) * shape p t f y +
        2 * ↑((a t)⁻¹) * (⟪y - p.X, e⟫_ℝ * shape p t (∂_{e} f) y)) +
      (↑((a t)⁻¹) : ℂ) ^ 2 * shape p t (∂_{e} (∂_{e} f)) y := by
  refine by_path (funext (shape_line p hg e)) ?_
  intro y hy
  have hd : HasDerivAt (fun u => ν t * ⟪y u - p.X, e⟫_ℝ) (ν t) 0 := by
    refine (((hy.sub_const p.X).inner ℝ (hasDerivAt_const _ e)).ofReal_comp.const_mul
      (ν t)).congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq, he, one_pow,
      Complex.ofReal_one, mul_one]
  refine ((hd.fun_mul (spatial p t hy f)).fun_add
    ((spatial p t hy (∂_{e} f)).const_mul _)).congr_deriv ?_
  have alg (x d u z z₁ z₂ : ℂ) :
      x * z + x * d * (x * d * z + u * z₁) + u * (x * d * z₁ + u * z₂) =
      x * ((1 + x * d ^ 2) * z + 2 * u * (d * z₁)) + u ^ 2 * z₂ := by ring
  rw [Complex.ofReal_pow]
  exact alg ..

private def remainder (t : ℝ) (f : 𝓢(E, ℂ)) (y : E) : ℂ :=
  ((Module.finrank ℝ E : ℂ) + ν t * ↑(‖y - p.X‖ ^ 2)) * shape p t f y +
    2 * ↑((a t)⁻¹) * shape p t (∂_{y - p.X} f) y

private lemma shape_laplacian [FiniteDimensional ℝ E] {f g : 𝓢(E, ℂ)}
    (hg : (g : E → ℂ) = shape p t f) (y : E) :
    Δ g y = ν t * remainder p t f y + (↑((a t)⁻¹) : ℂ) ^ 2 * shape p t (Δ f) y := by
  let e := stdOrthonormalBasis ℝ E
  have hsum (v : E) :
      (∑ i, ⟪v, e i⟫_ℝ * shape p t (∂_{e i} f) y) = shape p t (∂_{v} f) y := by
    conv => rhs; rw [← e.sum_repr' v]
    simp only [shape, lineDerivOp_left_sum, lineDerivOp_left_smul, sum_apply,
      smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, mul_left_comm]
  have hlap :
      (∑ i, shape p t (∂_{e i} (∂_{e i} f)) y) = shape p t (Δ f) y := by
    simp only [laplacian_eq_sum e, shape, sum_apply, Finset.mul_sum]
  rw [laplacian_eq_sum e g, sum_apply]
  simp only [fun i => second p hg (e i) (e.norm_eq_one i), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, hlap, ← Complex.ofReal_sum,
    e.sum_sq_inner_left, remainder, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

end Space

section Time

private def speed (t : ℝ) := (1 + t)⁻¹

private lemma radius_deriv (h : ℝ) (ht : 0 < 1 + t) :
    HasDerivAt (radius h) (speed t * radius h t) t := by
  unfold radius speed
  refine (((hasDerivAt_id' t).const_add _).const_mul _).congr_deriv ?_
  rw [mul_left_comm (1 + t)⁻¹, inv_mul_cancel₀ ht.ne']

private lemma scale_deriv (hh : 0 < p.h) (ht : 0 < 1 + t) :
    HasDerivAt (fun u => dilateScale E (a u))
      (-speed t / 2 * Module.finrank ℝ E * dilateScale E (a t)) t := by
  have ha := (radius_pos hh ht).ne'
  unfold dilateScale
  refine ((radius_deriv _ ht).rpow_const (Or.inl ha)).congr_deriv ?_
  rw [Real.rpow_sub_one ha, mul_right_comm _ (a t), mul_assoc _ (a t),
    mul_div_cancel₀ _ ha, ← mul_div_assoc, mul_neg, ← neg_mul, ← div_mul_eq_mul_div]

private lemma inv_radius_deriv (h : ℝ) (hh : 0 < h) (ht : 0 < 1 + t) :
    HasDerivAt (fun u => (radius h u)⁻¹) (-speed t * (radius h t)⁻¹) t := by
  have ha := (radius_pos hh ht).ne'
  refine ((radius_deriv _ ht).fun_inv ha).congr_deriv ?_
  rw [← neg_mul, sq, mul_div_mul_right _ _ ha, div_eq_mul_inv]

private lemma nu_deriv (s : Side) (h : ℝ) (ht : 0 < 1 + t) :
    HasDerivAt (nu s h) (-(speed t : ℂ) * nu s h t) t := by
  have hs : HasDerivAt (fun u => (1 + u)⁻¹) (-speed t * (1 + t)⁻¹) t := by
    refine (((hasDerivAt_id' t).const_add _).fun_inv ht.ne').congr_deriv ?_
    rw [sq, neg_div, one_div, mul_inv, speed, neg_mul]
  unfold nu
  refine (hs.ofReal_comp.const_mul _).congr_deriv ?_
  rw [Complex.ofReal_mul, Complex.ofReal_neg, mul_left_comm]

private lemma weight_deriv (hh : 0 < p.h) (ht : 0 < 1 + t) (v : E) :
    HasDerivAt (fun u => weight p u v)
      (-(speed t : ℂ) / 2 * (Module.finrank ℝ E + ν t * ↑(‖v‖ ^ 2)) * weight p t v) t := by
  unfold weight
  refine ((((nu_deriv _ _ ht).mul_const _).div_const _).cexp.fun_mul
    (scale_deriv p hh ht).ofReal_comp).congr_deriv ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  have alg (w k m x d n : ℂ) :
      w * (k * m * x / 2) * d + w * (k / 2 * n * d) = k / 2 * (n + m * x) * (w * d) := by ring
  exact alg ..

private lemma shape_deriv (hh : 0 < p.h) (ht : 0 < 1 + t) (f : 𝓢(E, ℂ)) (y : E) :
    HasDerivAt (fun u => shape p u f y) (-(speed t : ℂ) / 2 * remainder p t f y) t := by
  unfold remainder shape
  refine (profile_chain (weight_deriv p hh ht (y - p.X))
    (((inv_radius_deriv _ hh ht).smul_const (y - p.X)).sub_const p.b) f).congr_deriv ?_
  rw [Complex.ofReal_mul, Complex.ofReal_neg]
  have alg (k n u z z' : ℂ) :
      k / 2 * n * z + k * u * z' = k / 2 * (n * z + 2 * u * z') := by ring
  exact alg ..

private lemma H_nu (s : Side) {h : ℝ} (hh : 0 < h) :
    H s h * nu s h t = -(speed t : ℂ) / 2 := by
  have hs : ((s.time 1 : ℂ) * Complex.I) ^ 2 = -1 := by cases s <;> simp
  unfold H nu speed
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_assoc _ Complex.I,
    ← mul_assoc, mul_mul_mul_comm _ (h : ℂ), ← sq, hs,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'), mul_one, neg_one_mul]

variable [FiniteDimensional ℝ E] in
private lemma pointwise (hh : 0 < p.h) (ht : 0 < 1 + t) {f g : 𝓢(E, ℂ)}
    (hg : (g : E → ℂ) = shape p t f) (y : E) :
    HasDerivAt (fun u => shape p u f y)
      (H p.s p.h * Δ g y +
        (-H p.s p.h * (↑((a t)⁻¹) : ℂ) ^ 2) * shape p t (Δ f) y) t := by
  refine (shape_deriv p hh ht f y).congr_deriv ?_
  rw [shape_laplacian p hg, mul_add, ← mul_assoc (H _ _) (ν t), H_nu _ hh,
    mul_assoc (-_), neg_mul, add_neg_cancel_right]

end Time

section Wave

/-- Differentiate a wave via representatives and dominated convergence of slopes. -/
public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Five.Wave.hasDerivAt {X : Type}
    [MeasureSpace X]
    {F : ℝ → X → ℂ} {v : ℝ → Wave X} {d : Wave X}
    (hv : ∀ᶠ u in 𝓝 t, v u =ᵐ[volume] F u)
    (hd : ∀ᵐ y ∂volume, HasDerivAt (F · y) (d y) t)
    {B : X → ℝ} (hB : MemLp B 2)
    (hb : ∀ᶠ u in 𝓝[≠] t, ∀ y, ‖slope (F · y) t u‖ ≤ B y) :
    HasDerivAt v d t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_sub_nhds_zero_iff.mp
  refine Wave.tendsto_zero (fun u y => slope (F · y) t u - d y) ?_
    (hB.add (Lp.memLp d).norm) ?_ ?_
  · filter_upwards [hv.filter_mono nhdsWithin_le_nhds] with u hu
    rw [slope_def_module]
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [Lp.coeFn_smul (u - t)⁻¹ (v u - v t),
      Lp.coeFn_sub (v u) (v t), hu, hv.self_of_nhds] with y h₁ h₂ h₃ h₄
    rw [Pi.sub_apply, h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, slope_def_module]
  · exact hb.mono fun _ hu => .of_forall fun y =>
      (norm_sub_le _ _).trans (add_le_add (hu y) le_rfl)
  · exact hd.mono fun _ hy => tendsto_sub_nhds_zero_iff.mpr hy.tendsto_slope

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dominate the time slopes by a compact indicator. -/
private lemma slope_bound (hh : 0 < p.h) (ht : 0 < 1 + t)
    {f : 𝓢(E, ℂ)} (hf : HasCompactSupport f) :
    ∃ B : E → ℝ, MemLp B 2 ∧ ∀ᶠ u in 𝓝[≠] t, ∀ y, ‖slope (shape p · f y) t u‖ ≤ B y := by
  have hU : IsOpen {u : ℝ | 0 < 1 + u} :=
    isOpen_lt continuous_const (continuous_const.add continuous_id)
  obtain ⟨J, hJ, hj, hj'⟩ := exists_compact_subset hU ht
  obtain ⟨K, hK, hk⟩ := compact_shape p hh hJ (fun _ hu => hj' hu) hf
  have hloc : LocallyLipschitzOn (J ×ˢ K) (fun z => shape p z.1 f z.2) := by
    intro z hz
    obtain ⟨L, T, hT, hl⟩ := ((smooth_shape p hh (hj' hz.1) f z.2).of_le
      (by simp)).exists_lipschitzOnWith
    exact ⟨L, T, mem_nhdsWithin_of_mem_nhds hT, hl⟩
  obtain ⟨L, hl⟩ := hloc.exists_lipschitzOnWith_of_compact (hJ.prod hK)
  refine ⟨_, memLp_indicator_const _ hK.measurableSet (L : ℝ) (.inr hK.measure_lt_top.ne), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hj),
    self_mem_nhdsWithin] with u hu hn
  have htJ := interior_subset hj
  intro y
  rw [slope_def_module]
  by_cases hy : y ∈ K
  · have hb := hl.dist_le_mul (u, y) ⟨hu, hy⟩ (t, y) ⟨htJ, hy⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hb
    rw [norm_smul, norm_inv, ← dist_eq_norm, inv_mul_le_iff₀ (dist_pos.mpr hn),
      Set.indicator_of_mem hy, mul_comm, ← dist_eq_norm]
    exact hb
  · have hz (r) (hr : r ∈ J) : shape p r f y = 0 :=
      not_ne_iff.mp fun h => hy (hk r hr h)
    rw [Set.indicator_of_notMem hy, hz t htJ, hz u hu, sub_zero, smul_zero, norm_zero]

/-- Lens identity, with the Laplacian of the transported shape `g` and
a residual with the Laplacian of the profile `f`. -/
private lemma hasDerivAt_shape (hh : 0 < p.h) (ht : 0 < 1 + t)
    {f g : 𝓢(E, ℂ)} (hf : HasCompactSupport f) (hg : (g : E → ℂ) = shape p t f)
    {v : ℝ → Wave E} (hv : ∀ u, 0 < 1 + u → v u =ᵐ[volume] shape p u f)
    {w : Wave E} (hw : w =ᵐ[volume] shape p t (Δ f)) :
    HasDerivAt v
      (H p.s p.h • (Δ g).toLp 2 volume +
        (-H p.s p.h * (↑((a t)⁻¹) : ℂ) ^ 2) • w) t := by
  obtain ⟨_, hB, hb⟩ := slope_bound p hh ht hf
  have he : ∀ᶠ u in 𝓝 t, 0 < 1 + u :=
    (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds ht)
  refine Wave.hasDerivAt (he.mono hv) ?_ hB hb
  let u := (Δ g).toLp 2 volume
  let c := H p.s p.h
  let d := -c * (↑((a t)⁻¹) : ℂ) ^ 2
  filter_upwards [Lp.coeFn_add (c • u) (d • w), Lp.coeFn_smul c u, Lp.coeFn_smul d w,
    (Δ g).coeFn_toLp 2 volume, hw] with y ha hc hd hu hy
  change HasDerivAt _ ((c • u + d • w) y) _
  rw [ha, Pi.add_apply, hc, hd, Pi.smul_apply, Pi.smul_apply, hu, hy]
  exact pointwise p hh ht hg y

end Wave

end OAI.MathematicalPhysics.NewtonianGravity.Five.Lens

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Lens

variable {h t : ℝ}

/-! ## Window representatives -/

private def centered (s : Side) (h : ℝ) : Frame E := ⟨s, h, 0, 0⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shape_centered (s : Side) (h t : ℝ) (f : 𝓢(E, ℂ)) (y : E) :
    shape (centered s h) t f y = chirp s h t y *
      (dilateScale E (radius h t) * f ((radius h t)⁻¹ • y)) := by
  simp only [shape_eq, centered, sub_zero, mul_assoc]

private lemma window_rep (s : Side) (hh : 0 < h) (ht : 0 < 1 + t) (f : 𝓢(E, ℂ)) :
    window s h t (f.toLp 2 volume) =ᵐ[volume] shape (centered s h) t f := by
  rw [funext (shape_centered s h t f)]
  exact window_rep_eq s (radius_pos hh ht) f

private lemma lens_rep (f : Profile E) (s : Side) (hh : 0 < h) (ht : 0 < 1 + t) :
    f.win s h t =ᵐ[volume] shape (centered s h) t f.val := window_rep s hh ht _

public lemma Profile.continuousAt_win (f : Profile E) (s : Side)
    (hh : 0 < h) (ht : 0 < 1 + t) :
    ContinuousAt (f.win s h) t := by
  let p : Frame E := centered s h
  obtain ⟨g, _, hg⟩ := shape_schwartz p hh ht f.compact
  exact (hasDerivAt_shape p hh ht f.compact hg (fun _ hu => lens_rep f s hh hu)
    (window_rep s hh ht (Δ f.val))).continuousAt

private lemma lens_schwartz (f : Profile E) (s : Side) (hh : 0 < h) (ht : 0 < 1 + t) :
    ∃ g : 𝓢(E, ℂ), (g : E → ℂ) = shape (centered s h) t f.val ∧
      f.win s h t = g.toLp 2 volume := by
  obtain ⟨g, _, hg⟩ := shape_schwartz (centered (E := E) s h) hh ht f.compact
  refine ⟨g, hg, Lp.ext ((lens_rep f s hh ht).trans ?_)⟩
  rw [← hg]
  exact (g.coeFn_toLp 2 volume).symm

public lemma Profile.win_bound (f : Profile E) (s : Side) (hh : 0 < h) (ht : 0 < 1 + t) :
    ∃ A, ∀ᵐ y : E ∂volume, ‖f.win s h t y‖ ≤ A := by
  obtain ⟨g, _, hg⟩ := lens_schwartz f s hh ht
  rw [hg]
  refine ⟨_, (g.coeFn_toLp 2 volume).mono fun y hy => hy.symm ▸ g.norm_le_seminorm ℝ y⟩

public lemma Profile.win_support (f : Profile E) (s : Side) (hh : 0 < h) (ht : 0 < 1 + t) :
    ∀ᵐ y : E ∂volume, radius h t < ‖y‖ → f.win s h t y = 0 := by
  filter_upwards [lens_rep f s hh ht] with y hy hy'
  have ha := radius_pos hh ht
  have h' : 1 < ‖(radius h t)⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), lt_inv_mul_iff₀ ha, mul_one]
    exact hy'
  rw [hy, shape_centered, f.property _ h', mul_zero, mul_zero]

/-! ## Momentum concentration

Control the momentum tail by its second moment, via Plancherel on the spatial derivatives.
In those derivatives both contributions are small (after multiplying by `h`): differentiating
the profile costs `h/a`, while differentiating the phase costs at most `a/S` on the support.
-/

section Fourier

variable {r : ℝ}

open scoped Real FourierTransform

public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Five.fourierH_deriv (hh : 0 < h) (g :
    𝓢(E, ℂ)) (e : E) :
    ∀ᵐ y ∂volume, fourierH h ((∂_{e} g).toLp 2 volume) y =
      Complex.I * (⟪e, y⟫_ℝ / h : ℝ) * fourierH h (g.toLp 2 volume) y := by
  let k := 2 * π * h
  have hk : 0 < k := mul_pos (mul_pos zero_lt_two Real.pi_pos) hh
  have hrepr (f : 𝓢(E, ℂ)) : fourierH h (f.toLp 2 volume) =ᵐ[volume]
      fun y => dilateScale E k * (𝓕 f) (k⁻¹ • y) := by
    rw [fourierH_apply, toLp_fourier_eq]
    exact dilate_rep hk _ ((𝓕 f).coeFn_toLp 2 volume)
  have he : (inner ℝ · e).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  filter_upwards [hrepr (∂_{e} g), hrepr g] with y hd hg
  rw [hd, hg, fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply he]
  beta_reduce
  rw [smul_eq_mul, Complex.real_smul, real_inner_smul_left, real_inner_comm e]
  unfold k
  push_cast
  have := Real.pi_pos
  field_simp

private lemma fourier_line (hh : 0 < h) (g : 𝓢(E, ℂ)) (e : E) :
    ∀ᵐ y ∂volume,
      h * ‖fourierH h ((∂_{e} g).toLp 2 volume) y‖ =
      ‖⟪y, e⟫_ℝ‖ * ‖fourierH h (g.toLp 2 volume) y‖ := by
  filter_upwards [fourierH_deriv hh g e] with y hy
  rw [hy, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_div,
    Real.norm_of_nonneg hh.le, ← mul_assoc, mul_div_cancel₀ _ hh.ne', real_inner_comm e]

private lemma sum_bound {X : Type} [MeasureSpace X] {ι : Type} [Fintype ι]
    (v : Wave X) (w : ι → Wave X)
    (ha : ∀ᵐ y ∂volume, r ^ 2 * ‖v y‖ ^ 2 ≤ ∑ i, h ^ 2 * ‖w i y‖ ^ 2) :
    (r * ‖v‖) ^ 2 ≤ ∑ i, (h * ‖w i‖) ^ 2 := by
  have hw (i) : Integrable (fun y => h ^ 2 * ‖w i y‖ ^ 2) :=
    (w i).integrable_sq.const_mul _
  simp only [mul_pow, Wave.norm_sq, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hw i)]
  exact integral_mono_ae (v.integrable_sq.const_mul _)
    (integrable_finsetSum _ (fun i _ => hw i)) ha

private lemma tail_rep (v : Wave E) :
    Packet.tail v r =ᵐ[volume] {y | r < ‖y‖}.indicator ⇑v :=
  onSet_ae (Packet.tailSet_meas r) v

private lemma tail_bound {ι : Type} [Fintype ι]
    (hr : 0 < r) (hh : 0 < h) (g : 𝓢(E, ℂ)) (e : OrthonormalBasis ι ℝ E) :
    (r * ‖Packet.tail (fourierH h (g.toLp 2 volume)) r‖) ^ 2 ≤
      ∑ i, (h * ‖(∂_{e i} g).toLp 2 volume‖) ^ 2 := by
  let v := fourierH h (g.toLp 2 volume)
  let w i := fourierH h ((∂_{e i} g).toLp 2 volume)
  have hw : ∀ᵐ y ∂volume, ∀ i, h ^ 2 * ‖w i y‖ ^ 2 = ‖⟪y, e i⟫_ℝ‖ ^ 2 * ‖v y‖ ^ 2 := by
    refine ae_all_iff.mpr fun i => (fourier_line hh g (e i)).mono fun y hy => ?_
    unfold v w
    rw [← mul_pow, hy, mul_pow]
  refine (sum_bound (Packet.tail v r) w (h := h) ?_).trans_eq
    (by simp only [w, LinearIsometryEquiv.norm_map])
  filter_upwards [tail_rep (r := r) v, hw] with y hyv hyw
  simp only [hyw, ← Finset.sum_mul, e.sum_sq_norm_inner_left, hyv]
  by_cases hy : y ∈ {y : E | r < ‖y‖}
  · rw [Set.indicator_of_mem hy]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (le_of_lt hy) _) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hy, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end Fourier

private lemma scale_phase (s : Side) (hh : 0 < h) (ht : 0 < 1 + t) :
    h * (‖nu s h t‖ * radius h t) = delta h := by
  have hs : ‖s.time 1‖ = 1 := by cases s <;> simp
  simp only [nu, norm_mul, Complex.norm_real, norm_inv, hs, Complex.norm_I,
    Real.norm_of_nonneg hh.le, Real.norm_of_nonneg ht.le, one_mul]
  rw [mul_assoc h⁻¹, mul_inv_cancel_left₀ hh.ne', radius, mul_comm _ (1 + t),
    inv_mul_cancel_left₀ ht.ne']

public lemma scale_profile (hh : h ∈ Set.Ioc 0 1) (ht : 0 ≤ t) :
    h * (radius h t)⁻¹ ≤ delta h := by
  have hd : delta h ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  rw [← div_eq_mul_inv, div_le_iff₀ (radius_pos hh.1 (add_pos_of_pos_of_nonneg zero_lt_one ht))]
  calc
    h = delta h ^ 3 := (delta_cube hh.1).symm
    _ ≤ delta h * (delta h * (1 + t)) := by
      rw [pow_succ, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (hd.trans (le_add_of_nonneg_right ht)) (sq_nonneg _)

/-- Split according to `shape_line` and bound the two summands. -/
private lemma unscaled_line (s : Side) (hh : 0 < h) (ht : 0 < 1 + t) {g : 𝓢(E, ℂ)}
    (hg : (g : E → ℂ) = shape (centered s h) t (basic E).val) (e : E) (he : ‖e‖ = 1) :
    ‖(∂_{e} g).toLp 2 volume‖ ≤ ‖nu s h t‖ * radius h t +
      (radius h t)⁻¹ * ‖(∂_{e} (basic E).val).toLp 2 volume‖ := by
  let D := (∂_{e} g).toLp 2 volume
  let f := ∂_{e} (basic E).val
  let w := window s h t (f.toLp 2 volume)
  let c : ℂ := ↑((radius h t)⁻¹)
  have hD : ‖D‖ ≤ ‖D - c • w‖ + ‖c • w‖ :=
    (congrArg norm (sub_add_cancel D _)).symm.trans_le (norm_add_le _ _)
  refine hD.trans (add_le_add ?_ ?_)
  · rw [← mul_one (‖_‖ * _), ← norm_lensWin (E := E) s h t, ← basic_win]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub D (c • w), Lp.coeFn_smul c w, window_rep s hh ht f,
      (∂_{e} g).coeFn_toLp 2 volume, lens_rep (basic E) s hh ht, (basic E).win_support s hh ht]
      with y hsub hc hw hd hl hs
    rw [hsub, Pi.sub_apply, hc, Pi.smul_apply, hw, hd, shape_line _ hg, ← hl, smul_eq_mul]
    simp only [f, c, centered, sub_zero, add_sub_cancel_right, norm_mul, Complex.norm_real]
    by_cases hy : radius h t < ‖y‖
    · rw [hs hy, norm_zero, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)) (norm_nonneg _)
      rw [he, mul_one]
      exact le_of_not_gt hy
  · unfold c w
    rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (radius_pos hh ht).le,
      norm_window]

private def lineCost (e : E) : ℝ := 1 + ‖(∂_{e} (basic E).val).toLp 2 volume‖

private lemma scaled_line (s : Side) (hh : h ∈ Set.Ioc 0 1) (ht : 0 ≤ t) {g : 𝓢(E, ℂ)}
    (hg : (g : E → ℂ) = shape (centered s h) t (basic E).val) (e : E) (he : ‖e‖ = 1) :
    h * ‖(∂_{e} g).toLp 2 volume‖ ≤ lineCost e * delta h := by
  have ht' := add_pos_of_pos_of_nonneg zero_lt_one ht
  refine (mul_le_mul_of_nonneg_left (unscaled_line s hh.1 ht' hg e he) hh.1.le).trans ?_
  rw [mul_add, scale_phase s hh.1 ht', ← mul_assoc, mul_comm _ (delta h), lineCost,
    mul_add, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (scale_profile hh ht) (norm_nonneg _))

end Lens

open Lens

variable (E) in
public theorem Lens.concentration_pos (s : Side) (h t r : ℝ)
    (hh : 0 < h) (ht : 0 ≤ t) (hr : delta h * (1 + t) ≤ r) :
    Packet.tail (lensWin (E := E) s h t) r = 0 := by
  rw [← basic_win]
  apply Lp.ext
  refine (tail_rep _).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm)
  filter_upwards [(basic E).win_support s hh (add_pos_of_pos_of_nonneg zero_lt_one ht)]
    with y hy
  by_cases hy' : y ∈ {y : E | r < ‖y‖}
  · rw [Set.indicator_of_mem hy']
    exact hy (lt_of_le_of_lt hr hy')
  · exact Set.indicator_of_notMem hy' _

variable (E) in
public theorem Lens.concentration_mom (r : ℝ) (hr : 0 < r) :
    ∃ C, 0 ≤ C ∧ ∀ (s : Side) (h t : ℝ), h ∈ Set.Ioc 0 1 → 0 ≤ t →
      ‖Packet.tail (fourierH h (lensWin (E := E) s h t)) r‖ ≤ C * delta h := by
  let e := stdOrthonormalBasis ℝ E
  let K := ∑ i, lineCost (e i) ^ 2
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨r⁻¹ * Real.sqrt K, mul_nonneg (inv_nonneg.mpr hr.le) (Real.sqrt_nonneg _), ?_⟩
  intro s h t hh ht
  obtain ⟨g, hg, hl⟩ := lens_schwartz (basic E) s hh.1 (add_pos_of_pos_of_nonneg zero_lt_one ht)
  rw [← basic_win, hl, mul_assoc, le_inv_mul_iff₀ hr]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (delta_pos hh.1).le)
  refine (tail_bound hr hh.1 g e).trans ?_
  rw [mul_pow, Real.sq_sqrt hK]
  unfold K
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hh.1.le (norm_nonneg _))
    (scaled_line s hh ht hg (e i) (e.norm_eq_one i)) _

namespace Lens

/-! ## Rays are shapes up to a scalar phase

For momentum `p` and center `x + σ t p`, take frame with
`X = x - σ p`, `b = (σ / δ) p`, and multiply the packet by `chirp(σ S p)`.
This completes the square to give the shape anchored at `X`.
The gauge factor drops out of the absolute value.
-/

open Packet

variable (s : Side) {h t : ℝ}

private def ray (x p : E) (t : ℝ) : E × E := (x + (s.time t) • p, p)

private def anchor (h : ℝ) (x p : E) : Frame E :=
  ⟨s, h, x - (s.time 1) • p, ((delta h)⁻¹ * s.time 1) • p⟩

private def gauge (h : ℝ) (p : E) (t : ℝ) : ℂ :=
  chirp s h t (((1 + t) * s.time 1) • p)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma complete_square (h : ℝ) (ht : 0 < 1 + t) (p d : E) :
    chirp s h t (((1 + t) * s.time 1) • p + d) =
      gauge s h p t * cisH h ⟪p, d⟫_ℝ * chirp s h t d := by
  unfold gauge chirp
  rw [norm_add_sq_real, real_inner_smul_left, mul_add, add_div, mul_add, add_div,
    cisH_add, cisH_add]
  have hs : s.time 1 * s.time 1 = 1 := by cases s <;> simp
  have alg : s.time 1 * (2 * ((1 + t) * s.time 1 * ⟪p, d⟫_ℝ)) / (2 * (1 + t)) =
      ⟪p, d⟫_ℝ := by
    rw [div_eq_iff (mul_pos zero_lt_two ht).ne']
    conv => rhs; lhs; rw [← one_mul ⟪p, d⟫_ℝ, ← hs]
    ac_rfl
  rw [alg]

private def liftPacket (h : ℝ) (x p : E) (t : ℝ) (w : Wave E) :=
  gauge s h p t • packet h w (ray s x p t)

private lemma lift_rep (hh : 0 < h) (ht : 0 < 1 + t) (x p : E) (f : 𝓢(E, ℂ)) :
    liftPacket s h x p t (window s h t (f.toLp 2 volume)) =ᵐ[volume]
      shape (anchor s h x p) t f := by
  let z := x + (s.time t) • p
  unfold liftPacket ray
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [packet_rep h _ z p (window_rep s hh ht f)] with y hy
  have hx : y - (x - s.time 1 • p) = ((1 + t) * s.time 1) • p + (y - z) := by
    have hs : (1 + t) * s.time 1 = s.time 1 + s.time t := by
      rw [add_mul, one_mul]
      cases s <;> simp
    rw [hs, add_smul]
    unfold z
    abel
  have hr : (radius h t)⁻¹ * ((1 + t) * s.time 1) = (delta h)⁻¹ * s.time 1 := by
    rw [radius, mul_inv, mul_assoc, inv_mul_cancel_left₀ ht.ne', delta]
  rw [Pi.smul_apply, hy, smul_eq_mul, shape_centered, shape_eq]
  dsimp only [anchor]
  rw [hx, complete_square s h ht, smul_add, smul_smul, hr, add_sub_cancel_left]
  simp only [mul_assoc]

private lemma lift_smul (h t : ℝ) (x p : E) (c : ℂ) (w : Wave E) :
    liftPacket s h x p t (c • w) = c • liftPacket s h x p t w := by
  unfold liftPacket packet
  rw [map_smul, map_smul, smul_comm]

private def rate (h t : ℝ) : ℝ := delta h * (1 + t) ^ (-2 : ℝ)

private lemma residual (hh : 0 < h) (ht : 0 < 1 + t) :
    -H s h * (↑((radius h t)⁻¹) : ℂ) ^ 2 =
      ((rate h t / 2 : ℝ) : ℂ) * (-(s.time 1 : ℂ) * Complex.I) := by
  have hr : h * ((radius h t)⁻¹) ^ 2 = rate h t := by
    have hδ : h * ((delta h) ^ 2)⁻¹ = delta h := by
      rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ (delta_pos hh).ne'),
        ← pow_succ', delta_cube hh]
    rw [inv_pow, radius, mul_pow, mul_inv, ← mul_assoc, hδ, rate,
      Real.rpow_neg ht.le, Real.rpow_two]
  rw [H, ← hr, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, div_eq_mul_inv, div_eq_mul_inv, ← neg_mul]
  ac_rfl

/-- The gauged packet propagates freely modulo the residual error packet. -/
private lemma moving_test (f : Profile E) (hh : 0 < h) (ht : 0 < 1 + t) (x p : E) :
    let V r := liftPacket s h x p r (f.win s h r)
    let W := liftPacket s h x p t ((f.err s).win s h t)
    ∃ g : 𝓢(E, ℂ), HasCompactSupport g ∧ V t = g.toLp 2 volume ∧
      HasDerivAt V (H s h • (Δ g).toLp 2 volume + ((rate h t / 2 : ℝ) : ℂ) • W) t := by
  intro V W
  let a := anchor s h x p
  obtain ⟨g, hc, hg⟩ := shape_schwartz a hh ht f.compact
  have hv (u) (hu : 0 < 1 + u) : V u =ᵐ[volume] shape a u f.val :=
    lift_rep s hh hu x p f.val
  refine ⟨g, hc, Lp.ext ((hv t ht).trans ?_), ?_⟩
  · rw [← hg]
    exact (g.coeFn_toLp 2 volume).symm
  unfold W
  let c := -(s.time 1 : ℂ) * Complex.I
  have err : (f.err s).win s h t = c • window s h t ((Δ f.val).toLp 2 volume) := by
    let L : 𝓢(E, ℂ) →L[ℂ] Wave E := toLpCLM ℂ ℂ 2 volume
    change window s h t (L (c • Δ f.val)) = c • window s h t (L (Δ f.val))
    rw [map_smul, window, map_smul, map_smul, window]
  rw [err, lift_smul, smul_smul, ← residual s hh ht]
  exact hasDerivAt_shape a hh ht f.compact hg hv
    (lift_rep s hh ht x p (Δ f.val))

/-! ## Testing the weak equation -/

/-- Product rule for a moving test against a continuous path; the path only needs
an instantaneous weak derivative for the frozen test. -/
private lemma moving_inner {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    {u v : ℝ → G} {z : ℂ} {d : G}
    (hu : ContinuousAt u t) (hv : HasDerivAt v d t)
    (h : HasDerivAt (fun r => ⟪v t, u r⟫_ℂ) z t) :
    HasDerivAt (fun r => ⟪v r, u r⟫_ℂ) (z + ⟪d, u t⟫_ℂ) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (h.tendsto_slope.add (hv.tendsto_slope.inner
    (hu.tendsto.mono_left nhdsWithin_le_nhds))).congr fun r => ?_
  have scale (x : ℝ) (y : G) : (x : ℂ) • y = x • y := IsScalarTower.algebraMap_smul ℂ x y
  rw [slope_def_module, slope_def_module, slope_def_module,
    ← scale (r - t)⁻¹ (v r - v t), inner_smul_left, Complex.conj_ofReal,
    ← Complex.real_smul, inner_sub_left, ← smul_add]
  rw [add_comm, sub_add_sub_cancel]

variable {B : Wave E →L[ℂ] Wave E} {u : ℝ → Wave E}

/-- Test the weak equation. The Laplacian terms from the two factors cancel. -/
private lemma test (hu : Hamilton.WeakPDE B h u)
    {V : ℝ → Wave E} {W : Wave E} {R : ℝ} {g : 𝓢(E, ℂ)}
    (hc : HasCompactSupport g) (hg : V t = g.toLp 2 volume)
    (hV : HasDerivAt V (H s h • (Δ g).toLp 2 volume + (R : ℂ) • W) t) :
    HasDerivAt (fun r => ⟪V r, u (s.time r)⟫_ℂ)
      (↑(s.time 1 / h) * (Complex.I * ⟪V t, B (u (s.time t))⟫_ℂ)
        + R * ⟪W, u (s.time t)⟫_ℂ) t := by
  have ht : HasDerivAt s.time (s.time 1) t := by
    cases s
    · exact hasDerivAt_id' t
    · exact (hasDerivAt_id' t).neg
  let U := u (s.time t)
  have hd : HasDerivAt (fun r => ⟪V t, u (s.time r)⟫_ℂ)
      (H s h * ⟪(Δ g).toLp 2 volume, U⟫_ℂ +
        ↑(s.time 1 / h) * (Complex.I * ⟪V t, B U⟫_ℂ)) t := by
    rw [hg]
    refine ((hu.deriv _ g hc).scomp t ht).congr_deriv ?_
    rw [Complex.real_smul, mul_add, ← mul_assoc, H, Complex.ofReal_div,
      div_mul_eq_mul_div (a := Complex.I), div_mul_eq_mul_div, ← mul_div_assoc (c := (h : ℂ))]
  have hconj : conj (H s h) = -H s h := by
    simp only [H, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      neg_mul, neg_div, mul_neg]
  have hcont : ContinuousAt (fun r => u (s.time r)) t :=
    hu.continuous.continuousAt.comp ht.continuousAt
  refine (moving_inner hcont hV hd).congr_deriv ?_
  rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, hconj,
    neg_mul, add_add_add_comm, add_neg_cancel, zero_add]

private lemma norm_deriv {σ R : ℝ} {F a : ℝ → ℂ} {b c : ℂ}
    (hval : F t = a t) (hnorm : ∀ r, ‖F r‖ = ‖a r‖)
    (hd : HasDerivAt F (↑(σ / h) * b + ↑(R / 2) * c) t) :
    HasDerivAt (fun r => ‖a r‖ ^ 2)
      (σ * (2 / h * (⟪a t, b⟫_ℂ).re) + R * (⟪a t, c⟫_ℂ).re) t := by
  simp only [← hnorm]
  refine hd.norm_sq.congr_deriv ?_
  have re (x y : ℂ) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := real_inner_eq_re_inner ℂ x y
  rw [hval, inner_add_right, ← Complex.real_smul, ← Complex.real_smul, real_inner_smul_right,
    real_inner_smul_right, re, re]
  ring

end Lens

open Packet

/-- Approximate free transport along straight rays. This pointwise derivative formula
requires no hypothesis of finite energy for the evolving state: the weak equation
can be tested against our smooth compact packets. We use it for regularized
potentials so that multiplication by the potential is bounded.
-/
public theorem Lens.transport (f : Profile E) (s : Side) {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {B : Wave E →L[ℂ] Wave E} {u : ℝ → Wave E} (hu : Hamilton.WeakPDE B h u) (x p : E) :
    let ray (r : ℝ) := (x + (s.time r) • p, p)
    let a (r : ℝ) := amp h (f.win s h r) (u (s.time r)) (ray r)
    HasDerivAt (fun r => ‖a r‖ ^ 2)
      (s.time 1 * (2 / h * (⟪a t,
          Complex.I * amp h (f.win s h t) (B (u (s.time t))) (ray t)⟫_ℂ).re)
       + delta h * (1 + t) ^ (-2 : ℝ) *
          (⟪a t, amp h ((f.err s).win s h t) (u (s.time t)) (ray t)⟫_ℂ).re) t := by
  intro z a
  let V r := liftPacket s h x p r (f.win s h r)
  -- Undo the scalar gauge, frozen at time t; also introduce the Fourier normalization.
  let k : ℂ := fourierScale E h * Lens.gauge s h p t
  have hnorm (r : ℝ) : ‖Lens.gauge s h p r‖ = 1 := norm_cisH ..
  have hk (w v : Wave E) :
      k * ⟪liftPacket s h x p t w, v⟫_ℂ = amp h w v (z t) := by
    unfold k liftPacket amp
    rw [inner_smul_left, mul_assoc, ← mul_assoc (Lens.gauge ..), Complex.mul_conj', hnorm,
      Complex.ofReal_one, one_pow, one_mul]
    rfl
  let F (r : ℝ) := k * ⟪V r, u (s.time r)⟫_ℂ
  refine norm_deriv (F := F) (R := rate h t) (hk _ _) ?_ ?_
  · intro r
    unfold F k V liftPacket a amp
    simp only [inner_smul_left, norm_mul, Complex.norm_conj, hnorm, mul_one, one_mul]
    rfl
  obtain ⟨g, hc, hg, hV⟩ := moving_test s f hh (add_pos_of_pos_of_nonneg zero_lt_one ht) x p
  refine ((test s hu hc hg hV).const_mul k).congr_deriv ?_
  rw [mul_add, mul_left_comm k, mul_left_comm k, hk, mul_left_comm k, hk]

end OAI.MathematicalPhysics.NewtonianGravity.Five
