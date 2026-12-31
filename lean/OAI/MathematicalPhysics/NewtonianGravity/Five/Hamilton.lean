module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Base
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Sobolev

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open scoped SchwartzMap LineDeriv

namespace OAI.MathematicalPhysics.NewtonianGravity.Five
open scoped FastWave
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 3

noncomputable section

/-! ## Distance clipping -/

@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ}

/-- Regularization of pair potential by clipping the distance from below. -/
def Pair.regPot (P : Pair E d) (ε : ℝ) (x : E) : ℝ :=
  P.c * max ‖P.Q x‖ ε ^ (-P.alpha)

/-- Regularized system potential. -/
def System.regPot (S : System E) (ε : ℝ) (x : E) : ℝ :=
  ∑ i, (S.pair i).regPot ε x

@[simp]
theorem Pair.regPot_zero (P : Pair E d) : P.regPot 0 = P.pot := by
  funext x
  rw [Pair.regPot, max_eq_left (norm_nonneg _)]
  rfl

@[simp]
theorem System.regPot_zero (S : System E) : S.regPot 0 = S.pot := by
  funext x
  simp only [System.regPot, System.pot, Pair.regPot_zero]

variable [MeasurableSpace E] [BorelSpace E]

theorem Pair.regPot_measurable (P : Pair E d) (ε : ℝ) : Measurable (P.regPot ε) := by
  unfold Pair.regPot
  fun_prop

theorem Pair.regPot_memLp (P : Pair E d) {ε : ℝ} (hε : 0 < ε) :
    MemLp (P.regPot ε) ∞ volume := by
  refine memLp_top_of_bound (P.regPot_measurable _).aestronglyMeasurable
    (‖P.c‖ * ε ^ (-P.alpha)) (.of_forall fun x => ?_)
  rw [Pair.regPot, norm_mul, Real.norm_of_nonneg
    (Real.rpow_nonneg (hε.le.trans (le_max_right _ _)) _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hε (le_max_right _ _) (neg_nonpos.mpr P.alpha_pos.le))
    (norm_nonneg _)

theorem System.regPot_memLp (S : System E) {ε : ℝ} (hε : 0 < ε) :
    MemLp (S.regPot ε) ∞ volume :=
  memLp_finsetSum _ (fun i _ => (S.pair i).regPot_memLp hε)

theorem System.regPot_memLp_complex (S : System E) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x => (S.regPot ε x : ℂ)) ∞ volume :=
  (S.regPot_memLp hε).ofReal

end

namespace Hamilton

/-! ## Hardy-type estimate

Main calculation (see `div_bound` below). Write `s = ‖Qx‖² + δ` and `w = s^(-β/2)`.
Here δ > 0 and 1 ≤ β < 2.
Take divergence of the flux

  `F = (Q†Qx) w |v|²`.

With `K = 2/(2-β)`, complete squares to bound the gradient term:

  `K div F ≥ [K d w - ‖Qx‖² (K β w/s + w²)] |v|² - K² |∇v|²`.

The bracket is at least `w - 1`, by `d ≥ 2` and `s w² ≤ 1 + w`. Integrate to get
a uniform bound on multiplication by the weight `sqrt(1+w)`, see `hardy`.
Later we use `exists_multiplies` (Fatou) to send `δ` to zero.
-/

section Scalar

variable {β : ℝ} (h₁ : 1 ≤ β) (h₂ : β < 2)

private def w (β s : ℝ) : ℝ := s ^ (-β / 2)

private def K (β : ℝ) : ℝ := 2 / (2 - β)
private def loss (β s : ℝ) : ℝ :=
  K β * β * s ^ (-β / 2 - 1) + w β s ^ 2

include h₁ h₂

private lemma w_bound {s : ℝ} (hs : 0 < s) :
    s * w β s ^ 2 ≤ 1 + w β s := by
  have eq : s * w β s ^ 2 = s ^ (1 + (-β / 2 + -β / 2)) := by
    rw [Real.rpow_add hs, Real.rpow_add hs, Real.rpow_one, w, sq]
  rw [eq]
  rcases le_total s 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge hs h
      (show -β / 2 ≤ _ by linear_combination h₂ / 2)).trans (le_add_of_nonneg_left zero_le_one)
  · have b := Real.rpow_le_rpow_of_exponent_le h
      (show 1 + (-β / 2 + -β / 2) ≤ 0 by linear_combination h₁)
    rw [Real.rpow_zero] at b
    exact b.trans (le_add_of_nonneg_right (Real.rpow_nonneg hs.le _))

private lemma coeff_bound {d s r : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hr : r ≤ s) :
    w β s - 1 ≤ d * (K β * w β s) - r * loss β s := by
  have hK : 0 ≤ K β := div_nonneg (by norm_num) (sub_nonneg.mpr h₂.le)
  have hl : 0 ≤ loss β s :=
    add_nonneg (mul_nonneg (mul_nonneg hK (zero_le_one.trans h₁)) (Real.rpow_nonneg hs.le _))
      (sq_nonneg _)
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_right hd
    (mul_nonneg hK (Real.rpow_nonneg hs.le _))) (mul_le_mul_of_nonneg_right hr hl))
  have hw : s ^ (-β / 2 - 1) * s = w β s := by
    rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne', w]
  have eq : K β * (2 - β) = 2 := div_mul_cancel₀ _ (sub_pos.mpr h₂).ne'
  rw [loss]
  linear_combination w_bound h₁ h₂ hs + K β * β * hw - w β s * eq

omit h₁ h₂ in
-- Complete the square in the derivative of (the component of) the flux.
private lemma flux_bound {s τ : ℝ → ℝ} {v : ℝ → ℂ} {q : ℝ} {v' : ℂ}
    (hs : 0 < s 0) (ds : HasDerivAt s (2 * τ 0) 0) (dτ : HasDerivAt τ q 0)
    (dv : HasDerivAt v v' 0) :
    (q * (K β * w β (s 0)) - τ 0 ^ 2 * loss β (s 0)) * ‖v 0‖ ^ 2 ≤
      K β * deriv (fun t => τ t * w β (s t) * ‖v t‖ ^ 2) 0 + K β ^ 2 * ‖v'‖ ^ 2 := by
  have dw : HasDerivAt (fun t => w β (s t))
      (2 * τ 0 * (-β / 2) * s 0 ^ (-β / 2 - 1)) 0 :=
    ds.rpow_const (Or.inl hs.ne')
  rw [((dτ.fun_mul dw).fun_mul dv.norm_sq).deriv, loss]
  have h := sq_nonneg ‖(τ 0 * w β (s 0)) • v 0 + K β • v'‖
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    norm_smul, mul_pow, mul_pow _ ‖v'‖, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at h
  linear_combination h

end Scalar

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

section Hardy

local notation "e" => stdOrthonormalBasis ℝ E

private structure Traces (Q : E →L[ℝ] F) : Prop where
  parseval (y : F) : ∑ i, ⟪y, Q (e i)⟫_ℝ ^ 2 = ‖y‖ ^ 2
  trace : 2 ≤ ∑ i, ‖Q (e i)‖ ^ 2

private lemma traces (Q : E →L[ℝ] F) (hQ : ∀ y, Q (Q.adjoint y) = y)
    (hd : 2 ≤ Module.finrank ℝ F) : Traces Q := by
  have p (y : F) : ∑ i, ⟪y, Q (e i)⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
    simp only [← Q.adjoint_inner_left, OrthonormalBasis.sum_sq_inner_left]
    rw [← real_inner_self_eq_norm_sq, Q.adjoint_inner_left, hQ, real_inner_self_eq_norm_sq]
  refine ⟨p, ?_⟩
  let b := stdOrthonormalBasis ℝ F
  simp only [← b.sum_sq_inner_right]
  rw [Finset.sum_comm]
  simp only [p, b.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast hd

omit [FiniteDimensional ℝ F]

private def flux (Q : E →L[ℝ] F) (β δ : ℝ) (f : 𝓢(E, ℂ)) (a x : E) : ℝ :=
  ⟪Q x, Q a⟫_ℝ * w β (‖Q x‖ ^ 2 + δ) * ‖f x‖ ^ 2

variable {Q : E →L[ℝ] F} {β δ : ℝ}

omit [FiniteDimensional ℝ E] in
private lemma flux_contDiff (hδ : 0 < δ) (f : 𝓢(E, ℂ)) (a : E) :
    ContDiff ℝ 1 (flux Q β δ f a) := by
  refine ((Q.contDiff.inner ℝ contDiff_const).mul ?_).mul ((f.smooth _).norm_sq ℝ)
  exact ((Q.contDiff.norm_sq ℝ).add contDiff_const).rpow contDiff_const
    (fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ).ne')

private lemma div_bound (hQ : Traces Q) (h₁ : 1 ≤ β) (h₂ : β < 2) (hδ : 0 < δ)
    (f : 𝓢(E, ℂ)) (x : E) :
    (w β (‖Q x‖ ^ 2 + δ) - 1) * ‖f x‖ ^ 2 ≤
      K β * (∑ i, lineDeriv ℝ (flux Q β δ f (e i)) x (e i)) +
      K β ^ 2 * ∑ i, ‖(∂_{e i} f) x‖ ^ 2 := by
  have hs (y : E) : 0 < ‖Q y‖ ^ 2 + δ := add_pos_of_nonneg_of_pos (sq_nonneg _) hδ
  apply le_trans (mul_le_mul_of_nonneg_right (coeff_bound h₁ h₂ hQ.trace (hs x)
    (le_add_of_nonneg_right hδ.le)) (sq_nonneg _))
  -- Write also the |Qx|² term in the loss as a sum.
  nth_rw 2 [← hQ.parseval (Q x)]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let a := e i
  have dQ : HasDerivAt (fun t : ℝ => Q (x + t • a)) (Q a) 0 := Q.hasFDerivAt.hasLineDerivAt a
  have dv : HasDerivAt (fun t : ℝ => f (x + t • a)) ((∂_{a} f) x) 0 := by
    rw [f.lineDerivOp_apply_eq_fderiv]
    exact f.differentiableAt.hasFDerivAt.hasLineDerivAt a
  have dτ : HasDerivAt (fun t : ℝ => ⟪Q (x + t • a), Q a⟫_ℝ) (‖Q a‖ ^ 2) 0 := by
    simpa only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
      using dQ.inner ℝ (hasDerivAt_const 0 (Q a))
  simpa only [zero_smul, add_zero] using!
    flux_bound (β := β) (by apply hs) (dQ.norm_sq.add_const δ) dτ dv

variable [MeasurableSpace E] [BorelSpace E]

private lemma integral_div {g : E → ℝ} (hd : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (a : E) : Integrable (fun x => lineDeriv ℝ g x a) ∧ ∫ x, lineDeriv ℝ g x a = 0 := by
  have hi : Integrable (fun x => fderiv ℝ g x a) :=
    ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ a)
  simp_rw [fun x => (hd.differentiable one_ne_zero x).lineDeriv_eq_fderiv (v := a)]
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => 1) (g := g) (v := a)
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, one_mul,
    integral_zero, neg_zero] at h
  exact h (integrable_zero ..) hi (hd.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable one_ne_zero x)

private def weight (Q : E →L[ℝ] F) (β δ : ℝ) (x : E) : ℂ :=
  Real.sqrt (1 + w β (‖Q x‖ ^ 2 + δ))

omit [FiniteDimensional ℝ E] in
private lemma weight_measurable : Measurable (weight Q β δ) :=
  (Complex.measurable_ofReal.comp <|
    (measurable_const.add
      (((Q.continuous.norm.pow 2).add continuous_const).measurable.pow_const _)).sqrt)

private lemma weight_memLp (h₁ : 1 ≤ β) (hδ : 0 < δ) :
    MemLp (weight Q β δ) ∞ volume := by
  refine memLp_top_of_bound (weight_measurable.aestronglyMeasurable)
    (Real.sqrt (1 + w β δ)) (.of_forall fun x => ?_)
  rw [weight, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos hδ
    (le_add_of_nonneg_left (sq_nonneg _)) (by linear_combination h₁ / 2)))

private lemma closed_bound {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : X → X} (hf : Continuous f) (a b : ℝ) :
    IsClosed {z : X × Y | ‖f z.1‖ ^ 2 ≤ a * ‖z.1‖ ^ 2 + b * ‖z.2‖ ^ 2} :=
  isClosed_le ((hf.comp continuous_fst).norm.pow 2)
    ((continuous_const.mul (continuous_fst.norm.pow 2)).add
      (continuous_const.mul (continuous_snd.norm.pow 2)))

private lemma hardy (hQ : Traces Q) (h₁ : 1 ≤ β) (h₂ : β < 2) (hδ : 0 < δ)
    {u : Wave E} {du : Grad E} (hu : HasGrad u du) :
    ‖mult (weight Q β δ) u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + K β ^ 2 * ‖du‖ ^ 2 := by
  let M := mult (weight Q β δ)
  unfold HasGrad at hu
  refine closure_minimal (a := (u, du)) ?_ (closed_bound M.continuous 2 (K β ^ 2)) hu
  rintro _ ⟨f, hf, rfl⟩
  change ‖M (f.toLp 2 volume)‖ ^ 2 ≤ 2 * ‖f.toLp 2 volume‖ ^ 2 + K β ^ 2 * ‖grad f‖ ^ 2
  let D i x := lineDeriv ℝ (flux Q β δ f (e i)) x (e i)
  have hD (i) : Integrable (D i) ∧ ∫ x, D i x = 0 := by
    apply integral_div (flux_contDiff hδ f _)
    unfold flux
    simp only [sq]
    exact hf.norm.mul_left.mul_left
  let rhs x := K β * (∑ i, D i x) +
    (2 * ‖f x‖ ^ 2 + K β ^ 2 * ∑ i, ‖(∂_{e i} f) x‖ ^ 2)
  have hi (g : 𝓢(E, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) :=
    (g.memLp 2 volume).norm.integrable_sq
  have idiv : Integrable (fun x => K β * ∑ i, D i x) :=
    (integrable_finsetSum _ (fun i _ => (hD i).1)).const_mul _
  have ik := (hi f).const_mul 2
  have ig := (integrable_finsetSum Finset.univ (fun i _ => hi (∂_{e i} f))).const_mul (K β ^ 2)
  have eq (g : 𝓢(E, ℂ)) : ∫ x, ‖g x‖ ^ 2 = ‖g.toLp 2 volume‖ ^ 2 :=
    (Wave.norm_sq_of_ae _ (g.coeFn_toLp 2 volume)).symm
  have irhs : Integrable rhs := idiv.add (ik.add ig)
  rw [Wave.norm_sq (M _)]
  refine (integral_mono_ae (Wave.integrable_sq _) irhs ?_).trans (le_of_eq ?_)
  · filter_upwards [mult_ae (weight_memLp (Q := Q) h₁ hδ) (f.toLp 2 volume),
      f.coeFn_toLp 2 volume] with x hx hfx
    have hw : 0 ≤ w β (‖Q x‖ ^ 2 + δ) :=
      Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.le) _
    rw [hx, hfx, norm_mul, mul_pow, weight, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (add_nonneg zero_le_one hw)]
    unfold rhs D
    linear_combination div_bound hQ h₁ h₂ hδ f x
  · unfold rhs
    rw [integral_add idiv (ik.fun_add ig), integral_add ik ig, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_finsetSum _ (fun i _ => (hD i).1),
      integral_finsetSum _ (fun i _ => hi (∂_{e i} f)), PiLp.norm_sq_eq_of_L2 _ (grad f)]
    simp only [fun i => (hD i).2, eq, Finset.sum_const_zero, mul_zero, zero_add]
    rfl

private lemma ae_ne_zero (hQ : Traces Q) : ∀ᵐ x ∂volume, Q x ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  apply Measure.addHaar_submodule volume Q.ker
  intro h
  have zero (x) : Q x = 0 := show x ∈ Q.ker from h.symm ▸ Submodule.mem_top
  have h := hQ.trace
  simp only [zero, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at h
  exact (by norm_num : ¬ (2 : ℝ) ≤ 0) h

private lemma ae_weight (hQ : Traces Q) {δ : ℕ → ℝ} (ht : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, Tendsto (fun n => weight Q β (δ n) x) atTop (𝓝 (weight Q β 0 x)) := by
  filter_upwards [ae_ne_zero hQ] with x hx
  have pos : 0 < ‖Q x‖ ^ 2 + 0 := by rw [add_zero]; exact pow_pos (norm_pos_iff.mpr hx) _
  exact (tendsto_const_nhds.add ((tendsto_const_nhds.add ht).rpow_const
    (Or.inl pos.ne'))).sqrt.ofReal

end Hardy

/-! ## Form representation by factoring through a weight -/

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

section Factor
variable {X : Type} [MeasureSpace X]
  {J M : G →L[ℂ] Wave X} {W : X → ℂ}

/-- `M` multiplies the image of `J` by the (possibly unbounded) weight `W`. -/
private def Multiplies (J : G →L[ℂ] Wave X) (W : X → ℂ) (M : G →L[ℂ] Wave X) : Prop :=
  ∀ u, M u =ᵐ[volume] fun x => W x * J u x

private lemma exists_multiplies (hW : Measurable W) {w : ℕ → X → ℂ}
    (hw : ∀ n, MemLp (w n) ∞ volume)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (W x)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n u, ‖mult (w n) (J u)‖ ≤ C * ‖u‖) :
    ∃ M, Multiplies J W M := by
  let f (u : G) (x : X) := W x * J u x
  have bound (u : G) : eLpNorm (f u) 2 volume ≤ ENNReal.ofReal (C * ‖u‖) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (hw n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (J u))) (f u)
      (hW.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (J u)))
      (ht.mono fun _ hx => hx.mul_const _)).trans ?_
    refine liminf_le_of_frequently_le (.of_forall fun n => ?_)
    refine le_trans (le_of_eq (eLpNorm_congr_ae (mult_ae (hw n) (J u)).symm)) ?_
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb n u)
  have mem (u : G) : MemLp (f u) 2 volume :=
    (bound u).trans_lt ENNReal.ofReal_lt_top
  let L (u : G) : Wave X := (mem u).toLp _
  have rep (u : G) : L u =ᵐ[volume] fun x => W x * J u x := (mem u).coeFn_toLp
  let T : G →ₗ[ℂ] Wave X :=
    { toFun := L
      map_add' := fun u v => by
        refine Lp.ext ((rep _).trans ?_)
        rw [map_add]
        filter_upwards [Lp.coeFn_add (L u) (L v), Lp.coeFn_add (J u) (J v),
          rep u, rep v] with x hx hx' hu hv
        rw [hx, hx', Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
      map_smul' := fun c u => by
        refine Lp.ext ((rep _).trans ?_)
        rw [map_smul, RingHom.id_apply]
        filter_upwards [Lp.coeFn_smul c (L u), Lp.coeFn_smul c (J u), rep u] with x hx hx' hu
        rw [hx, hx', Pi.smul_apply, Pi.smul_apply, hu, mul_smul_comm] }
  refine ⟨T.mkContinuous C (fun u => ?_), rep⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg _))).mp
  change ENNReal.ofReal ‖(mem u).toLp _‖ ≤ _
  rw [ofReal_norm, Lp.enorm_toLp]
  exact bound u

private lemma represents_sandwich [CompleteSpace G] (hM : Multiplies J W M)
    {g : X → ℂ} (hg : MemLp g ∞ volume)
    {V : X → ℝ} (he : ∀ᵐ x ∂volume, (V x : ℂ) = (‖W x‖ ^ 2 : ℝ) * g x) :
    Represents J V (dag M ∘L mult g ∘L M) := by
  have ae (u v : G) : ∀ᵐ x ∂volume,
      (V x : ℂ) * ⟪J u x, J v x⟫_ℂ = ⟪M u x, mult g (M v) x⟫_ℂ := by
    filter_upwards [he, hM u, hM v, mult_ae hg (M v)] with x h hu hv hx
    rw [h, hu, hx, hv]
    change _ = ⟪W x • J u x, g x • W x • J v x⟫_ℂ
    rw [inner_smul_right, inner_smul_left, inner_smul_right, ← mul_assoc (starRingEnd ℂ _),
      Complex.conj_mul', Complex.ofReal_pow, mul_comm _ (g x), mul_assoc]
  refine ⟨fun u v => (L2.integrable_inner ..).congr (EventuallyEq.symm (ae u v)), fun u v => ?_⟩
  change _ = ⟪u, dag M (mult g (M v))⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae (ae u v)

/-- Form representatives exist, continuous from the right at zero (in operator norm). -/
private def Family (J : G →L[ℂ] Wave X) (V : ℝ → X → ℝ) : Prop :=
  ∃ T : ℝ → G →L[ℂ] G, (∀ ε, Represents J (V ε) (T ε)) ∧
    Tendsto T (𝓝[>] 0) (𝓝 (T 0))

private lemma family_sum {ι : Type} [Fintype ι] {V : ι → ℝ → X → ℝ}
    (h : ∀ i, Family J (V i)) :
    Family J (fun ε x => ∑ i, V i ε x) := by
  unfold Family at h
  choose T rep cont using h
  exact ⟨fun ε => ∑ i, T i ε, fun ε => represents_sum (fun i => rep i ε),
    tendsto_finsetSum _ (fun i _ => cont i)⟩

private lemma family_sandwich [CompleteSpace G] (hM : Multiplies J W M)
    {g : ℝ → X → ℂ} (hg : ∀ ε, MemLp (g ε) ∞ volume)
    {V : ℝ → X → ℝ} (he : ∀ ε, ∀ᵐ x ∂volume, (V ε x : ℂ) = (‖W x‖ ^ 2 : ℝ) * g ε x)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hb : ∀ ε : ℝ, 0 < ε → 0 ≤ r ε ∧ ∀ᵐ x ∂volume, ‖g ε x - g 0 x‖ ≤ r ε) :
    Family J V := by
  refine ⟨_, fun ε => represents_sandwich hM (hg ε) (he ε), ?_⟩
  have c : Continuous (fun B => dag M ∘L B ∘L M) :=
    continuous_const.clm_comp (continuous_id'.clm_comp continuous_const)
  have t : Tendsto (fun ε => mult (g ε)) (𝓝[>] 0) (𝓝 (mult (g 0))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hr
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have eq : mult (g ε) - mult (g 0) = mult (fun x => g ε x - g 0 x) :=
      ContinuousLinearMap.ext fun v => (mult_sub (hg ε) (hg 0) v).symm
    rw [eq]
    exact norm_mult_le (hb ε hε).1 (hb ε hε).2
  exact (c.tendsto _).comp t

end Factor

/-! ## Comparing exponents and setting up the factorization for pair potentials -/

private def ratio (α β ε r : ℝ) : ℝ :=
  max r ε ^ (-α) / (1 + r ^ (-β))

section

variable {α β : ℝ}

private lemma ratio_bound (ha : 0 < α) (hab : α < β) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    |ratio α β ε r| ≤ 1 ∧
    (0 < ε → |ratio α β ε r - ratio α β 0 r| ≤ ε ^ (β - α)) := by
  have hd : 0 < 1 + r ^ (-β) := add_pos zero_lt_one (Real.rpow_pos_of_pos hr _)
  have hpos : 0 ≤ ratio α β ε r :=
    div_nonneg (Real.rpow_nonneg (hr.le.trans (le_max_left _ _)) _) hd.le
  have hle : ratio α β ε r ≤ ratio α β 0 r := by
    rw [ratio, ratio, max_eq_left hr.le]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _) (neg_nonpos.mpr ha.le)) hd.le
  have gain : ratio α β 0 r ≤ r ^ (β - α) := by
    rw [ratio, max_eq_left hr.le, div_le_iff₀ hd, mul_add, mul_one, ← Real.rpow_add hr,
      show β - α + -β = -α by abel]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hr.le _)
  rw [abs_of_nonneg hpos]
  constructor
  · apply hle.trans
    rcases le_total r 1 with h | h
    · exact gain.trans (Real.rpow_le_one hr.le h (sub_nonneg.mpr hab.le))
    · rw [ratio, max_eq_left hr.le, div_le_one hd]
      have hr1 := Real.rpow_le_rpow_of_exponent_le h (neg_nonpos.mpr ha.le)
      rw [Real.rpow_zero] at hr1
      exact hr1.trans (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
  · intro hε
    rcases le_total ε r with h | h
    · rw [ratio, max_eq_left h, ratio, max_eq_left hr.le, sub_self, abs_zero]
      exact Real.rpow_nonneg hε.le _
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact ((sub_le_self _ hpos).trans gain).trans
        (Real.rpow_le_rpow hr.le h (sub_nonneg.mpr hab.le))

end

variable [MeasurableSpace E] [BorelSpace E]
  {J : G →L[ℂ] Wave E} {d : G →L[ℂ] Grad E}

section

variable {Q : E →L[ℝ] F} {α β : ℝ} (m : Model HasGrad J d)
omit [FiniteDimensional ℝ F]
include m

private lemma exists_weight (hQ : Traces Q) (h₁ : 1 ≤ β) (h₂ : β < 2) :
    ∃ M, Multiplies J (weight Q β 0) M := by
  obtain ⟨δ, -, pos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let C := max 2 (K β ^ 2)
  refine exists_multiplies weight_measurable (fun n => weight_memLp h₁ (pos n))
    (ae_weight hQ ht) (Real.sqrt_nonneg C) (fun n u => ?_)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hC : 0 ≤ C := (sq_nonneg _).trans (le_max_right _ _)
  rw [mul_pow, Real.sq_sqrt hC, m.norm_eq u, mul_add]
  exact (hardy hQ h₁ h₂ (pos n) (m.rel u)).trans <|
    add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private lemma family_power [CompleteSpace G] (hQ : Traces Q)
    (ha : 0 < α) (ha' : α < 2) (c : ℝ) :
    Family J (fun ε x => c * max ‖Q x‖ ε ^ (-α)) := by
  obtain ⟨β, hlo, hhi⟩ := exists_between (max_lt ha' (by norm_num : (1 : ℝ) < 2))
  obtain ⟨hab, hb⟩ := max_lt_iff.mp hlo
  obtain ⟨M, hM⟩ := exists_weight m hQ hb.le hhi
  let g (ε : ℝ) (x : E) : ℂ := ((c * ratio α β ε ‖Q x‖ : ℝ) : ℂ)
  have ae : ∀ᵐ x ∂volume, 0 < ‖Q x‖ := (ae_ne_zero hQ).mono fun _ => norm_pos_iff.mpr
  refine family_sandwich hM (g := g) ?_ ?_ (r := fun ε => |c| * ε ^ (β - α)) ?_ ?_
  · intro ε
    have n := Q.continuous.norm.measurable
    have meas : Measurable (g ε) :=
      Complex.measurable_ofReal.comp (measurable_const.mul
        (((n.max measurable_const).pow_const _).div (measurable_const.add (n.pow_const _))))
    refine memLp_top_of_bound meas.aestronglyMeasurable |c| ?_
    filter_upwards [ae] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ratio_bound ha hab hx ε).1
  · intro ε
    filter_upwards [ae] with x hx
    rw [weight, Complex.norm_real, Real.norm_eq_abs, sq_abs, w, add_zero,
      ← Real.rpow_natCast_mul hx.le,
      show ((2 : ℕ) : ℝ) * (-β / 2) = -β by push_cast; ring]
    have p := add_pos zero_lt_one (Real.rpow_pos_of_pos hx (-β))
    rw [Real.sq_sqrt p.le]
    unfold g ratio
    rw [← Complex.ofReal_mul, mul_left_comm (1 + _) c, mul_div_cancel₀ _ p.ne']
  · have h : Tendsto (fun ε : ℝ => ε ^ (β - α)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (β - α))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const
        (Or.inr (sub_pos.mpr hab).le))
    rw [Real.zero_rpow (sub_pos.mpr hab).ne'] at h
    simpa only [mul_zero] using h.const_mul |c|
  · intro ε hε
    refine ⟨mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hε.le _), ?_⟩
    filter_upwards [ae] with x hx
    unfold g
    rw [← Complex.ofReal_sub, ← mul_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((ratio_bound ha hab hx ε).2 hε) (abs_nonneg _)

end

private lemma family_pair [CompleteSpace G] (m : Model HasGrad J d)
    {n : ℕ} (P : Pair E n) : Family J P.regPot :=
  family_power m (traces P.Q P.Q_sq (by
    simpa only [finrank_euclideanSpace_fin] using P.hd)) P.alpha_pos P.alpha_lt _

/-! ## Results -/

public theorem ae_reg (S : System E) : ∀ᵐ x ∂volume, x ∈ S.reg :=
  ae_all_iff.mpr fun i =>
    ae_ne_zero (traces _ (S.pair i).Q_sq (by simpa using (S.pair i).hd))

private theorem family [CompleteSpace G] (m : Model HasGrad J d) (S : System E) :
    ∃ T, (∀ ε, Represents J (S.regPot ε) (T ε)) ∧ Tendsto T (𝓝[>] 0) (𝓝 (T 0)) ∧
      ∀ ε : ℝ, 0 ≤ ε → FormSmall J (T ε) := by
  have f : Family J S.regPot := family_sum fun i => family_pair m (S.pair i)
  obtain ⟨T, hT, ht⟩ := f
  have hs (ε : ℝ) (hε : 0 < ε) : FormSmall J (T ε) :=
    (hT ε).formSmall_of_memLp (S.regPot_memLp hε)
  refine ⟨T, hT, ht, fun ε hε => ?_⟩
  rcases hε.eq_or_lt with rfl | he
  · exact formSmall_of_tendsto ht (eventually_nhdsWithin_of_forall hs)
  · exact hs _ he

public theorem small (S : System E) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ (x : Wave E) (dx : Grad E), HasGrad x dx →
      (∫ p, S.pot p * ⟪x p, x p⟫_ℂ).re ≤ η * ‖dx‖ ^ 2 + C * ‖x‖ ^ 2 := by
  obtain ⟨H, _, _, _, J, d, m⟩ := sobolev E
  obtain ⟨T, hT, -, hs⟩ := family m S
  obtain ⟨C, hC⟩ := hs 0 le_rfl η hη
  refine ⟨η + C, fun x dx hx => ?_⟩
  obtain ⟨u, rfl, rfl⟩ := (m.graph _ _).mp hx
  rw [← S.regPot_zero, (hT 0).integral]
  exact (hC u).trans_eq (by rw [m.norm_eq]; ring)

end Hamilton

namespace System

open Hamilton

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (S : System E) {h : ℝ}

public theorem wellPosed_regPot (hh : 0 < h) {ε : ℝ} (hε : 0 ≤ ε) :
    WellPosed (S.regPot ε) h := by
  obtain ⟨H, _, _, _, J, d, m⟩ := sobolev E
  obtain ⟨T, hT, -, hs⟩ := family m S
  exact (hT ε).wellPosed m (hs ε hε) hh

/-- The Hamiltonian of a system is well-defined as a form sum; its unitary evolution
is well-defined. -/
public theorem wellPosed (hh : 0 < h) : WellPosed S.pot h := by
  rw [← S.regPot_zero]
  exact S.wellPosed_regPot hh le_rfl

public theorem tendsto_evolution_regPot (hh : 0 < h) (t : ℝ) (v : Wave E) :
    Tendsto (fun ε => evolution (S.regPot ε) h t v) (𝓝[>] 0) (𝓝 (evolution S.pot h t v)) := by
  obtain ⟨H, _, _, _, J, d, m⟩ := sobolev E
  obtain ⟨T, hT, ht, hs⟩ := family m S
  rw [← S.regPot_zero]
  exact (hT 0).tendsto_evolution m (hs 0 le_rfl) (.of_forall hT) ht hh t v

end System

end
end OAI.MathematicalPhysics.NewtonianGravity.Five
