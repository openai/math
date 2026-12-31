module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Observable
import OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic.Tight
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic

open Hamilton MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastWave FastNormed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S : System E} {h : ℝ} {A : E →L[ℝ] E}

@[expose] public section

open scoped NNReal
variable (S)

/-- Skew infinitesimal generator of a symmetry of the potential. -/
def Rotational (A : E →L[ℝ] E) : Prop :=
  (∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ) ∧
  ∀ t : ℝ, ∀ᵐ x ∂volume, S.pot (NormedSpace.exp (t • A) x) = S.pot x

/-- For any small-`h` family as in the finite propagation theorem. -/
structure GeometryBounds {ι : Type} (l : Filter ι) (h : ι → ℝ) (ψ : ι → State E) : Prop where
  pair {ε : ℝ≥0} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ᶠ i in l, ∀ t,
      husimi (h i) (S.evolve (h i) t (ψ i))
        {z | R < ‖z.2‖ ∧ ∀ j, 0 < (S.pair j).c → δ < ‖(S.pair j).Q z.1‖} < ε
  angular {A : E →L[ℝ] E} (hA : Rotational S A)
      {ε : ℝ≥0} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ᶠ i in l, ∀ t,
      husimi (h i) (S.evolve (h i) t (ψ i))
        {z | R < ‖z.1‖ ∧ R < ‖z.2‖ ∧ δ * ‖z.1‖ * ‖z.2‖ < |⟪A z.1, z.2⟫_ℝ|} < ε

end

section

local notation "X" => Wave E
local notation "ι" => Fin (Module.finrank ℝ E)

section Pair
open scoped NNReal

/-! ## Compact windows -/

private structure Window (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E → ℝ
  test : Test f

namespace Window

variable (w : Window E)

private lemma mem : MemLp (fun x => (w.f x : ℂ)) 2 :=
  (w.test.1.continuous.memLp_of_hasCompactSupport w.test.2).ofReal

private def base : X := w.mem.toLp _

private lemma base_ae : w.base =ᵐ[volume] fun x => (w.f x : ℂ) :=
  w.mem.coeFn_toLp

private def wave (h : ℝ) : X := dilate √h w.base

private lemma norm_wave (h) : ‖w.wave h‖ = ‖w.base‖ := LinearIsometryEquiv.norm_map _ _

private lemma wave_ae (hh : 0 < h) :
    w.wave h =ᵐ[volume] fun x => dilateScale E √h * (w.f ((√h)⁻¹ • x) : ℂ) :=
  dilate_rep (Real.sqrt_pos.mpr hh) w.base w.base_ae

private def D (i : ι) : Window E :=
  ⟨diff i w.f, w.test.deriv i⟩

private lemma approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Window E, ∀ h : ℝ, 0 < h → ‖Packet.gaussian h - w.wave h‖ < ε := by
  let u : X := Packet.gaussian 1
  obtain ⟨v, ⟨g, hv, hc, hg⟩, hdist⟩ :=
    (Lp.dense_hasCompactSupport_contDiff (by simp)).exists_dist_lt u hε
  let w : Window E := ⟨fun x => (g x).re, Complex.reCLM.contDiff.comp hg,
    hc.comp_left Complex.zero_re⟩
  have hu : ∀ᵐ x ∂volume, ((u x).re : ℂ) = u x := by
    unfold u
    filter_upwards [Packet.gaussian_ae (E := E) zero_lt_one] with x hx
    rw [hx, Packet.gaussianFn, Complex.ofReal_re]
  refine ⟨w, fun h hh => ?_⟩
  rw [Packet.gaussian_dilate hh, wave, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [dist_eq_norm] at hdist
  change ‖u - _‖ < ε
  refine lt_of_le_of_lt (Lp.norm_le_norm_of_ae_le ?_) hdist
  filter_upwards [Lp.coeFn_sub u w.base, Lp.coeFn_sub u v, hu, hv, w.base_ae]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h4, h5]
  have hz : u x - w.f x = ((u x - g x).re : ℂ) := by
    rw [Complex.sub_re, Complex.ofReal_sub, h3]
  rw [hz, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

end Window

/-! ## Tail reduction -/

/-- A sufficient criterion on a family of tail events indexed by radius. -/
private structure Controlled (S : System E) (event : ℝ → Set (E × E)) : Prop where
  meas : ∀ R, MeasurableSet (event R)
  bound (w : Window E) (b : Bump E) (hb : tsupport b.f ⊆ S.reg) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t R, 1 ≤ R → ∀ v, ‖v‖ = 1 →
      R * ‖onSet (event R) (Packet.transform h (w.wave h)
        (evolution S.pot h t (localizer b h v)))‖ ≤ C

section

private def measureOp (S : System E) (s : Set (E × E)) (h t : ℝ) : X →L[ℂ] Wave (E × E) :=
  onSet s ∘L Packet.transform h (Packet.gaussian h) ∘L
    (evolution S.pot h t).toLinearIsometry.toContinuousLinearMap

private lemma measureOp_le (S : System E) (s : Set (E × E)) (h t : ℝ) :
    ‖measureOp S s h t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
  intro v hv
  change ‖onSet s (Packet.transform h (Packet.gaussian h) (evolution S.pot h t v))‖ ≤ 1
  refine ((onSet s).le_of_opNorm_le (norm_onSet _) _).trans_eq ?_
  rw [Packet.norm_transform, Packet.norm_gaussian, LinearIsometryEquiv.norm_map, hv,
    mul_one, mul_one]

private lemma measureOp_eq (S : System E) {s : Set (E × E)} (hs : MeasurableSet s)
    (ψ : State E) (h t : ℝ) :
    (husimi h (S.evolve h t ψ) s : ℝ) = ‖LP.lift (measureOp S s h t) ψ.purify‖ ^ 2 := by
  let φ := (S.evolve h t ψ).map (Packet.isometry h _ (Packet.norm_gaussian h))
  change φ.law.toMeasure.real s = _
  exact (φ.weight_onSet hs).symm.trans (φ.weight_eq (onSet s))

variable {event : ℝ → Set (E × E)} {α : Type} {l : Filter α}

/-- Reduce to the criterion: apply the energy localization principle; to use the
bound on each localized class, approximate the Gaussian by a compact window. -/
private lemma Controlled.vanish (hc : Controlled S event) {g r : α → ℝ}
    (hg : Tendsto g l (𝓝[>] 0)) (hr : Tendsto r l atTop) {ψ : α → State E}
    (ha : Approx S l g ψ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t, husimi (g i) (S.evolve (g i) t (ψ i)) (event (r i)) < ε := by
  refine uniform fun t => ?_
  let B i := measureOp S (event (r i)) (g i) (t i)
  suffices hB : Tendsto (fun i => ‖LP.lift (B i) (ψ i).purify‖) l (𝓝 0) by
    have hh := hB.pow 2
    rw [zero_pow (by decide)] at hh
    exact (hh.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))).mono fun i hi =>
      NNReal.coe_lt_coe.mp ((measureOp_eq S (hc.meas _) _ _ _).trans_lt hi)
  refine ha.transfer B zero_lt_one (fun i => measureOp_le ..) (fun b hb δ hδ => ?_)
  obtain ⟨w, hw⟩ := Window.approximation (E := E) (half_pos hδ)
  obtain ⟨C, hC⟩ := hc.bound w b hb
  filter_upwards [hg.eventually hC, hg.eventually self_mem_nhdsWithin,
    hr.eventually (eventually_ge_atTop 1),
    hr.eventually (eventually_ge_atTop (C / (δ / 2)))] with i hi hgi hri hc'
  intro v hv
  let u := evolution S.pot (g i) (t i) (localizer b (g i) v)
  let P := onSet (event (r i))
  have hu : ‖u‖ ≤ 1 := (LinearIsometryEquiv.norm_map ..).trans_le
    ((norm_localizer ..).trans_eq hv)
  have ht : ‖P (Packet.transform (g i) (w.wave (g i)) u)‖ ≤ δ / 2 :=
    le_of_mul_le_mul_left
      ((hi (t i) _ hri v hv).trans ((div_le_iff₀ (half_pos hδ)).mp hc'))
      (zero_lt_one.trans_le hri)
  change ‖P (Packet.transform (g i) (Packet.gaussian (g i)) u)‖ ≤ δ
  refine (norm_le_norm_sub_add ..).trans ((add_le_add ?_ ht).trans_eq (add_halves δ))
  rw [← map_sub]
  refine (P.le_of_opNorm_le (norm_onSet _) _).trans ?_
  rw [one_mul, ← Packet.transform_window_sub hgi, Packet.norm_transform]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (hw _ hgi).le

private lemma Controlled.tail (hc : Controlled S event) {g : α → ℝ}
    {ψ : α → State E} {μ : ProbabilityMeasure (E × E)}
    (hg : Tendsto g l (𝓝[>] 0))
    (hμ : Tendsto (fun i => husimi (g i) (ψ i)) l (𝓝 μ))
    (ha : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ i in l, ∀ t, husimi (g i) (S.evolve (g i) t (ψ i)) (event R) < ε := by
  obtain ⟨_, h₁, _, h₂, h₃⟩ := eventually_prod_iff.mp
    (hc.vanish (hg.comp tendsto_fst) tendsto_snd
      (approx (ψ := ψ ∘ Prod.fst) (hg.comp tendsto_fst) (hμ.comp tendsto_fst) ha) hε)
  obtain ⟨R, hR⟩ := h₂.exists
  exact ⟨R, h₁.mono fun _ hi => h₃ hi hR⟩

end

/-! ## Localized energy (IMS) -/

section

variable {χ : E → ℝ} {x y : Wave E} {dx : Grad E} {r : ℝ}

private lemma ims_kin (hc : Test χ) :
    ‖cutGrad χ r x dx‖ ^ 2 -
      (⟪cutGrad χ r (cut χ r x) (cutGrad χ r x dx), dx⟫_ℂ).re =
      r⁻¹ ^ 2 * ∑ i, ‖cut (diff i χ) r x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re,
    ← Complex.sub_re, cut_comm hc,
    Finset.smul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have comm : cut (diff i χ) r (cut χ r x) = cut χ r (cut (diff i χ) r x) := by
    unfold cut
    rw [← mult_mul ((hc.deriv i).memLp _) (hc.memLp _),
      ← mult_mul (hc.memLp _) ((hc.deriv i).memLp _)]
    exact congrArg (fun f => mult f x) (funext fun _ => mul_comm _ _)
  have he (c : ℝ) (v : X) : c • v = (c : ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ c v).symm
  rw [cutGrad_apply, comm, hc.symmetry, inner_add_left, he,
    inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← inner_conj_symm (cut χ r _)]
  vector

/-- Test the Hamiltonian against `χ² x` and expand, giving IMS. -/
private lemma ims (hxy : Witness S h x y dx) (hc : Test χ) (hr : 0 < r) :
    h ^ 2 / 2 * ‖cutGrad χ r x dx‖ ^ 2 =
      (⟪cut χ r x, cut χ r y⟫_ℂ).re + (∫ q, S.pot q * ‖cut χ r x q‖ ^ 2) +
        h ^ 2 / 2 * (r⁻¹ ^ 2 * ∑ i, ‖cut (diff i χ) r x‖ ^ 2) := by
  have h1 := (deriv_of_hasGrad hxy.1).cut_hasGrad hc hr
  have h2 := (deriv_of_hasGrad h1).cut_hasGrad hc hr
  have he := congrArg Complex.re (hxy.2 _ _ h2)
  have hp :
      (∫ q, S.pot q * ⟪cut χ r (cut χ r x) q, x q⟫_ℂ) =
      ∫ q, S.pot q * ⟪cut χ r x q, cut χ r x q⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [hc.cut_ae r (cut χ r x), hc.cut_ae r x] with q h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply]
    vector
  rw [form, Complex.sub_re, Complex.re_ofReal_mul, hp, re_pot_integral, hc.symmetry] at he
  rw [← he, sub_add_cancel, ← ims_kin hc, ← mul_add, add_sub_cancel]

private lemma ims_bound (hxy : Witness S h x y dx) (hc : Test χ) (hr : 0 < r)
    {M : ℝ} (hp : ∀ q, χ (r⁻¹ • q) ≠ 0 → S.pot q ≤ M) :
    h ^ 2 * ‖cutGrad χ r x dx‖ ^ 2 ≤
      (1 + 2 * M) * ‖cut χ r x‖ ^ 2 + ‖cut χ r y‖ ^ 2 +
        h ^ 2 * r⁻¹ ^ 2 * ∑ i, ‖cut (diff i χ) r x‖ ^ 2 := by
  have h1 := (deriv_of_hasGrad hxy.1).cut_hasGrad hc hr
  have hp' : (∫ q, S.pot q * ‖cut χ r x q‖ ^ 2) ≤ M * ‖cut χ r x‖ ^ 2 := by
    rw [Wave.norm_sq, ← integral_const_mul]
    refine integral_mono_ae (pot_integrable S h1) ((Wave.integrable_sq _).const_mul _) ?_
    filter_upwards [hc.cut_ae r x] with q hq
    by_cases hz : χ (r⁻¹ • q) = 0
    · rw [hq, hz, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero,
        mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hp q hz) (sq_nonneg _)
  have he := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ)
    (cut χ r x) (cut χ r y))
  linarith only [ims hxy hc hr, hp', he, sq_nonneg (‖cut χ r x‖ - ‖cut χ r y‖)]

end

namespace Window

variable (w : Window E)

/-- Real window for use as a cut multiplier at scale √h. -/
private def shifted (h : ℝ) (x : E) (q : E) :=
  dilateScale E √h * w.f (q - (√h)⁻¹ • x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shifted_test (h : ℝ) (x : E) : Test (w.shifted h x) :=
  ⟨contDiff_const.mul (w.test.1.comp (contDiff_id.sub contDiff_const)),
    (w.test.2.comp_homeomorph (.subRight _)).mul_left⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma shifted_diff (h : ℝ) (x : E) (i : ι) :
    diff i (w.shifted h x) = (w.D i).shifted h x := by
  funext q
  have hd := (w.test.1.differentiable (by simp) (q - (√h)⁻¹ • x)).hasFDerivAt
  have he : HasFDerivAt (w.shifted h x)
      (dilateScale E √h • fderiv ℝ w.f (q - (√h)⁻¹ • x)) q :=
    (hd.comp q ((hasFDerivAt_id q).sub_const _)).const_mul _
  rw [diff, he.fderiv]
  rfl

private def piece (h : ℝ) (x : E) := cut (w.shifted h x) √h

open Packet in
private lemma piece_ae (hh : 0 < h) (x : E) (u : X) :
    w.piece h x u =ᵐ[volume] fun y => conj (w.wave h (y - x)) * u y := by
  let v := w.wave h
  refine ((w.shifted_test h x).cut_ae _ _).trans ?_
  filter_upwards [translate_ae x v, translate_rep x v (w.wave_ae hh)]
    with y h1 h2
  rw [← h1, h2, shifted, smul_sub, Complex.ofReal_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal]

private lemma integral_piece (hh : 0 < h) (u : X) :
    Integrable (fun x => ‖w.piece h x u‖ ^ 2) ∧
    (∫ x, ‖w.piece h x u‖ ^ 2) = ‖w.base‖ ^ 2 * ‖u‖ ^ 2 := by
  simp_rw [Packet.norm_sq_localized (w.piece_ae hh _ u)]
  rw [Packet.integral_posDensity, w.norm_wave]
  exact ⟨Packet.integrable_posDensity .., rfl⟩

/-- Upper bound for the momentum second moment at a fixed position,
provided `M` bounds the potential on the packet support. See `kinetic`. -/
private def cost (M h : ℝ) (u y : X) (x : E) :=
  (1 + 2 * M) * ‖w.piece h x u‖ ^ 2 + ‖w.piece h x y‖ ^ 2 +
    ∑ i, ‖(w.D i).piece h x u‖ ^ 2

private lemma total_cost {M B : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ u y : X, ‖u‖ + ‖y‖ ≤ B →
      Integrable (w.cost M h u y) ∧ (∫ x, w.cost M h u y x) ≤ C := by
  refine ⟨(1 + 2 * M) * (‖w.base‖ ^ 2 * B ^ 2) + ‖w.base‖ ^ 2 * B ^ 2 +
    ∑ i, ‖(w.D i).base‖ ^ 2 * B ^ 2, fun h hh u y hb => ?_⟩
  obtain ⟨hi, he⟩ := w.integral_piece hh u
  obtain ⟨hj, hf⟩ := w.integral_piece hh y
  have hd i (_ : i ∈ Finset.univ) := ((w.D i).integral_piece hh u).1
  have hs := integrable_finsetSum _ hd
  have hk := hi.const_mul (1 + 2 * M)
  refine ⟨(hk.add hj).add hs, ?_⟩
  unfold cost
  have ha : Integrable (fun x => (1 + 2 * M) * ‖w.piece h x u‖ ^ 2 +
      ‖w.piece h x y‖ ^ 2) := hk.add hj
  rw [integral_add ha hs, integral_add hk hj,
    integral_const_mul, he, hf, integral_finsetSum _ hd]
  have hu := pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_right (norm_nonneg _)).trans hb) 2
  have hy := pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_left (norm_nonneg _)).trans hb) 2
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left hy (sq_nonneg _))) (Finset.sum_le_sum fun i _ => ?_)
  rw [((w.D i).integral_piece hh u).2]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

private lemma kinetic {u y : Wave E} (huy : graph S.pot h u y) (hh : h ∈ Ioc 0 1) (x : E)
    {M : ℝ} (hp : ∀ q, w.shifted h x ((√h)⁻¹ • q) ≠ 0 → S.pot q ≤ M) :
    Integrable (fun p => ‖p‖ ^ 2 * ‖fourierH h (w.piece h x u) p‖ ^ 2) ∧
    (∫ p, ‖p‖ ^ 2 * ‖fourierH h (w.piece h x u) p‖ ^ 2) ≤ w.cost M h u y x := by
  obtain ⟨du, hdu⟩ := huy
  have hr := Real.sqrt_pos.mpr hh.1
  have hc := w.shifted_test h x
  obtain ⟨hi, he⟩ := (deriv_of_hasGrad
    ((deriv_of_hasGrad hdu.1).cut_hasGrad hc hr)).moment hh.1
  refine ⟨hi, he.trans_le ((ims_bound hdu hc hr hp).trans ?_)⟩
  unfold cost piece
  simp only [w.shifted_diff]
  apply add_le_add le_rfl
  apply mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [inv_pow, Real.sq_sqrt hh.1.le, sq, mul_assoc, mul_inv_cancel₀ hh.1.ne', mul_one]
  exact hh.2

/-- Integrate in position, paying for the second moment on any event
where that local potential bound holds and momentum is large. -/
private lemma cost_bound {u y : Wave E} (huy : graph S.pot h u y)
    (hh : h ∈ Ioc 0 1) {M : ℝ} (hM : 0 ≤ M)
    (hc : Integrable (w.cost M h u y)) {s : Set (E × E)} (hs : MeasurableSet s)
    {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ x p, (x, p) ∈ s → R ≤ ‖p‖ ∧
      ∀ q, w.shifted h x ((√h)⁻¹ • q) ≠ 0 → S.pot q ≤ M) :
    (R * ‖onSet s (Packet.transform h (w.wave h) u)‖) ^ 2 ≤ ∫ x, w.cost M h u y x := by
  let v := onSet s (Packet.transform h (w.wave h) u)
  have hv : v =ᵐ[volume] s.indicator (Packet.amp h (w.wave h) u) :=
    (onSet_ae hs _).trans ((Packet.transform_ae hh.1 _ _).indicator)
  have hi := (Wave.integrable_sq v).const_mul (R ^ 2)
  rw [mul_pow, Wave.norm_sq, ← integral_const_mul]
  change Integrable _ (volume.prod volume) at hi
  change _ =ᵐ[volume.prod volume] _ at hv
  refine (integral_prod _ hi).trans_le ?_
  refine integral_mono_ae hi.integral_prod_left hc ?_
  filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hv] with x hx hv'
  by_cases he : ∃ p, (x, p) ∈ s
  · obtain ⟨p, hp'⟩ := he
    obtain ⟨hk, hk'⟩ := w.kinetic huy hh x (hp x p hp').2
    refine (integral_mono_ae hx hk ?_).trans hk'
    filter_upwards [hv', Packet.norm_amp_fiber hh.1 (w.piece_ae hh.1 x u)] with p hvp hfp
    rw [hvp]
    by_cases hs' : (x, p) ∈ s
    · rw [indicator_of_mem hs', hfp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (hp x p hs').1 2) (sq_nonneg _)
    · rw [indicator_of_notMem hs', norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · refine le_trans (integral_nonpos_of_ae ?_) ?_
    · filter_upwards [hv'] with p hp
      rw [hp, indicator_of_notMem (fun h => he ⟨p, h⟩), norm_zero, zero_pow two_ne_zero, mul_zero]
      exact le_rfl
    · unfold cost
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Window

/-! ## High momentum requires proximity to attractive interactions -/

variable {δ : ℝ}

private def far (S : System E) (δ : ℝ) (x : E) : Prop :=
  ∀ j, 0 < (S.pair j).c → δ < ‖(S.pair j).Q x‖

private lemma pair_meas (S : System E) (δ R : ℝ) :
    MeasurableSet {z : E × E | R < ‖z.2‖ ∧ far S δ z.1} := by
  simp only [far, ofPred_and, ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_snd.norm).inter <|
    .iInter fun j => .iInter fun _ => ?_
  exact measurableSet_lt measurable_const
    (((S.pair j).Q.continuous.comp continuous_fst).norm.measurable)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma potential (S : System E) (hδ : 0 < δ) :
    ∃ M, 0 ≤ M ∧ ∀ x, far S δ x → ∀ q, ‖q - x‖ ≤ δ / 2 → S.pot q ≤ M := by
  have hp := half_pos hδ
  refine ⟨∑ j, |(S.pair j).c| * (δ / 2) ^ (-(S.pair j).alpha),
    Finset.sum_nonneg (fun j _ => by positivity), fun x hx q hq =>
    Finset.sum_le_sum fun j _ => ?_⟩
  let P := S.pair j
  change P.c * ‖P.Q q‖ ^ (-P.alpha) ≤ |P.c| * (δ / 2) ^ (-P.alpha)
  rcases lt_or_ge 0 P.c with hc | hc
  · have hq' : ‖P.Q x‖ - ‖P.Q q‖ ≤ δ / 2 := by
      refine (norm_sub_norm_le ..).trans ?_
      rw [norm_sub_rev, ← map_sub]
      exact (P.norm_Q_le _).trans hq
    have hx' : δ < ‖P.Q x‖ := hx j hc
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_nonpos hp
      (by linarith only [hq', hx']) (neg_nonpos.mpr P.alpha_pos.le)) (by positivity)
      (abs_nonneg _)
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)).trans (by positivity)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma Window.radius (w : Window E) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x q, w.shifted h x ((√h)⁻¹ • q) ≠ 0 → ‖q - x‖ ≤ δ := by
  obtain ⟨B, hB⟩ := w.test.2.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs := Packet.tendsto_sqrt_h.mul_const B
  rw [zero_mul] at hs
  filter_upwards [self_mem_nhdsWithin, hs.eventually (ge_mem_nhds hδ)] with h hh hb
  intro x q hn
  rw [shifted, ← smul_sub] at hn
  have he := hB _ (subset_tsupport _ (right_ne_zero_of_mul hn))
  have hp := Real.sqrt_pos.mpr hh
  rw [id_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_le_iff₀ hp] at he
  exact he.trans hb

/-- High momentum localizes near one or more of the attractive planes,
uniformly in time. See `Controlled.tail`. -/
private lemma controlled_pair (S : System E) (hδ : 0 < δ) :
    Controlled S (fun R => {z | R < ‖z.2‖ ∧
      ∀ j, 0 < (S.pair j).c → δ < ‖(S.pair j).Q z.1‖}) where
  meas := pair_meas S δ
  bound w b hb := by
    obtain ⟨B, _, hB⟩ := graph_localizer hb zero_le_one
    obtain ⟨M, hM, hp⟩ := potential S hδ
    obtain ⟨C, hC⟩ := w.total_cost (B := B) hM
    refine ⟨√C, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, w.radius (half_pos hδ)] with h hh hw
    intro t R hR v hv
    obtain ⟨y, hy, hxy⟩ := hB h hh v
    rw [hv, mul_one] at hxy
    have he := (S.wellPosed hh.1).isEvolution.comm hy t
    obtain ⟨hi, hc⟩ := hC h hh.1 (evolution S.pot h t (localizer b h v)) (evolution S.pot h t y)
      (by rwa [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map])
    refine Real.le_sqrt_of_sq_le ((w.cost_bound he hh hM hi (pair_meas S δ R)
      (zero_le_one.trans hR) ?_).trans hc)
    exact fun x _ hx => ⟨hx.1.le, fun q hq => hp x hx.2 q (hw x q hq)⟩

end Pair

local notation "e" => stdOrthonormalBasis ℝ E

section
variable {Y : Type} [MeasureSpace Y] {f : Y → ℂ} {u : Wave Y}

private lemma ae_smul (c : ℂ) (hu : u =ᵐ[volume] f) :
    ↑↑(c • u) =ᵐ[volume] fun x => c * f x :=
  (Lp.coeFn_smul ..).trans (hu.const_smul c)

private lemma ae_sum {I : Type} [Fintype I] {w : I → Wave Y} {a : I → Y → ℂ}
    (hw : ∀ i, w i =ᵐ[volume] a i) :
    ↑↑(∑ i, w i) =ᵐ[volume] fun x => ∑ i, a i x :=
  (Lp.coeFn_fun_finsetSum ..).trans ((ae_all_iff.mpr hw).mono fun _ hx =>
    Finset.sum_congr rfl fun i _ => hx i)

end

omit [MeasurableSpace E] [BorelSpace E] in
private lemma expand {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : E →L[ℝ] Y) (x : E) : D x = ∑ i, ⟪e i, x⟫_ℝ • D (e i) := by
  conv_lhs => rw [← (e).sum_repr' x, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul ..

/-! ## Rotation symmetry of the propagator -/

section
variable (O : E ≃ₗᵢ[ℝ] E)

private def pull : X →ₗᵢ[ℂ] X :=
  Lp.compMeasurePreservingₗᵢ ℂ O O.measurePreserving

private lemma pull_rep {x : X} {f : E → ℂ} (hx : x =ᵐ[volume] f) :
    pull O x =ᵐ[volume] fun q => f (O q) :=
  (Lp.coeFn_compMeasurePreserving x O.measurePreserving).trans
    (hx.comp_tendsto O.measurePreserving.quasiMeasurePreserving.tendsto_ae)

private lemma inner_pull (x y : X) :
    ⟪x, pull O y⟫_ℂ = ⟪pull O.symm x, y⟫_ℂ := by
  have he : pull O (pull O.symm x) = x :=
    Lp.ext ((pull_rep O (pull_rep O.symm (EventuallyEq.refl _ (⇑x)))).trans
      (.of_forall fun q => congrArg x (O.symm_apply_apply q)))
  rw [← (pull O).inner_map_map _ y, he]

private def pullGrad (dx : Grad E) : Grad E :=
  WithLp.toLp 2 fun i => ∑ j, (⟪e j, O (e i)⟫_ℝ : ℂ) • pull O (dx j)

private lemma inner_pullGrad (dx dy : Grad E) :
    ⟪dx, pullGrad O dy⟫_ℂ = ⟪pullGrad O.symm dx, dy⟫_ℂ := by
  simp only [PiLp.inner_apply, pullGrad, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, inner_pull,
    real_inner_comm, O.inner_map_eq_flip]

private lemma hasGrad_pull {x : X} {dx : Grad E} (hx : HasGrad x dx) :
    HasGrad (pull O x) (pullGrad O dx) := by
  have hc : Continuous (fun z : X × Grad E => (pull O z.1, pullGrad O z.2)) := by
    unfold pullGrad
    fun_prop
  refine closure_minimal ?_ (isClosed_closure.preimage hc) hx
  rintro _ ⟨f, hf, rfl⟩
  have hk : HasCompactSupport (f ∘ O) := hf.comp_homeomorph O.toHomeomorph
  refine hasGrad_of_smooth hk (f.smooth'.comp O.contDiff)
    (pull_rep O (f.coeFn_toLp 2 volume)) (fun i => ?_)
  refine (ae_sum (fun j => ae_smul _ (pull_rep O (grad_ae f j)))).trans (.of_forall fun q => ?_)
  symm
  change fderiv ℝ (f ∘ O) q _ = _
  rw [(f.differentiableAt.hasFDerivAt.comp q O.hasFDerivAt).fderiv]
  exact expand (fderiv ℝ f (O q)) (O (e i))

private lemma graph_pull (hp : ∀ᵐ q ∂volume, S.pot (O q) = S.pot q)
    {x y : X} (hx : graph S.pot h x y) : graph S.pot h (pull O x) (pull O y) := by
  obtain ⟨dx, hdx, hv⟩ := hx
  refine ⟨_, hasGrad_pull O hdx, fun z dz hz => ?_⟩
  rw [inner_pull, ← hv _ _ (hasGrad_pull O.symm hz), form, inner_pullGrad, form]
  refine congrArg₂ (· - ·) rfl (Eq.trans ?_
    (O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding _))
  apply integral_congr_ae
  filter_upwards [hp, pull_rep O (EventuallyEq.refl _ (⇑x)),
    O.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually
      (pull_rep O.symm (EventuallyEq.refl _ (⇑z)))] with q hq hx hz
  rw [hq, hz, hx, O.symm_apply_apply]

private lemma apply_deriv (T : X →ₗᵢ[ℂ] X) {f : ℝ → X} {v : X} {s : ℝ}
    (hf : HasDerivAt f v s) : HasDerivAt (fun r => T (f r)) (T v) s :=
  (T.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hf

private lemma constant {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    (hf : ∀ s, HasDerivAt f 0 s) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0

private lemma pull_comm (hp : ∀ᵐ q ∂volume, S.pot (O q) = S.pot q)
    (hh : 0 < h) (t : ℝ) (x : X) :
    evolution S.pot h t (pull O x) = pull O (evolution S.pot h t x) := by
  have hw := S.wellPosed hh
  exact hw.isEvolution.intertwine hw.isEvolution hw.selfAdjoint
    (pull O).toContinuousLinearMap (graph_pull O hp) t x

end

/-! ## Differentiation of the rotation action -/

private def exp (A : E →L[ℝ] E) (r : ℝ) := NormedSpace.exp (r • A)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exp_zero (A : E →L[ℝ] E) (q : E) : exp A 0 q = q := by simp [exp]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exp_deriv (A : E →L[ℝ] E) (q : E) (t : ℝ) :
    HasDerivAt (fun r => exp A r q) (A (exp A t q)) t := by
  have hd := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const _ q)
  rw [map_zero, add_zero] at hd
  exact hd

section
variable (ha : Rotational S A)
include ha

private lemma exp_norm (t : ℝ) (q : E) : ‖exp A t q‖ = ‖q‖ := by
  let f (r : ℝ) := exp A r q
  have hd r : HasDerivAt (fun s => ⟪f s, f s⟫_ℝ) 0 r := by
    have ht := (exp_deriv A q r).inner ℝ (exp_deriv A q r)
    rw [ha.1, add_neg_cancel] at ht
    exact ht
  have he := constant hd t
  have hz : f 0 = q := exp_zero A q
  rw [hz, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private def rot (t : ℝ) : E ≃ₗᵢ[ℝ] E :=
  let B : E →ₗᵢ[ℝ] E := ⟨(exp A t).toLinearMap, exp_norm ha t⟩
  .ofSurjective B (B.toLinearMap.injective_iff_surjective.mp B.injective)

private def orbit (h : ℝ) (r : ℝ) := pull (rot ha (r * h))

private lemma rot_zero (h : ℝ) (q : E) : rot ha (0 * h) q = q := by
  rw [zero_mul]
  exact exp_zero A q

private lemma orbit_zero (h : ℝ) (x : X) : orbit ha h 0 x = x :=
  Lp.ext ((pull_rep _ (EventuallyEq.refl _ (⇑x))).trans
    (.of_forall fun q => congrArg x (rot_zero ha h q)))

/-- `y` is the ℏ-scaled rotation derivative of `x`. -/
private def RotDeriv (h : ℝ) (x y : X) : Prop :=
  HasDerivAt (fun r => orbit ha h r x) y 0

private lemma transfer_rotDeriv (hh : 0 < h) {x y p q : X}
    (hx : RotDeriv ha h x y) (hp : RotDeriv ha h p q) (t : ℝ) :
    ⟪p, evolution S.pot h t y⟫_ℂ + ⟪q, evolution S.pot h t x⟫_ℂ = 0 := by
  let U := (evolution S.pot h t).toLinearIsometry
  have he : (fun r => ⟪orbit ha h r p, U (orbit ha h r x)⟫_ℂ) = fun _ => ⟪p, U x⟫_ℂ := by
    funext r
    have hc : U (orbit ha h r x) = orbit ha h r (U x) :=
      pull_comm (rot ha _) (ha.2 _) hh t x
    rw [hc, LinearIsometry.inner_map_map]
  have hd := HasDerivAt.inner ℂ hp (apply_deriv U hx)
  rw [he, orbit_zero, orbit_zero] at hd
  exact hd.unique (hasDerivAt_const ..)

omit ha in
private lemma wave_deriv {x : ℝ → X} {y : X} {f d : E → ℝ → ℂ} {B : E → ℝ}
    (hx : ∀ r, x r =ᵐ[volume] fun q => f q r)
    (hy : y =ᵐ[volume] fun q => d q 0)
    (hd : ∀ q r, HasDerivAt (f q) (d q r) r)
    (hB : MemLp B 2)
    (hle : ∀ q r, ‖d q r‖ ≤ B q) : HasDerivAt x y 0 := by
  refine Wave.hasDerivAt (.of_forall hx)
    (hy.mono fun q h => (hd q 0).congr_deriv h.symm) hB ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  intro q
  rw [slope_def_module, norm_smul, norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hr)), mul_comm]
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd q s).differentiableAt)
    (fun s _ => by rw [(hd q s).deriv]; exact hle q s) (mem_univ _) (mem_univ _)

/-- Differentiability on compactly supported smooth functions, by dominated
convergence for the difference quotient with a common support ball. -/
private lemma rotDeriv {x y : X} {f : E → ℂ} (hc : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hx : x =ᵐ[volume] f)
    (hy : y =ᵐ[volume] fun q => h • fderiv ℝ f q (A q)) :
    RotDeriv ha h x y := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (hk.fderiv ℝ).isCompact.isBounded
  let D q := h • fderiv ℝ f q (A q)
  have hd : Continuous D :=
    ((hc.continuous_fderiv (by simp)).clm_apply A.continuous).const_smul h
  have hK := isCompact_closedBall (0 : E) R
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  refine wave_deriv (f := fun q r => f (rot ha (r * h) q))
    (d := fun q r => D (rot ha (r * h) q)) (fun r => pull_rep _ hx) ?_ ?_
    (memLp_indicator_const 2 hK.measurableSet C (.inr hK.measure_lt_top.ne)) ?_
  · simp only [rot_zero]
    exact hy
  · intro q r
    have hm := (hasDerivAt_id' r).mul_const h
    rw [one_mul] at hm
    have he : HasDerivAt (fun r => rot ha (r * h) q)
        (h • A (rot ha (r * h) q)) r :=
      (exp_deriv A q _).scomp r hm
    unfold D
    rw [← map_smul]
    exact ((hc.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r he
  · intro q r
    have he : rot ha (r * h) q ∈ Metric.closedBall 0 R ↔ q ∈ Metric.closedBall 0 R := by
      simp
    by_cases hq : q ∈ Metric.closedBall 0 R
    · rw [indicator_of_mem hq]
      exact hC _ (he.mpr hq)
    · unfold D
      rw [indicator_of_notMem hq,
        image_eq_zero_of_notMem_tsupport (fun h => hq (he.mp (hR h)))]
      simp
end

/-! ## Differentiating on the initial (localized) side -/

private def coord (A : E →L[ℝ] E) (i : ι) (q : E) := ⟪e i, A q⟫_ℝ

omit [MeasurableSpace E] [BorelSpace E] in
private lemma Test.coord_mul {χ : E → ℝ} (hc : Test χ) (A : E →L[ℝ] E) (i : ι) :
    Test (coord A i * χ) :=
  ⟨(((innerSL ℝ (e i)).comp A).contDiff).mul hc.1, hc.2.mul_left⟩

private lemma Test.cut_one {χ : E → ℝ} (hc : Test χ) {x : X} {f : E → ℂ}
    (hx : x =ᵐ[volume] f) :
    cut χ 1 x =ᵐ[volume] fun q => χ q * f q := by
  simpa only [inv_one, one_smul] using hc.cut_rep 1 hx

private def rotDerivCut (A : E →L[ℝ] E) (χ : E → ℝ) (h : ℝ) (x : X) (dx : Grad E) : X :=
  ∑ i, (h : ℂ) • (cut (coord A i * χ) 1 (dx i) + cut (coord A i * diff i χ) 1 x)

section
variable (ha : Rotational S A) {χ : E → ℝ} (hc : Test χ)
include ha hc

private lemma rotDeriv_cut (f : SchwartzMap E ℂ) :
    RotDeriv ha h (cut χ 1 (f.toLp 2 volume))
      (rotDerivCut A χ h (f.toLp 2 volume) (grad f)) := by
  have hk := hc.2.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hf := f.coeFn_toLp 2 volume
  refine rotDeriv (f := (Complex.ofRealCLM ∘ χ) * (⇑f)) ha
    ((Complex.ofRealCLM.contDiff.comp hc.1).mul f.smooth')
    hk.mul_right (hc.cut_one hf) ?_
  refine (ae_sum fun i => ae_smul _ (ae_add
    ((hc.coord_mul A i).cut_one (grad_ae f i))
    (((hc.deriv i).coord_mul A i).cut_one hf))).trans (.of_forall fun q => ?_)
  beta_reduce
  rw [expand (fderiv ..) (A q), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := Complex.ofRealCLM.hasFDerivAt.comp q
    (hc.1.differentiable (by simp) q).hasFDerivAt
  rw [(hd.mul f.differentiableAt.hasFDerivAt).fderiv]
  change _ = h • coord A i q • ((χ q : ℂ) * fderiv ℝ f q (e i) + f q * diff i χ q)
  rw [Pi.mul_apply, Pi.mul_apply]
  vector

private def WeakRotDeriv (ha : Rotational S A) (h : ℝ) (u y : X) : Prop :=
  ∀ p q, RotDeriv ha h p q → ⟪p, y⟫_ℂ + ⟪q, u⟫_ℂ = 0

/-- Push a rotation derivative onto initial data, weak version for H¹ data
after a cutoff. For Schwartz data use product rule and `transfer_rotDeriv`
(the differentiated symmetry); then extend by closure. -/
private lemma weak_cut {x : X} {dx : Grad E} (hx : Deriv x dx) (hh : 0 < h) (t : ℝ) :
    WeakRotDeriv ha h (evolution S.pot h t (cut χ 1 x))
      (evolution S.pot h t (rotDerivCut A χ h x dx)) := by
  intro p q hp
  let U := evolution S.pot h t
  have hc' : IsClosed {z : X × Grad E |
      ⟪p, U (rotDerivCut A χ h z.1 z.2)⟫_ℂ + ⟪q, U (cut χ 1 z.1)⟫_ℂ = 0} := by
    unfold rotDerivCut
    exact isClosed_eq (by fun_prop) continuous_const
  refine (closure_minimal ?_ hc' hx :)
  rintro _ ⟨f, rfl⟩
  exact (transfer_rotDeriv ha hh (rotDeriv_cut ha hc f) hp t :)

end

private lemma rotDeriv_initial (ha : Rotational S A) (b : Bump E) :
    ∃ C, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t v, ‖v‖ = 1 →
      ∃ y, WeakRotDeriv ha h (evolution S.pot h t (localizer b h v)) y ∧ ‖y‖ ≤ C := by
  let L i := cut (coord A i * b.f) 1
  let M i := cut (coord A i * diff i b.f) 1
  refine ⟨∑ i, (‖L i‖ + ‖M i‖), fun h hh t v hv => ?_⟩
  have hw := weak_cut ha b.test (deriv_free hh.1 v) hh.1 t
  refine ⟨_, hw, ?_⟩
  rw [LinearIsometryEquiv.norm_map, rotDerivCut]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖(h : ℂ) • (L i (part h i v) + M i (free h v))‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) hh.1.le).trans ?_
  rw [mul_add]
  apply add_le_add
  · have hp := (part h i).le_of_opNorm_le (norm_part hh.1 i) v
    rw [hv, mul_one] at hp
    refine (mul_le_mul_of_nonneg_left ((L i).le_opNorm_of_le hp) hh.1.le).trans_eq ?_
    vector [hh.1]
  · refine (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans ?_
    exact ((M i).le_opNorm_of_le ((norm_free h v).trans_eq hv)).trans_eq (mul_one _)

/-! ## Differentiating on the packet side -/

namespace Window
open Packet

variable (w : Window E)

private def fn (h : ℝ) (x p q : E) : ℂ :=
  cisH h ⟪p, q - x⟫_ℝ * (dilateScale E √h * (w.f ((√h)⁻¹ • (q - x)) : ℂ))

private lemma rep (hh : 0 < h) (x p : E) :
    packet h (w.wave h) (x, p) =ᵐ[volume] w.fn h x p :=
  packet_rep _ _ _ _ (w.wave_ae hh)

section
omit [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma smooth (h : ℝ) (x p : E) : ContDiff ℝ ∞ (w.fn h x p) := by
  have ht := contDiff_id (𝕜 := ℝ) (n := ∞) |>.sub (contDiff_const (c := x))
  exact ((Complex.ofRealCLM.contDiff.comp (((innerSL ℝ p).contDiff.comp ht).div_const h)).mul
    contDiff_const).cexp.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (w.test.1.comp (contDiff_const.smul ht))))

omit [FiniteDimensional ℝ E] in
private lemma support (hh : 0 < h) (x p : E) : HasCompactSupport (w.fn h x p) :=
  ((((w.test.scale (Real.sqrt_pos.mpr hh)).2.comp_homeomorph (.subRight x)).comp_left
    (g := Complex.ofReal) Complex.ofReal_zero).mul_left).mul_left

private lemma fn_diff (hh : 0 < h) (x p q : E) (i : ι) :
    h • fderiv ℝ (w.fn h x p) q (e i) =
      (Complex.I * ⟪p, e i⟫_ℝ) * w.fn h x p q + √h • (w.D i).fn h x p q := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) q).sub_const x
  have hphase := ((Complex.ofRealCLM.hasFDerivAt.comp q
    (((innerSL ℝ p).hasFDerivAt.comp q ht).mul_const h⁻¹)).mul_const Complex.I).cexp
  have hw := Complex.ofRealCLM.hasFDerivAt.comp q
    ((w.test.1.differentiable (by simp) _).hasFDerivAt.comp q (ht.const_smul (√h)⁻¹))
  have hd := hphase.mul (hw.const_mul (dilateScale E √h : ℂ))
  change HasFDerivAt (𝕜 := ℝ) (w.fn h x p) _ q at hd
  let z := (√h)⁻¹ • (q - x)
  let c := cisH h ⟪p, q - x⟫_ℝ
  let d : ℂ := dilateScale E √h
  rw [hd.fderiv]
  change h • (c * (d * ↑(fderiv ℝ w.f z ((√h)⁻¹ • e i))) +
      (d * w.f z) * (c * (Complex.I * ↑(h⁻¹ * ⟪p, e i⟫_ℝ)))) =
    _ * (c * (d * w.f z)) + √h • (c * (d * fderiv ℝ w.f z (e i)))
  rw [map_smul]
  vector [Real.sq_sqrt hh.le, Real.sqrt_pos.mpr hh, hh]

private def position (A : E →L[ℝ] E) (i : ι) : Window E :=
  ⟨_, w.test.coord_mul A i⟩

private lemma fn_position (A : E →L[ℝ] E) (h : ℝ) (x p q : E) (i : ι) :
    (w.position A i).fn h x p q = coord A i ((√h)⁻¹ • (q - x)) * w.fn h x p q := by
  simp only [fn, position, Pi.mul_apply]
  vector

private def error (A : E →L[ℝ] E) : ι ⊕ ι ⊕ ι → Window E
  | .inl i => w.position A i
  | .inr (.inl i) => w.D i
  | .inr (.inr i) => (w.D i).position A i

private def coeff (A : E →L[ℝ] E) (h : ℝ) (x p : E) : ι ⊕ ι ⊕ ι → ℂ
  | .inl i => Complex.I * (√h * ⟪p, e i⟫_ℝ : ℝ)
  | .inr (.inl i) => (√h * coord A i x : ℝ)
  | .inr (.inr _) => h

/-- Packet rotation derivative pointwise formula. Main term has coefficient
`i ⟨Ax,p⟩` and there are three kinds of packet errors: one from differentiating
the phase and two from differentiating the window, splitting the linear
field into its value at `x` and remainder. -/
private lemma expansion (A : E →L[ℝ] E) (hh : 0 < h) (x p q : E) :
    h • fderiv ℝ (w.fn h x p) q (A q) =
      Complex.I * ⟪A x, p⟫_ℝ * w.fn h x p q +
      ∑ j, coeff A h x p j * (w.error A j).fn h x p q := by
  have hm : ⟪A x, p⟫_ℝ = ∑ i, coord A i x * ⟪p, e i⟫_ℝ :=
    (real_inner_comm ..).trans (expand (innerSL ℝ p) (A x))
  rw [expand (fderiv ..), Finset.smul_sum, hm, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeff, error, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ⟪e i, A q⟫_ℝ = coord A i x + √h * coord A i ((√h)⁻¹ • (q - x)) := by
    unfold coord
    rw [map_smul, map_sub, real_inner_smul_right, inner_sub_right,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hh).ne', add_sub_cancel]
  rw [smul_comm, w.fn_diff hh, he, fn_position, fn_position]
  vector [Real.sq_sqrt hh.le]

end

private lemma rotDeriv_packet (ha : Rotational S A) (hh : 0 < h) (x p : E) :
    RotDeriv ha h (packet h (w.wave h) (x, p))
      ((Complex.I * ⟪A x, p⟫_ℝ) • packet h (w.wave h) (x, p) +
        ∑ j, coeff A h x p j • packet h ((w.error A j).wave h) (x, p)) :=
  rotDeriv ha (w.smooth h x p) (w.support hh x p) (w.rep hh x p)
    ((ae_add (ae_smul _ (w.rep hh x p)) (ae_sum fun j =>
      ae_smul _ ((w.error A j).rep hh x p))).trans
        (.of_forall fun q => (w.expansion A hh x p q).symm))

variable {ha : Rotational S A} {u y : Wave E}

/-- Packet formula transferred to amplitudes, isolating the main term. -/
private lemma angular_amp (hh : 0 < h) (hw : WeakRotDeriv ha h u y) (x p : E) :
    -(conj (Complex.I * ⟪A x, p⟫_ℝ) * amp h (w.wave h) u (x, p)) =
      amp h (w.wave h) y (x, p) +
      ∑ j, conj (coeff A h x p j) * amp h ((w.error A j).wave h) u (x, p) := by
  have he := hw _ _ (w.rotDeriv_packet ha hh x p)
  simp only [inner_add_left, inner_smul_left, sum_inner] at he
  unfold amp
  rw [neg_eq_iff_add_eq_zero, mul_left_comm, add_left_comm]
  conv_lhs => rhs; rhs; arg 2; ext j; rw [mul_left_comm]
  rw [← Finset.mul_sum, ← mul_add, ← mul_add, he, mul_zero]

/-! ## Estimate -/

private def theta (h : ℝ) (x p : E) := 1 + √h * ‖x‖ + √h * ‖p‖

section
omit [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private lemma one_le (h : ℝ) (x p : E) : 1 ≤ theta h x p :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ √h * ‖x‖)).trans
    (le_add_of_nonneg_right (by positivity))

private lemma le_coeff (A : E →L[ℝ] E) (hh : h ∈ Ioc 0 1) (x p : E) (j) :
    ‖coeff A h x p j‖ ≤ theta h x p * (1 + ‖A‖) := by
  have ht := one_le h x p
  have ht' := zero_le_one.trans ht
  have hle := le_mul_of_one_le_right ht' (le_add_of_nonneg_right (norm_nonneg A))
  have hs := Real.sqrt_nonneg h
  rcases j with i | (i | i)
  · rw [coeff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) hs).trans (le_trans ?_ hle)
    rw [(e).norm_eq_one, mul_one, theta]
    exact le_add_of_nonneg_left (by positivity)
  · rw [coeff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, coord]
    have hi := abs_real_inner_le_norm (e i) (A x)
    rw [(e).norm_eq_one, one_mul] at hi
    refine (mul_le_mul_of_nonneg_left (hi.trans (A.le_opNorm x)) hs).trans ?_
    rw [mul_comm ‖A‖, ← mul_assoc]
    refine mul_le_mul ?_ (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) ht'
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  · rw [coeff, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
    exact (hh.2.trans ht).trans hle

end

private lemma angular_bound (hh : h ∈ Ioc 0 1) (hw : WeakRotDeriv ha h u y) {x p : E} {M : ℝ}
    (hp : theta h x p * M ≤ |⟪A x, p⟫_ℝ|) :
    M * ‖amp h (w.wave h) u (x, p)‖ ≤
      ‖amp h (w.wave h) y (x, p)‖ +
      ∑ j, (1 + ‖A‖) * ‖amp h ((w.error A j).wave h) u (x, p)‖ := by
  have ht := one_le h x p
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ht)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
  have he := congrArg norm (w.angular_amp hh.1 hw x p)
  rw [norm_neg, norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at he
  rw [he, mul_add, Finset.mul_sum]
  refine (norm_add_le ..).trans (add_le_add (le_mul_of_one_le_left (norm_nonneg _) ht)
    ((norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [norm_mul, RCLike.norm_conj, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_coeff A hh x p j) (norm_nonneg _)

private lemma magnitude (hh : 0 < h) (u : X) :
    ∃ v : Wave (E × E), ‖v‖ ≤ ‖w.base‖ * ‖u‖ ∧
      v =ᵐ[volume] fun z => ‖amp h (w.wave h) u z‖ := by
  have hm : MemLp (fun z => (‖amp h (w.wave h) u z‖ : ℂ)) 2 := (memLp_amp hh _ _).norm.ofReal
  refine ⟨_, ?_, hm.coeFn_toLp⟩
  rw [← w.norm_wave h, ← norm_transform h]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hm.coeFn_toLp, transform_ae hh (w.wave h) u] with z hv ht
  rw [hv, ht, Complex.norm_real, norm_norm]

/-- Tail estimate where angular momentum at packet parameters dominates
`theta * M`. Take L² norms in the pointwise bound; each error window
has the same norm for all ℏ. -/
private lemma restricted_bound (hh : h ∈ Ioc 0 1) (hw : WeakRotDeriv ha h u y)
    {s : Set (E × E)} (hs : MeasurableSet s) {M B : ℝ} (hM : 0 ≤ M)
    (hp : ∀ x p, (x, p) ∈ s → theta h x p * M ≤ |⟪A x, p⟫_ℝ|)
    (hu : ‖u‖ ≤ 1) (hy : ‖y‖ ≤ B) :
    M * ‖onSet s (transform h (w.wave h) u)‖ ≤
      ‖w.base‖ * B + ∑ j, (1 + ‖A‖) * ‖(w.error A j).base‖ := by
  obtain ⟨v, hv, hv'⟩ := w.magnitude hh.1 y
  choose g hg hg' using fun j => (w.error A j).magnitude hh.1 u
  let c := 1 + ‖A‖
  let a := onSet s (transform h (w.wave h) u)
  have hc : 0 ≤ c := by unfold c; positivity
  have hle : ‖(M : ℂ) • a‖ ≤ ‖v + ∑ j, (c : ℂ) • g j‖ := by
    have hae : a =ᵐ[volume] s.indicator (amp h (w.wave h) u) :=
      (onSet_ae hs _).trans (transform_ae hh.1 _ _).indicator
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [ae_smul M hae, ae_add hv' (ae_sum fun j => ae_smul c (hg' j))]
      with ⟨x, p⟩ h1 h2
    rw [h1]
    by_cases hx : (x, p) ∈ s
    · rw [indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM, h2]
      refine (w.angular_bound hh hw (hp x p hx)).trans ?_
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    · rw [indicator_of_notMem hx, mul_zero, norm_zero]
      exact norm_nonneg _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM] at hle
  refine hle.trans ((norm_add_le ..).trans (add_le_add
    (hv.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
    ((norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_))))
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    ((hg j).trans (mul_le_of_le_one_right (norm_nonneg _) hu)) hc

end Window

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
private lemma theta_bound (hh : h ∈ Ioc 0 1) {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R)
    {x p : E} (hx : R < ‖x‖) (hp : R < ‖p‖) :
    Window.theta h x p * (δ / 3 * R) ≤ δ * ‖x‖ * ‖p‖ := by
  have hr := zero_le_one.trans hR
  have hs := Real.sqrt_le_one.mpr hh.2
  have hx' := mul_le_mul_of_nonneg_left hp.le (norm_nonneg x)
  have hp' := mul_le_mul_of_nonneg_right hx.le (norm_nonneg p)
  have he : (1 + ‖x‖ + ‖p‖) * R ≤ 3 * ‖x‖ * ‖p‖ := by
    linarith only [hx', hp', le_mul_of_one_le_left hr (hR.trans hx.le)]
  have ht : Window.theta h x p ≤ 1 + ‖x‖ + ‖p‖ :=
    add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hs))
      (mul_le_of_le_one_left (norm_nonneg _) hs)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ht hr).trans he)
    (by positivity)).trans_eq (by vector)

private lemma controlled_angular (ha : Rotational S A) {δ : ℝ} (hδ : 0 < δ) :
    Controlled S (fun R =>
      {z | R < ‖z.1‖ ∧ R < ‖z.2‖ ∧ δ * ‖z.1‖ * ‖z.2‖ < |⟪A z.1, z.2⟫_ℝ|}) := by
  have hs (R : ℝ) : MeasurableSet
      {z : E × E | R < ‖z.1‖ ∧ R < ‖z.2‖ ∧ δ * ‖z.1‖ * ‖z.2‖ < |⟪A z.1, z.2⟫_ℝ|} := by
    simp only [ofPred_and]
    exact ((isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt (by fun_prop) (by fun_prop)))).measurableSet
  refine ⟨hs, fun w b _ => ?_⟩
  obtain ⟨B, hB⟩ := rotDeriv_initial ha b
  have hd : 0 < δ / 3 := by positivity
  refine ⟨(‖w.base‖ * B + ∑ j, (1 + ‖A‖) * ‖(w.error A j).base‖) / (δ / 3), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
  intro t R hR v hv
  obtain ⟨y, hw, hy⟩ := hB h hh t v hv
  rw [le_div_iff₀' hd, ← mul_assoc]
  exact w.restricted_bound hh hw (hs R) (mul_nonneg hd.le (zero_le_one.trans hR))
    (fun _ _ hz => (theta_bound hh hδ hR hz.1 hz.2.1).trans hz.2.2.le)
    ((LinearIsometryEquiv.norm_map ..).trans_le ((norm_localizer ..).trans_eq hv)) hy

end

/-- The pair and angular tail bounds used for the geometry of escaped mass. -/
public theorem geometryBounds (S : System E)
    {ι : Type} {l : Filter ι} {h : ι → ℝ} {ψ : ι → State E}
    {μ : ProbabilityMeasure (E × E)}
    (hh : Tendsto h l (𝓝[>] 0))
    (hμ : Tendsto (fun i => husimi (h i) (ψ i)) l (𝓝 μ))
    (ha : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega) :
    GeometryBounds S l h ψ where
  pair hε _ hδ := (controlled_pair S hδ).tail hh hμ ha hε
  angular hA _ hε _ hδ := (controlled_angular hA hδ).tail hh hμ ha hε

end OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic
