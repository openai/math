module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Volume.Volume
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of coordinates, measure calculation
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral

open MeasureTheory Filter Set
open scoped ENNReal

section Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Y : Type} [TopologicalSpace Y] [T2Space Y]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {I : Type} [Fintype I]
  {s : I → Set E} {φ : I → E → Y} {D : I → E → E →L[ℝ] E}
  (hφ : Function.Bijective (fun z : (i : I) × s i => φ z.1 z.2.val))
  (hs : ∀ i, MeasurableSet (s i)) (hc : ∀ i, ContinuousOn (φ i) (s i))
  [MeasurableSpace Y] [BorelSpace Y]

section
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space Y] [Fintype I] [μ.IsAddHaarMeasure]
include hs hc

private lemma pre (i : I) {t : Set Y} (ht : MeasurableSet t) :
    MeasurableSet (s i ∩ φ i ⁻¹' t) := by
  obtain ⟨u, hu, e⟩ := (hc i).domRestrict.measurable ht
  convert (hs i).inter hu using 1
  ext x
  exact and_congr_right fun hx => (Set.ext_iff.mp e ⟨x, hx⟩).symm

private lemma μmk {w : I → E → ℝ≥0∞} :
    ∃ ν : Measure Y, ∀ t : Set Y, MeasurableSet t →
      ν t = ∑' i, ∫⁻ x in s i ∩ φ i ⁻¹' t, w i x ∂μ := by
  refine ⟨Measure.ofMeasurable (fun t _ => ∑' i, ∫⁻ x in s i ∩ φ i ⁻¹' t, w i x ∂μ)
    (by simp) ?_, fun t ht => Measure.ofMeasurable_apply t ht⟩
  intro f hf hd
  simp_rw [preimage_iUnion, inter_iUnion]
  rw [eq_comm, ENNReal.tsum_comm]
  refine tsum_congr fun i => (lintegral_iUnion (fun j => pre hs hc i (hf j)) ?_ _).symm
  intro j k h
  exact (Disjoint.preimage (φ i) (hd h)).mono inter_subset_right inter_subset_right

end

include hs hc hφ

section

variable {ν : Measure Y}
  (hν : ∀ t, MeasurableSet t →
    ν t = ∑' i, ∫⁻ x in s i ∩ φ i ⁻¹' t, ENNReal.ofReal |(D i x).det| ∂μ)
  {g : E → Y} (cg : Continuous g)
  (hg : ∀ i, ∀ t ⊆ s i, ∀ f : E → E, ContinuousOn f t → EqOn (g ∘ f) (φ i) t →
    ∀ x ∈ t, HasFDerivWithinAt f (D i x) t x)
include hν cg hg

private lemma compact {k : Set E} (hk : IsCompact k) (hi : InjOn g k) :
    ν (g '' k) = μ k := by
  have ht := (hk.image cg).measurableSet
  rw [hν _ ht]
  let u i := s i ∩ φ i ⁻¹' (g '' k)
  choose! f fmem feq using show ∀ i x, x ∈ u i → ∃ y ∈ k, g y = φ i x from fun _ _ h => h.2
  have fc (i) : ContinuousOn (f i) (u i) := by
    let F : u i → k := fun x => ⟨_, fmem i x x.2⟩
    rw [_root_.continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (f := F) ?_
    have := isCompact_iff_compactSpace.mp hk
    apply (cg.continuousOn.domRestrict.isClosedEmbedding hi.injective).isEmbedding.continuous_iff.mpr
    exact ((hc i).mono (t := u i) inter_subset_left).domRestrict.congr fun x => (feq i x x.2).symm
  have hu (i) : MeasurableSet (u i) := pre hs hc i ht
  have hd (i) := hg i _ inter_subset_left _ (fc i) (fun x h => feq i x h)
  have hf (i j : I) (x y : E) (hx : x ∈ u i) (hy : y ∈ u j) (e : f i x = f j y) :
      (⟨i, x, hx.1⟩ : (i : I) × s i) = ⟨j, y, hy.1⟩ :=
    hφ.1 <| (feq i x hx).symm.trans ((congrArg g e).trans (feq j y hy))
  have fi (i) : InjOn (f i) (u i) := fun x hx y hy e =>
    congrArg (fun z => z.2.val) (hf i i x y hx hy e)
  have ker : (⋃ i, f i '' u i) = k := by
    refine subset_antisymm (iUnion_subset fun i =>
      (show MapsTo (f i) (u i) k from fun x => fmem i x).image_subset) ?_
    intro y hy
    obtain ⟨⟨i, x, hx⟩, e⟩ := hφ.2 (g y)
    have hux : x ∈ u i := ⟨hx, y, hy, e.symm⟩
    exact mem_iUnion.mpr ⟨i, x, hux, hi (fmem i x hux) hy ((feq i x hux).trans e)⟩
  refine (tsum_congr (fun i => lintegral_abs_det_fderiv_eq_addHaar_image μ (hu i) (hd i) (fi i))).trans ?_
  rw [← measure_iUnion _ (fun i => measurable_image_of_fderivWithin (hu i) (hd i) (fi i)), ker]
  rintro i j h
  rw [Function.onFun, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact h (congrArg Sigma.fst (hf i j x y hx hy e.symm))

private lemma sigma {k : Set E} (hk : IsSigmaCompact k) (hi : InjOn g k) :
    MeasurableSet (g '' k) ∧ ν (g '' k) = μ k := by
  obtain ⟨l, hl, e⟩ := hk
  have el := iUnion_accumulate.trans e
  rw [← el] at hi ⊢
  rw [image_iUnion]
  have hml : Monotone fun i => g '' accumulate l i :=
    fun _ _ h => image_mono (monotone_accumulate h)
  refine ⟨MeasurableSet.iUnion fun i => ((isCompact_accumulate hl i).image cg).measurableSet, ?_⟩
  rw [hml.measure_iUnion, monotone_accumulate.measure_iUnion]
  exact iSup_congr fun i => compact μ hφ hs hc hν cg hg (isCompact_accumulate hl i)
    (hi.mono (subset_iUnion _ i))

end

/-- Change-of-variables lemma for a space partitioned in two ways:
 * finitely many patches indexed by `i`, parametrized on Borel sets,
   specifying densities |det D|;
 * finitely many patches indexed by `j`, parametrized on one σ-compact
   set, with constant unit density.
Checking the derivative of continuous transitions on overlaps suffices
to prove the masses agree. -/
lemma chart
    {J : Type} [Fintype J] {k : Set E} (hk : IsSigmaCompact k)
    {g : J → E → Y} (cg : ∀ j, Continuous (g j))
    (bg : Function.Bijective (fun z : J × k => g z.1 z.2.val))
    (hg : ∀ j i, ∀ t ⊆ s i, ∀ f : E → E, ContinuousOn f t → EqOn (g j ∘ f) (φ i) t →
      ∀ x ∈ t, HasFDerivWithinAt f (D i x) t x) :
    (∑ i, ∫⁻ x in s i, ENNReal.ofReal |(D i x).det| ∂μ) =
      μ k * Fintype.card J := by
  obtain ⟨ν, hν⟩ := μmk μ hs hc (w := fun i x => ENNReal.ofReal |(D i x).det|)
  have h := hν _ MeasurableSet.univ
  simp only [preimage_univ, inter_univ, tsum_fintype] at h
  rw [← h]
  have hi (j : J) : InjOn (g j) k := by
    intro x hx y hy e
    exact congrArg (fun z : J × k => z.2.val)
      (bg.1 (a₁ := ⟨j, x, hx⟩) (a₂ := ⟨j, y, hy⟩) e)
  have hs' (j : J) := sigma μ hφ hs hc hν (cg j) (hg j) hk (hi j)
  have uu : univ = ⋃ j, g j '' k := by
    symm
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨j, x, hx⟩, rfl⟩ := bg.2 y
    exact mem_iUnion.mpr ⟨j, x, hx, rfl⟩
  rw [uu, measure_iUnion _ (fun j => (hs' j).1), tsum_fintype]
  · simp [(hs' _).2, mul_comm]
  · rintro i j ne
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact ne (congrArg Prod.fst (bg.1 (a₁ := ⟨i, x, hx⟩) (a₂ := ⟨j, y, hy⟩) e.symm))

end Chart

/-! ## Trace-Gram factor -/

open Module Volume
open scoped RealInnerProductSpace ComplexConjugate

variable {F : Type} [RCLike F] {d : ℕ}

def traceForm (F : Type) [RCLike F] (d : ℕ) : LinearMap.BilinForm ℝ (Coord F d) :=
  (traceDot ℝ F d).comp (WithLp.linearEquiv _ ℝ _).toLinearMap (WithLp.linearEquiv _ ℝ _).toLinearMap

lemma traceForm_apply (x y : Coord F d) :
    traceForm F d x y = Algebra.trace ℝ F (∑ i, x i * y i) :=
  traceDot_apply ℝ F d x.ofLp y.ofLp

private lemma trace_re (a : F) :
    Algebra.trace ℝ F a = finrank ℝ F * RCLike.re a := by
  have h : a + RCLike.conjAe a = algebraMap ℝ F (2 * RCLike.re a) := by
    rw [map_mul, map_ofNat]; exact RCLike.add_conj a
  apply_fun Algebra.trace ℝ F at h
  rw [map_add, Algebra.trace_eq_of_algEquiv, Algebra.trace_algebraMap, nsmul_eq_mul] at h
  linarith

private lemma norm_re (a : F) : |Algebra.norm ℝ a| = ‖a‖ ^ finrank ℝ F := by
  have h : a * RCLike.conjAe a = algebraMap ℝ F (‖a‖ ^ 2) := by
    rw [map_pow]; exact RCLike.mul_conj a
  apply_fun Algebra.norm ℝ at h
  rw [map_mul, Algebra.norm_eq_of_algEquiv, Algebra.norm_algebraMap, pow_right_comm] at h
  exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs, sq]; exact h)

lemma det_real (f : Coord F d →ₗ[F] Coord F d) :
    ENNReal.ofReal |LinearMap.det (f.restrictScalars ℝ)| = ‖f.det‖ₑ ^ finrank ℝ F := by
  rw [LinearMap.det_restrictScalars, norm_re, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma traceOrtho (o : OrthonormalBasis ι ℝ (Coord F d)) :
    vol (traceForm F d) o.toBasis = (finrank ℝ F : ℝ) ^ d := by
  let j : Coord F d →ₗ[ℝ] Coord F d :=
    (LinearIsometryEquiv.piLpCongrRight 2 (fun _ => RCLike.conjLIE)).toLinearEquiv.toLinearMap
  have e : LinearMap.BilinForm.toMatrix o.toBasis (traceForm F d) =
      (finrank ℝ F : ℝ) • LinearMap.toMatrix o.toBasis o.toBasis j := by
    ext r s
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.smul_apply, LinearMap.toMatrix_apply,
      o.coe_toBasis_repr_apply, o.repr_apply_apply, real_inner_comm, PiLp.inner_apply,
      traceForm_apply, smul_eq_mul, trace_re, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change RCLike.re (o r i * o s i) = RCLike.re (o r i * conj (conj (o s i)))
    rw [starRingEnd_self_apply]
  have aj : |j.det| = 1 := by
    have jj : j.comp j = LinearMap.id := by
      ext x i; exact starRingEnd_self_apply _
    apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, sq, ← LinearMap.det_comp, jj, LinearMap.det_id, one_pow]
  have c : Fintype.card ι = d * finrank ℝ F := by
    rw [← finrank_eq_card_basis o.toBasis,
      (WithLp.linearEquiv 2 ℝ (Fin d → F)).finrank_eq, finrank_pi_fintype]
    simp
  rw [vol, e, Matrix.det_smul, LinearMap.det_toMatrix, abs_mul, aj, mul_one, c,
    abs_of_nonneg (by positivity), pow_mul]
  have h := RCLike.finrank_le_two F
  have hp : 0 < finrank ℝ F := finrank_pos
  interval_cases finrank ℝ F
  · simp
  · rw [Real.sqrt_sq (by positivity)]

lemma traceVol [MeasurableSpace F] [BorelSpace F] (b : Basis ι ℝ (Coord F d)) :
    0 < vol (traceForm F d) b ∧
    ENNReal.ofReal (vol (traceForm F d) b) =
      (finrank ℝ F : ℝ≥0∞) ^ d * volume (ZSpan.fundamentalDomain b) := by
  have h : ENNReal.ofReal (vol (traceForm F d) b) =
      (finrank ℝ F : ℝ≥0∞) ^ d * volume (ZSpan.fundamentalDomain b) := by
    let p := stdOrthonormalBasis ℝ (Coord F d)
    let o := p.reindex (p.toBasis.indexEquiv b)
    have e : volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
      rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _)]
      exact o.volume_parallelepiped
    rw [vol_eq _ o.toBasis b, traceOrtho, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      ZSpan.measure_fundamentalDomain b _ o.toBasis, e, mul_one]
  refine ⟨ENNReal.ofReal_pos.mp ?_, h⟩
  rw [h]
  have hp : 0 < finrank ℝ F := finrank_pos
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by positivity) (ZSpan.measure_fundamentalDomain_ne_zero b))

/-! ## Fundamental domain -/

omit [DecidableEq ι]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma domainSigma [FiniteDimensional ℝ E] (b : Basis ι ℝ E) :
    IsSigmaCompact (ZSpan.fundamentalDomain b) := by
  have h : IsLocallyClosed (ZSpan.fundamentalDomain b) := by
    rw [show ZSpan.fundamentalDomain b =
        (⋂ i, {x | 0 ≤ b.coord i x}) ∩ (⋂ i, {x | b.coord i x < 1}) by
      ext x; simp only [mem_inter_iff, mem_iInter, _root_.Set.mem_ofPred, ← forall_and]; rfl]
    apply IsLocallyClosed.inter
    · exact (isClosed_iInter (fun i => isClosed_le continuous_const
        (b.coord i).continuous_of_finiteDimensional)).isLocallyClosed
    · exact (isOpen_iInter_of_finite (fun i => isOpen_lt (b.coord i).continuous_of_finiteDimensional
        continuous_const)).isLocallyClosed
  have := h.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

lemma partition {Y : Type} [AddCommGroup Y]
    (e : E →+ Y) (b : Basis ι ℝ E)
    (ker : ∀ x, e x = 0 ↔ x ∈ Submodule.span ℤ (range b)) :
    Function.Bijective (fun z : (Y ⧸ e.range) × ZSpan.fundamentalDomain b =>
      z.1.out + e z.2.val) := by
  let π := QuotientAddGroup.mk' e.range
  have p (q : Y ⧸ e.range) (x : E) : π (q.out + e x) = q := by
    have px : π (e x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
    rw [map_add, px, add_zero]
    exact Quotient.out_eq _
  constructor
  · rintro ⟨q, x, hx⟩ ⟨r, y, hy⟩ (h : q.out + e x = r.out + e y)
    obtain rfl : q = r := (p q x).symm.trans ((congrArg π h).trans (p r y))
    let z : Submodule.span ℤ (range b) := ⟨x - y, (ker _).mp (by
      rw [map_sub, add_left_cancel h, sub_self])⟩
    have : z = 0 :=
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain b y).unique
        (show x - y + y ∈ _ by rwa [sub_add_cancel])
        (show 0 + y ∈ _ by rwa [zero_add])
    obtain rfl : x = y := sub_eq_zero.mp (congrArg Subtype.val this)
    rfl
  · intro y
    obtain ⟨x, hx⟩ : y - (π y).out ∈ e.range :=
      QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (π y)).symm
    obtain ⟨z, hz⟩ := (ZSpan.exist_unique_vadd_mem_fundamentalDomain b x).exists
    refine ⟨⟨π y, _, hz⟩, ?_⟩
    change (π y).out + e (z.val + x) = y
    rw [map_add, (ker _).mpr z.2, zero_add, hx, add_sub_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral
