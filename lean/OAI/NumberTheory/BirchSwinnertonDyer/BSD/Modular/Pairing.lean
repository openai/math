module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coset
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
Petersson integration with an orbit-partition weight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane CongruenceSubgroup Filter
open scoped ModularForm MatrixGroups Manifold Topology
open Auto
local notation "𝟚" => (2 : ℤ)
namespace Hecke
open MeasureTheory
open scoped ComplexConjugate ENNReal

section volume

open ModularGroup (fd)

private theorem vol_fd : volume fd < ⊤ := by
  have t : IntegrableOn (fun x : ℝ => x⁻¹^2) (Set.Ioi (1/2)) volume := by
    simpa only [Real.rpow_intCast,zpow_neg,zpow_ofNat,inv_pow] using
      (integrableOn_Ioi_rpow_of_lt (a := ((-2:ℤ):ℝ)) (c := 1/2) (by norm_num) (by norm_num))
  have p : IntegrableOn (fun x : ℝ × ℝ => x.2⁻¹^2)
      (Set.Icc (-(1/2)) (1/2) ×ˢ Set.Ioi (1/2)) volume := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact t.integrable.comp_snd _
  have h : IntegrableOn (fun z : ℂ => z.im⁻¹^2) (UpperHalfPlane.coe '' fd) volume := by
    have e := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mpr p
    apply e.mono_set
    rintro _ ⟨z,hz,rfl⟩
    have hi : 1/2 < z.im := by
      nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
    exact ⟨abs_le.mp hz.2,hi⟩
  rw [volume_eq_lintegral]
  simpa [HasFiniteIntegral,enorm_eq_nnnorm] using h.integrable.hasFiniteIntegral

theorem vol_pos : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  constructor
  intro s hs hn
  have h := isOpenEmbedding_coe.isOpenMap _ hs
  rw [volume_eq_lintegral,← pos_iff_ne_zero,lintegral_pos_iff_support (by fun_prop),
    Measure.restrict_apply' h.measurableSet,
    Set.inter_eq_self_of_subset_right]
  · exact h.measure_pos volume (hn.image _)
  · rintro _ ⟨z,-,rfl⟩
    simp [Function.mem_support,z.im_ne_zero]

private theorem few_fd (z : ℍ) : Set.Finite {γ : SL(2,ℤ) | γ • z ∈ fd} := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_max_im z
  let j (γ : SL(2,ℤ)) : 𝒮ℒ := ⟨γ.mapGL ℝ,γ,rfl⟩
  have t := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ)
    (isCompact_singleton (x := z))
    (ModularGroup.isCompact_truncatedFundamentalDomain (g • z).im)
  refine Set.Finite.of_injOn (f := j) ?_ ?_ t
  · intro γ h
    exact ⟨γ • z,⟨z,rfl,rfl⟩,h,hg γ⟩
  · intro _ _ _ _ e
    exact Matrix.SpecialLinearGroup.mapGL_injective (congrArg Subtype.val e)


theorem measure_sl (γ : SL(2,ℤ)) : MeasurePreserving (fun z : ℍ => γ • z) volume volume :=
  measurePreserving_smul (γ.mapGL ℝ) _

private theorem region (Γ : Subgroup SL(2,ℤ)) [Γ.FiniteIndex] :
    ∃ s : Set ℍ, MeasurableSet s ∧ volume s < ⊤ ∧ ∀ z : ℍ,
      (∃ γ : Γ, γ • z ∈ s) ∧ Set.Finite {γ : Γ | γ • z ∈ s} := by
  let u (q : SL(2,ℤ) ⧸ Γ) := (fun z : ℍ => q.out • z) ⁻¹' fd
  have hm := ModularGroup.isClosed_fd.measurableSet
  refine ⟨⋃ q, u q,MeasurableSet.iUnion
    (fun q => (measure_sl q.out).measurable hm), ?_, fun z => ⟨?_,?_⟩⟩
  · let := Fintype.ofFinite (SL(2,ℤ) ⧸ Γ)
    refine lt_of_le_of_lt (measure_iUnion_le u) ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun q _ => ?_
    rw [show volume (u q) = _ from (measure_sl q.out).measure_preimage hm.nullMeasurableSet]
    exact vol_fd
  · obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
    let q : SL(2,ℤ) ⧸ Γ := g
    have h : q.out⁻¹ * g ∈ Γ := QuotientGroup.eq.mp q.out_eq
    refine ⟨⟨_,h⟩,Set.mem_iUnion.mpr ⟨q,?_⟩⟩
    change q.out • (q.out⁻¹*g) • z ∈ fd
    rwa [← mul_smul,mul_inv_cancel_left]

  · change Set.Finite ((fun γ : Γ => γ • z) ⁻¹' _)
    rw [Set.preimage_iUnion]
    refine Set.finite_iUnion fun q =>
      Set.Finite.of_injOn (f := fun γ => q.out * γ.val) ?_
        (fun _ _ _ _ e => Subtype.ext (mul_left_cancel e)) (few_fd z)
    intro γ h
    change (q.out * γ.val) • z ∈ fd
    rw [mul_smul]
    exact h

end volume


theorem countable_sl : Countable SL(2,ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Subtype.val_injective.countable

attribute [local instance] countable_sl

structure Weight (Γ : Subgroup SL(2,ℤ)) where
  w : ℍ → ℝ
  measurable : Measurable w
  nonneg : ∀ z, 0 ≤ w z
  integrable : Integrable w volume
  partition : ∀ z : ℍ, HasSum (fun γ : Γ => w (γ • z)) 1

theorem weight_exists (Γ : Subgroup SL(2,ℤ)) [Γ.FiniteIndex] : Nonempty (Weight Γ) := by
  obtain ⟨s,sm,sv,sh⟩ := region Γ
  let a := s.indicator (fun _ => (1:ℝ))
  have hm : Measurable a := measurable_const.indicator sm
  have hi : Integrable a volume := (integrableOn_const sv.ne).integrable_indicator sm
  have ha (z) : 0 ≤ a z := Set.indicator_nonneg (fun _ _ => zero_le_one) z
  let n (z : ℍ) := ∑' γ : Γ, a (γ • z)
  have sum (z) : Summable (fun γ : Γ => a (γ • z)) :=
    summable_of_hasFiniteSupport ((sh z).2.subset fun γ h =>
      by_contra fun h' => h (Set.indicator_of_notMem (show γ • z ∉ s from h') _))
  have h1 (z) : 1 ≤ n z := by
    obtain ⟨γ,hγ⟩ := (sh z).1
    exact le_trans (by simp [a,hγ]) ((sum z).le_tsum γ fun _ _ => ha _)

  have hn (z) : 0 < n z := zero_lt_one.trans_le (h1 z)
  have hw : Measurable (fun z => a z / n z) :=
    hm.div (Measurable.tsum fun γ => hm.comp (measure_sl γ.val).measurable)
  have hp (z) := div_nonneg (ha z) (hn z).le
  refine ⟨⟨_,hw,hp,hi.mono_nonneg hw.aestronglyMeasurable (Eventually.of_forall hp)
    (Eventually.of_forall fun z => div_le_self (ha z) (h1 z)), ?_⟩⟩
  intro z
  have hinv (γ : Γ) : n (γ • z) = n z := by
    simp only [n,← mul_smul]
    exact (Equiv.mulRight γ).tsum_eq (fun δ => a (δ • z))
  simp_rw [hinv]
  rw [← div_self (hn z).ne']
  exact (sum z).hasSum.div_const _

namespace Weight

variable {Γ : Subgroup SL(2,ℤ)} (W : Weight Γ) {f g h : ℍ → ℂ}

def prod (f g : ℍ → ℂ) (z : ℍ) : ℂ := W.w z * petersson 2 f g z
def pair (f g : ℍ → ℂ) : ℂ := ∫ z, W.prod f g z

structure Decays (f : ℍ → ℂ) : Prop where
  cont : Continuous f
  bound : ∃ C, ∀ z, ‖f z‖ * z.im ≤ C

theorem decays [Γ.FiniteIndex] (hf : IsCuspForm Γ 2 f) : Decays f :=
  ⟨hf.controlled.holo.continuous,hf.bound_two⟩

theorem decays_slash [Γ.FiniteIndex] (hf : IsCuspForm Γ 2 f) (r : GQ) :
    Decays (f ∣[𝟚] r) := by
  refine ⟨(hf.controlled.slashQ _ _).holo.continuous,?_⟩
  obtain ⟨C,h⟩ := hf.bound_two
  refine ⟨C,fun z => le_of_eq_of_le ?_ (h (r.real • z))⟩
  rw [GQ.slash_def,ModularForm.slash_apply,norm_mul,norm_mul,norm_σ,
    im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
  simp [zpow_ofNat]
  ring

theorem int (hf : Decays f) (hg : Decays g) : Integrable (W.prod f g) volume := by
  have hm := (petersson_continuous 2 hf.cont hg.cont).measurable
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  refine (W.integrable.mul_const (a*b)).mono'
    ((Complex.measurable_ofReal.comp W.measurable).mul hm).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [prod,norm_mul,Complex.norm_real,Real.norm_of_nonneg (W.nonneg z)]
  refine mul_le_mul_of_nonneg_left ?_ (W.nonneg z)
  rw [petersson,norm_mul,norm_mul,Complex.norm_conj,norm_zpow,Complex.norm_real,
    Real.norm_of_nonneg z.im_pos.le,zpow_ofNat,sq,mul_mul_mul_comm]
  have := z.im_pos
  exact mul_le_mul (ha z) (hb z) (by positivity) (le_trans (by positivity) (ha z))

theorem symm (f g) : conj (W.pair f g) = W.pair g f := by
  unfold pair prod
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_ofReal,petersson_symm 2 f g]

theorem smul (f g) (c : ℂ) : W.pair f (c • g) = c * W.pair f g := by
  rw [pair,pair,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [prod,petersson,Pi.smul_apply,smul_eq_mul]
  ring

theorem smul_left (f g) (c : ℂ) : W.pair (c • f) g = conj c * W.pair f g := by
  rw [← W.symm g, W.smul,map_mul,W.symm]

theorem sub (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    W.pair f (g-h) = W.pair f g - W.pair f h := by
  unfold pair
  rw [← integral_sub (W.int hf hg) (W.int hf hh)]
  simp [prod,petersson,mul_sub,sub_mul]

theorem sum_left {ι : Type*} [Fintype ι] (F : ι → ℍ → ℂ) (hF : ∀ i, Decays (F i))
    (hg : Decays g) :
    W.pair (∑ i, F i) g = ∑ i, W.pair (F i) g := by
  unfold pair
  rw [← integral_finsetSum _ (fun i _ => W.int (hF i) hg)]
  simp [prod,petersson,Finset.mul_sum,Finset.sum_mul]

theorem definite [Γ.FiniteIndex] (hf : IsCuspForm Γ 2 f) (h0 : W.pair f f = 0) :
    f = 0 := by
  have e (z) : (W.prod f f z).re = W.w z * (‖f z‖^2 * z.im^2) := by
    rw [prod,petersson,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      zpow_ofNat,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hi := W.int (decays hf) (decays hf)
  have hz : ∀ᵐ z ∂volume, (W.prod f f z).re = 0 := by
    refine (integral_eq_zero_iff_of_nonneg ?_ hi.re).mp ?_
    · intro z
      change 0 ≤ (W.prod f f z).re
      rw [e]; have := W.nonneg z; positivity
    · rw [integral_re hi,← pair,h0]; rfl
  have := vol_pos
  apply ((decays hf).cont.ae_eq_iff_eq volume continuous_const).mp
  filter_upwards [ae_all_iff.mpr fun γ : Γ =>
    (measure_sl γ.val).quasiMeasurePreserving.ae hz] with z hz
  obtain ⟨γ,hγ⟩ : ∃ γ : Γ, W.w (γ • z) ≠ 0 := by
    by_contra! h
    have := (W.partition z).tsum_eq
    simp [h] at this
  have hu := hz γ
  rw [e] at hu
  have h : f (γ.val • z) = 0 := by
    simpa [im_ne_zero] using (mul_eq_zero.mp hu).resolve_left hγ
  rw [← hf.invariant γ.val γ.property, ModularForm.SL_slash_apply,h,zero_mul]
  rfl

private theorem insert {F : ℍ → ℂ} (hi : Integrable F volume)
    {u : ℍ → ℍ} (hu : Measurable u) :
    HasSum (fun γ : Γ => ∫ z, W.w (γ • u z) * F z) (∫ z, F z) := by
  let b (γ : Γ) z := W.w (γ • u z) * ‖F z‖
  have hb (z) : HasSum (fun γ => b γ z) ‖F z‖ := by
    simpa using (W.partition (u z)).mul_right ‖F z‖
  refine hasSum_integral_of_dominated_convergence b ?_ ?_
    (Eventually.of_forall fun z => (hb z).summable) ?_ ?_
  · intro γ
    exact (Complex.measurable_ofReal.comp
      (W.measurable.comp ((measure_sl γ.val).measurable.comp hu))).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
  · exact fun γ => Eventually.of_forall fun z => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (W.nonneg _)]
  · rw [funext fun z => (hb z).tsum_eq]
    exact hi.norm
  · exact Eventually.of_forall fun z => by
      simpa using ((W.partition (u z)).map Complex.ofRealHom Complex.continuous_ofReal).mul_right (F z)

private def tile (f g : ℍ → ℂ) (r : GQ) : ℂ :=
  ∫ z, W.w (r.real • z) * W.prod (f ∣[𝟚] r) g z

private theorem tile_coset [Γ.FiniteIndex]
    (hf : IsCuspForm Γ 2 f) (hg : IsCuspForm Γ 2 g) (r : GQ) :
    HasSum (fun γ : Γ => W.tile f g (GQ.int γ.val * r)) (W.pair (f ∣[𝟚] r) g) := by
  refine (W.insert (W.int (decays_slash hf r) (decays hg))
    (measurePreserving_smul r.real volume).measurable).congr_fun fun γ => ?_
  simp only [tile,map_mul,GQ.real_int,mul_smul,SlashAction.slash_mul,GQ.slash_int,
    hf.invariant _ γ.property]
  rfl

private theorem tile_flip (f g) (r : GQ) (c : ℚˣ) :
    W.tile f g r = conj (W.tile g f (GQ.scalar c * r⁻¹)) := by
  rw [tile,tile,← integral_conj, ← integral_smul_eq_self _ (g := r⁻¹.real)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [prod,map_mul,mul_smul,GQ.smul_scalar,SlashAction.slash_mul,GQ.slash_scalar,
    sub_self,zpow_zero,one_smul,map_mul,Complex.conj_ofReal,map_inv,smul_inv_smul]

  rw [← petersson_symm]
  rw [mul_left_comm]
  have h := petersson_slash 2 (f ∣[𝟚] r) g r⁻¹.real z
  rw [GQ.sigma_real,← GQ.slash_def,← GQ.slash_def, ← SlashAction.slash_mul,
    mul_inv_cancel,SlashAction.slash_one,sub_self,zpow_zero,one_mul,map_inv] at h
  rw [h]

private theorem sums {ι τ : Type} [Fintype ι] {a : ι × τ → ℂ} {b : ι → ℂ}
    (h : ∀ i, HasSum (fun j => a (i,j)) (b i)) : HasSum a (∑ i, b i) := by
  have hs : Summable a := summable_norm_iff.mp
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (h i).summable.norm,(hasSum_fintype _).summable⟩)
  rw [← (hs.hasSum.prod_fiberwise h).unique (hasSum_fintype b)]
  exact hs.hasSum

open Delta

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]

private theorem unfold_T (W : Weight (Gamma0 N)) (hc : N.Coprime ℓ)
    (hf : IsCuspForm (Gamma0 N) 2 f) (hg : IsCuspForm (Gamma0 N) 2 g) :
    HasSum (fun A : {A : Delta ℓ // Borel N A} => W.tile f g (rat A.val))
      (W.pair (T ℓ f) g) := by
  rw [T_sum,W.sum_left _ (fun _ => decays_slash hf _) (decays hg)]
  refine (borelEquiv hc).hasSum_iff.mp (sums fun i => ?_)
  refine (W.tile_coset hf hg _).congr_fun fun γ => ?_
  change W.tile f g (rat (γ.val • rep i)) = _
  rw [rat_smul]

theorem adjoint (W : Weight (Gamma0 N)) (hc : N.Coprime ℓ)
    (hf : IsCuspForm (Gamma0 N) 2 f) (hg : IsCuspForm (Gamma0 N) 2 g) :
    W.pair (T ℓ f) g = W.pair f (T ℓ g) := by
  rw [← W.symm (T ℓ g)]
  apply (W.unfold_T hc hf hg).unique
  refine ((adjEquiv N ℓ).hasSum_iff.mpr
    ((W.unfold_T hc hg hf).map (starRingEnd ℂ) Complex.continuous_conj)).congr_fun fun A => ?_
  change _ = conj (W.tile g f (rat (adj A.val)))
  rw [rat_adj]
  exact W.tile_flip ..

end Weight

open Weight

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {f : ℍ → ℂ} {c : ℂ}

theorem eigen_real (hc : N.Coprime ℓ) (hf : IsCuspForm (Gamma0 N) 2 f)
    (hne : f ≠ 0) (he : T ℓ f = c • f) : conj c = c := by
  obtain ⟨W⟩ := weight_exists (Gamma0 N)
  have h := W.adjoint hc hf hf
  rw [he,W.smul_left,W.smul] at h
  exact mul_right_cancel₀ (fun h => hne (W.definite hf h)) h

theorem semisimple (hc : N.Coprime ℓ) (hf : IsCuspForm (Gamma0 N) 2 f)
    (he : T ℓ (T ℓ f - c • f) = c • (T ℓ f - c • f)) :
    T ℓ f = c • f := by
  let g := T ℓ f - c • f
  have hg : IsCuspForm (Gamma0 N) 2 g := (cusp_T hf hc).sub (hf.smul _)
  change T ℓ g = c • g at he
  apply sub_eq_zero.mp
  by_contra h
  have r := eigen_real hc hg h he
  obtain ⟨W⟩ := weight_exists (Gamma0 N)
  apply h
  refine W.definite hg ?_
  change W.pair g (T ℓ f - c • f) = 0
  rw [W.sub (decays hg) (decays (cusp_T hf hc)) (decays (hf.smul _)),
    ← W.adjoint hc hg hf,he,W.smul_left,W.smul,r,sub_self]

end Hecke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
