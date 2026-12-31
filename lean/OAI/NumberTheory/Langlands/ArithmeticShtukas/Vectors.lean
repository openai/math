module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cusp
public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
public import OAI.NumberTheory.Langlands.AutoApprox
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AutLevel
import OAI.NumberTheory.Langlands.RealizationBasic
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.VecHeight

/-!
# Smooth cusp vectors provide basic data

Translate between normalized vectors and automorphic realizations.
Realization gives vanishing at infinity, and lets us test both level
and Hecke eigenvalue on a smooth vector (then on its projections to
local factors).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.MeasureTheory _root_.Filter Topology MGL
open scoped InnerProductSpace ComplexConjugate

section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]

local notation "G" => MGL n (Adele F)

variable (π : UCusp F n)

lemma volume_pos [HasFiniteVolume] :
    0 < (spaceMeasure n F).real Set.univ :=
  ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top _ _)

lemma corr_one {Φ : AutoSpace n F → ℂ} (h : Continuous Φ) :
    (∫ d, conj (Φ d) * Φ d ∂markMeasure n F) =
      ((spaceMeasure n F).real Set.univ : ℂ)⁻¹ * l2Corr (Φ ∘ toAuto) 1 := by
  rw [markMeasure,integral_smul_measure,l2Corr,ENNReal.toReal_inv,Complex.real_smul,
    spaceMeasure, integral_map measurable_toAuto.aemeasurable]
  · simp only [Measure.real, mul_one,Function.comp_apply, Complex.ofReal_inv]
  · exact (h.star.mul h).aestronglyMeasurable

omit [NeZero n] in
lemma descends (hc : π.Centered) (r : CuspRealization π.rep) (u : π.rep.ASmooth) :
    ∃ Φ : AutoSpace n F → ℂ, Continuous Φ ∧ Φ ∘ toAuto = r.form u := by
  choose g hg using (toAuto_surjective (n := n) (F := F))
  let Φ := r.form u ∘ g
  have h : Φ ∘ toAuto = r.form u := by
    funext x
    obtain ⟨γ,t,e⟩ := toAuto_eq.mp (hg (toAuto x))
    simp only [Φ,Function.comp_apply]
    rw [← e,mul_assoc,r.rational,r.split_inv hc]
  exact ⟨_,isOpenQuotientMap_toAuto.isQuotientMap.continuous_iff.mpr
    (h.symm ▸ r.continuous u), h⟩


lemma vector [HaveAutoApprox] [HaveCuspRealization] [HasFiniteVolume]
    (hc : π.Centered) : ∃ Φ, IsVector π Φ := by
  let m := (spaceMeasure n F).real Set.univ
  have hp : 0 < m := volume_pos
  obtain ⟨w,hw⟩ := π.rep.denseRange_aVal.exists_mem_open
    (isOpen_ne_fun continuous_id continuous_const) (exists_ne 0)
  let u := ((Real.sqrt m / ‖π.rep.aVal w‖ : ℝ) : ℂ) • w
  have nu : ‖π.rep.aVal u‖ = Real.sqrt m := by
    change π.rep.aVal w ≠ 0 at hw
    unfold u
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
  obtain ⟨r⟩ := π.exists_realization
  obtain ⟨Φ,hΦ,e⟩ := descends π hc r u
  have corr g : l2Corr (Φ ∘ toAuto) g =
      ⟪π.rep.aVal u, π.rep.ρ g (π.rep.aVal u)⟫_ℂ := by
    rw [e,← π.rep.aVal_aρ,r.inner]
    simp_rw [l2Corr,r.form_mul]
  refine ⟨Φ,hΦ,show IsCuspidal (Φ ∘ toAuto) from e.symm ▸ r.cusp u,?_,u,corr⟩
  rw [corr_one hΦ,corr,map_one]
  change (m : ℂ)⁻¹ * ⟪_,π.rep.aVal u⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K,nu, ← RCLike.ofReal_pow, Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ (by exact_mod_cast hp.ne')

variable {π} {Φ : AutoSpace n F → ℂ}

lemma realize [HaveCuspRealization] (h : IsVector π Φ) :
    ∃ (r : CuspRealization π.rep), ∃ u, π.rep.aVal u ≠ 0 ∧ r.form u = Φ ∘ toAuto := by
  obtain ⟨u,he⟩ := h.coeff
  let f := Φ ∘ toAuto
  have hn : l2Corr f 1 ≠ 0 := by
    intro e
    have hm := h.norm
    change l2Corr (Φ ∘ toAuto) 1 = 0 at e
    rw [corr_one h.continuous,e,mul_zero] at hm
    exact zero_ne_one hm
  have hx : π.rep.aVal u ≠ 0 := fun e => hn ((he 1).trans (by rw [e,inner_zero_left]))
  have hf := h.continuous.comp continuous_toAuto
  have ha : IsAutoL2 f := by
    refine ⟨hf,fun _ _ => congrArg Φ (toAuto_rat_mul ..),
      fun _ _ => congrArg Φ (toAuto_split_mul ..),
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr ?_⟩
    have hi : Integrable (fun x => conj (f x) * f (x * 1)) (autoMeasure n F) :=
      by_contra fun g => hn (integral_undef g)
    simpa [f,pow_two] using hi.norm
  obtain ⟨r,hr⟩ := HaveCuspRealization.realize_witness π ha h.cusp u
    (fun e => hx (by rw [e,map_zero])) he
  exact ⟨r,u,hx,hr⟩

variable {r : CuspRealization π.rep} {u : π.rep.ASmooth} (e : r.form u = Φ ∘ toAuto)
include e

lemma vanishes [CuspDecay] : Tendsto Φ (cocompact _) (𝓝 0) := by
  obtain ⟨m,hm,hu⟩ := π.rep.exists_level u
  obtain ⟨d,C,_,h⟩ := CuspDecay.rapid r.toAutoRealization π.unitary r.cusp 1 hm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let c := C * π.rep.aSemi d u
  filter_upwards [((isCompact_height_le (F := F) (n := n) (c/ε+1)).image
    continuous_toAuto).compl_mem_cocompact] with x hx
  obtain ⟨g,rfl⟩ := toAuto_surjective x
  rw [dist_zero_right, ← show r.form u g = Φ (toAuto g) from congrFun e g]
  by_contra! hb
  have low : qheight (centered g) < c/ε+1 := by
    refine lt_of_le_of_lt ((le_div_iff₀' hε).mpr
      ((mul_le_mul_of_nonneg_right hb (qheight_pos _).le).trans ?_)) (lt_add_one _)
    simpa only [pow_one] using h u hu g
  obtain ⟨γ,hγ⟩ := exists_lt_of_ciInf_lt low
  exact hx ⟨_,hγ.le, by rw [toAuto_rat_mul, centered_apply,toAuto_split_mul]⟩

omit [NeZero n]
lemma level_iff (b : ℕ) : AtLevel Φ b ↔ u ∈ π.rep.aLevel b := by
  constructor
  · intro h
    refine (π.rep.mem_aLevel_iff).mpr fun k hk => r.form_injective ?_
    funext g
    rw [← r.form_mul,e,Function.comp_apply,toAuto_mul]
    exact h _ ((levelK _ _ _).inv_mem hk)
  · intro h d k hk
    obtain ⟨g,rfl⟩ := toAuto_surjective d
    have eq := r.level h g _ ((levelK _ _ _).inv_mem hk)
    rwa [e,Function.comp_apply,toAuto_mul,inv_inv] at eq

lemma fixed {b} (hl : AtLevel Φ b) (v : FinPlace F) (hv : ¬ v.p.val ∣ b)
    (k : MGL n v.Comp) (hk : k ∈ maxK n v.Comp) :
    π.rep.ρ (single v.toPlace k) (π.rep.aVal u) = π.rep.aVal u := by
  refine π.rep.mem_aLevel.mp ((level_iff e b).mp hl) _ ?_
  -- As in Plaque.Cal.level_at.
  have norm := norm_natCast_one_of_coprime v.Comp
    (v.norm_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)))
    (v.p.property.coprime_iff_not_dvd.mpr hv)
  rw [← levelAt_one_finite] at hk
  rw [single_mem_levelK,mem_levelAt,norm]
  rwa [mem_levelAt,Nat.cast_one,norm_one] at hk

variable [HasFlath] (hu : π.rep.aVal u ≠ 0) {b} (hl : AtLevel Φ b)
include hu hl

lemma spherical (v : FinPlace F) (hv : ¬ v.p.val ∣ b) :
    (π.loc v).Spherical :=
  (π.base.fixed_loc_ne_bot_iff v _).mpr fun h => hu (h.le (fixed e hl v hv))

variable [Satake.Law]

lemma eigen (v : FinPlace F) (hv : ¬ v.p.val ∣ b)
    (j : ℕ) (hj : j ≤ n) :
    ∑ c : Satake.Cell n v.Comp j, π.rep.aρ (single v.toPlace c.rep) u
      = Satake.eigen n v.Comp (π.satake v) j • u := by
  apply π.rep.aVal_injective
  simp only [map_sum, HilbRep.aVal_aρ,map_smul]
  apply sub_eq_zero.mp
  by_contra h
  obtain ⟨L,hL,ne⟩ := π.base.exists_loc_intertwiner v h
  rw [map_sub, map_sum, map_smul,Ne,sub_eq_zero] at ne
  apply ne
  refine (Finset.sum_congr rfl (fun _ _ => hL ..)).trans
    ((spherical e hu hl v hv).laws.hasSatake.hecke j hj ?_)
  intro k hk
  exact (hL _ _).symm.trans (congrArg L (fixed e hl v hv k hk))

lemma hecke (v : FinPlace F) (hv : ¬ v.p.val ∣ b) (j : ℕ) (hj : j ≤ n)
    (d : AutoSpace n F) :
    ∑ c : Satake.Cell n v.Comp j, Φ ((single v.toPlace c.rep)⁻¹ • d)
      = Satake.eigen n v.Comp (π.satake v) j * Φ d := by
  obtain ⟨g,rfl⟩ := toAuto_surjective d
  have h := congrFun (congrArg r.form (eigen e hu hl v hv j hj)) g
  rw [map_sum, map_smul, Finset.sum_apply] at h
  simp_rw [← r.form_mul,e,Function.comp_apply,toAuto_mul] at h
  exact h

end

public theorem haveVectors [HasFiniteVolume] [HaveAutoApprox] [HaveCuspRealization]
    [CuspDecay] [HasFlath] [Satake.Law] : HaveVectors where
  exists_vector π := vector π
  exists_level π _ _ h := by
    obtain ⟨_,u,_,e⟩ := realize h
    obtain ⟨b,hb,hl⟩ := π.rep.exists_level u
    exact ⟨b,hb,(level_iff e b).mpr hl⟩
  basic π _ Φ h _ _ hl := by
    obtain ⟨_,_,hu,e⟩ := realize h
    exact ⟨⟨Φ,π.satake,h.continuous,vanishes e,hl,h.norm,
      fun hv => (spherical e hu hl _ hv).laws.card,
      fun hv => (spherical e hu hl _ hv).laws.zero_notMem,
      fun hv => (spherical e hu hl _ hv).laws.unitary,
      fun hv => hecke e hu hl _ hv⟩, rfl,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
