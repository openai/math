module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.Variation
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Profiles of bounded variation

`Profile.BV` refers to bounded variation in each balanced (signal) slice.
Equivalent to a uniform bound by finite level. For compact profiles, also
equivalent to bounded variation of the raw (profile) slices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P1 Set

variable {F : Level} {p q : Profile} {C D : ℝ}

/-- `C` bounds variation in balanced units on each color. -/
def HasVariation (p : Profile) (C : ℝ) : Prop :=
  ∀ g, VariationBound (fun t ↦ p.bal ⟨t, g⟩) univ C

lemma BV.balDown (hp : p.BV) (F : Level) (g : F.G) :
    BoundedVariationOn (fun t ↦ p.balDown F ⟨t, g⟩) univ :=
  hp (F.surjective_res g).choose

lemma AtLevel.bv_iff (hp : p.AtLevel F) :
    p.BV ↔ ∀ g, BoundedVariationOn (fun t ↦ p.balDown F ⟨t, g⟩) univ := by
  refine ⟨(·.balDown F), fun h g ↦ ?_⟩
  simp_rw [← hp.balDown_resTime]
  exact h (F.res g)

lemma HasVariation.balDown (hp : p.HasVariation C) (F : Level) (g : F.G) :
    VariationBound (fun t ↦ p.balDown F ⟨t, g⟩) univ C :=
  hp (F.surjective_res g).choose

lemma AtLevel.hasVariation_iff (hp : p.AtLevel F) :
    p.HasVariation C ↔ ∀ g, VariationBound (fun t ↦ p.balDown F ⟨t, g⟩) univ C := by
  refine ⟨(·.balDown F), fun h g ↦ ?_⟩
  simp_rw [← hp.balDown_resTime]
  exact h (F.res g)

lemma HasVariation.bv (hp : p.HasVariation C) : p.BV := fun g ↦ (hp g).bv

lemma HasVariation.nonneg (hp : p.HasVariation C) : 0 ≤ C := (hp 1).nonneg

lemma HasVariation.abs_bal_le (hp : p.HasVariation C) (z) : |p.bal z| ≤ C :=
  (hp z.g).norm_le_of_integrable (p.integrable_bal_slice z.g) z.t

lemma BV.exists_hasVariation (hp : p.BV) : ∃ C, p.HasVariation C := by
  obtain ⟨F, hF⟩ := p.level
  choose c hc using fun g ↦ (hp.balDown F g).exists_variationBound
  obtain ⟨C, hC⟩ := (finite_range c).bddAbove
  exact ⟨C, hF.hasVariation_iff.mpr (fun g ↦ (hc g).mono (hC (mem_range_self g)))⟩

/-! ## Algebra -/

namespace HasVariation

lemma mono (hp : p.HasVariation C) (h : C ≤ D) : p.HasVariation D :=
  fun g ↦ (hp g).mono h

lemma zero : (0 : Profile).HasVariation 0 := by
  intro g
  simp only [bal_zero]
  exact .const _ _

lemma neg (hp : p.HasVariation C) : (-p).HasVariation C := by
  intro g
  simp only [bal_neg]
  exact (hp g).neg

lemma abs (hp : p.HasVariation C) : (|p|).HasVariation C := by
  intro g
  simp only [bal_abs]
  exact (hp g).abs

lemma add (hp : p.HasVariation C) (hq : q.HasVariation D) :
    (p + q).HasVariation (C + D) := by
  intro g
  simp only [bal_add]
  exact (hp g).add (hq g)

lemma sub (hp : p.HasVariation C) (hq : q.HasVariation D) :
    (p - q).HasVariation (C + D) := by
  intro g
  simp only [bal_sub]
  exact (hp g).sub (hq g)

lemma sup (hp : p.HasVariation C) (hq : q.HasVariation D) :
    (p ⊔ q).HasVariation (C + D) := by
  intro g
  simp only [bal_sup]
  exact (hp g).sup (hq g)

lemma inf (hp : p.HasVariation C) (hq : q.HasVariation D) :
    (p ⊓ q).HasVariation (C + D) := by
  intro g
  simp only [bal_inf]
  exact (hp g).inf (hq g)

lemma posPart (hp : p.HasVariation C) : p⁺.HasVariation C := by
  simpa [posPart_def] using hp.sup zero

lemma negPart (hp : p.HasVariation C) : p⁻.HasVariation C := by
  simpa [negPart_def] using hp.neg.sup zero

lemma smul (hp : p.HasVariation C) (r : ℝ) :
    (r • p).HasVariation (|r| * C) := by
  intro g
  simp only [bal_smul]
  exact (hp g).const_mul r

lemma sum {ι : Type*} {s : Finset ι} {p : ι → Profile} {c : ι → ℝ}
    (h : ∀ i ∈ s, (p i).HasVariation (c i)) :
    (∑ i ∈ s, p i).HasVariation (∑ i ∈ s, c i) := by
  intro g
  simp only [bal_sum]
  simpa only [← Finset.sum_apply] using VariationBound.sum (fun i hi ↦ h i hi g)

lemma transpose (hp : p.HasVariation C) : p.transpose.HasVariation C := by
  intro g
  simp only [bal_transpose]
  exact (hp g⁻¹).comp_anti (φ := (fun t ↦ -t)) (fun _ _ h ↦ neg_le_neg h)

lemma U (hp : p.HasVariation C) (z : TimeAxis) : (p.U z).HasVariation C := by
  intro g
  simp only [bal_U]
  exact (hp (g * z.g⁻¹)).comp_mono (φ := fun t ↦ t + -z.t)
    (fun _ _ h ↦ add_le_add h le_rfl)

lemma left (hp : p.HasVariation C) (z : TimeAxis) :
    (p.left z).HasVariation (Real.exp (z.t / 2) * C) := by
  intro g
  simp only [bal_left]
  have h := (hp (z.g⁻¹ * g)).comp_mono (φ := fun t ↦ -z.t + t)
    (fun _ _ h ↦ add_le_add le_rfl h)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using!
    h.const_mul (Real.exp (z.t / 2))

lemma right (hp : p.HasVariation C) (z : TimeAxis) :
    (p.right z).HasVariation (Real.exp (z.t / 2) * C) := by
  intro g
  simp only [bal_right]
  have h := (hp (g * z.g⁻¹)).comp_mono (φ := fun t ↦ t + -z.t)
    (fun _ _ h ↦ add_le_add h le_rfl)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using!
    h.const_mul (Real.exp (z.t / 2))

end HasVariation

namespace BV

@[simp] lemma zero : (0 : Profile).BV := HasVariation.zero.bv

lemma neg (hp : p.BV) : (-p).BV := by
  intro g
  simp only [bal_neg]
  exact (hp g).neg

lemma abs (hp : p.BV) : (|p|).BV := by
  intro g
  simp only [bal_abs]
  exact (hp g).abs

lemma add (hp : p.BV) (hq : q.BV) :
    (p + q).BV := by
  intro g
  simp only [bal_add]
  exact (hp g).add (hq g)

lemma sub (hp : p.BV) (hq : q.BV) :
    (p - q).BV := by
  intro g
  simp only [bal_sub]
  exact (hp g).sub (hq g)

lemma sup (hp : p.BV) (hq : q.BV) :
    (p ⊔ q).BV := by
  intro g
  simp only [bal_sup]
  exact (hp g).sup (hq g)

lemma inf (hp : p.BV) (hq : q.BV) :
    (p ⊓ q).BV := by
  intro g
  simp only [bal_inf]
  exact (hp g).inf (hq g)

lemma posPart (hp : p.BV) : p⁺.BV := hp.sup zero

lemma negPart (hp : p.BV) : p⁻.BV := hp.neg.sup zero

lemma smul (hp : p.BV) (r : ℝ) : (r • p).BV :=
  (hp.exists_hasVariation.choose_spec.smul r).bv

lemma nsmul (hp : p.BV) (n : ℕ) : (n • p).BV := by
  simpa [Nat.cast_smul_eq_nsmul] using hp.smul n

lemma zsmul (hp : p.BV) (n : ℤ) : (n • p).BV := by
  simpa [Int.cast_smul_eq_zsmul] using hp.smul n

lemma transpose (hp : p.BV) : p.transpose.BV :=
  hp.exists_hasVariation.choose_spec.transpose.bv

lemma U (hp : p.BV) (z : TimeAxis) : (p.U z).BV :=
  (hp.exists_hasVariation.choose_spec.U z).bv

lemma left (hp : p.BV) (z : TimeAxis) : (p.left z).BV :=
  (hp.exists_hasVariation.choose_spec.left z).bv

lemma right (hp : p.BV) (z : TimeAxis) : (p.right z).BV :=
  (hp.exists_hasVariation.choose_spec.right z).bv

end BV

def bvModule : Submodule ℝ Profile where
  carrier := {p | p.BV}
  zero_mem' := BV.zero
  add_mem' := BV.add
  smul_mem' _ _ h := BV.smul h _

lemma BV.sum {ι : Type*} {s : Finset ι} {p : ι → Profile}
    (h : ∀ i ∈ s, (p i).BV) : (∑ i ∈ s, p i).BV :=
  bvModule.sum_mem h

/-! ## Compact tests -/

lemma BV.test (hp : p.BV) (hc : p.Compact) :
    BVTest (fun g t ↦ p.bal ⟨t, g⟩) :=
  ⟨fun g ↦ (hc.hasCompactSupport_slice g).mul_left (f := fun t ↦ Real.exp (t / 2)), hp⟩

lemma BV.raw (hp : p.BV) (hc : p.Compact) (g : GQ) :
    BoundedVariationOn (fun t ↦ p ⟨t, g⟩) univ := by
  simp_rw [← p.unbal]
  simpa only [show ∀ t : ℝ, -1/2 * t = -t / 2 from fun t ↦ by ring] using
    ((hp.test hc).exp_mul (-1 / 2)).bv g

lemma BV.test_raw (hp : p.BV) (hc : p.Compact) :
    BVTest (fun g t ↦ p ⟨t, g⟩) :=
  ⟨hc.hasCompactSupport_slice, hp.raw hc⟩

lemma BV.test_balDown (hp : p.BV) (hc : p.Compact) (F : Level) :
    BVTest (fun g t ↦ p.balDown F ⟨t, g⟩) :=
  (hp.test hc).reindex (fun g ↦ (F.surjective_res g).choose)

lemma BV.test_down (hp : p.BV) (hc : p.Compact) (F : Level) :
    BVTest (fun g t ↦ p.down F ⟨t, g⟩) :=
  (hp.test_raw hc).reindex (fun g ↦ (F.surjective_res g).choose)

lemma BV.down (hp : p.BV) (hc : p.Compact) (F : Level) (g : F.G) :
    BoundedVariationOn (fun t ↦ p.down F ⟨t, g⟩) univ :=
  (hp.test_down hc F).bv g

lemma Compact.bv_iff (hc : p.Compact) :
    p.BV ↔ ∀ g, BoundedVariationOn (fun t ↦ p ⟨t, g⟩) univ := by
  refine ⟨(·.raw hc), fun h g ↦ ?_⟩
  simpa only [bal, show ∀ t : ℝ, 1/2 * t = t / 2 from fun t ↦ by ring] using
    (h g).exp_mul (hc.hasCompactSupport_slice g) (1 / 2)

lemma AtLevel.bv_iff_down (hp : p.AtLevel F) (hc : p.Compact) :
    p.BV ↔ ∀ g, BoundedVariationOn (fun t ↦ p.down F ⟨t, g⟩) univ := by
  refine ⟨(·.down hc F), fun h ↦ hc.bv_iff.mpr fun g ↦ ?_⟩
  simp_rw [← hp.down_resTime]
  exact h (F.res g)

/-! ## Uniform variation: changing units -/

/-- From raw variation; only the *upper* time bound is needed. -/
lemma hasVariation_of_raw {T : ℝ} (hs : ∀ z, p z ≠ 0 → z.t ≤ T)
    (hv : ∀ g, VariationBound (fun t ↦ p ⟨t, g⟩) univ C) :
    p.HasVariation (2 * Real.exp (T / 2) * C) := by
  intro g
  have he (t) (ht : p ⟨t, g⟩ ≠ 0) : Real.exp (1 / 2 * t) ≤ Real.exp (T / 2) := by
    have : t ≤ T := hs _ ht
    exact Real.exp_le_exp.mpr (by linarith)
  simpa only [bal, show ∀ t : ℝ, 1/2 * t = t / 2 from fun t ↦ by ring] using
    (hv g).exp_mul (p.integrable_slice g) (Real.exp_pos _).le he

lemma HasVariation.raw {T : ℝ} (hp : p.HasVariation C) (hs : ∀ z, p z ≠ 0 → T ≤ z.t) (g : GQ) :
    VariationBound (fun t ↦ p ⟨t, g⟩) univ (2 * Real.exp (-T / 2) * C) := by
  simp_rw [← p.unbal]
  have he (t) (ht : p.bal ⟨t, g⟩ ≠ 0) : Real.exp (-1 / 2 * t) ≤ Real.exp (-T / 2) := by
    have : T ≤ t := hs ⟨t, g⟩ (by simpa using ht)
    exact Real.exp_le_exp.mpr (by linarith)
  simpa only [show ∀ t : ℝ, -1/2 * t = -t / 2 from fun t ↦ by ring] using
    (hp g).exp_mul (p.integrable_bal_slice g) (Real.exp_pos _).le he

/-! ## Continuity -/

open MeasureTheory Filter

lemma continuousAt_iff_slice (p : Profile) (z) :
    ContinuousAt p z ↔ ContinuousAt (fun t ↦ p ⟨t, z.g⟩) z.t := by
  obtain ⟨F, hp⟩ := p.level
  constructor
  · intro hc
    exact hc.comp (f := fun t ↦ (⟨t, z.g⟩ : TimeAxis))
      (TimeType.continuous_mk continuous_id' continuous_const).continuousAt
  intro hc
  apply (hc.comp (f := TimeType.t) TimeType.continuous_t.continuousAt).congr_of_eventuallyEq
  have hg : ∀ᶠ x in nhds z, F.res x.g = F.res z.g :=
    (F.continuous_res.comp TimeType.continuous_g).continuousAt.eventually
      (show ∀ᶠ y in nhds ((F.res ∘ TimeType.g) z), y = F.res z.g from by simp [nhds_discrete])
  filter_upwards [hg] with x hx
  exact hp (TimeType.ext rfl hx)

lemma BV.countable_time_not_continuousAt (hp : p.BV) :
    {t | ∃ g, ¬ContinuousAt p ⟨t, g⟩}.Countable := by
  obtain ⟨F, hF⟩ := p.level
  apply (countable_iUnion fun g ↦ (hp.balDown F g).countable_not_continuousAt).mono
  rintro t ⟨g, h⟩
  apply mem_iUnion.mpr
  refine ⟨F.res g, fun hc ↦ h ((p.continuousAt_iff_slice _).mpr ?_)⟩
  simp_rw [← p.unbal, ← hF.balDown_resTime]
  exact (show Continuous (fun t ↦ Real.exp (-t / 2)) by fun_prop).continuousAt.mul hc

lemma BV.ae_time_continuousAt (hp : p.BV) :
    ∀ᵐ t, ∀ g, ContinuousAt p ⟨t, g⟩ := by
  simpa only [ae_iff, not_forall] using hp.countable_time_not_continuousAt.measure_zero volume

lemma BV.ae_continuousAt (hp : p.BV) : ∀ᵐ z, ContinuousAt p z := by
  filter_upwards [TimeType.measurePreserving_t.quasiMeasurePreserving.ae hp.ae_time_continuousAt] with z hz
  exact hz z.g

lemma BV.ae_continuousAt_down (hp : p.BV) (F : Level) : ∀ᵐ z, ContinuousAt (p.down F) z := by
  filter_upwards [TimeType.measurePreserving_t.quasiMeasurePreserving.ae hp.ae_time_continuousAt]
    with z hz
  have hz' : ContinuousAt p (F.liftTime z) := hz (F.liftTime z).g
  exact hz'.comp F.continuous_liftTime.continuousAt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
