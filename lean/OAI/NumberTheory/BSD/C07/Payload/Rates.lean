module

public import OAI.NumberTheory.BSD.C07.Pair.Length
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.C07.Payload.Settings
public import OAI.NumberTheory.BSD.C07.Payload.Moment
public import OAI.NumberTheory.BSD.C07.Profile.Law

/-!
# Lengths on a phase mask

This file: the real-variable rate functions used in Mosaic.

* Base law (`maskedBase`) on (log frequency, age), as `boxMass` of
  a mask image.
* Masked length formula expressions for a singleton paired cone and
  for a cone on many pairs.
* Affinity and Euler identities.

We also give affine dependence results for the **unmasked** rates.
These only involve the `diagFrac`, `coneFrac` expressions and are used
upstream (e.g. for acyclicity of length quotients).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C07

/-- Separate affinity on the positive diagonal widths. -/
structure RateAffine {κ η : Type} (R : (κ → ℚ) → (η → ℚ) → ℝ) : Prop where
  left {a c} (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j) (i) :
    ∃ u v : ℝ, ∀ a', AxisStep i a a' → 0 < a' i → R a' c = (a' i : ℝ) * u + v
  right {a c} (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j) (j) :
    ∃ u v : ℝ, ∀ c', AxisStep j c c' → 0 < c' j → R a c' = (c' j : ℝ) * u + v

variable {κ η : Type}

namespace RateAffine

variable {R : (κ → ℚ) → (η → ℚ) → ℝ}

theorem mul_const (h : RateAffine R) (r : ℝ) :
    RateAffine (fun a c => R a c * r) where
  left ha hc i := by
    obtain ⟨u,v,he⟩ := h.left ha hc i
    exact ⟨u*r, v*r, fun a' hs hp => by rw [he _ hs hp, add_mul, mul_assoc]⟩
  right ha hc i := by
    obtain ⟨u,v,he⟩ := h.right ha hc i
    exact ⟨u*r, v*r, fun a' hs hp => by rw [he _ hs hp, add_mul, mul_assoc]⟩

theorem const_mul (h : RateAffine R) (r : ℝ) :
    RateAffine (fun a c => r * R a c) := by
  simp_rw [mul_comm r]
  exact h.mul_const r

theorem width (κ η : Type) [Finite κ] [Finite η] :
    RateAffine (fun a : κ → ℚ => fun c : η → ℚ => widthProd a * widthProd c) where
  left {a c} _ _ i :=
    ⟨widthMinor a i * widthProd c, 0, fun a' hs _ => by
      rw [add_zero, widthMinor_congr hs, ← widthMinor_mul a' i, mul_comm _ (a' i : ℝ), mul_assoc]⟩
  right {a c} _ _ j :=
    ⟨widthProd a * widthMinor c j, 0, fun c' hs _ => by
      rw [add_zero, widthMinor_congr hs, ← widthMinor_mul c' j, ← mul_assoc, mul_comm]⟩

end RateAffine

variable [Finite κ] [Finite η]
variable {B : Box} {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]

theorem integrable_of_continuous_box (hm : ∀ᵐ z ∂μ, z ∈ B.Ioc)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have h : ∀ᵐ z ∂μ, z ∈ closure B.Ioc :=
    hm.mono (fun _ hz => subset_closure hz)
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact
    (Bornology.IsBounded.prod (Metric.isBounded_Ioc ..) (Metric.isBounded_Ioc ..)).isCompact_closure


private theorem pair_factor (hm : ∀ᵐ z ∂μ, z ∈ B.Ioc)
    (a : κ → ℚ) (c : η → ℚ) (i : κ) (j : η)
    (ha : 0 < a i) (hc : 0 < c j)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    widthProd a * widthProd c *
        (∫ p, f p / harm (Real.exp p.1 * a i) (c j) ∂μ) =
      widthMinor a i * widthMinor c j *
        (a i * (∫ p, f p ∂μ) +
          c j * (∫ p, f p / Real.exp p.1 ∂μ)) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add, ← integral_const_mul]
  · rw [← widthMinor_mul _ i, ← widthMinor_mul _ j]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have ha' : 0 < (a i : ℝ) := Rat.cast_pos.mpr ha
    have hc' : 0 < (c j : ℝ) := Rat.cast_pos.mpr hc
    dsimp only
    rw [div_harm _ (mul_pos (Real.exp_pos _) ha') hc']
    field_simp
    ring
  · exact (integrable_of_continuous_box hm hf).const_mul _
  · exact (integrable_of_continuous_box hm (hf.div continuous_fst.rexp
      (fun _ => (Real.exp_pos _).ne'))).const_mul _

variable {ι : Type} [Fintype ι]
variable {i : ι → κ} {j : ι → η} {a : κ → ℚ} {c : η → ℚ}

private def factorFrac (F : ℝ × ℝ → ℝ) (a c : ι → ℚ) (p : ℝ × ℝ) : ℝ :=
  F p / ∏ n, harm (Real.exp p.1 * a n) (c n)

omit [Finite κ] [Finite η] in
private theorem factor_partial {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hi : Function.Injective i) (hj : Function.Injective j) (k : ι)
    (ha : ∀ x, 0 < a x) (hc : ∀ x, 0 < c x) :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
      ∀ a' c', AxisStep (i k) a a' → AxisStep (j k) c c' →
        factorFrac F (a' ∘ i) (c' ∘ j) =
          fun p => f p / harm (Real.exp p.1 * a' (i k)) (c' (j k)) := by
  classical
  refine ⟨fun p =>
    F p /
      ∏ n ∈ Finset.univ.erase k, harm (Real.exp p.1 * a (i n)) (c (j n)), ?_, ?_⟩
  · refine hF.div
      (continuous_finsetProd _ ?_) (fun p => Finset.prod_ne_zero_iff.mpr ?_)
    · exact fun _ _ => (continuous_harm_exp (Rat.cast_pos.mpr (ha _))
        (Rat.cast_pos.mpr (hc _))).comp continuous_fst
    · exact fun _ _ => (harm_pos_exp (Rat.cast_pos.mpr (ha _)) (Rat.cast_pos.mpr (hc _)) _).ne'
  · intro a' c' ha' hc'
    funext p
    simp only [factorFrac, Function.comp_apply]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), div_div]
    congr 2
    refine Finset.prod_congr rfl fun n hn => ?_
    have h := (Finset.mem_erase.mp hn).1
    rw [ha' _ (hi.ne h), hc' _ (hj.ne h)]

private def factorRate (μ : Measure (ℝ × ℝ)) (F : ℝ × ℝ → ℝ)
    (i : ι → κ) (j : ι → η) (a : κ → ℚ) (c : η → ℚ) : ℝ :=
  widthProd a * widthProd c * ∫ p, factorFrac F (a ∘ i) (c ∘ j) p ∂μ

/-- Joint linearity in either matched pair of widths. -/
private theorem factor_linear (hm : ∀ᵐ z ∂μ, z ∈ B.Ioc)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hi : Function.Injective i) (hj : Function.Injective j) (k : ι)
    (ha : ∀ x, 0 < a x) (hc : ∀ x, 0 < c x) :
    ∃ u v : ℝ, ∀ a' c', AxisStep (i k) a a' → AxisStep (j k) c c' →
      0 < a' (i k) → 0 < c' (j k) →
      factorRate μ F i j a' c' = a' (i k) * u + c' (j k) * v := by
  obtain ⟨f,hf,he⟩ := factor_partial hF hi hj k ha hc
  refine ⟨widthMinor a (i k) * widthMinor c (j k) * (∫ p, f p ∂μ),
    widthMinor a (i k) * widthMinor c (j k) * (∫ p, f p / Real.exp p.1 ∂μ),
    fun a' c' h₁ h₂ h₃ h₄ => ?_⟩
  rw [factorRate, he _ _ h₁ h₂, pair_factor hm _ _ _ _ h₃ h₄ hf,
    widthMinor_congr h₁, widthMinor_congr h₂, mul_add, mul_left_comm,
    mul_left_comm _ (c' (j k) : ℝ)]

private theorem factor_affine (hm : ∀ᵐ z ∂μ, z ∈ B.Ioc)
    {F : ℝ × ℝ → ℝ} (hF : ι → Continuous F)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    RateAffine (factorRate μ F i j) where
  left {a c} ha hc x := by
    by_cases hx : x ∈ range i
    · obtain ⟨k, rfl⟩ := hx
      obtain ⟨u,v,h⟩ := factor_linear hm (hF k) hi hj k ha hc
      exact ⟨u, c (j k) * v, fun _ hs hp => h _ _ hs .refl hp (hc _)⟩
    · refine (((RateAffine.width κ η).mul_const
        (∫ p, factorFrac F (a ∘ i) (c ∘ j) p ∂μ)).left ha hc x).imp fun _ =>
          Exists.imp fun _ h _ hs hp => ?_
      rw [factorRate, ← hs.comp_eq hx]
      exact h _ hs hp
  right {a c} ha hc x := by
    by_cases hx : x ∈ range j
    · obtain ⟨k, rfl⟩ := hx
      obtain ⟨u,v,h⟩ := factor_linear hm (hF k) hi hj k ha hc
      exact ⟨v, a (i k) * u, fun _ hs hp => (h _ _ .refl hs (ha _) hp).trans (add_comm ..)⟩
    · refine (((RateAffine.width κ η).mul_const
        (∫ p, factorFrac F (a ∘ i) (c ∘ j) p ∂μ)).right ha hc x).imp fun _ =>
          Exists.imp fun _ h _ hs hp => ?_
      rw [factorRate, ← hs.comp_eq hx]
      exact h _ hs hp

private theorem continuous_simplex_comp (l e : ℝ) (k : ι) :
    Continuous (fun p : ℝ × ℝ => simplex (Fintype.card ι) (e - l * p.2)) := by
  have : Nonempty ι := ⟨k⟩
  exact (simplex_continuous Fintype.card_pos.ne').comp (by fun_prop)

/-- Multi-pair total cone. -/
theorem RateAffine.cone (B : Box) (l e : ℝ)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    RateAffine (fun a c => widthProd a * widthProd c *
      ∫ p, coneFrac (fun k => a (i k)) (fun k => c (j k)) l e p ∂B.vol) :=
  factor_affine B.ae_vol (continuous_simplex_comp l e) hi hj

/-- Multi-pair conjunction of individual cones. -/
theorem RateAffine.diags (B : Box) (l e : ι → ℝ)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    RateAffine (fun a c => widthProd a * widthProd c *
      ∫ p, ∏ k, diagFrac (a (i k)) (c (j k)) (l k) (e k) p ∂B.vol) := by
  simp_rw [diagFrac, Finset.prod_div_distrib]
  exact factor_affine B.ae_vol (F := fun p => ∏ k, max (e k - l k * p.2) 0)
    (fun _ => by fun_prop) hi hj

/-- Single diagonal cone. -/
theorem RateAffine.diag (B : Box) (l e : ℝ) (i : κ) (j : η) :
    RateAffine (fun a c => widthProd a * widthProd c *
      ∫ p, diagFrac (a i) (c j) l e p ∂B.vol) := by
  simpa only [Fintype.prod_unique] using RateAffine.diags B (fun _ => l) (fun _ => e)
    (Function.injective_of_subsingleton (fun _ : Unit => i))
    (Function.injective_of_subsingleton (fun _ => j))

end OAI.NumberTheory.BSD.C07

namespace OAI.NumberTheory.BSD.LayerLaw
open C07

variable {G : PhaseGroup} (L : LayerLaw G) (B : Box) (s : Set (Z G))

/-- Projected base measure of an event. -/
def maskedBase : Measure (ℝ × ℝ) :=
  (L.μ.restrict ((Prod.fst ⁻¹' s) ∩ B.region G)).map Z.base

instance : IsFiniteMeasure (L.maskedBase B s) := by
  unfold maskedBase
  refine @Measure.isFiniteMeasure_map _ _ _ _ _ ?_ _
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono inter_subset_right).trans_lt
    (by rw [measure_region]; exact ENNReal.ofReal_lt_top)

theorem ae_maskedBase : ∀ᵐ z ∂(L.maskedBase B s), z ∈ B.Ioc := by
  apply (ae_map_iff Z.measurable_base.aemeasurable B.measurableSet_Ioc_box).mpr
  apply ae_restrict_of_ae_restrict_of_subset inter_subset_right
  exact (ae_restrict_mem (B.measurableSet_region G)).mono
    (fun _ h => ⟨Ioo_subset_Ioc_self h.1, Ioo_subset_Ioc_self h.2⟩)

theorem region_ae :
    B.region G =ᵐ[L.μ] Z.base ⁻¹' B.Ioc := by
  have h : L.μ (Z.base ⁻¹' B.Ioc) = ENNReal.ofReal B.m := by
    rw [← Measure.map_apply Z.measurable_base B.measurableSet_Ioc_box, L.marginal]
    rw [← B.volume_Ioc, Measure.volume_eq_prod, Box.Ioc, Measure.prod_prod, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact ae_eq_of_subset_of_measure_ge
    (fun _ h => ⟨Ioo_subset_Ioc_self h.1, Ioo_subset_Ioc_self h.2⟩)
    (by rw [h, measure_region]) (B.measurableSet_region G).nullMeasurableSet
    (by rw [h]; exact ENNReal.ofReal_lt_top.ne)

theorem maskedBase_Ioc {s : Set (Z G)} (hs : MeasurableSet s) {b : Box} (hb : b ≤ B) :
    L.maskedBase B s b.Ioc = L.project (b.profile G) s := by
  rw [maskedBase, Measure.map_apply Z.measurable_base b.measurableSet_Ioc_box,
    Measure.restrict_apply (Z.measurable_base b.measurableSet_Ioc_box),
    inter_left_comm, project_apply _ _ hs, Box.subgraph_profile]
  apply measure_congr
  apply ae_eq_set_inter Filter.EventuallyEq.rfl
  exact (ae_eq_set_inter (L.region_ae b).symm Filter.EventuallyEq.rfl).trans
    (Filter.EventuallyEq.of_eq (inter_eq_left.mpr (Box.region_mono hb)))

theorem boxMass_mask {T : Type*} [RankLat T] {s : Set (Z G)} (hs : MeasurableSet s)
    {x : T} {slot : Box → T} {r : ℝ} (hr : 0 ≤ r)
    (hlen : ∀ b ≤ B, len (x ⊓ slot b) = r * (L.project (b.profile G)).real s) :
    boxMass B slot x = ENNReal.ofReal r • L.maskedBase B s := by
  refine IsBoxMass.boxMass_eq ⟨⟨?_⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)
  · rw [ae_iff, Measure.smul_apply, ae_iff.mp (L.ae_maskedBase B s), smul_zero]
  · intro b hb
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, L.maskedBase_Ioc B hs hb,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, hlen _ hb, Measure.real]

theorem integrable_maskedBase {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (L.maskedBase B s) :=
  integrable_of_continuous_box (L.ae_maskedBase B s) hf

variable (l e : ℝ)

theorem maskedBase_threshold {s : Set (Z G)} (hs : MeasurableSet s) :
    ∫ p, max (e - l * p.2) 0 ∂(L.maskedBase B s) =
      ∫ z in s, z.freq ∂(L.coneMoment B l e) := by
  rw [maskedBase, integral_map Z.measurable_base.aemeasurable (by fun_prop),
    setIntegral_coneMoment _ _ _ _ Z.continuous_freq.stronglyMeasurable hs]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [coneWeight, smul_eq_mul, Z.freq, div_mul_cancel₀ _ (Real.exp_pos _).ne']
  rfl

theorem maskedBase_weight {s : Set (Z G)} (hs : MeasurableSet s) :
    ∫ p, max (e - l * p.2) 0 / Real.exp p.1 ∂(L.maskedBase B s) =
      (L.coneMoment B l e).real s := by
  have h := L.setIntegral_coneMoment B l e (f := fun _ => (1 : ℝ))
    stronglyMeasurable_const hs
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  have hc := continuous_coneWeight l e continuous_fst continuous_snd
  change Continuous (fun p : ℝ × ℝ => max (e - l * p.2) 0 / Real.exp p.1) at hc
  rw [maskedBase, integral_map Z.measurable_base.aemeasurable hc.aestronglyMeasurable, h]
  rfl

variable {κ η : Type} [Finite κ] [Finite η]

/-- Singleton cone length on a mask, in paired modules. -/
def diagRate (i : κ) (j : η) (a : κ → ℚ) (c : η → ℚ) : ℝ :=
  widthProd a * widthProd c *
    ∫ p, diagFrac (a i) (c j) l e p ∂(L.maskedBase B s)

/-- Affine dependence of singleton rate on widths at the selected pair. -/
theorem diagRate_eq {s : Set (Z G)} (hs : MeasurableSet s)
    {i : κ} {j : η} {a : κ → ℚ} {c : η → ℚ} (ha : 0 < a i) (hc : 0 < c j) :
    L.diagRate B s l e i j a c =
      widthMinor a i * widthMinor c j *
        (a i * (∫ z in s, z.freq ∂(L.coneMoment B l e))
          + c j * (L.coneMoment B l e).real s) := by
  rw [← maskedBase_threshold _ _ _ _ hs, ← maskedBase_weight _ _ _ _ hs]
  exact pair_factor (L.ae_maskedBase B s) _ _ _ _ ha hc (by fun_prop)

theorem diagRate_sub_left {s : Set (Z G)} (hs : MeasurableSet s)
    {i : κ} {j : η} {a a' : κ → ℚ} {c : η → ℚ} (ha : 0 < a i) (hc : 0 < c j)
    (h : AxisStep i a a') (h' : a' i = a i + 1) :
    L.diagRate B s l e i j a' c - L.diagRate B s l e i j a c =
      widthMinor a i * widthMinor c j *
        ∫ z in s, z.freq ∂(L.coneMoment B l e) := by
  rw [L.diagRate_eq B l e hs (by rw [h']; exact add_pos ha zero_lt_one) hc,
    L.diagRate_eq B l e hs ha hc, ← widthMinor_congr h,
    h', Rat.cast_add, Rat.cast_one, ← mul_sub, add_sub_add_right_eq_sub,
    ← sub_mul, add_sub_cancel_left, one_mul]

theorem diagRate_sub_right {s : Set (Z G)} (hs : MeasurableSet s)
    {i : κ} {j : η} {a : κ → ℚ} {c c' : η → ℚ} (ha : 0 < a i) (hc : 0 < c j)
    (h : AxisStep j c c') (h' : c' j = c j + 1) :
    L.diagRate B s l e i j a c' - L.diagRate B s l e i j a c =
      widthMinor a i * widthMinor c j * (L.coneMoment B l e).real s := by
  rw [L.diagRate_eq B l e hs ha (by rw [h']; exact add_pos hc zero_lt_one),
    L.diagRate_eq B l e hs ha hc, ← widthMinor_congr h,
    h', Rat.cast_add, Rat.cast_one, ← mul_sub, add_sub_add_left_eq_sub,
    ← sub_mul, add_sub_cancel_left, one_mul]

variable {ι : Type} [Fintype ι]

/-- Multi-pair cone length on a mask. -/
def coneRate (i : ι → κ) (j : ι → η) (a : κ → ℚ) (c : η → ℚ) : ℝ :=
  widthProd a * widthProd c *
    ∫ p, coneFrac (fun k => a (i k)) (fun k => c (j k)) l e p ∂(L.maskedBase B s)

variable {i : ι → κ} {j : ι → η} {a : κ → ℚ} {c : η → ℚ}

/-- Joint linearity in either matched pair of widths. -/
theorem coneRate_linear (hi : Function.Injective i) (hj : Function.Injective j) (k : ι)
    (ha : ∀ x, 0 < a x) (hc : ∀ x, 0 < c x) :
    ∃ u v : ℝ, ∀ a' c', AxisStep (i k) a a' → AxisStep (j k) c c' →
      0 < a' (i k) → 0 < c' (j k) →
      L.coneRate B s l e i j a' c' = a' (i k) * u + c' (j k) * v :=
  factor_linear (L.ae_maskedBase B s) (continuous_simplex_comp l e k) hi hj k ha hc

/-- Euler identity for the masked cone length. -/
theorem coneRate_euler (hi : Function.Injective i) (hj : Function.Injective j) (k : ι)
    (ha : ∀ x, 0 < a x) (hc : ∀ x, 0 < c x) {a' : κ → ℚ} {c' : η → ℚ}
    (h₁ : AxisStep (i k) a a') (h₂ : AxisStep (j k) c c')
    (h₃ : a' (i k) = a (i k) + 1) (h₄ : c' (j k) = c (j k) + 1) :
    let R := L.coneRate B s l e i j
    (a (i k) : ℝ) * (R a' c - R a c) + (c (j k) : ℝ) * (R a c' - R a c) = R a c := by
  dsimp only
  obtain ⟨u,v,he⟩ := L.coneRate_linear B s l e hi hj k ha hc
  have ha' : 0 < a' (i k) := by rw [h₃]; exact add_pos (ha _) zero_lt_one
  have hc' : 0 < c' (j k) := by rw [h₄]; exact add_pos (hc _) zero_lt_one
  rw [he _ _ h₁ .refl ha' (hc _), he _ _ .refl h₂ (ha _) hc', he _ _ .refl .refl (ha _) (hc _),
    h₃, h₄, Rat.cast_add, Rat.cast_add, Rat.cast_one, add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub, add_mul, add_mul, add_sub_cancel_left, add_sub_cancel_left,
    one_mul, one_mul]

end OAI.NumberTheory.BSD.LayerLaw
