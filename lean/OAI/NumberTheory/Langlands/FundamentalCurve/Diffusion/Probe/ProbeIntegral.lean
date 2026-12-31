module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Probe.Partial

/-!
# Integrating the partial lower bill
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [MeasurableSpace G] [BorelSpace G]

namespace Probe

variable {F : Frame G} {c : Profile G}
variable (T : Probe F c)

section
variable [CompactSpace G]
/-- Partial bill in the active variable. -/
def one (n : ℕ) (y : TimeGroup G) (t : ℝ) : ℝ :=
  ∫ x, T.fee n y x t ∂kappa G

/-- Full partial bill. -/
def total (n : ℕ) (u : Profile G) : ℝ :=
  ∫ y, T.one n y (u y) ∂kappa G

/-- Sliced step cost. -/
def rate (y : TimeGroup G) (t : ℝ) : ℝ :=
  ∫ x, T.slope y x t ∂kappa G
end

section
variable {Z : Type*} [TopologicalSpace Z]
variable {x y : Z → TimeGroup G} {t d : Z → ℝ}

omit [IsMatrixLie G] [BorelSpace G] in
@[fun_prop] theorem continuous_height (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => T.height (x z) (y z)) :=
  T.bound.cont.comp (T.i.continuous_pair hx hy)

omit [BorelSpace G] in
@[fun_prop] theorem continuous_slide (j) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => T.slide j (x z) (y z)) := by
  unfold slide
  cases T.i <;> simp only [Axis.move] <;> fun_prop

omit [BorelSpace G] in
@[fun_prop] theorem continuous_fee (n)
    (hy : Continuous y) (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => T.fee n (y z) (x z) (t z)) := by
  unfold fee tick vol
  fun_prop (disch := simp [scale_ne_zero])

theorem continuous_slice_apply (hy : Continuous y) (ht : Continuous t)
    (hd : Continuous d) (hx : Continuous x) :
    Continuous (fun z => slice c T.h T.i (y z) (t z) (d z) (x z)) := by
  simp only [slice_apply T.bound.cont]
  have := T.bound.cont
  have := T.cc
  fun_prop (disch := simp [scale_ne_zero])

@[fun_prop] theorem continuous_profile_apply (hy : Continuous y) (ht : Continuous t)
    (hx : Continuous x) :
    Continuous (fun z => T.profile (y z) (t z) (x z)) :=
  T.continuous_slice_apply hy ht continuous_const hx

theorem continuous_slope (hy : Continuous y) (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => T.slope (y z) (x z) (t z)) := by
  change Continuous (fun z => scale (x z)/2 * ∑ j,
    ((T.profile (y z) (t z) (T.slide j (x z) (y z)) - T.profile (y z) (t z) (x z))/T.s)^2)
  fun_prop

end

variable [CompactSpace G]

theorem continuous_slice {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {y : Z → TimeGroup G} {t d : Z → ℝ}
    (hy : Continuous y) (ht : Continuous t) (hd : Continuous d) :
    Continuous (fun z => slice c T.h T.i (y z) (t z) (d z)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    Profile.tendsto_of_dominated c
      (.of_forall fun _ => (T.continuous_slice_apply hy ht hd continuous_const).tendsto _)
      (.of_forall fun _ => slice_le T.bound.cont _ _ _ _)

@[fun_prop] theorem continuous_profile {Z : Type*} [TopologicalSpace Z]
    {y : Z → TimeGroup G} {t : Z → ℝ} (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun z => T.profile (y z) (t z)) :=
  (T.continuous_slice continuous_fst continuous_snd continuous_const).comp (hy.prodMk ht)

private theorem slope_supp :
    ∃ K : Set (TimeGroup G), IsCompact K ∧ ∀ y x t, x ∉ K → T.slope y x t = 0 := by
  refine ⟨_, (c.hasCompactSupport.isCompact.image continuous_fst).prod isCompact_univ,
    fun y x t hx => ?_⟩
  have z b (e : scale b = scale x) : T.profile y t b = 0 := by
    have e' : b.1 = x.1 := Multiplicative.toAdd.injective (Real.exp_injective e)
    have h : b ∉ tsupport c := fun hb => hx ⟨⟨b,hb,e'⟩,trivial⟩
    exact le_antisymm ((T.profile_le y t b).trans_eq (image_eq_zero_of_notMem_tsupport h))
      ((T.profile y t).nonneg b)
  unfold slope Frame.step
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j _
  change ((T.profile y t (T.slide j x y) - T.profile y t x)/_)^2 = 0
  rw [z x rfl,z _ (T.scale_slide ..)]
  simp

@[fun_prop] theorem continuous_rate {Z : Type*} [TopologicalSpace Z]
    {y : Z → TimeGroup G} {t : Z → ℝ} (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun z => T.rate (y z) (t z)) := by
  obtain ⟨K,hK,k⟩ := T.slope_supp
  unfold rate
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support hK
    (T.continuous_slope (hy.comp continuous_fst) continuous_snd
      (ht.comp continuous_fst)).continuousOn (fun _ _ _ => k _ _ _)

theorem integrable_slope (y t) : Integrable (fun x => T.slope y x t) (kappa G) := by
  obtain ⟨K,hK,k⟩ := T.slope_supp
  exact (T.continuous_slope continuous_const continuous_id continuous_const)
    |>.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK
      (fun x hx => by_contra fun h => hx (k y x t h)))

theorem integrable_fee (n y) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => T.fee n y x t) (kappa G) := by
  apply (T.continuous_fee n continuous_const continuous_id continuous_const)
    |>.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact c.hasCompactSupport.isCompact
  intro x hx
  by_contra h
  exact hx (T.fee_off _ _ _ ht (T.height_zero _ _ (.inl (image_eq_zero_of_notMem_tsupport h))))

theorem one_step (n : ℕ) (y) {u z : ℝ} (hu : 0 ≤ u) (uz : u ≤ z) :
    T.one n y z - T.one n y u ≤
      (z-u) * (T.rate y u - n * (T.profile y z).mass) := by
  have k := T.integrable_slope y u
  have p := (T.profile y z).integrable
  have a := T.integrable_fee n y hu
  have b := T.integrable_fee n y (hu.trans uz)
  unfold one rate Profile.mass
  rw [← integral_sub b a, ← integral_const_mul, ← integral_sub k (p.const_mul _),
    ← integral_const_mul]
  exact integral_mono (b.sub a) ((k.sub (p.const_mul _)).const_mul _)
    (fun x => T.fee_step n y x hu uz)

theorem one_off (n y) {t} (ht : 0 ≤ t) (hy : c y = 0) : T.one n y t = 0 := by
  simp [one, T.fee_off n y _ ht (T.height_zero _ _ (.inr hy))]

theorem integrable_fee_joint (n) {u : Profile G} (hu : Continuous u) :
    Integrable (fun p => T.fee n p.1 p.2 (u p.1)) (joint G) := by
  apply (T.continuous_fee n continuous_fst continuous_snd (hu.comp continuous_fst))
    |>.integrable_of_hasCompactSupport
  have k := c.hasCompactSupport.isCompact
  apply HasCompactSupport.of_support_subset_isCompact (k.prod k)
  rintro ⟨y,x⟩ h
  have hh : ¬(c x = 0 ∨ c y = 0) := fun e =>
    h (T.fee_off n y x (u.nonneg y) (T.height_zero _ _ e))
  exact ⟨subset_tsupport _ (not_or.mp hh).2,subset_tsupport _ (not_or.mp hh).1⟩

/-- Bound total increment via uniform one-axis bound coefficient
where the profile changes. -/
theorem total_step (n) {u z : Profile G} (hu : Continuous u) (hz : Continuous z) (uz : u ≤ z)
    {d : ℝ} (hd : ∀ y, u y < z y →
      T.one n y (z y) - T.one n y (u y) ≤ (z y - u y)*d) :
    T.total n z - T.total n u ≤ (z.mass - u.mass)*d := by
  have int (p : Profile G) (hp : Continuous p) :
      Integrable (fun y => T.one n y (p y)) (kappa G) :=
    (T.integrable_fee_joint n hp).integral_prod_left
  unfold total Profile.mass
  rw [← integral_sub (int z hz) (int u hu), ← integral_sub z.integrable u.integrable,
    ← integral_mul_const]
  apply integral_mono ((int z hz).sub (int u hu))
    ((z.integrable.sub u.integrable).mul_const _)
  intro y
  change T.one n y (z y) - T.one n y (u y) ≤ (z y - u y)*d
  rcases (uz y).eq_or_lt with e|l
  · rw [e,sub_self,sub_self,zero_mul]
  · exact hd y l

theorem total_start (n) : T.total n 0 = 0 := by
  simp [total, one, T.fee_start]

theorem total_end (n : ℕ) {u : Profile G} (hu : Continuous u) (cu : c ≤ u) :
    Costs (joint G) (-T.total n u)
      (fun z => -(F.billStep T.i T.h T.s z - n * volumeDensity T.h z)) := by
  have pre : Costs (joint G) (-T.total n u) (fun z => -(F.billStep T.i T.h T.s (T.i.pair z.2 z.1)
      - n * volumeDensity T.h (T.i.pair z.2 z.1))) := by
    have k := T.integrable_fee_joint n hu
    refine ⟨fun z => -T.fee n z.1 z.2 (u z.1), k.neg, ?_, fun z => ?_⟩
    · rw [integral_neg, integral_prod _ k]
      exact le_rfl
    · beta_reduce; rw [T.fee_end n z.1 z.2 (cu z.1)]
  generalize T.i = i at pre ⊢
  cases i
  · exact pre.pull Measure.measurePreserving_swap
  · exact pre

end Probe
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
