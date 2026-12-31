module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Dues
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid

/-!
# Tin: reserve pins for all local seal costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open scoped NNReal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections FundamentalCurve
open scoped ENNReal

open Real Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Ensure primitive pail estimates at a fixed level. -/
structure Tin (q : LieQuotient K) where
  C : ℝ
  pots : ℝ → Pin
  arch : ℝ → ℝ
  one_le : 1 ≤ C
  pots_nn (A) : 0 ≤ pots A
  arch_nn (A) : 0 ≤ arch A
  through (A D) : (pots A).Through D
  off (A) : pots A ⊓ Pin.H = 0
  bound {A} : 1 ≤ A → Pin.width (pots A) + arch A ≤ C * A^6
  seals {A H L} {F G : Profile K} : 1 ≤ A → 0 ≤ H → 1 ≤ L →
    Separated q A H L F G → Seal F G (H • pots A + (H*L*arch A) • Pin.H)

variable (q : LieQuotient K)

-- Universal displacement cap, before charging 2*A*H.
private def shell (A L : ℝ) : Profile K where
  toFun := (slab A).indicator (fun z ↦ radial L (TimeGroup.map q.proj z))
  isSignal := by
    constructor
    · exact ((radial_meas _).comp (map_continuous _).measurable).indicator (slab_ms _)
    · refine HasCompactSupport.of_support_subset_isCompact (slab_compact A) ?_
      exact support_indicator_subset ..
    · refine ⟨1,fun z ↦ ?_⟩
      by_cases hz : z ∈ slab A
      · rw [indicator_of_mem hz,Real.norm_of_nonneg (radial_nonneg ..)]
        exact radial_le ..
      · simp [hz]
  nonneg z := indicator_nonneg (fun _ _ ↦ radial_nonneg ..) _

private lemma shell_center (A L : ℝ) (x : PlacePt K) :
    (shell q A L).fee x.contact = (shell q A L).fee (contactAt K x.rational) := by
  rw [← x.contactAvg_eq, PlacePt.contactAvg]
  symm
  refine lintegral_conjAvg_class _ ((shell ..).measurable.ennreal_ofReal) ?_
  intro a z
  have e : a*z*a⁻¹ ∈ slab A ↔ z ∈ slab A := by
    simp [slab, mul_comm a.1 z.1]
  simp only [shell]
  by_cases h : z ∈ slab A
  · rw [indicator_of_mem (e.mpr h), indicator_of_mem h, map_mul,map_inv,map_mul,radial_conj]
  · rw [indicator_of_notMem (mt e.mp h),indicator_of_notMem h]

omit [Stabilizers K] [HasContact K] in
private lemma shell_fee (A L : ℝ) (μ : Measure (TimeGroup K)) :
    (shell q A L).fee μ =
      ∫⁻ z in slab A, ENNReal.ofReal (radial L (TimeGroup.map q.proj z)) ∂μ := by
  rw [← lintegral_indicator (slab_ms _), Profile.fee]
  refine lintegral_congr (fun z ↦ ?_)
  by_cases h : z ∈ slab A <;> simp [shell,h]

private lemma shell_fin (A L : ℝ) (x : PlacePt K) (v : FinPlace ℚ)
    (hx : x.rational = v) :
    (shell q A L).fee x.contact ≤ dues q A v := by
  rw [shell_center, hx, Profile.fee, dues,
    ← lintegral_indicator_one (blot_ms ..)]
  refine lintegral_mono fun z ↦ ?_
  simp only [shell]
  by_cases h : z ∈ slab A
  · rw [indicator_of_mem h]
    by_cases he : TimeGroup.map q.proj z = 1
    · rw [he, radial_one, ENNReal.ofReal_zero]
      exact bot_le
    have hz : z ∈ blot q A := ⟨h,he⟩
    rw [indicator_of_mem hz]
    simpa using ENNReal.ofReal_le_ofReal (radial_le L (TimeGroup.map q.proj z))
  · rw [indicator_of_notMem h, ENNReal.ofReal_zero]; exact bot_le

variable {q}

private lemma shell_seal (x : PlacePt K) {A H L} {F G : Profile K} (ha : 1 ≤ A)
    (hh : 0 ≤ H) (h : Separated q A H L F G) {d : ℝ}
    (fit : ENNReal.ofReal (2*A*H) * (shell q A L).fee x.contact ≤ ENNReal.ofReal d) :
    SealAt F G x d := by
  have : 0 ≤ A := zero_le_one.trans ha
  let k := NNReal.mk (2*A*H) (by positivity)
  refine ⟨k • shell q A L, ?_,fun a z _ hf hg ↦ ?_⟩
  · rwa [Profile.fee_smul, ← ENNReal.ofReal_coe_nnreal]
  · have hz : z ∈ slab A := h.short _ _ hf hg
    rw [Profile.smul_apply]
    simp only [shell,indicator_of_mem hz]
    refine le_mul_radial k.coe_nonneg (h.small _ _ hf hg) ?_
    rintro r ⟨ht,X,hx,he⟩
    apply (h.tiny _ _ hf hg _ he.symm).trans
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (add_le_add ht hx) (exp_pos _).le).trans_eq (by ring))
      k.coe_nonneg

variable (q)

section

variable [Wave K] [WaveContact K] [Wave.Laws K] [Wave.Tails K]

private lemma shell_global :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A L : ℝ, 1 ≤ A → 1 ≤ L → ∀ x : PlacePt K,
      (shell q A L).fee x.contact ≤ ENNReal.ofReal (C*A^2*L) := by
  obtain ⟨C,hc,h⟩ := center_cost q
  obtain ⟨D,hd,h'⟩ := rim_cost (K := K)
  refine ⟨(C+D).toReal, by positivity, fun A L ha hl x ↦ ?_⟩
  have : 0 ≤ A := zero_le_one.trans ha
  let μ := lambda (Wave.omega K)
  let f (z) := ENNReal.ofReal (radial L (TimeGroup.map q.proj z))
  calc
    _ ≤ (shell q A L).fee μ := by
      rw [shell_center]
      unfold μ
      rw [WaveContact.lambda_eq_sum]
      exact lintegral_mono' (Measure.le_sum _ _) le_rfl
    _ ≤ (∫⁻ z in slab (exp 1), f z ∂μ) + ∫⁻ z in rim A, f z ∂μ := by
      rw [shell_fee]
      have sub : slab A ⊆ slab (K := K) (exp 1) ∪ rim A := by unfold rim; grind
      exact (lintegral_mono' (Measure.restrict_mono sub le_rfl) le_rfl).trans (lintegral_union_le _ _ _)
    _ ≤ C * ENNReal.ofReal L + μ (rim A) := by
      gcongr
      · exact h L hl
      · rw [← setLIntegral_one]
        exact lintegral_mono (fun z ↦ by simpa [f] using radial_le L (TimeGroup.map q.proj z))
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (by finiteness), ENNReal.ofReal_pow this, add_mul, add_mul]
      gcongr
      · exact le_mul_of_one_le_right' (one_le_pow₀ (by simpa using ha))
      · apply (h' A ha).trans
        rw [mul_comm _ D]
        exact le_mul_of_one_le_right' (by simpa using hl)
end

section

variable [FiniteContactTail K]

private def finPot (A : ℝ) : Pin :=
  ∑ v ∈ (dues_support q A).toFinset,
    (dues q A v).toReal • Pin.base v

private lemma finPot_nn (A) : 0 ≤ finPot q A :=
  Finset.sum_nonneg (fun _ _ ↦ smul_nonneg (by positivity) (Pin.base_nonneg _))

private lemma finPot_through (A D) : (finPot q A).Through D := by
  intro x y e
  rw [finPot, Voice.sum_apply, Voice.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ ((Pin.through_base _ _).smul _) e)

private lemma finPot_arch (A) (x : PinPoint) (hx : x.rational = .infinite default) :
    finPot q A x = 0 := by
  simp [finPot,Voice.sum_apply,hx]

private lemma finPot_fin (A) (x : PinPoint) (v : FinPlace ℚ) (hx : x.rational = v) :
    finPot q A x = (dues q A v).toReal := by
  rw [finPot,Voice.sum_apply, Finset.sum_eq_single v]
  · simp [hx]
  · intro w _ hw
    simp [hx, Ne.symm hw]
  · intro h
    have : dues q A v = 0 := by simpa using h
    simp [this]

private lemma width_finPot (A) :
    ENNReal.ofReal (Pin.width (finPot q A)) = ∑' v, dues q A v := by
  rw [tsum_eq_sum (s := (dues_support q A).toFinset) (fun v hv ↦ by simpa using hv)]
  simp only [finPot, map_sum, map_smul, smul_eq_mul, Pin.width_base, mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl (fun _ _ ↦ ENNReal.ofReal_toReal (dues_ne _ _ _))

end

theorem tin [FiniteContactTail K] [Wave K] [WaveContact K] [Wave.Laws K] [Wave.Tails K] :
    Nonempty (Tin q) := by
  obtain ⟨D,hd,hg⟩ := shell_global q
  obtain ⟨C,hc,hf⟩ := dues_bound q
  have cn := ENNReal.toReal_nonneg (a := C)
  refine ⟨{
    C := 2*(C.toReal + D)+1
    pots := fun A ↦ (2 * |A|) • finPot q A
    arch := fun A ↦ 2 * |A| * (D*A^2)
    one_le := by linarith
    pots_nn := fun _ ↦ smul_nonneg (by positivity) (finPot_nn _ _)
    arch_nn := fun _ ↦ by positivity
    through := fun A D ↦ (finPot_through q A D).smul _
    off := fun A ↦ ?_
    bound := ?_
    seals := ?_ }⟩
  · ext x
    simp only [Voice.inf_apply, Voice.smul_apply, Voice.zero_apply, Pin.H, Pin.base_apply]
    split
    · next hx => simp [finPot_arch q A x hx]
    · exact min_eq_right (mul_nonneg (by positivity) (finPot_nn q A x))
  · intro A ha
    have : 0 ≤ A := zero_le_one.trans ha
    have w : Pin.width (finPot q A) ≤ A^2*C.toReal := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [width_finPot, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow this,
        ENNReal.ofReal_toReal hc]
      exact hf A ha
    rw [map_smul, smul_eq_mul, abs_of_nonneg this]
    calc
      _ ≤ 2*A*(A^2*C.toReal) + 2*A*(D*A^2) := by gcongr
      _ = 2*(C.toReal + D) * A^3 := by ring
      _ ≤ _ := by gcongr <;> linarith
  · intro A H L F G ha hh hl h x
    have : 0 ≤ A := zero_le_one.trans ha
    apply shell_seal x ha hh h
    simp only [Voice.add_apply, Voice.smul_apply, abs_of_nonneg this, Pin.H, Pin.base_apply,
      PlacePt.pinPoint_rational]
    have alt : (∃ v : FinPlace ℚ, x.rational = v) ∨ x.rational = .infinite default := by
      cases x.rational with
      | finite v => exact .inl ⟨v, rfl⟩
      | infinite v => exact .inr (congrArg _ (Subsingleton.elim ..))
    rcases alt with ⟨v,hx⟩|hx
    · erw [ite_eq_right (by simp [hx]), finPot_fin q A x.pinPoint v hx]
      apply (mul_le_mul_right (shell_fin q A L x v hx) _).trans
      conv_lhs => rw [← ENNReal.ofReal_toReal (dues_ne q A v), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · erw [ite_eq_left hx, finPot_arch q A x.pinPoint hx]
      apply (mul_le_mul_right (hg A L ha hl x) _).trans
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
