module

public import OAI.NumberTheory.Langlands.FRep.HT

/-! Elementary label range lemmas. -/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] [PeriodRings] {p : ℕ} [Fact p.Prime]

variable {X : FRep (QpBar p) (AbsGal F)} {a b a' b' : ℤ}

lemma HTRange.mono (h : X.HTRange a b) (ha : a' ≤ a) (hb : b ≤ b') :
    X.HTRange a' b' :=
  fun τ i hi => Set.Icc_subset_Icc ha hb (h τ i hi)

lemma HTRange.effective (h : X.HTRange 0 b) : X.Effective :=
  fun τ i hi => (h τ i hi).1

lemma exists_htRange (X : FRep (QpBar p) (AbsGal F)) : ∃ a b, X.HTRange a b := by
  classical
  let s := Finset.univ.biUnion fun τ => (X.ht τ).toFinset
  obtain ⟨a, ha⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  refine ⟨a, b, fun τ i hi => ?_⟩
  have h : i ∈ s := Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, Multiset.mem_toFinset.mpr hi⟩
  exact ⟨ha h, hb h⟩

lemma Effective.exists_htRange (he : X.Effective) : ∃ b, X.HTRange 0 b :=
  let ⟨_, b, h⟩ := X.exists_htRange
  ⟨b, fun τ i hi => ⟨he τ i hi, (h τ i hi).2⟩⟩

lemma Effective.nonneg (he : X.Effective) : 0 ≤ X.arithWeight := by
  have h (τ) : 0 ≤ ((X.ht τ).sum : ℚ) := by
    exact_mod_cast Multiset.sum_nonneg (s := X.ht τ) (fun _ hi => he _ _ hi)
  exact div_nonneg (mul_nonneg (by decide) (Finset.sum_nonneg fun _ _ => h _)) (by positivity)

@[simp] lemma arithWeight_of_dim_eq_zero (h : X.dim = 0) : X.arithWeight = 0 := by
  simp [arithWeight, h]

lemma dim_finrank_mul_arithWeight_of_pos (h : 0 < X.dim) :
    (X.dim : ℚ) * (Module.finrank ℚ F) * X.arithWeight = 2 * ∑ τ, ((X.ht τ).sum : ℚ) := by
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  have h' : 0 < (Module.finrank ℚ F : ℚ) * X.dim := by positivity
  rw [mul_comm (X.dim : ℚ), arithWeight, mul_div_cancel₀ _ h'.ne']
