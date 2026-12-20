module

public import OAI.RingTheory.CommonField.Denominators
public import OAI.RingTheory.CommonField.Domination
public import OAI.RingTheory.CommonField.Principal
public import OAI.RingTheory.CommonField.Span

/-!
# Blowup points and affine charts

A local overring represents a point of the blowup if it is minimal under
domination among the local rings principalizing the center. We identify these
rings with localizations of the standard affine charts and show that they
are unchanged when the center is replaced by a positive power.
-/

open OAI.RingTheory.CommonField

@[expose] public section

namespace OAI.AlgebraicGeometry.Blowup

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Algebraic criterion for a local ring `R` in a common field to be a local
ring on the blowup of `M` over `A`. -/
structure IsPoint (A : Subalgebra k K) (M : Submodule k K) (R : Subalgebra k K) : Prop where
  le : A ≤ R
  ne_zero : M ≠ 0
  principal : Principal R M
  minimal : ∀ (S : Subalgebra k K) [IsLocalRing S], A ≤ S → Principal S M → DominatedBy S R → R ≤ S

/-- Standard chart of a blowup in a common field, for denominator `g`.
For applications, `g` should be a nonzero element of `M`. -/
def chart (A : Subalgebra k K) (M : Submodule k K) (g : K) : Subalgebra k K :=
  A ⊔ Algebra.adjoin k ((· / g) '' M)

variable {A B R S : Subalgebra k K} {M N : Submodule k K} {g x : K}

/-! ### Chart algebra -/

lemma le_chart (A : Subalgebra k K) (M : Submodule k K) (g : K) :
    A ≤ chart A M g :=
  le_sup_left

lemma chart_le_iff :
    chart A M g ≤ B ↔ A ≤ B ∧ ∀ x ∈ M, x / g ∈ B := by
  rw [chart, sup_le_iff, Algebra.adjoin_le_iff, Set.image_subset_iff]
  exact Iff.rfl

lemma div_mem_chart (A : Subalgebra k K) (g : K) (hx : x ∈ M) :
    x / g ∈ chart A M g :=
  (chart_le_iff.mp le_rfl).2 x hx

lemma chart_le_iff_generator (hg : g ∈ extendSpan A M) (hg0 : g ≠ 0) :
    chart A M g ≤ B ↔ A ≤ B ∧ extendSpan B M = principalSpan B g := by
  rw [chart_le_iff]
  refine and_congr_right fun h ↦ ?_
  rw [extendSpan_eq_principalSpan, and_iff_right (extendSpan_mono₂ h le_rfl hg)]
  exact ⟨fun H x hx ↦ (mem_principalSpan_iff_div_mem hg0).mpr (H x hx),
    fun H _ hx ↦ (mem_principalSpan_iff_div_mem hg0).mp (H hx)⟩

lemma chart_le_iff_span {s : Set K} (hM : extendSpan A M = ringSpan A s) (hg0 : g ≠ 0) :
    chart A M g ≤ B ↔ A ≤ B ∧ ∀ x ∈ s, x / g ∈ B := by
  rw [chart_le_iff]
  refine and_congr_right fun h ↦ ?_
  simp_rw [← mem_principalSpan_iff_div_mem hg0]
  change M ≤ principalSpan B g ↔ s ⊆ principalSpan B g
  have hstable := (stable_principalSpan B g).of_le h
  rw [← hstable.extendSpan_le, hM, hstable.ringSpan_le]

lemma finiteType_chart [Algebra.FiniteType k A] (hm : FinitelyGenerated A M) (hg0 : g ≠ 0) :
    Algebra.FiniteType k (chart A M g) := by
  obtain ⟨s, hs, hM⟩ := hm
  have e : chart A M g = A ⊔ Algebra.adjoin k ((· / g) '' s) := by
    apply eq_of_forall_ge_iff
    intro B
    rw [chart_le_iff_span hM hg0, sup_le_iff, Algebra.adjoin_le_iff,
      Set.image_subset_iff]
    exact Iff.rfl
  rw [← Subalgebra.fg_iff_finiteType, e]
  refine Subalgebra.FG.sup ((Subalgebra.fg_iff_finiteType A).mpr inferInstance) ?_
  exact ⟨(hs.image _).toFinset, by rw [Set.Finite.coe_toFinset]⟩

/-- Denominator description when `M` itself is stable under `A`. -/
lemma mem_chart (hM : Stable A M) (hg : g ∈ M) (hg0 : g ≠ 0) :
    x ∈ chart A M g ↔ ∃ n : ℕ, 0 < n ∧ g ^ n * x ∈ M ^ n := by
  constructor
  · have base (x : K) (hx : x ∈ A) : ∃ n : ℕ, 0 < n ∧ g ^ n * x ∈ M ^ n :=
      ⟨1, Nat.zero_lt_one, by rw [pow_one, pow_one]; exact hM.mul_mem_right hg hx⟩
    rw [chart, ← Algebra.adjoin_eq A, ← Algebra.adjoin_union]
    intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨x, hx, rfl⟩
      · exact base _ hx
      · exact ⟨1, Nat.zero_lt_one, by rw [pow_one, pow_one, mul_div_cancel₀ _ hg0]; exact hx⟩
    | algebraMap r => exact base _ (A.algebraMap_mem _)
    | add x y _ _ ih jh =>
      obtain ⟨m, hm, hmx⟩ := ih
      obtain ⟨n, hn, hny⟩ := jh
      refine ⟨m+n, Nat.add_pos_left hm _, ?_⟩
      rw [mul_add]
      apply add_mem
      · rw [add_comm m, pow_add, pow_add, mul_assoc]
        exact Submodule.mul_mem_mul (M.pow_mem_pow hg _) hmx
      · rw [pow_add, pow_add, mul_assoc]
        exact Submodule.mul_mem_mul (M.pow_mem_pow hg _) hny
    | mul x y _ _ ih jh =>
      obtain ⟨m, hm, hmx⟩ := ih
      obtain ⟨n, hn, hny⟩ := jh
      refine ⟨m+n, Nat.add_pos_left hm _, ?_⟩
      rw [pow_add, pow_add, mul_mul_mul_comm]
      exact Submodule.mul_mem_mul hmx hny
  · rintro ⟨n, -, hx⟩
    let B := chart A M g
    have he : extendSpan B M = principalSpan B g :=
      ((chart_le_iff_generator (mem_extendSpan A hg) hg0).mp le_rfl).2
    have hw := mem_extendSpan B hx
    rw [pow_principalSpan he, mem_principalSpan_iff_div_mem (pow_ne_zero _ hg0),
      mul_div_cancel_left₀ _ (pow_ne_zero _ hg0)] at hw
    exact hw

/-! ### Points -/

lemma IsPoint.of_localization_of_mem_extendSpan (h : LocalizationOf (chart A M g) R)
    (hg : g ∈ extendSpan A M) (hg0 : g ≠ 0) : IsPoint A M R := by
  obtain ⟨hAR, he⟩ := (chart_le_iff_generator hg hg0).mp h.le
  refine ⟨hAR, ?_, ⟨g, he⟩, fun S _ hAS hp hd ↦ h.minimal ?_ hd⟩
  · rw [← extendSpan_ne_zero (A := R), he]
    exact principalSpan_eq_zero.not.mpr hg0
  · exact (chart_le_iff_generator hg hg0).mpr
      ⟨hAS, hd.generator_descends hp (extendSpan_mono₂ hAS le_rfl hg) he hg0⟩

lemma IsPoint.of_localization (h : LocalizationOf (chart A M g) R) (hg : g ∈ M) (hg0 : g ≠ 0) :
    IsPoint A M R :=
  IsPoint.of_localization_of_mem_extendSpan h (mem_extendSpan A hg) hg0

lemma IsPoint.localizationOf_chart [IsLocalRing R] (h : IsPoint A M R)
    (hg : g ∈ extendSpan A M) (he : extendSpan R M = principalSpan R g) :
    LocalizationOf (chart A M g) R := by
  have hg0 := generator_ne_zero he h.ne_zero
  refine LocalizationOf.of_minimal ((chart_le_iff_generator hg hg0).mpr ⟨h.le, he⟩) ?_
  intro S _ hS
  obtain ⟨hAS, heS⟩ := (chart_le_iff_generator hg hg0).mp hS
  exact h.minimal S hAS ⟨g, heS⟩

lemma IsPoint.of_equiv (h : IsPoint A M R) (hne : N ≠ 0)
    (he : ∀ (S : Subalgebra k K) [IsLocalRing S], A ≤ S → (Principal S M ↔ Principal S N))
    [IsLocalRing R] :
    IsPoint A N R :=
  ⟨h.le, hne, (he _ h.le).mp h.principal, fun S _ hS hp ↦
    h.minimal S hS ((he S hS).mpr hp)⟩

lemma IsPoint.congr [IsLocalRing R] (h : IsPoint A M R) (he : extendSpan A M = extendSpan A N) :
    IsPoint A N R := by
  refine h.of_equiv ?_ ?_
  · rw [← extendSpan_ne_zero (A := A), ← he, extendSpan_ne_zero]
    exact h.ne_zero
  · intro S _ hS
    rw [Principal, Principal, extendSpan_eq_of_le hS he]

lemma IsPoint.mono_left (h : IsPoint A M R) (hAB : A ≤ B) (hBR : B ≤ R) :
    IsPoint B M R :=
  ⟨hBR, h.ne_zero, h.principal, fun S _ hS ↦ h.minimal S (hAB.trans hS)⟩

lemma IsPoint.restrict [IsLocalRing R] (h : IsPoint B M R) (hAB : PreservesLocalizations A B) :
    IsPoint A M R :=
  ⟨hAB.le.trans h.le, h.ne_zero, h.principal, fun S _ hAS hp hd ↦
    h.minimal S (hAB.le_of_dominatedBy h.le hAS hd) hp hd⟩

lemma IsPoint.localizationOf_of_unit [IsLocalRing R] (h : IsPoint A M R) (hle : M ≤ A.toSubmodule)
    (hu : UnitSpan R M) :
    LocalizationOf A R := by
  refine LocalizationOf.of_minimal h.le ?_
  intro S _ hS hd
  have huS := hd.of_unitSpan (fun _ hx ↦ hS (hle hx)) hu
  exact h.minimal S hS ⟨1, by rw [principalSpan_one]; exact huS.eq⟩ hd

lemma IsPoint.of_localization_of_principal (h : LocalizationOf A R) (hne : M ≠ 0) (hp : Principal R M) :
    IsPoint A M R :=
  ⟨h.le, hne, hp, fun _ _ hS _ ↦ h.minimal hS⟩

variable [IsLocalRing R]

lemma IsPoint.exists_localizationOf_chart (h : IsPoint A M R) :
    ∃ g ∈ M, g ≠ 0 ∧ LocalizationOf (chart A M g) R := by
  obtain ⟨g, hg, hg0, he⟩ := h.principal.exists_mem_ne_zero h.ne_zero
  exact ⟨_, hg, hg0, h.localizationOf_chart (mem_extendSpan A hg) he⟩

lemma IsPoint.essFiniteType [Algebra.FiniteType k A] (h : IsPoint A M R) (hm : FinitelyGenerated A M) :
    Algebra.EssFiniteType k R := by
  obtain ⟨g, -, hg0, hloc⟩ := h.exists_localizationOf_chart
  have := finiteType_chart hm hg0
  exact hloc.essFiniteType

lemma IsPoint.pow (h : IsPoint A M R) {n : ℕ} (hn : n ≠ 0) : IsPoint A (M ^ n) R :=
  h.of_equiv (pow_ne_zero _ h.ne_zero) fun _ _ _ ↦ (principal_pow_iff hn).symm

lemma IsPoint.of_pow {n : ℕ} (h : IsPoint A (M ^ n) R) (hn : n ≠ 0) : IsPoint A M R := by
  refine h.of_equiv ?_ fun _ _ _ ↦ principal_pow_iff hn
  rintro rfl
  exact h.ne_zero (zero_pow hn)

lemma exists_point_dominatedBy (h : A ≤ R) (hne : M ≠ 0) (hp : Principal R M) :
    ∃ S : Subalgebra k K, IsLocalRing S ∧ IsPoint A M S ∧ DominatedBy S R := by
  obtain ⟨g, hg, hg0, he⟩ := hp.exists_mem_ne_zero hne
  obtain ⟨_, _, hloc, hd⟩ :=
    exists_localizationOf_dominatedBy ((chart_le_iff_generator (mem_extendSpan A hg) hg0).mpr ⟨h, he⟩)
  exact ⟨_, ‹_›, IsPoint.of_localization hloc hg hg0, hd⟩

end OAI.AlgebraicGeometry.Blowup
