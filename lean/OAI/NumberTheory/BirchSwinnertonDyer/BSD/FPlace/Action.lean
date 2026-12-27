module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Coset

/-!
# Conjugation and Frobenius
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace

variable (K : Type) [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L] (w : FPlace L)

omit [NumberField K] in
lemma lower_zero : w.lower K 0 = w.inertiaOver K := lower_zero_eq ..

lemma upper_nonpos {r : ℝ} (hr : r ≤ 0) :
    w.upper K r = w.inertiaOver K :=
  (upper_nonpos_eq K w hr).trans (w.lower_zero K)

lemma upper_le (r : ℝ) : w.upper K r ≤ w.inertiaOver K := by
  rw [← lower_zero]
  exact upper_le_lower_zero ..

variable {K}

open NumberField
open scoped Pointwise

section
omit [NumberField K]

lemma lower_smul (σ : Gal(L/K)) (i : ℕ) :
    (σ • w).lower K i = (w.lower K i).map (MulAut.conj σ).toMonoidHom := by
  ext g
  obtain ⟨g, rfl⟩ := (MulAut.conj σ).surjective g
  have hI : (σ • w.asIdeal) ^ (i+1) = σ • (w.asIdeal ^ (i+1)) := by
    simp [Ideal.pointwise_smul_def]
  change (MulAut.conj σ).toMonoidHom g ∈ _ ↔ (MulAut.conj σ).toMonoidHom g ∈ _
  rw [Subgroup.mem_map_iff_mem (by exact (MulAut.conj σ).injective), mem_lower, mem_lower]
  conv_lhs =>
    rw [(MulAction.toPerm σ).surjective.forall]
  refine forall_congr' fun x => ?_
  change (σ * g * σ⁻¹) • σ • x - σ • x ∈ _ ↔ _
  rw [mul_smul, inv_smul_smul, mul_smul, ← smul_sub, asIdeal_smul, hI,
    Ideal.smul_mem_pointwise_smul_iff]

lemma upper_smul (σ : Gal(L/K)) (r : ℝ) :
    (σ • w).upper K r = (w.upper K r).map (MulAut.conj σ).toMonoidHom := by
  have hi (i) : Nat.card ((σ • w).lower K i) = Nat.card (w.lower K i) := by
    rw [lower_smul, Subgroup.card_map_of_injective (by exact (MulAut.conj σ).injective)]
  simp only [upper, Common.Herbrand.upper, Common.Herbrand.phi, hi]
  rw [lower_smul]

lemma inertiaOver_smul (σ : Gal(L/K)) :
    (σ • w).inertiaOver K = (w.inertiaOver K).map (MulAut.conj σ).toMonoidHom := by
  simpa only [lower_zero] using w.lower_smul σ 0

lemma card_inertiaOver_smul (σ : Gal(L/K)) :
    Nat.card ((σ • w).inertiaOver K) = Nat.card (w.inertiaOver K) := by
  rw [inertiaOver_smul, Subgroup.card_map_of_injective (by exact (MulAut.conj σ).injective)]

lemma card_upper_smul (σ : Gal(L/K)) (r : ℝ) :
    Nat.card ((σ • w).upper K r) = Nat.card (w.upper K r) := by
  rw [upper_smul, Subgroup.card_map_of_injective (by exact (MulAut.conj σ).injective)]

end

variable [IsGalois K L]

lemma mem_frobCoset_of_isArithFrobAt {σ : Gal(L/K)}
    (h : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    σ ∈ w.frobCoset K 1 := by
  have h' := IsArithFrobAt.mul_inv_mem_inertia h (w.frobOver_spec K)
  rw [mem_frobCoset, zpow_one]
  simpa [mul_assoc] using w.conj_inertiaOver K h'
    ((w.decompOver K).inv_mem (w.frobOver_mem K))

lemma frobCoset_eq_image
    {E : Type} [Field E] [NumberField E] [Places E] [Algebra K E] [IsGalois K E]
    (u : FPlace E) (φ : Gal(L/K) →* Gal(E/K))
    (hi : (w.inertiaOver K).map φ = u.inertiaOver K)
    (hf : φ (w.frobOver K) ∈ u.frobCoset K 1)
    (n : ℤ) :
    u.frobCoset K n = φ '' w.frobCoset K n := by
  have hn : φ (w.frobOver K ^ n) ∈ u.frobCoset K n := by
    simpa using u.zpow_mem_frobCoset K hf n
  ext g
  rw [u.mem_frobCoset_iff K hn, ← hi]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨w.frobOver K ^ n * x, by simpa [mem_frobCoset] using hx, ?_⟩
    rw [map_mul, he, mul_inv_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (w.mem_frobCoset K).mp hx, by rw [map_mul, map_inv]⟩

lemma frobCoset_smul (σ : Gal(L/K)) (n : ℤ) :
    (σ • w).frobCoset K n = (MulAut.conj σ) '' w.frobCoset K n := by
  apply frobCoset_eq_image _ _ (MulAut.conj σ).toMonoidHom (w.inertiaOver_smul σ).symm
  apply mem_frobCoset_of_isArithFrobAt
  rw [asIdeal_smul]
  exact IsArithFrobAt.conj (w.frobOver_spec K) σ

variable (K)

private lemma generates_residue {k l : Type*} [Field k] [Finite k] [Field l] [Finite l]
    [Algebra k l] (g : Gal(l/k)) (h : ∀ x, g x = x ^ Nat.card k) :
    orderOf g = Module.finrank k l ∧ Subgroup.zpowers g = ⊤ := by
  let := Fintype.ofFinite k
  have ho : orderOf g = Module.finrank k l := by
    have he : g = FiniteField.frobeniusAlgEquivOfAlgebraic k l :=
      AlgEquiv.ext fun x => by
        rw [h, Nat.card_eq_fintype_card, FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
    rw [he, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  refine ⟨ho, Subgroup.eq_top_of_card_eq _ ?_⟩
  refine le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective) ?_
  rw [Nat.card_zpowers, ho, Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le

attribute [local instance] Ideal.Quotient.field in
private lemma residue_step :
    (∀ n : ℤ, 1 ∈ w.frobCoset K n ↔ (w.inertiaDeg K : ℤ) ∣ n) ∧
    (∀ g ∈ w.decompOver K, ∃ n : ℤ, g ∈ w.frobCoset K n) := by
  let P := w.asIdeal.under (𝓞 K)
  have : P.IsMaximal := Ideal.IsMaximal.under _ _
  have : Finite (𝓞 K ⧸ P) :=
    Finite.of_injective _ Ideal.algebraMap_quotient_injective
  let f : w.decompOver K := ⟨_, w.frobOver_mem K⟩
  let φ : w.decompOver K →* Gal((𝓞 L ⧸ w.asIdeal)/(𝓞 K ⧸ P)) :=
    Ideal.Quotient.stabilizerHom _ _ _
  have hk (g : w.decompOver K) :
      (g : Gal(L/K)) ∈ w.inertiaOver K ↔ φ g = 1 := by
    change _ ↔ g ∈ (Ideal.Quotient.stabilizerHom w.asIdeal P Gal(L/K)).ker
    rw [Ideal.Quotient.ker_stabilizerHom]
    rfl
  obtain ⟨ho, hz⟩ := generates_residue (φ f) (by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact AlgHom.IsArithFrobAt.mk_apply (w.frobOver_spec K) x)
  have he (g : w.decompOver K) (n : ℤ) :
      (g : Gal(L/K)) ∈ w.frobCoset K n ↔ φ f ^ n = φ g := by
    exact (hk ((f^n)⁻¹ * g)).trans (by rw [map_mul, map_inv, map_zpow, inv_mul_eq_one])
  constructor
  · intro n
    exact (he 1 n).trans (by
      rw [map_one, ← orderOf_dvd_iff_zpow_eq_one, ho,
        inertiaDeg, Ideal.inertiaDeg_eq_of_isMaximal P])
  · intro g hg
    have : φ ⟨g,hg⟩ ∈ Subgroup.zpowers (φ f) := by rw [hz]; trivial
    obtain ⟨n,hn⟩ := this
    exact ⟨n, (he ⟨g,hg⟩ n).mpr hn⟩

lemma one_mem_frobCoset (n : ℤ) :
    1 ∈ w.frobCoset K n ↔ (w.inertiaDeg K : ℤ) ∣ n :=
  (w.residue_step K).1 n

lemma iUnion_frobCoset :
    ⋃ n, w.frobCoset K n = w.decompOver K := by
  apply Set.Subset.antisymm (Set.iUnion_subset (fun _ => w.frobCoset_subset K))
  exact fun g hg => Set.mem_iUnion.mpr ((w.residue_step K).2 g hg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace
