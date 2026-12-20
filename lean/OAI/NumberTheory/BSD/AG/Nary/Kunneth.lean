module
public import OAI.NumberTheory.BSD.AG.Nary.Product
public import OAI.NumberTheory.BSD.AG.Nary.Defs

/-!
# Künneth for finite products (API)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

section
variable (A : Type) [CommRing A] {I : Type} [Fintype I]
variable {P : Space} {X : I → Space} [Over A P] [∀ i, Over A (X i)]
variable (p : ∀ i, Hom P (X i))

def VBKunneth : Prop :=
  ∀ E : ∀ i, VB (X i),
    ∃ e : PiTensorProduct A (fun i => (E i).Γ) ≃ₗ[A]
        (VB.prodTensor (fun i => (E i).pull (p i))).Γ,
      ∀ (s : ∀ i, (E i).Γ) (j : ∀ i, (E i).ι),
        (e (PiTensorProduct.tprod A s)).val j =
          ∏ i, (p i).val ((s i).val (j i))

def LineKunneth : Prop :=
  ∀ L : ∀ i, Line (X i),
    ∃ e : PiTensorProduct A (fun i => (L i).Γ) ≃ₗ[A]
        (∑ i, (L i).pull (p i)).Γ,
      ∀ s : ∀ i, (L i).Γ,
        (e (PiTensorProduct.tprod A s)).val =
          ∏ i, (p i).val (s i).val

variable {A p}

def VBKunneth.equiv (h : VBKunneth A p) (E : ∀ i, VB (X i)) :
    PiTensorProduct A (fun i => (E i).Γ) ≃ₗ[A]
        (VB.prodTensor (fun i => (E i).pull (p i))).Γ :=
  (h E).choose

theorem VBKunneth.equiv_tprod (h : VBKunneth A p) {E : ∀ i, VB (X i)}
    (s : ∀ i, (E i).Γ) (j : ∀ i, (E i).ι) :
    (h.equiv E (PiTensorProduct.tprod A s)).val j =
      ∏ i, (p i).val ((s i).val (j i)) :=
  (h E).choose_spec s j

def LineKunneth.equiv (h : LineKunneth A p) (L : ∀ i, Line (X i)) :
    PiTensorProduct A (fun i => (L i).Γ) ≃ₗ[A] (∑ i, (L i).pull (p i)).Γ :=
  (h L).choose

theorem LineKunneth.equiv_tprod (h : LineKunneth A p) {L : ∀ i, Line (X i)}
    (s : ∀ i, (L i).Γ) :
    (h.equiv L (PiTensorProduct.tprod A s)).val =
      ∏ i, (p i).val (s i).val :=
  (h L).choose_spec s

theorem LineKunneth.section_iff (h : LineKunneth A p) (L : ∀ i, Line (X i))
    (s : Val P) :
    (∑ i, (L i).pull (p i)).Section s ↔
      s ∈ Submodule.span A (Set.range (fun t : ∀ i, (L i).Γ => ∏ i, (p i).val (t i).val)) := by
  let S := Set.range (fun t : ∀ i, (L i).Γ => ∏ i, (p i).val (t i).val)
  let M := (∑ i, (L i).pull (p i)).sections.restrictScalars A
  change s ∈ M ↔ s ∈ Submodule.span A S
  constructor
  · intro hs
    have aux (x : PiTensorProduct A (fun i => (L i).Γ)) :
        (h.equiv L x).val ∈ Submodule.span A S := by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r t =>
        rw [map_smul, Submodule.coe_smul_of_tower, h.equiv_tprod]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    have := aux ((h.equiv L).symm ⟨s, hs⟩)
    rwa [LinearEquiv.apply_symm_apply] at this
  · suffices Submodule.span A S ≤ M from fun hs => this hs
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [← h.equiv_tprod]
    exact (h.equiv L _).property

end

/-- Künneth for finite products of QCS spaces over a field. -/
class FiniteKunneth : Prop where
  formula : ∀ {K : Type} [Field K] {I : Type} [Fintype I]
    {P : Space} {X : I → Space} [Over K P] [∀ i, Over K (X i)] [∀ i, QCS (X i)]
    {p : ∀ i, Hom P (X i)},
    IsPi K p → VBKunneth K p ∧ HomKunneth K p ∧ LineKunneth K p

variable [FiniteKunneth] {K : Type} [Field K] {I : Type}
variable {P : Space} {X : I → Space} [Over K P] [∀ i, Over K (X i)] [∀ i, QCS (X i)]
variable {p : ∀ i, Hom P (X i)}

theorem IsPi.vbKunneth [Fintype I] (e : IsPi K p) : VBKunneth K p :=
  (FiniteKunneth.formula e).1

theorem IsPi.homKunneth [Finite I] (e : IsPi K p) : HomKunneth K p :=
  letI := Fintype.ofFinite I
  (FiniteKunneth.formula e).2.1

theorem IsPi.lineKunneth [Fintype I] (e : IsPi K p) : LineKunneth K p :=
  (FiniteKunneth.formula e).2.2

end OAI.NumberTheory.BSD.AG
