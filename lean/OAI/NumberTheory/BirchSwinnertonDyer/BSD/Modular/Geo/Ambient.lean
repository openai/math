module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Large ambient fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Cardinal

/-- In pointwise algebra, extend homomorphisms on small subfields using
the large transcendence degree. Here small always means at most continuum. -/
class Ambient (F : Type) [Field F] [IsAlgClosed F] : Prop where
  big : 𝔠 < #F

def Modest (α : Type) : Prop := #α ≤ 𝔠

variable {α β : Type}

lemma Modest.of_injective (h : Modest β) {f : α → β} (hf : Function.Injective f) :
    Modest α := (mk_le_of_injective hf).trans h

lemma Modest.of_surjective (h : Modest α) {f : α → β} (hf : Function.Surjective f) :
    Modest β := (mk_le_of_surjective hf).trans h

lemma Modest.range (h : Modest α) (f : α → β) :
    Modest (Set.range f) := h.of_surjective Set.rangeFactorization_surjective

lemma Modest.prod (h : Modest α) (g : Modest β) : Modest (α × β) := by
  rw [Modest,mk_prod,lift_id,lift_id]; exact mul_le_of_le aleph0_lt_continuum.le h g

lemma Modest.arrow (h : Modest β) [Countable α] : Modest (α → β) := by
  rw [Modest,mk_arrow,lift_id,lift_id]
  exact (power_le_power_right h).trans
    ((power_le_power_left continuum_ne_zero (mk_le_aleph0 (α := α))).trans (by simp))

lemma Modest.polynomial [Semiring α] (h : Modest α) : Modest (Polynomial α) :=
  Polynomial.cardinalMk_le_max.trans (max_le h aleph0_lt_continuum.le)

variable {K L F : Type} [Field K] [Field L] [Field F]

lemma Modest.algebraic [Algebra K L] [Algebra.IsAlgebraic K L] (h : Modest K) :
    Modest L :=
  (Algebra.IsAlgebraic.cardinalMk_le_max K L).trans (max_le h aleph0_lt_continuum.le)

namespace Ambient

variable [IsAlgClosed F] [Ambient F]

lemma full {R : Type} [CommRing R] [Algebra R F] (h : Modest R)
    {s : Set F} (hs : IsTranscendenceBasis R (Subtype.val : s → F)) :
    #s = #F := by
  have hb : 𝔠 < #F := big
  refine le_antisymm (mk_le_of_injective Subtype.val_injective) ?_
  contrapose! hb
  exact le_of_not_gt fun ha =>
    (IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs).not_gt
      (max_lt (max_lt (lt_of_le_of_lt h ha) hb) (aleph0_lt_continuum.trans ha))

private lemma hom [Algebra K F] [Algebra K L] (hK : Modest K) (hL : Modest L) :
    Nonempty (L →ₐ[K] F) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K F
  obtain ⟨e⟩ : #s ≤ #t := by
    rw [full hK ht]
    exact (mk_le_of_injective Subtype.val_injective).trans (le_trans hL big.le)
  let A := Algebra.adjoin K (Set.range (Subtype.val : s → L))
  let y := Subtype.val ∘ e
  let B := Algebra.adjoin K (Set.range y)
  have hy : AlgebraicIndependent K y := ht.1.comp e e.injective
  let g : A ≃ₐ[K] B := hs.1.aevalEquiv.symm.trans hy.aevalEquiv
  let := (B.val.comp g.toAlgHom).toRingHom.toAlgebra
  have : Module.IsTorsionFree A F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (Subtype.val_injective.comp g.injective)
  have : IsScalarTower K A F := IsScalarTower.of_algebraMap_eq fun a =>
    ((B.val.comp g.toAlgHom).commutes a).symm
  have : Algebra.IsAlgebraic A L := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : L →ₐ[A] F).restrictScalars K⟩

lemma extend (hK : Modest K) (hL : Modest L) (i : K →+* L) (f : K →+* F) :
    ∃ g : L →+* F, ∀ x, g (i x) = f x := by
  let := i.toAlgebra
  let := f.toAlgebra
  obtain ⟨g⟩ := hom (F := F) hK hL
  exact ⟨g.toRingHom,g.commutes⟩

section
variable {R : Type} [CommRing R] [IsDomain R]

private lemma ext_aux [IsAlgClosed L] [Ambient L]
    (h : Modest R) (he : #F = #L)
    (f : R →+* F) (g : R →+* L) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : F ≃+* L, ∀ x, σ (f x) = g x := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Module.IsTorsionFree R F := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R L
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by rw [← Cardinal.eq,full h hs,full h ht,he]
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → F))
  let B := Algebra.adjoin R (Set.range (Subtype.val : t → L))
  let p : A ≃ₐ[R] B := hs.1.aevalEquiv.symm.trans <|
    (MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv
  have : IsAlgClosure A F := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv F L p.toRingEquiv, fun x => ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap F L p.toRingEquiv
    (algebraMap R A x)).trans (congrArg (algebraMap B L) (p.commutes x))

lemma move_ring (h : Modest R) (f g : R →+* F)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : F ≃+* F, ∀ x, σ (f x) = g x := ext_aux h rfl f g hf hg
end

lemma move (h : Modest K) (f g : K →+* F) :
    ∃ σ : F ≃+* F, ∀ x, σ (f x) = g x := move_ring h f g f.injective g.injective

end Ambient

/-- Pointwise fixing. -/
def Fixes (E : Subfield F) (σ : F ≃+* F) : Prop := ∀ x ∈ E, σ x = x

namespace Fixes

variable {E E' : Subfield F} {σ τ : F ≃+* F}

lemma one : Fixes E 1 := fun _ _ => rfl

lemma mul (h : Fixes E σ) (g : Fixes E τ) : Fixes E (σ*τ) := fun x hx =>
  (congrArg σ (g x hx)).trans (h x hx)

lemma inv (h : Fixes E σ) : Fixes E σ⁻¹ :=
  fun x hx => σ.injective ((σ.apply_symm_apply x).trans (h x hx).symm)

lemma mono (h : Fixes E σ) (le : E' ≤ E) : Fixes E' σ :=
  fun x hx => h x (le hx)

lemma conjugate (h : Fixes E σ) (m : Set.MapsTo τ E' E) : Fixes E' (τ⁻¹*σ*τ) :=
  fun x hx => (congrArg τ.symm (h _ (m hx))).trans (τ.symm_apply_apply x)

lemma eq_iff : Fixes E (σ⁻¹*τ) ↔ ∀ x ∈ E, τ x = σ x :=
  forall₂_congr fun _ _ => σ.symm_apply_eq

lemma mem (h : Fixes E σ) (x : E) : σ x = x := h _ x.property

end Fixes

def conjugates (E : Subfield F) (x : F) : Set F :=
  {y | ∃ σ, Fixes E σ ∧ σ x = y}

lemma mem_conjugates (E : Subfield F) (x : F) : x ∈ conjugates E x :=
  ⟨1,Fixes.one,rfl⟩

namespace Ambient

open Polynomial IntermediateField

variable [IsAlgClosed F] [Ambient F] {x : F} {E : Subfield F}

lemma moved_trans (h : Modest E) {y : F}
    (hx : Transcendental E x) (hy : Transcendental E y) : y ∈ conjugates E x := by
  obtain ⟨σ,e⟩ := move_ring h.polynomial (aeval x).toRingHom (aeval y).toRingHom
    (transcendental_iff_injective.mp hx) (transcendental_iff_injective.mp hy)
  refine ⟨σ,fun a ha => ?_,?_⟩
  · have eh : σ (algebraMap _ _ (⟨a,ha⟩ : E)) = algebraMap _ _ (⟨a,ha⟩ : E) := by
      simpa using e (C ⟨a,ha⟩)
    exact eh
  · simpa using e X

lemma integral (h : Modest E) (hf : (conjugates E x).Finite) : IsIntegral E x := by
  apply IsAlgebraic.isIntegral
  by_contra hx
  change Transcendental E x at hx
  have hi : Function.Injective (fun n : ℕ => x ^ (n+1)) := by
    intro n m en
    have e : (X : Polynomial E)^(n+1) = X^(m+1) :=
      transcendental_iff_injective.mp hx (by simpa using en)
    simpa using congrArg natDegree e
  exact Set.infinite_range_of_injective hi (hf.subset (by
    rintro _ ⟨n,rfl⟩; exact moved_trans h hx (hx.pow (by omega))))

lemma moved_root (h : Modest E) (hx : IsIntegral E x)
    {y : F} (hy : y ∈ (minpoly E x).aroots F) :
    y ∈ conjugates E x := by
  let f := (algHomAdjoinIntegralEquiv _ hx).symm ⟨y,hy⟩
  have e : f (AdjoinSimple.gen E x) = y :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ..
  have := adjoin.finiteDimensional hx
  obtain ⟨σ,hσ⟩ := move h.algebraic (algebraMap _ F) f.toRingHom
  refine ⟨σ,fun a ha => ?_,(hσ (AdjoinSimple.gen E x)).trans e⟩
  exact (hσ (algebraMap _ _ (⟨a,ha⟩ : E))).trans (f.commutes _)

lemma fixed_pow (h : Modest E) (p : ℕ) [ExpChar F p]
    (hx : ∀ σ, Fixes E σ → σ x = x) :
    ∃ n : ℕ, x ^ (p ^ n) ∈ E := by
  classical
  have : ExpChar E p := E.subtype.expChar E.subtype_injective p
  have hi : conjugates E x ⊆ {x} := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact hx σ hσ
  have ha := integral h ((Set.finite_singleton x).subset hi)
  have : (minpoly E x).natSepDegree = 1 := by
    rw [natSepDegree_eq_of_isAlgClosed F,Finset.card_eq_one]
    refine ⟨x, Finset.ext fun y => ?_⟩
    rw [Multiset.mem_toFinset,Finset.mem_singleton]
    refine ⟨fun hy => hi (moved_root h ha hy),?_⟩
    rintro rfl; exact mem_aroots.mpr ⟨minpoly.ne_zero ha,minpoly.aeval ..⟩
  obtain ⟨n,a,e⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).mp this
  exact ⟨n, e ▸ a.property⟩

lemma fixed [CharZero F] (h : Modest E) (hx : ∀ σ, Fixes E σ → σ x = x) :
    x ∈ E := by
  obtain ⟨n,hn⟩ := fixed_pow h 1 hx
  simpa using hn

lemma in_range_pow (p : ℕ) [ExpChar F p] (h : Modest K) (f : K →+* F)
    (hx : ∀ σ : F ≃+* F, (∀ a, σ (f a) = f a) → σ x = x) :
    ∃ n : ℕ, x ^ (p ^ n) ∈ Set.range f :=
  fixed_pow (E := f.fieldRange) (h.range f) p fun σ hσ =>
    hx σ fun a => hσ _ ⟨a,rfl⟩

lemma in_range [CharZero F] (h : Modest K) (f : K →+* F)
    (hx : ∀ σ : F ≃+* F, (∀ a, σ (f a) = f a) → σ x = x) : x ∈ Set.range f := by
  obtain ⟨n,hn⟩ := in_range_pow 1 h f hx
  simpa using hn


lemma degree_le [CharZero F] (h : Modest E) (hf : (conjugates E x).Finite) :
    (minpoly E x).natDegree ≤ (conjugates E x).ncard := by
  classical
  have hi := integral h hf
  rw [← natSepDegree_eq_natDegree_of_separable _ (minpoly.irreducible hi).separable,
    natSepDegree_eq_of_isAlgClosed F,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun _ hy => moved_root h hi (Multiset.mem_toFinset.mp hy)) hf

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
