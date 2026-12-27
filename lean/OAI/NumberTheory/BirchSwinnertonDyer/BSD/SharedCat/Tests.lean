module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Testing families
Small interface for transporting exactness tests on a quiver of objects in
a distinguished class. In application: represented objects of exact-category
envelopes and their evaluations at placements.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

open scoped ZeroObject

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Closure under finite sums and isomorphisms. -/
structure SumClosed (P : ObjectProperty C) : Prop where
  zero : P 0
  biprod {X Y} : P X → P Y → P (X ⊞ Y)
  iso {X Y} (e : X ≅ Y) : P X → P Y

namespace SumClosed

variable {P : ObjectProperty C} (h : SumClosed P)
include h

lemma containsZero : P.ContainsZero :=
  ⟨⟨0, isZero_zero C, h.zero⟩⟩

lemma closedIso : P.IsClosedUnderIsomorphisms :=
  ⟨@h.iso⟩

lemma closedBinary : P.IsClosedUnderBinaryProducts := by
  constructor
  rintro X ⟨d⟩
  let l := (IsLimit.postcomposeHomEquiv (diagramIsoPair d.diag) _).symm d.isLimit
  exact h.iso ((BinaryBiproduct.isLimit _ _).conePointUniqueUpToIso l)
      (h.biprod (d.prop_diag_obj _) (d.prop_diag_obj _))

lemma closedFinite [HasFiniteProducts C] : P.IsClosedUnderFiniteProducts := by
  have := h.containsZero
  have := h.closedIso
  have := h.closedBinary
  exact .mk'

lemma zero_of {X : C} (hX : IsZero X) : P X :=
  h.iso ((isZero_zero _).iso hX) h.zero

lemma biproduct [HasFiniteProducts C] {ι : Type*} [Finite ι]
    {f : ι → C} [HasBiproduct f] (hf : ∀ i, P (f i)) : P (⨁ f) := by
  have := h.closedFinite
  exact P.prop_of_isLimit_fan (biproduct.isLimit _) hf

end SumClosed

end

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] {ι : Type*}

/--
Joint testing hypothesis on an additive class `P`: a family of additive
(typically exact) functors reflects equality of maps and middle exactness
between objects in `P`, with admissible kernels and cokernels again in `P`.
-/
structure Tests (P : ObjectProperty C) (T : ι → C ⥤ D) [∀ i, (T i).Additive] : Prop
    extends SumClosed P where
  map_zero_reflect {X Y} (f : X ⟶ Y) (hX : P X) (hY : P Y)
    (hf : ∀ i, (T i).map f = 0) : f = 0
  lift_reflect (S : ShortComplex C) (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃)
    (h : ∀ i, (S.map (T i)).Exact) : S.Exact ∧ P (kernel S.f)
  kernel_epi {X Y} (f : X ⟶ Y) (hX : P X) (hY : P Y) [Epi f] : P (kernel f)
  cokernel_mono {X Y} (f : X ⟶ Y) (hX : P X) (hY : P Y) [Mono f] : P (cokernel f)

namespace Tests

variable {P : ObjectProperty C} {T : ι → C ⥤ D} [∀ i, (T i).Additive]
  (t : Tests P T) {X Y : C}

include t

lemma exact_reflect (S : ShortComplex C) (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃)
    (h : ∀ i, (S.map (T i)).Exact) : S.Exact :=
  (t.lift_reflect S h₁ h₂ h₃ h).1

lemma eq_reflect (hX : P X) (hY : P Y) {f g : X ⟶ Y} (h : ∀ i, (T i).map f = (T i).map g) :
    f = g := by
  apply sub_eq_zero.mp
  refine t.map_zero_reflect _ hX hY fun i => ?_
  rw [Functor.map_sub, h i, sub_self]

lemma mono_reflect (f : X ⟶ Y) (hX : P X) (hY : P Y)
    (h : ∀ i, Mono ((T i).map f)) : Mono f := by
  let S : ShortComplex C := .mk (0 : 0 ⟶ X) f (zero_comp)
  refine (S.exact_iff_mono rfl).1 ?_
  refine t.exact_reflect S t.zero hX hY fun i => ?_
  exact ((S.map (T i)).exact_iff_mono ((T i).map_zero _ _)).2 (h i)

lemma epi_reflect (f : X ⟶ Y) (hX : P X) (hY : P Y)
    (h : ∀ i, Epi ((T i).map f)) : Epi f := by
  let S : ShortComplex C := .mk f (0 : Y ⟶ 0) (comp_zero)
  refine (S.exact_iff_epi rfl).1 ?_
  refine t.exact_reflect S hX hY t.zero fun i => ?_
  exact ((S.map (T i)).exact_iff_epi ((T i).map_zero _ _)).2 (h i)

lemma isIso_reflect (f : X ⟶ Y) (hX : P X) (hY : P Y)
    (h : ∀ i, IsIso ((T i).map f)) : IsIso f := by
  have := t.mono_reflect f hX hY (fun _ => inferInstance)
  have := t.epi_reflect f hX hY (fun _ => inferInstance)
  exact isIso_of_mono_of_epi f

lemma isZero_reflect (hX : P X) (h : ∀ i, IsZero ((T i).obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact t.map_zero_reflect _ hX hX fun i => (h i).eq_of_src _ _

lemma shortExact_reflect (S : ShortComplex C) (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃)
    (h : ∀ i, (S.map (T i)).ShortExact) : S.ShortExact where
  exact := t.exact_reflect S h₁ h₂ h₃ fun i => (h i).exact
  mono_f := t.mono_reflect _ h₁ h₂ fun i => (h i).mono_f
  epi_g := t.epi_reflect _ h₂ h₃ fun i => (h i).epi_g

lemma exactAt_reflect {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c)
    (hK : ∀ j, P (K.X j)) (j : I)
    (h : ∀ i, (((T i).mapHomologicalComplex _).obj K).ExactAt j) :
    K.ExactAt j :=
  t.exact_reflect (K.sc j) (hK _) (hK _) (hK _) h

/-- For representing the defect in a separated Mayer--Vietoris square. -/
lemma homology_short (S : ShortComplex C) [Mono S.f] [Epi S.g]
    (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.homology := by
  have := mono_of_mono_fac S.toCycles_i
  exact t.iso ((cokernelIsCokernel S.toCycles).coconePointUniqueUpToIso S.homologyIsCokernel)
    (t.cokernel_mono _ h₁ (t.iso S.cyclesIsoKernel.symm (t.kernel_epi _ h₂ h₃)))

lemma homology_short_zero_reflect {S S' : ShortComplex C} (φ : S ⟶ S')
    (hS : P S.homology) (hS' : P S'.homology)
    [∀ i, PreservesFiniteLimits (T i)] [∀ i, PreservesFiniteColimits (T i)]
    (h : ∀ i, ShortComplex.homologyMap ((T i).mapShortComplex.map φ) = 0) :
    ShortComplex.homologyMap φ = 0 := by
  refine t.map_zero_reflect _ hS hS' fun i => ?_
  rw [← cancel_mono (S'.mapHomologyIso (T i)).inv, zero_comp,
    ShortComplex.mapHomologyIso_inv_naturality]
  erw [h i, comp_zero]

lemma epi_factor (f : X ⟶ Y) [Epi f] {Z} (g : X ⟶ Z)
    (hX : P X) (hY : P Y) (hZ : P Z)
    (h : ∀ i, ∃ k, (T i).map f ≫ k = (T i).map g) :
    ∃ k, f ≫ k = g := by
  refine ⟨_, Abelian.comp_epiDesc f g ?_⟩
  refine t.map_zero_reflect _ (t.kernel_epi f hX hY) hZ fun i => ?_
  obtain ⟨k, hk⟩ := h i
  rw [Functor.map_comp, ← hk, ← Category.assoc, ← Functor.map_comp, kernel.condition,
    Functor.map_zero, zero_comp]

lemma mono_factor (f : X ⟶ Y) [Mono f] {Z} (g : Z ⟶ Y)
    (hX : P X) (hY : P Y) (hZ : P Z)
    (h : ∀ i, ∃ k, k ≫ (T i).map f = (T i).map g) :
    ∃ k, k ≫ f = g := by
  refine ⟨_, Abelian.monoLift_comp f g ?_⟩
  refine t.map_zero_reflect _ hZ (t.cokernel_mono f hX hY) fun i => ?_
  obtain ⟨k, hk⟩ := h i
  rw [Functor.map_comp, ← hk, Category.assoc, ← Functor.map_comp, cokernel.condition,
    Functor.map_zero, comp_zero]

end Tests

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
