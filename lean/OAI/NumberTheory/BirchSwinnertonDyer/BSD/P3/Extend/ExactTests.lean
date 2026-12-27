module
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Exactness for a family of tests

A family `test : ∀ i, Y ⟶ V i` of outgoing evaluations on an object `Y`,
and an arrow `ι : X ⟶ Y` generating the simultaneous kernel on inputs
`Z` (that is, giving an exact sequence on hom-sets at `Y`).
We collect transfer methods including:

* after a fully faithful functor;
* reflection through a family of probes jointly detecting equality
  of certain types of morphisms (when `ι` splits);
* transport in the abelian setting through exact embeddings
  closed under subobjects;
* unrestricted kernel tests transported via exact functors between
  abelian categories preserving the relevant products.

We usually have `ι` mono; the definitions themselves do not impose this.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Extend

variable {C D : Type*} [Category* C] [Category* D]
  {X Y Z : C} {I : Type*} {V : I → C}

section
variable [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- `ι` generates the test kernel, on inputs `Z`. -/
structure ExactTests (ι : X ⟶ Y) (test : ∀ i, Y ⟶ V i) (Z : C) : Prop where
  vanish (i) : ι ≫ test i = 0
  lift (f : Z ⟶ Y) : (∀ i, f ≫ test i = 0) → ∃ g, g ≫ ι = f

namespace ExactTests

variable {ι : X ⟶ Y} {test : ∀ i, Y ⟶ V i}

theorem map_full (h : ExactTests ι test Z) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.Full] [F.Faithful] :
    ExactTests (F.map ι) (fun i => F.map (test i)) (F.obj Z) where
  vanish i := by rw [← F.map_comp, h.vanish, F.map_zero]
  lift f hf := by
    obtain ⟨f,rfl⟩ := F.map_surjective f
    obtain ⟨g,hg⟩ := h.lift f fun i => F.map_injective (by rw [F.map_comp, hf, F.map_zero])
    exact ⟨F.map g, by rw [← F.map_comp, hg]⟩

theorem iso {X' Y' Z' : C} {V' : I → C} {ι' : X' ⟶ Y'} {test' : ∀ i, Y' ⟶ V' i}
    (h : ExactTests ι' test' Z')
    (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') (v : ∀ i, V i ≅ V' i)
    (hι : ι ≫ y.hom = x.hom ≫ ι')
    (ht : ∀ i, test i ≫ (v i).hom = y.hom ≫ test' i) : ExactTests ι test Z where
  vanish i := by
    rw [← cancel_mono (v i).hom, Category.assoc, ht, ← Category.assoc, hι,
      Category.assoc, h.vanish, comp_zero, zero_comp]
  lift f hf := by
    obtain ⟨g,hg⟩ := h.lift (z.inv ≫ f ≫ y.hom) fun i => by
      rw [Category.assoc, Category.assoc, ← ht, ← Category.assoc f, hf, zero_comp, comp_zero]
    exact ⟨z.hom ≫ g ≫ x.inv, by
      rw [← cancel_mono y.hom, Category.assoc, hι, Category.assoc, Category.assoc,
        x.inv_hom_id_assoc, hg, z.hom_inv_id_assoc]⟩

theorem reflect {J : Type*} (F : J → C ⥤ D) [∀ j, (F j).PreservesZeroMorphisms]
    (h : ∀ j, ExactTests ((F j).map ι) (fun i => (F j).map (test i)) ((F j).obj Z))
    (joint0 : ∀ i (g : X ⟶ V i), (∀ j, (F j).map g = 0) → g = 0)
    (joint : ∀ f g : Z ⟶ Y, (∀ j, (F j).map f = (F j).map g) → f = g)
    (split : IsSplitMono ι) : ExactTests ι test Z where
  vanish i := joint0 i _ fun j => by rw [Functor.map_comp, (h j).vanish]
  lift f hf := by
    refine ⟨f ≫ retraction ι, joint _ _ fun j => ?_⟩
    obtain ⟨g,hg⟩ := (h j).lift ((F j).map f) fun i => by rw [← Functor.map_comp, hf, Functor.map_zero]
    rw [Functor.map_comp, Functor.map_comp, ← hg, Category.assoc g, ← Functor.map_comp,
      IsSplitMono.id, (F j).map_id, Category.comp_id]

end ExactTests

/-- Generates the simultaneous kernel (for all inputs). -/
def TestKernel (ι : X ⟶ Y) (test : ∀ i, Y ⟶ V i) : Prop :=
  ∀ Z, ExactTests ι test Z

end

namespace TestKernel
open Subobject

variable [Abelian C] [Abelian D] {ι : X ⟶ Y} [Mono ι] {test : ∀ i, Y ⟶ V i}

theorem lift_iff (f : Z ⟶ Y) :
    (∃ g, g ≫ ι = f) ↔ imageSubobject f ≤ imageSubobject ι := by
  rw [imageSubobject_mono ι, image_le_iff, mk_factors_iff]
  rfl

theorem iff_sub :
    TestKernel ι test ↔
      ∀ S, S ≤ imageSubobject ι ↔ ∀ i, S ≤ kernelSubobject (test i) := by
  constructor
  · intro h S
    constructor
    · exact fun k i => k.trans (image_le_kernel_iff.mpr ((h X).vanish i))
    · intro k
      have := (lift_iff S.arrow).mp ((h _).lift S.arrow (fun i => le_kernel_iff.mp (k i)))
      rwa [imageSubobject_mono, mk_arrow] at this
  · intro h Z
    exact ⟨fun i => image_le_kernel_iff.mp ((h _).mp le_rfl i),
      fun _ k => (lift_iff _).mpr ((h _).mpr fun i => image_le_kernel_iff.mpr (k i))⟩

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem map_sub [F.Faithful] (onto : Function.Surjective (fmap (X := Y) F))
    (h : TestKernel ι test) :
    TestKernel (F.map ι) (fun i => F.map (test i)) := by
  rw [iff_sub] at *
  intro S
  obtain ⟨T,rfl⟩ := onto S
  simp only [← fmap_kernel, ← fmap_image, fmap_le_fmap_iff]
  exact h T

variable [HasProduct V] [HasProduct (fun i => F.obj (V i))]
  [PreservesLimitsOfShape (Discrete I) F]

omit [Abelian C] [Abelian D] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
theorem map_lift_eq {Z : D} (f g : Z ⟶ F.obj Y)
    (h : ∀ i, f ≫ F.map (test i) = g ≫ F.map (test i)) :
    f ≫ F.map (Pi.lift test) = g ≫ F.map (Pi.lift test) := by
  rw [← cancel_mono (piComparison F V)]
  exact Pi.hom_ext _ _ fun i => by
    simp only [Category.assoc, piComparison_comp_π, ← F.map_comp, Pi.lift_comp_π, h]

omit [Abelian C] [Abelian D] [PreservesFiniteColimits F] in
theorem joint_map
    (joint : ∀ {Z} (f g : Z ⟶ Y), (∀ i, f ≫ test i = g ≫ test i) → f = g)
    {Z} (f g : Z ⟶ F.obj Y) (h : ∀ i, f ≫ F.map (test i) = g ≫ F.map (test i)) : f = g := by
  have : Mono (Pi.lift test) := ⟨fun x y k => joint x y fun i => by
    rw [← Pi.lift_comp_π test i, ← Category.assoc, k, Category.assoc]⟩
  exact (cancel_mono _).1 (map_lift_eq F f g h)

theorem map_limits (h : TestKernel ι test) :
    TestKernel (F.map ι) (fun i => F.map (test i)) := by
  intro Z
  refine ⟨fun i => by rw [← F.map_comp, (h X).vanish, F.map_zero], ?_⟩
  intro f hf
  have k : kernelSubobject (Pi.lift test) ≤ imageSubobject ι := by
    refine (iff_sub.mp h _).mpr fun i => le_kernel_iff.mpr ?_
    rw [← Pi.lift_comp_π test i, ← Category.assoc, le_kernel_iff.mp le_rfl, zero_comp]
  have e : f ≫ F.map (Pi.lift test) = 0 :=
    (map_lift_eq F f 0 (by simpa using hf)).trans zero_comp
  rw [lift_iff, ← fmap_image]
  apply le_trans _ (fmap_mono F k)
  rwa [fmap_kernel, image_le_kernel_iff]

end TestKernel
end BSD.P3.Extend

end OAI.NumberTheory.BirchSwinnertonDyer
