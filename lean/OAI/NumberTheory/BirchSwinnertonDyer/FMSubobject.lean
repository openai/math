module

public import OAI.NumberTheory.BirchSwinnertonDyer.Limits
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Elements and subobjects

`S : Subobject X` is determined by the submodule of `El X` consisting of elements
in its image. We write `x ∈ S`. This gives a concrete calculus for **finite**
sums, intersections, images and preimages. Use `FM.le_iff` on a goal `S ≤ T`,
or `FM.ext_iff` on `S = T`. `simp` knows finite membership rules.

Note: elements of a subobject *as an object* have type `El (S : C)`, not `El S`,
due to coercion inference. To transfer to ambient elements use `ap S.arrow`.
Membership reduces to `∃ s, ap S.arrow s = x`.

Caveats: not every submodule comes from a subobject; membership does not in
general compute infinitary meets/joins.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

instance : Membership (El X) (Subobject X) where
  mem S x := ∃ s, ap S.arrow s = x

variable {S T : Subobject X} {x : El X}

lemma mem_iff : x ∈ S ↔ ∃ s, ap S.arrow s = x :=
  Iff.rfl

@[simp] lemma arrow_mem (S : Subobject X) (s : El (S : C)) : ap S.arrow s ∈ S :=
  ⟨s, rfl⟩

lemma ap_proj_eq_zero : ap S.proj x = 0 ↔ x ∈ S :=
  cokernel_iff _ _

@[simp] lemma ap_ofLE (h : S ≤ T) (s : El (S : C)) :
    ap T.arrow (ap (S.ofLE T h) s) = ap S.arrow s := by
  rw [← ap_comp, Subobject.ofLE_arrow]

@[simp] lemma ap_factorThru (S : Subobject Y) (f : X ⟶ Y) (h : S.Factors f) (x : El X) :
    ap S.arrow (ap (S.factorThru f h) x) = ap f x := by
  rw [← ap_comp, Subobject.factorThru_arrow]

lemma factors_iff (S : Subobject Y) (f : X ⟶ Y) :
    S.Factors f ↔ ∀ x, ap f x ∈ S := by
  refine ⟨fun h x => ⟨_, ap_factorThru S f h x⟩, fun h => ?_⟩
  have hg : f ≫ cokernel.π S.arrow = 0 := by
    apply ap_ext
    intro x
    rw [ap_comp, ap_zero]
    exact ap_proj_eq_zero.mpr (h x)
  exact Abelian.monoLift_comp S.arrow f hg ▸
    (Subobject.factors_comp_arrow (Abelian.monoLift S.arrow f hg))

lemma mem_of_le (h : S ≤ T) (hx : x ∈ S) : x ∈ T := by
  obtain ⟨s, rfl⟩ := hx
  exact ⟨_, ap_ofLE h s⟩

lemma le_iff : S ≤ T ↔ ∀ {x : El X}, x ∈ S → x ∈ T :=
  ⟨fun h _ => mem_of_le h, fun h =>
    Subobject.le_of_factors ((factors_iff T S.arrow).mpr fun s => h (arrow_mem S s))⟩

lemma ext_iff : S = T ↔ ∀ x : El X, x ∈ S ↔ x ∈ T := by
  rw [le_antisymm_iff, le_iff, le_iff]
  exact ⟨fun h x => ⟨h.1, h.2⟩, fun h => ⟨fun {x} => (h x).mp, fun {x} => (h x).mpr⟩⟩

/-- Order embedding on associated submodules (not necessarily surjective). -/
def submodule : Subobject X ↪o Submodule (R C) (El X) :=
  OrderEmbedding.ofMapLEIff (fun S => LinearMap.range (ap S.arrow)) (fun a b => (le_iff (S := a) (T := b)).symm)

@[simp] lemma mem_submodule : x ∈ submodule S ↔ x ∈ S := Iff.rfl

end BSD.SharedCat.FM

namespace CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject
open BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

@[simp] lemma zero_mem (S : Subobject X) : (0 : El X) ∈ S :=
  (submodule S).zero_mem

lemma add_mem (S : Subobject X) {x y : El X} (hx : x ∈ S) (hy : y ∈ S) :
    x + y ∈ S :=
  (submodule S).add_mem (x := x) (y := y) hx hy

lemma sub_mem (S : Subobject X) {x y : El X} (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ S :=
  (submodule S).sub_mem (x := x) (y := y) hx hy

lemma neg_mem (S : Subobject X) {x : El X} (hx : x ∈ S) : -x ∈ S :=
  (submodule S).neg_mem (x := x) hx

lemma smul_mem (S : Subobject X) (a : R C) {x : El X} (hx : x ∈ S) : a • x ∈ S :=
  (submodule S).smul_mem (x := x) a hx

lemma sum_mem (S : Subobject X) {ι : Type*} {s : Finset ι} {f : ι → El X}
    (h : ∀ i ∈ s, f i ∈ S) : (∑ i ∈ s, f i) ∈ S := by
  exact (submodule S).sum_mem h

end CategoryTheory.Subobject

namespace BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

lemma mem_mk (f : X ⟶ Y) [Mono f] (y : El Y) :
    y ∈ Subobject.mk f ↔ ∃ x, ap f x = y := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨ap (Subobject.underlyingIso f).hom s, by
      rw [← ap_comp, Subobject.underlyingIso_hom_comp_eq_mk]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨ap (Subobject.underlyingIso f).inv x, by
      rw [← ap_comp, Subobject.underlyingIso_arrow]⟩

@[simp] lemma mem_imageSubobject (f : X ⟶ Y) (y : El Y) :
    y ∈ imageSubobject f ↔ ∃ x, ap f x = y :=
  (mem_mk (image.ι f) y).trans (image_iff f y)

@[simp] lemma mem_kernelSubobject (f : X ⟶ Y) (x : El X) :
    x ∈ kernelSubobject f ↔ ap f x = 0 :=
  (mem_mk (kernel.ι f) x).trans (kernel_iff f x).symm

@[simp] lemma mem_top (x : El X) : x ∈ (⊤ : Subobject X) := by
  rw [Subobject.top_eq_id, mem_mk]
  exact ⟨x, ap_id x⟩

@[simp] lemma mem_bot (x : El X) : x ∈ (⊥ : Subobject X) ↔ x = 0 := by
  rw [mem_iff, Subobject.bot_arrow]
  simp [eq_comm]

@[simp] lemma mem_push (f : X ⟶ Y) (S : Subobject X) (y : El Y) :
    y ∈ S.push f ↔ ∃ x ∈ S, ap f x = y := by
  rw [Subobject.push, mem_imageSubobject]
  simp only [ap_comp]
  constructor
  · rintro ⟨s, h⟩
    exact ⟨_, arrow_mem S s, h⟩
  · rintro ⟨_, ⟨s, rfl⟩, h⟩
    exact ⟨s, h⟩

@[simp] lemma mem_pull (f : X ⟶ Y) (S : Subobject Y) (x : El X) :
    x ∈ S.pull f ↔ ap f x ∈ S := by
  have pb := Subobject.isPullback f S
  change x ∈ (Subobject.pullback f).obj S ↔ _
  constructor
  · rintro ⟨p, rfl⟩
    rw [← ap_comp, ← pb.w, ap_comp]
    exact arrow_mem _ _
  · rintro ⟨s, h⟩
    obtain ⟨p, _, hp⟩ := pb.ex_el s x h
    exact ⟨p, hp⟩

@[simp] lemma mem_pullback (f : X ⟶ Y) (S : Subobject Y) (x : El X) :
    x ∈ (Subobject.pullback f).obj S ↔ ap f x ∈ S :=
  mem_pull f S x

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.map_obj_eq_push (f : X ⟶ Y) [Mono f]
    (S : Subobject X) : (Subobject.map f).obj S = S.push f := by
  rw [Subobject.push, imageSubobject_mono, ← Subobject.map_mk, Subobject.mk_arrow]

@[simp] lemma mem_map (f : X ⟶ Y) [Mono f] (S : Subobject X) (y : El Y) :
    y ∈ (Subobject.map f).obj S ↔ ∃ x ∈ S, ap f x = y := by
  rw [Subobject.map_obj_eq_push, mem_push]

variable {S T : Subobject X} {x : El X}

@[simp] lemma mem_inf : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := by
  rw [Subobject.inf_eq_map_pullback, mem_map]
  simp only [mem_pullback]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨arrow_mem S s, hs⟩
  · rintro ⟨⟨s, rfl⟩, hs⟩
    exact ⟨s, hs, rfl⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.sup_eq_image_desc (S T : Subobject X) :
    S ⊔ T = imageSubobject (biprod.desc S.arrow T.arrow) := by
  apply le_antisymm
  · apply sup_le <;> rw [le_iff]
    · rintro _ ⟨s, rfl⟩
      rw [mem_imageSubobject]
      exact ⟨biPair s 0, by simp⟩
    · rintro _ ⟨t, rfl⟩
      rw [mem_imageSubobject]
      exact ⟨biPair 0 t, by simp⟩
  · rw [le_iff]
    intro x hx
    rw [mem_imageSubobject] at hx
    obtain ⟨p, rfl⟩ := hx
    rw [ap_biprod_desc]
    exact (S ⊔ T).add_mem (mem_of_le le_sup_left (arrow_mem S _))
      (mem_of_le le_sup_right (arrow_mem T _))

@[simp] lemma mem_sup : x ∈ S ⊔ T ↔ ∃ y ∈ S, ∃ z ∈ T, y + z = x := by
  rw [Subobject.sup_eq_image_desc, mem_imageSubobject]
  constructor
  · rintro ⟨p, rfl⟩
    rw [ap_biprod_desc]
    exact ⟨_, arrow_mem S _, _, arrow_mem T _, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨biPair s t, by simp⟩

@[simp] lemma submodule_sup (S T : Subobject X) :
    submodule (S ⊔ T) = submodule S ⊔ submodule T := by
  ext
  simp [Submodule.mem_sup]

@[simp] lemma submodule_inf (S T : Subobject X) :
    submodule (S ⊓ T) = submodule S ⊓ submodule T := by
  ext
  simp

@[simp] lemma submodule_top : submodule (⊤ : Subobject X) = ⊤ := by
  ext
  simp

@[simp] lemma submodule_bot : submodule (⊥ : Subobject X) = ⊥ := by
  ext
  simp

instance : IsModularLattice (Subobject X) := by
  constructor
  intro S T U h
  rw [← submodule.le_iff_le]
  simp only [submodule_sup, submodule_inf]
  exact IsModularLattice.sup_inf_le_assoc_of_le _ (submodule.le_iff_le.mpr h)

@[simp] lemma mem_finset_inf {ι : Type*} (s : Finset ι) (S : ι → Subobject X) :
    x ∈ s.inf S ↔ ∀ i ∈ s, x ∈ S i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [ih]

lemma mem_finset_sup {ι : Type*} (s : Finset ι) (S : ι → Subobject X) :
    x ∈ s.sup S ↔ ∃ y : ι → El X, (∀ i ∈ s, y i ∈ S i) ∧ ∑ i ∈ s, y i = x := by
  classical
  constructor
  · induction s using Finset.induction_on generalizing x with
    | empty =>
      simp only [Finset.sup_empty, mem_bot]
      rintro rfl
      exact ⟨0, by simp⟩
    | insert i s hn ih =>
      rw [Finset.sup_insert, mem_sup]
      rintro ⟨z, hz, y, hy, rfl⟩
      obtain ⟨p, hp, rfl⟩ := ih hy
      refine ⟨Function.update p i z, ?_, ?_⟩
      · intro j hj
        obtain rfl | hj := Finset.mem_insert.mp hj
        · simpa using hz
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hn)] using hp j hj
      · rw [Finset.sum_insert hn, Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hn) _ _
  · rintro ⟨y, hy, rfl⟩
    exact (s.sup S).sum_mem fun i hi => mem_of_le (Finset.le_sup hi) (hy i hi)

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
