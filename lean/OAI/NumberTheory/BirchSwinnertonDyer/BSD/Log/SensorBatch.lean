module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Batching for sensors

* `BundlePi.adj C β`: batch adjunction between sensor families on I
  and on Σ β. Total is pointwise biproduct.
* `BundlePi.mapAdj`: pointwise additive functors preserve batching.
* `BundlePi.watchAdj`: batch comparison for VP realized by pointwise
  additive functors.
* `panAdj`: batch adjunction at an extra parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Log

variable {D : Type*} {I J : Type}

/-- Category of families, indexed by I and sensor set D. -/
abbrev BundlePi (C : I × D → Type*) := ∀ z, C z

namespace BundlePi

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable (C : I × D → Type*) [∀ z, Category* (C z)] (β : I → Type)

abbrev reindex (s : J → I) (z : J × D) := C (s z.1,z.2)
abbrev Fans := BundlePi (reindex C (Sigma.fst (β := β)))

@[instance_reducible]
def pull (s : J → I) : BundlePi C ⥤ BundlePi (reindex C s) where
  obj X z := X (s z.1,z.2)
  map f z := f (s z.1,z.2)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev fan : BundlePi C ⥤ Fans C β :=
  pull C Sigma.fst

/-- Fiber object. -/
abbrev fiber (X : Fans C β) (i : I) (d : D) (j : β i) : C (i,d) :=
  X (⟨i,j⟩,d)

variable [∀ d, Preadditive (C d)] [∀ d, HasFiniteProducts (C d)]
  [∀ i, Fintype (β i)]

@[instance_reducible]
def total : Fans C β ⥤ BundlePi C where
  obj X z := ⨁ fiber C β X z.1 z.2
  map f z := biproduct.map (fun j => f (⟨z.1,j⟩,z.2))
  map_id X := by
    funext z
    apply biproduct.hom_ext
    simp
  map_comp f g := by
    funext z
    apply biproduct.hom_ext
    simp

theorem total_obj (X : Fans C β) (z : I × D) :
    (total C β).obj X z = ⨁ fiber C β X z.1 z.2 := rfl

theorem total_map {X Y : Fans C β} (f : X ⟶ Y) (z : I × D) :
    (total C β).map f z = biproduct.map (fun j => f (⟨z.1,j⟩,z.2)) := rfl

set_option backward.isDefEq.respectTransparency false in
def adj : BatchAdj (fan (C := C) β) (total C β) where
  left := {
    unit.app X z := biproduct.ι (fiber C β X z.1.1 z.2) z.1.2
    unit.naturality X Y f := funext fun z =>
      (biproduct.ι_map (f := fiber C β X z.1.1 z.2) (g := fiber C β Y z.1.1 z.2) (fun j => f (⟨z.1.1,j⟩,z.2)) z.1.2).symm
    counit.app Y z := biproduct.desc (fun _ : β z.1 => 𝟙 (Y z))
    counit.naturality X Y f := by
      funext z
      simp only [Functor.comp_map, Functor.id_map, Pi.comp_apply, total_map]
      apply biproduct.hom_ext'
      simp
      intro
      erw [Category.comp_id, Category.id_comp]
      rfl
    left_triangle_components X := by
      funext z
      simp only [Pi.comp_apply, total_map, Pi.id_apply]
      apply biproduct.hom_ext'
      simp
    right_triangle_components Y := funext fun z =>
      biproduct.ι_desc (fun _ : β z.1.1 => 𝟙 (Y (z.1.1,z.2))) z.1.2
  }
  right := {
    counit.app X z := biproduct.π (fiber C β X z.1.1 z.2) z.1.2
    counit.naturality X Y f := funext fun z =>
      biproduct.map_π (f := fiber C β X z.1.1 z.2) (g := fiber C β Y z.1.1 z.2)
        (fun j => f (⟨z.1.1,j⟩,z.2)) z.1.2
    unit.app Y z := biproduct.lift (fun _ : β z.1 => 𝟙 (Y z))
    unit.naturality X Y f := by
      funext z
      simp only [Functor.comp_map, Functor.id_map, Pi.comp_apply, total_map]
      apply biproduct.hom_ext
      simp
      intro
      rfl
    left_triangle_components Y := funext fun z =>
      biproduct.lift_π (fun _ : β z.1.1 => 𝟙 (Y (z.1.1,z.2))) z.1.2
    right_triangle_components X := by
      funext z
      simp only [Pi.comp_apply, total_map, Pi.id_apply]
      apply biproduct.hom_ext
      simp
  }
  split X := funext fun z => biproduct.ι_π_self (fiber C β X z.1.1 z.2) z.1.2

instance : (total (C := C) β).IsLeftAdjoint := (adj C β).left.isLeftAdjoint
instance : (total (C := C) β).IsRightAdjoint := (adj C β).right.isRightAdjoint
instance : (total (C := C) β).Additive := Functor.additive_of_preserves_binary_products _
instance : (total (C := C) β).Faithful := (adj C β).faithful
instance : (total (C := C) β).ReflectsIsomorphisms := (adj C β).reflectsIsomorphisms

variable {X : Fans C β} {Y Y' : BundlePi C}

theorem adj_incl (z) :
    (adj C β).incl X z = biproduct.ι (fiber C β X z.1.1 z.2) z.1.2 := rfl
theorem adj_proj (z) :
    (adj C β).proj X z = biproduct.π (fiber C β X z.1.1 z.2) z.1.2 := rfl

theorem adj_desc (f : X ⟶ (fan C β).obj Y) (z) :
    (adj C β).desc f z = biproduct.desc (fun j : β z.1 => f (⟨z.1,j⟩,z.2)) := by
  apply biproduct.hom_ext'
  intro j
  rw [biproduct.ι_desc]
  exact congrFun ((adj C β).incl_desc f) (⟨z.1,j⟩,z.2)

theorem adj_lift (f : (fan C β).obj Y ⟶ X) (z) :
    (adj C β).lift f z = biproduct.lift (fun j : β z.1 => f (⟨z.1,j⟩,z.2)) := by
  apply biproduct.hom_ext
  intro j
  rw [biproduct.lift_π]
  exact congrFun ((adj C β).lift_proj f) (⟨z.1,j⟩,z.2)

theorem adj_sum (f : (fan C β).obj Y ⟶ (fan C β).obj Y') (z) :
    (adj C β).sum f z = ∑ j : β z.1, f (⟨z.1,j⟩,z.2) := by
  conv_lhs => rw [← Category.id_comp f, ← BatchAdj.lift_desc, Pi.comp_apply,
    adj_lift, adj_desc]
  erw [biproduct.lift_desc]
  exact Finset.sum_congr rfl fun j _ => Category.id_comp (f (⟨z.1,j⟩,z.2))

set_option backward.isDefEq.respectTransparency false in
/-- Strict pull compatibility. -/
def pullAdj (s : J → I) :
    (adj (C := C) β).Hom (adj (reindex C s) (fun j => β (s j))) (pull C s)
      (pull (reindex C Sigma.fst) (reindexBatch β s)) where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by simp; rfl
  total_nat f := by simp; rfl
  incl _ := by simp; rfl
  proj _ := by simp; rfl

variable {C} {C' : I × D → Type*} [∀ z, Category* (C' z)]
  [∀ z, Preadditive (C' z)] [∀ z, HasFiniteProducts (C' z)]
  (F : ∀ z, C z ⥤ C' z) [∀ z, (F z).Additive]

@[instance_reducible]
def map : BundlePi C ⥤ BundlePi C' :=
  { Functor.pi F with obj := fun X z => (F z).obj (X z) }

omit [∀ z, HasFiniteProducts (C z)] [∀ z, HasFiniteProducts (C' z)] in
instance : (map F).Additive where
  map_add := funext fun z => (F z).map_add

abbrev mapFan : Fans C β ⥤ Fans C' β :=
  map (fun z => F (z.1.1,z.2))

set_option backward.isDefEq.respectTransparency false in
def mapAdj : (adj C β).Hom (adj C' β) (map F) (mapFan β F) where
  pull _ := Iso.refl _
  total X := Pi.isoMk (fun z => (F z).mapBiproduct (fiber C β X z.1 z.2))
  pull_nat f := by simp; rfl
  total_nat {X Y} f := by
    funext z
    let u := fiber C β X z.1 z.2
    let v := fiber C β Y z.1 z.2
    let g : ∀ j, u j ⟶ v j := fun j => f _
    change (F z).map (biproduct.map g) ≫ ((F z).mapBiproduct v).hom =
      ((F z).mapBiproduct u).hom ≫ biproduct.map (fun j => (F z).map (g j))
    apply biproduct.hom_ext; intro j
    erw [Functor.mapBiproduct_hom, Functor.mapBiproduct_hom, Category.assoc, Category.assoc,
      biproduct.map_π, biproduct.lift_π, biproduct.lift_π_assoc, ← (F z).map_comp,
      biproduct.map_π, (F z).map_comp]
  incl X := by
    rw [Iso.refl_hom, Category.id_comp]
    funext z
    let u := fiber C β X z.1.1 z.2
    let G := F (z.1.1,z.2)
    change G.map (biproduct.ι u z.1.2) ≫ (G.mapBiproduct u).hom = biproduct.ι (G.obj ∘ u) z.1.2
    rw [← cancel_mono (G.mapBiproduct u).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Functor.mapBiproduct_inv, biproduct.ι_desc]
  proj X := by
    rw [Iso.refl_hom, Category.id_comp]
    funext z
    let u := fiber C β X z.1.1 z.2
    let G := F (z.1.1,z.2)
    change (G.mapBiproduct u).hom ≫ biproduct.π (G.obj ∘ u) z.1.2 = G.map (biproduct.π u z.1.2)
    erw [Functor.mapBiproduct_hom, biproduct.lift_π]

end BundlePi

variable {R : Type*} [Ring R]

namespace RawOver

variable {α : Type} [Fintype α] [DecidableEq α] {S : Subring R} {A : Type*} [Category* A]
    [Preadditive A] (F : RawOver S ⥤ A) [F.Additive]
    (X Y : α → RawOver S)

/-- Realizations of raw sums. -/
def sumIsoF : F.obj (sum X) ≅ ⨁ (fun i => F.obj (X i)) where
  hom := biproduct.lift (fun i => F.map (sumProj X i))
  inv := biproduct.desc (fun i => F.map (sumIncl X i))
  hom_inv_id := by rw [biproduct.lift_desc]; simp only [← F.map_comp, ← F.map_sum, sum_total, F.map_id]
  inv_hom_id := by
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext; intro j
    rw [Category.comp_id, biproduct.ι_desc_assoc, Category.assoc,
      biproduct.lift_π, ← F.map_comp]
    have e : _ := (sumBicone X).ι_π i j
    change sumIncl X i ≫ sumProj X j = _ at e
    rw [e]
    by_cases h : i = j
    · subst j; simp
    · simp [h]

@[reassoc]
theorem sumIsoF_π (i : α) :
    (sumIsoF F X).hom ≫ biproduct.π _ i = F.map (sumProj X i) :=
  biproduct.lift_π _ _

@[reassoc]
theorem ι_sumIsoF_inv (i : α) :
    biproduct.ι _ i ≫ (sumIsoF F X).inv = F.map (sumIncl X i) :=
  biproduct.ι_desc _ _

@[reassoc]
theorem sumIncl_sumIsoF (i : α) :
    F.map (sumIncl X i) ≫ (sumIsoF F X).hom = biproduct.ι (fun i => F.obj (X i)) i := by
  rw [← ι_sumIsoF_inv]
  simp

variable {X Y}

@[reassoc]
theorem sumIsoF_nat (f : ∀ i, X i ⟶ Y i) :
    F.map (sumMap f) ≫ (sumIsoF F Y).hom =
      (sumIsoF F X).hom ≫ biproduct.map (fun i => F.map (f i)) := by
  apply biproduct.hom_ext
  intro i
  have hp : sumMap f ≫ sumProj Y i = sumProj X i ≫ f i :=
    Proj.Hom.raw_ext (Raw.map_sumProj (fun j => (f j).raw) i)
  rw [Category.assoc, Category.assoc, biproduct.map_π, sumIsoF_π, sumIsoF_π_assoc,
    ← F.map_comp, hp, F.map_comp]

end RawOver

namespace BundlePi
variable {C : I × D → Type*} [∀ z, Category* (C z)]
  {b : Budget I} {L : Plot R} {S : I → Subring R}
  (F : ∀ z, RawOver (S z.1) ⥤ C z)

@[instance_reducible]
def watch : VP L b S ⥤ BundlePi C where
  obj X z := (F z).obj (X.overObj z.1)
  map f z := (F z).map ((VP.evalOver z.1).map f)
  map_id _ := funext fun z => (F z).map_id _
  map_comp f g := funext fun z => (F z).map_comp ((VP.evalOver _).map f) ((VP.evalOver _).map g)

abbrev watchFan (β : I → Type) : VP.Batched L b S β ⥤ Fans C β :=
  watch (S := spread β S) (fun z => F (z.1.1,z.2))

variable [∀ z, Preadditive (C z)] [∀ z, (F z).Additive]

instance : (watch (b := b) (L := L) F).Additive where
  map_add {_ _ f g} := funext fun z =>
    (F z).map_add (f := (VP.evalOver _).map f) (g := (VP.evalOver _).map g)

variable [∀ z, HasFiniteProducts (C z)]
  {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (h : b.Batch β)

def watchAdj :
    (VP.adj (L := L) (S := S) h).Hom (adj C β) (watch F) (watchFan F β) where
  pull _ := Iso.refl _
  total X := Pi.isoMk fun z => RawOver.sumIsoF (F z) (fun j => X.overObj ⟨z.1,j⟩)
  pull_nat f := by erw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]; rfl
  total_nat {X Y} f := funext fun z =>
    RawOver.sumIsoF_nat (X := fun j => X.overObj ⟨z.1,j⟩)
      (Y := fun j => Y.overObj ⟨z.1,j⟩) (F z) (fun j => (VP.evalOver (S := spread β S) ⟨z.1,j⟩).map f)
  incl X := by
    erw [Iso.refl_hom, Category.id_comp]
    exact funext fun z => RawOver.sumIncl_sumIsoF (F (z.1.1,z.2)) (fun j => X.overObj ⟨z.1.1,j⟩) z.1.2
  proj X := by
    erw [Iso.refl_hom, Category.id_comp]
    exact funext fun z => RawOver.sumIsoF_π (F (z.1.1,z.2)) (fun j => X.overObj ⟨z.1.1,j⟩) z.1.2

@[simp] theorem watchAdj_pull (X : VP L b S) :
    (watchAdj F h).pull X = Iso.refl _ := rfl
theorem watchAdj_total (X : VP.Batched L b S β) :
    (watchAdj F h).total X = Pi.isoMk (fun z =>
      RawOver.sumIsoF (F z) (fun j => X.overObj ⟨z.1,j⟩)) := rfl

end BundlePi

section
variable (β : I → Type)
/-! ## Batching at an extra parameter -/

variable (K : Type)

/-- Product of batch projection with the identity (unchanged extra parameter).
We will especially use this when K is an extra precision parameter. -/
abbrev pan (p : (Σ i, β i) × K) : I × K := (p.1.1,p.2)

abbrev panShape (p : I × K) := β p.1

abbrev panIn (p : Σ q, panShape β K q) : (Σ i, β i) × K :=
  (⟨p.1.1,p.2⟩,p.1.2)

abbrev panOut (p : (Σ i, β i) × K) : (Σ q, panShape β K q) :=
  ⟨pan β K p,p.1.2⟩

end

namespace BundlePi

variable {K : Type}
section
variable (C : (I × K) × D → Type*) [∀ z, Category* (C z)] (β : I → Type)

abbrev Pans := BundlePi (reindex C (pan β K))

abbrev into : Pans C β ⥤ Fans C (panShape β K) :=
  pull _ (panIn β K)
abbrev outOf : Fans C (panShape β K) ⥤ Pans C β :=
  pull _ (panOut β K)

variable [∀ d, Preadditive (C d)] [∀ d, HasFiniteProducts (C d)] [∀ i, Fintype (β i)]

@[instance_reducible]
def panTotal : Pans C β ⥤ BundlePi C :=
  { into C β ⋙ total C _ with
    obj := fun X => (total C _).obj ((into C β).obj X) }

def panAdj : BatchAdj (pull C (pan β K)) (panTotal C β) :=
  let s := into C β
  let t := outOf C β
  let a := adj (C := C) (panShape β K)
  {
    left := {
      unit.app X := t.map (a.incl (s.obj X))
      unit.naturality _ _ f := congrArg t.map (a.incl_nat (s.map f))
      counit.app := a.fold
      counit.naturality _ _ f := a.fold_nat f
      left_triangle_components X := a.total_incl_fold (X := s.obj X)
      right_triangle_components X := congrArg t.map (a.incl_fold (Y := X))
    }
    right := {
      unit.app := a.diag
      unit.naturality _ _ f := a.diag_nat f
      counit.app X := t.map (a.proj (s.obj X))
      counit.naturality _ _ f := congrArg t.map (a.proj_nat (s.map f))
      left_triangle_components X := congrArg t.map (a.diag_proj (Y := X))
      right_triangle_components X := a.diag_total_proj (X := s.obj X)
    }
    split X := congrArg t.map (a.incl_proj (X := s.obj X))
  }

instance : (panTotal C β).IsLeftAdjoint := (panAdj C β).left.isLeftAdjoint
instance : (panTotal C β).IsRightAdjoint := (panAdj C β).right.isRightAdjoint
instance : (panTotal C β).Additive := Functor.additive_of_preserves_binary_products _
instance : (panTotal C β).Faithful := (panAdj C β).faithful
instance : (panTotal C β).ReflectsIsomorphisms := (panAdj C β).reflectsIsomorphisms


theorem panAdj_sum {Y Y' : BundlePi C}
    (f : (pull C (pan β K)).obj Y ⟶ (pull C (pan β K)).obj Y') (i k d) :
    (panAdj C β).sum f ((i,k),d) = ∑ j, f ((⟨i,j⟩,k),d) :=
  adj_sum (Y := Y) (Y' := Y') C _ ((into C β).map f) _

variable {C} {C' : (I × K) × D → Type*} [∀ z, Category* (C' z)]
  [∀ z, Preadditive (C' z)] [∀ z, HasFiniteProducts (C' z)]
  (F : ∀ z, C z ⥤ C' z) [∀ z, (F z).Additive]

abbrev mapPan : Pans C β ⥤ Pans C' β :=
  map (fun z => F (pan β K z.1,z.2))

def mapPanAdj : (panAdj C β).Hom (panAdj C' β) (map F) (mapPan β F) where
  pull _ := Iso.refl _
  total X := (mapAdj _ F).total ((into C β).obj X)
  pull_nat f := by erw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]; rfl
  total_nat f := (mapAdj _ F).total_nat ((into C β).map f)
  incl X := congrArg (outOf C' β).map ((mapAdj _ F).incl ((into C β).obj X))
  proj X := congrArg (outOf C' β).map ((mapAdj _ F).proj ((into C β).obj X))

end

variable (C : I × D → Type*) [∀ z, Category* (C z)] (β : I → Type)
  [∀ z, Preadditive (C z)] [∀ z, HasFiniteProducts (C z)] [∀ i, Fintype (β i)]

set_option backward.isDefEq.respectTransparency false in
def prodAdj (K : Type) :
    (adj C β).Hom (panAdj (K := K) (reindex C Prod.fst) β)
      (pull C Prod.fst) (pull (reindex C Sigma.fst) Prod.fst) where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by simp; rfl
  total_nat f := by simp; rfl
  incl _ := by simp; rfl
  proj _ := by simp; rfl

end BundlePi

section
variable (β : I → Type) (K : Type)
namespace VP

variable {K} {L : Plot R} {b : Budget (I × K)} {S : I × K → Subring R}

abbrev Panned (L : Plot R) (b : Budget (I × K)) (S : I × K → Subring R) (β : I → Type) :=
  VP L (b.comp (pan β K)) (fun p => S (pan β K p))

abbrev into : Panned L b S β ⥤ Batched L b S (panShape β K) :=
  reindex (panIn β K)

abbrev outOf : Batched L b S (panShape β K) ⥤ Panned L b S β :=
  reindex (panOut β K)

variable {β} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (h : b.Batch (panShape β K))

@[instance_reducible]
def panTotal : Panned L b S β ⥤ VP L b S :=
  { into β ⋙ total h with obj := fun X => (total h).obj ((into β).obj X) }

instance : (panTotal (L := L) (S := S) h).Additive :=
  inferInstanceAs (into β ⋙ total h).Additive

def panAdj : BatchAdj (reindex (L := L) (S := S) (pan β K)) (panTotal h) :=
  let s := into (L := L) (b := b) (S := S) β
  let t := outOf (L := L) (b := b) (S := S) β
  let a := adj (L := L) (S := S) h
  {
    left := {
      unit.app X := t.map (a.incl (s.obj X))
      unit.naturality _ _ f := congrArg t.map (a.incl_nat (s.map f))
      counit.app := a.fold
      counit.naturality _ _ f := a.fold_nat f
      left_triangle_components X := a.total_incl_fold (X := s.obj X)
      right_triangle_components X := congrArg t.map (a.incl_fold (Y := X))
    }
    right := {
      unit.app := a.diag
      unit.naturality _ _ f := a.diag_nat f
      counit.app X := t.map (a.proj (s.obj X))
      counit.naturality _ _ f := congrArg t.map (a.proj_nat (s.map f))
      left_triangle_components X := congrArg t.map (a.diag_proj (Y := X))
      right_triangle_components X := a.diag_total_proj (X := s.obj X)
    }
    split X := congrArg t.map (a.incl_proj (X := s.obj X))
  }

instance : (panTotal (L := L) (S := S) h).Faithful := (panAdj h).faithful
instance : (panTotal (L := L) (S := S) h).ReflectsIsomorphisms :=
  (panAdj h).reflectsIsomorphisms

variable {X Y : Panned L b S β} {U V : VP L b S}

theorem panTotal_obj_raw (i k) :
    ((panTotal h).obj X).raw (i,k) = Raw.sum (fun j => X.raw (⟨i,j⟩,k)) := rfl
theorem panTotal_map_raw (f : X ⟶ Y) (i k) :
    ((panTotal h).map f).raw (i,k) = Raw.sumMap (fun j => f.raw (⟨i,j⟩,k)) := rfl

theorem panAdj_incl_raw (i j k) :
    ((panAdj h).incl X).raw (⟨i,j⟩,k) = Raw.sumIncl (fun j => X.raw (⟨i,j⟩,k)) j := rfl
theorem panAdj_proj_raw (i j k) :
    ((panAdj h).proj X).raw (⟨i,j⟩,k) = Raw.sumProj (fun j => X.raw (⟨i,j⟩,k)) j := rfl
theorem panAdj_desc_raw (f : X ⟶ (reindex (pan β K)).obj U) (i k) :
    ((panAdj h).desc f).raw (i,k) = Raw.sumDesc (fun j => f.raw (⟨i,j⟩,k)) :=
  adj_desc_raw (U := U) h ((into β).map f) (i,k)
theorem panAdj_lift_raw (f : (reindex (pan β K)).obj U ⟶ X) (i k) :
    ((panAdj h).lift f).raw (i,k) = Raw.sumLift (fun j => f.raw (⟨i,j⟩,k)) :=
  adj_lift_raw (U := U) h ((into β).map f) (i,k)
theorem panAdj_sum_raw
    (f : (reindex (pan β K)).obj U ⟶ (reindex (pan β K)).obj V) (i k) :
    ((panAdj h).sum f).raw (i,k) = ∑ j, f.raw (⟨i,j⟩,k) :=
  adj_sum_raw (U := U) (V := V) h ((into β).map f) (i,k)

variable {c : Budget I} {T : I → Subring R}

set_option backward.isDefEq.respectTransparency false in
def prodAdj (hc : c.Batch β)
    (le : (c.comp Prod.fst).Le b) (hs : ∀ p, T p.1 ≤ S p) :
    (adj (L := L) hc).Hom (panAdj (hc.reindex _ le)) (pull Prod.fst le hs)
      (pull Prod.fst (le.comp (pan β K)) (fun p => hs (pan β K p))) where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by simp; rfl
  total_nat f := by simp; rfl
  incl _ := by simp; rfl
  proj _ := by simp; rfl

end VP
end

namespace BundlePi

variable {K : Type} {C : (I × K) × D → Type*} [∀ z, Category* (C z)]
  [∀ z, Preadditive (C z)] [∀ z, HasFiniteProducts (C z)]
  {b : Budget (I × K)} {L : Plot R} {S : I × K → Subring R}
  (F : ∀ z, RawOver (S z.1) ⥤ C z) [∀ z, (F z).Additive]

abbrev watchPan (β : I → Type) : VP.Panned L b S β ⥤ Pans C β :=
  watch (S := fun p => S (pan β K p)) (fun z => F (pan β K z.1,z.2))

variable {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  (h : b.Batch (panShape β K))

def watchPanAdj :
    (VP.panAdj (L := L) (S := S) h).Hom (panAdj C β) (watch F) (watchPan F β) where
  pull _ := Iso.refl _
  total X := (watchAdj F h).total ((VP.into β).obj X)
  pull_nat f := by erw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]; rfl
  total_nat f := (watchAdj F h).total_nat ((VP.into β).map f)
  incl X := congrArg (outOf C β).map
    ((watchAdj F h).incl ((VP.into β).obj X))
  proj X := congrArg (outOf C β).map
    ((watchAdj F h).proj ((VP.into β).obj X))

end BundlePi

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
