module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Presents

/-!
Short exact sequences with biproduct middle term, independently of choices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat


open _root_.CategoryTheory CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D]

section
variable [Abelian C] {X Y A B : C}

@[instance_reducible] def BinarySES (f : X ⟶ A) (g : X ⟶ B) (u : A ⟶ Y) (v : B ⟶ Y) : Prop :=
  ∀ p : BinSum A B, IsSES (p.lift f g) (p.desc u v)

namespace BinarySES

variable {f : X ⟶ A} {g : X ⟶ B} {u : A ⟶ Y} {v : B ⟶ Y}

lemma of (p : BinSum A B) (h : IsSES (p.lift f g) (p.desc u v)) :
    BinarySES f g u v := by
  intro q
  refine h.of_iso (Iso.refl _) (p.iso q) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ _ = _ ≫ p.map q (𝟙 _) (𝟙 _)
    rw [p.lift_map]; simp
  · change p.map q (𝟙 _) (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [p.map_desc]; simp

lemma iff : BinarySES f g u v ↔ IsSES (biprod.lift f g) (biprod.desc u v) := by
  rw [← BinSum.std_lift, ← BinSum.std_desc]
  exact ⟨fun h => h _, of _⟩

variable (h : BinarySES f g u v)
include h

lemma biprod : IsSES (biprod.lift f g) (biprod.desc u v) := iff.mp h

lemma map [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    BinarySES (F.map f) (F.map g) (F.map u) (F.map v) := by
  let p := BinSum.std A B
  apply of (p.image F)
  rw [← p.image_lift, ← p.image_desc]
  exact (h p).map F

end BinarySES
end

lemma BinarySES.of_app [Abelian D] {X Y A B : C ⥤ D}
    {f : X ⟶ A} {g : X ⟶ B} {u : A ⟶ Y} {v : B ⟶ Y}
    (h : ∀ c, BinarySES (f.app c) (g.app c) (u.app c) (v.app c)) :
    BinarySES f g u v := by
  intro p
  refine .of_app fun c => ?_
  let F := (evaluation C D).obj c
  change IsSES (F.map (p.lift f g)) (F.map (p.desc u v))
  rw [p.image_lift, p.image_desc]
  exact h c (p.image F)

variable {I : Type*}

section
variable [Preadditive C] [Preadditive D] {X A : C} {W : I → C}
  (p : Parts W A) (F : C ⥤ D) [F.Additive]

lemma Parts.functor_lift (f : ∀ i, X ⟶ W i) :
    F.map (p.lift f) = (p.map F).lift (fun i => F.map (f i)) :=
  (p.map F).π_ext fun i => by rw [lift_π, map_π, ← F.map_comp, lift_π]

lemma Parts.functor_desc (f : ∀ i, W i ⟶ X) :
    F.map (p.desc f) = (p.map F).desc (fun i => F.map (f i)) :=
  (p.map F).ι_ext fun i => by rw [ι_desc, map_ι, ← F.map_comp, ι_desc]

end

section
variable [Abelian C] {X Y A : C} {W : I → C}

@[instance_reducible] def RowSES (f : ∀ i, X ⟶ W i) (g : ∀ i, W i ⟶ Y) : Prop :=
  ∀ ⦃B⦄ (p : Parts W B), IsSES (p.lift f) (p.desc g)

namespace RowSES

variable {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Y}

lemma of (p : Parts W A) (h : IsSES (p.lift f) (p.desc g)) : RowSES f g := by
  intro _ q
  refine h.of_iso (Iso.refl _) (p.diagIso q (fun _ => Iso.refl _)) (Iso.refl _) ?_ ?_
  · refine q.π_ext fun i => ?_
    rw [Category.assoc, Category.assoc, q.lift_π, Parts.diagIso_hom, p.diag_π,
      p.lift_π_assoc]; simp
  · refine p.ι_ext fun i => ?_
    rw [Parts.diagIso_hom, p.ι_diag_assoc, q.ι_desc, p.ι_desc_assoc]; simp

variable [Finite I]

lemma map [Abelian D] (h : RowSES f g) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    RowSES (fun i => F.map (f i)) (fun i => F.map (g i)) := by
  let p := Parts.pi W
  apply of (p.map F)
  rw [← p.functor_lift, ← p.functor_desc]
  exact (h p).map F

lemma split {J : Type*} {Z : J → C} {k : J → I} {u : ∀ j, W (k j) ⟶ Z j}
    (h : RowSES f g) (v : SplitsOver W k u) :
    RowSES (fun j => f (k j) ≫ u j) (fun j => v.incl j ≫ g (k j)) := by
  let p := Parts.pi W
  apply of (v.parts p)
  have e : (v.parts p).lift (fun j => f (k j) ≫ u j) = p.lift f :=
    (v.parts p).π_ext fun j => by rw [Parts.lift_π, SplitsOver.parts_π, p.lift_π_assoc]
  have e' : (v.parts p).desc (fun j => v.incl j ≫ g (k j)) = p.desc g :=
    (v.parts p).ι_ext fun j => by rw [Parts.ι_desc, SplitsOver.parts_ι, Category.assoc, p.ι_desc]
  rw [e, e']; exact h p

lemma pi (h : RowSES f g) : IsSES (Pi.lift f) ((Parts.pi W).desc g) := by
  have : Pi.lift f = (Parts.pi W).lift f :=
    (Parts.pi W).π_ext fun i => by rw [Parts.lift_π]; exact Pi.lift_comp_π f i
  rw [this]; exact h _


lemma hom_ext (h : RowSES f g) {u v : Y ⟶ A} (e : ∀ i, g i ≫ u = g i ≫ v) :
    u = v := by
  let p := Parts.pi W
  have := (h p).epi
  rw [← cancel_epi (p.desc g)]
  exact p.ι_ext fun i => by rw [p.ι_desc_assoc, p.ι_desc_assoc, e]

lemma exists_map {X' Y' : C} {W' : I → C}
    {f' : ∀ i, X' ⟶ W' i} {g' : ∀ i, W' i ⟶ Y'}
    (h : RowSES f g) (h' : RowSES f' g')
    (u : X ⟶ X') (v : ∀ i, W i ⟶ W' i)
    (e : ∀ i, f i ≫ v i = u ≫ f' i) :
    ∃ t : Y ⟶ Y', ∀ i, g i ≫ t = v i ≫ g' i := by
  let p := Parts.pi W
  let q := Parts.pi W'
  have w : p.lift f ≫ p.diag q v = u ≫ q.lift f' :=
    q.π_ext fun i => by rw [Category.assoc, p.diag_π, p.lift_π_assoc,
      Category.assoc, q.lift_π, e]
  have z : p.lift f ≫ p.diag q v ≫ q.desc g' = 0 := by
    rw [← Category.assoc, w, Category.assoc, (h' q).zero, comp_zero]
  refine ⟨(h p).desc _ z, fun i => ?_⟩
  rw [← p.ι_desc g i, Category.assoc, (h p).g_desc, p.ι_diag_assoc, q.ι_desc]

end RowSES
end

lemma RowSES.of_app [Abelian D] {X Y : C ⥤ D} {W : I → C ⥤ D}
    {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Y}
    (h : ∀ c, RowSES (fun i => (f i).app c) (fun i => (g i).app c)) :
    RowSES f g := by
  intro B p
  refine .of_app fun c => ?_
  let F := (evaluation C D).obj c
  change IsSES (F.map (p.lift f)) (F.map (p.desc g))
  rw [p.functor_lift, p.functor_desc]
  exact h c (p.map F)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
