module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Changing coefficient categories and reindexing for ordinary quotients

There is an unconditional comparison (assuming the functor respects zeros).
When the functor preserves cokernels, this is an isomorphism.
Affine reindexing also gives an isomorphism. We give the key formulae and
naturality (including for Sat maps).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}
variable {x y z : T} {ps qs : List (Cut T)} {p q : Cut T}

namespace QSlot

open Functor

section Comparison
-- We pass freely through the definal equality on composition of functors.
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] (B : C ⥤ D)

/-- Taking a mono-preserving functor preserves regularity of a cut. -/
lemma Reg.map (h : Reg F p) [B.PreservesMonomorphisms] :
    Reg (F ⋙ B) p := by
  intro x
  have := h x
  exact inferInstanceAs (Mono (B.map (inc F p x)))

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [B.PreservesZeroMorphisms]

lemma Killed.map (h : Killed F p) : Killed (F ⋙ B) p := by
  intro x
  change B.map (inc F p x) = _
  rw [h x, B.map_zero]

variable [HasCokernels C]

section

variable [HasCokernels D]

/-- Canonical comparison for quotient slots. -/
def comparison (F : T ⥤ C) (ps : List (Cut T)) (B : C ⥤ D) [B.PreservesZeroMorphisms] :
    QSlot (F ⋙ B) ps ⟶ QSlot F ps ⋙ B :=
  down ps (whiskerRight (π F ps) B) fun _ h => (killed F h).map B

@[reassoc (attr := simp)]
lemma π_comparison (F : T ⥤ C) (ps : List (Cut T)) :
    π (F ⋙ B) ps ≫ comparison F ps B = whiskerRight (π F ps) B :=
  by simp [comparison]

@[reassoc (attr := simp)]
lemma π_comparison_app (F : T ⥤ C) (ps : List (Cut T)) (x : T) :
    (π (F ⋙ B) ps).app x ≫ (comparison F ps B).app x = B.map ((π F ps).app x) :=
  by simp [comparison]

@[reassoc]
lemma comparison_natural (f : F ⟶ G) (ps : List (Cut T)) :
    map ps (whiskerRight f B) ≫ comparison G ps B =
      comparison F ps B ≫ whiskerRight (map ps f) B := by
  ext x
  rw [← cancel_epi ((π (F ⋙ B) ps).app x)]
  simp only [NatTrans.comp_app, π_map_app_assoc, π_comparison_app, π_comparison_app_assoc,
    whiskerRight_app, ← Functor.map_comp, π_map_app]

@[reassoc]
lemma comparison_sat (f : Sat F G d) (ps : List (Cut T)) (x y : T) (h) :
    ((f.map B).qslot ps).app x y h ≫ (comparison G ps B).app y =
      (comparison F ps B).app x ≫ B.map ((f.qslot ps).app x y h) := by
  rw [← cancel_epi ((π (F ⋙ B) ps).app x)]
  rw [Sat.π_qslot_assoc, π_comparison_app, π_comparison_app_assoc, Sat.map_app,
    ← B.map_comp, ← B.map_comp, Sat.π_qslot]

end

variable [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) B]

lemma isQuotient_whiskerRight_singleπ (F : T ⥤ C) (p : Cut T) :
    IsQuotient (F ⋙ B) [p] (whiskerRight (singleπ F p) B) := by
  intro x
  let h := isColimitOfHasCokernelOfPreservesColimit B (inc F p x)
  constructor
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    change B.map _ ≫ B.map (cokernel.π _) = _
    rw [← B.map_comp, cokernel.condition, B.map_zero]
  · exact Cofork.IsColimit.epi h
  · intro Y g hg
    obtain ⟨h, hh⟩ := CokernelCofork.IsColimit.desc' h g (hg p List.mem_cons_self)
    exact ⟨h, hh⟩

lemma isQuotient_whiskerRight_π (F : T ⥤ C) (ps : List (Cut T)) :
    IsQuotient (F ⋙ B) ps (whiskerRight (π F ps) B) := by
  induction ps with
  | nil =>
    change IsQuotient _ [] (whiskerRight (NatTrans.id F) B)
    rw [whiskerRight_id]
    exact isQuotient_nil _
  | cons p ps ih =>
    rw [π_cons, whiskerRight_comp]
    exact ih.comp (isQuotient_whiskerRight_singleπ B _ p)

lemma epi_map_π_app (F : T ⥤ C) (ps : List (Cut T)) (x : T) :
    Epi (B.map ((π F ps).app x)) :=
  (isQuotient_whiskerRight_π B F ps x).epi

variable [HasCokernels D]

instance (F : T ⥤ C) (ps : List (Cut T)) : IsIso (comparison F ps B) := by
  suffices e : comparison F ps B =
      ((π_isQuotient _ _).iso (isQuotient_whiskerRight_π B F ps)).hom by
    rw [e]; infer_instance
  rw [← cancel_epi (π (F ⋙ B) ps)]
  simp

@[reassoc (attr := simp)]
lemma π_inv_comparison (F : T ⥤ C) (ps : List (Cut T)) :
    whiskerRight (π F ps) B ≫ inv (comparison F ps B) = π (F ⋙ B) ps := by
  rw [← π_comparison, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

@[reassoc (attr := simp)]
lemma π_inv_comparison_app (F : T ⥤ C) (ps : List (Cut T)) (x : T) :
    B.map ((π F ps).app x) ≫ (inv (comparison F ps B)).app x =
      (π (F ⋙ B) ps).app x :=
  congrArg (fun f => f.app x) (π_inv_comparison B F ps)

lemma Regular.map (h : Regular F ps) [B.PreservesMonomorphisms] :
    Regular (F ⋙ B) ps := by
  intro p qs hq
  exact ((h _ _ hq).map B).of_iso (asIso (comparison F qs B)).symm

end Comparison

section Reindex

-- Again pass through composition.
set_option backward.isDefEq.respectTransparency false

variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable (i : TMap T U)

lemma Reg.reindex {F : U ⥤ C} (hp : Reg F (i.cut p)) :
    Reg (i.functor ⋙ F) p := by
  intro x
  apply hp.mono_map (x := i (x - p)) (y := i x)
  rw [i.sub, TMap.coe_cut, sub_add_cancel]

variable [HasZeroMorphisms C]

lemma Killed.reindex {F : U ⥤ C} (hp : Killed F (i.cut p)) :
    Killed (i.functor ⋙ F) p := by
  intro x
  apply hp.eq_zero (x := i (x - p)) (y := i x)
  rw [i.sub, TMap.coe_cut, sub_add_cancel]

lemma kills_reindex_iff {F : U ⥤ C} {X : C} {x : T} (f : F.obj (i x) ⟶ X) :
    Kills (i.functor ⋙ F) ps (x := x) f ↔ Kills F (ps.map i.cut) f := by
  constructor
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    suffices ∀ y g, y = i (x - q) → F.map (g : y ⟶ i x) ≫ f = 0 from
      this _ _ (by simp [i.sub])
    rintro _ g rfl
    exact h q hq
  · intro h p hp
    exact h.comp_zero _ (List.mem_map_of_mem hp) (by simp [i.sub])

lemma IsQuotient.reindex {F G : U ⥤ C} {f : F ⟶ G} (h : IsQuotient F (ps.map i.cut) f) :
    IsQuotient (i.functor ⋙ F) ps (whiskerLeft i.functor f) :=
  fun x =>
    { kills := (kills_reindex_iff i _).2 (h (i x)).kills
      epi := (h _).epi
      factors := fun _ hg => (h _).factors _ ((kills_reindex_iff i _).1 hg) }

variable [HasCokernels C]

/-- Reindexing isomorphism for quotient slots. -/
def reindex (F : U ⥤ C) (ps : List (Cut T)) (i : TMap T U) :
    QSlot (i.functor ⋙ F) ps ≅ i.functor ⋙ QSlot F (ps.map i.cut) :=
  (π_isQuotient _ _).iso ((π_isQuotient _ _).reindex i)

section

variable (F : U ⥤ C) (ps : List (Cut T))

@[reassoc (attr := simp)]
lemma π_reindex_hom :
    π (i.functor ⋙ F) ps ≫ (reindex F ps i).hom =
      whiskerLeft i.functor (π F (ps.map i.cut)) := by simp [reindex]

@[reassoc (attr := simp)]
lemma π_reindex_hom_app (x : T) :
    (π (i.functor ⋙ F) ps).app x ≫ (reindex F ps i).hom.app x =
      (π F (ps.map i.cut)).app (i x) := by simp [reindex]

@[reassoc (attr := simp)]
lemma π_reindex_inv :
    whiskerLeft i.functor (π F (ps.map i.cut)) ≫ (reindex F ps i).inv =
      π (i.functor ⋙ F) ps := by simp [reindex]

@[reassoc (attr := simp)]
lemma π_reindex_inv_app (x : T) :
    (π F (ps.map i.cut)).app (i x) ≫ (reindex F ps i).inv.app x =
      (π (i.functor ⋙ F) ps).app x :=
  congrArg (fun f => f.app x) (π_reindex_inv i F ps)

end

@[reassoc]
lemma reindex_natural {F G : U ⥤ C} (f : F ⟶ G) (ps : List (Cut T)) :
    map ps (whiskerLeft i.functor f) ≫ (reindex G ps i).hom =
      (reindex F ps i).hom ≫ whiskerLeft i.functor (map (ps.map i.cut) f) := by
  ext x
  rw [← cancel_epi ((π (i.functor ⋙ F) ps).app x)]
  simp

@[reassoc]
lemma reindex_sat {F G : U ⥤ C} {e : U} (f : Sat F G e) (ps : List (Cut T))
    (h : ∀ x, i x + e ≤ i (x + d)) (x y : T) (hxy) :
    ((f.reindex i.functor h).qslot ps).app x y hxy ≫ (reindex G ps i).hom.app y =
      (reindex F ps i).hom.app x ≫
        (f.qslot (ps.map i.cut)).app (i x) (i y) ((h x).trans (i.monotone hxy)) := by
  rw [← cancel_epi ((π (i.functor ⋙ F) ps).app x)]
  simp

lemma Regular.reindex {F : U ⥤ C} (h : Regular F (ps.map i.cut)) :
    Regular (i.functor ⋙ F) ps := by
  intro p qs hq
  apply Reg.of_iso _ (QSlot.reindex F qs i).symm
  apply Reg.reindex i
  apply h
  obtain ⟨rs, hr, hs⟩ := hq
  exact ⟨_, hr.map i.cut, hs.map i.cut⟩

end Reindex

end QSlot

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
