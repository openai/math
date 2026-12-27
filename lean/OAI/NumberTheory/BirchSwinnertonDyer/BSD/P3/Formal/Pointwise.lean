module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Flags on functors and complexes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits

variable {I C D : Type*} [Category* C] [Category* D] [Abelian D]

section Functor
variable [Category* I]

/-- Flags on functors after applying a given functor to the values
(typically the exact embedding of the actual category). -/
abbrev Tags (E : C ⥤ D) (X : I ⥤ C) := FTag (X ⋙ E)

namespace FTag

variable {X Y : I ⥤ D} {t : FTag X} {u : FTag Y} {g : X ⟶ Y}
    {d : ∀ p, t.child p ⟶ u.child p}

abbrev app (t : FTag X) (i : I) : FTag (X.obj i) where
  child p := (t.child p).obj i
  kb := t.kb.app i
  ba := t.ba.app i
  bf := t.bf.app i
  ses := t.ses.app i
  mono := inferInstance

lemma relates_map (t : FTag X) {i j} (f : i ⟶ j) :
    (t.app i).Relates (t.app j) (X.map f) (fun p => (t.child p).map f) :=
  ⟨(t.kb.naturality f).symm,t.ba.naturality f,(t.bf.naturality f).symm⟩

lemma maps_map (t : FTag X) {i j} (f : i ⟶ j) : (t.app i).Maps (t.app j) (X.map f) :=
  (t.relates_map f).maps

lemma child_map (t : FTag X) {i j} (f : i ⟶ j) (p) :
    (t.maps_map f).child p = (t.child p).map f :=
  (t.relates_map f).child p

lemma Relates.app (r : t.Relates u g d) (i) :
    (t.app i).Relates (u.app i) (g.app i) (fun p => (d p).app i) :=
  ⟨NatTrans.congr_app r.kb i,NatTrans.congr_app r.ba i,NatTrans.congr_app r.bf i⟩

lemma Relates.of_app (h : ∀ i, (t.app i).Relates (u.app i) (g.app i) (fun p => (d p).app i)) :
    t.Relates u g d :=
  ⟨by ext i; exact (h i).kb,by ext i; exact (h i).ba,by ext i; exact (h i).bf⟩

lemma Maps.app (h : t.Maps u g) (i) : (t.app i).Maps (u.app i) (g.app i) :=
  (h.relates.app i).maps

lemma Maps.child_app (h : t.Maps u g) (i p) :
    (h.app i).child p = (h.child p).app i :=
  (h.relates.app i).child p

lemma Maps.of_app (h : ∀ i, (t.app i).Maps (u.app i) (g.app i)) : t.Maps u g := by
  let d (p) : t.child p ⟶ u.child p :=
    ⟨fun i => (h i).child p, fun i j f =>
      ((t.relates_map f).comp (h j).relates).unique ((h i).relates.comp (u.relates_map f))
        (g.naturality f) p⟩
  exact (Relates.of_app (d := d) (fun i => (h i).relates)).maps


section
variable (T : ∀ i, FTag (X.obj i))
    (h : ∀ {i j} (f : i ⟶ j), (T i).Maps (T j) (X.map f))

abbrev gatherChild (p : Child) : I ⥤ D where
  obj i := (T i).child p
  map f := (h f).child p
  map_id i := (h (𝟙 i)).relates.unique (.id _) (X.map_id _) p
  map_comp f g := (h (f ≫ g)).relates.unique ((h f).relates.comp (h g).relates)
    (X.map_comp ..) p

/-- Pointwise construction. -/
abbrev gather : FTag X where
  child := gatherChild T h
  kb := ⟨fun i => (T i).kb, fun _ _ f => (h f).kb.symm⟩
  ba := ⟨fun i => (T i).ba, fun _ _ f => (h f).ba⟩
  bf := ⟨fun i => (T i).bf, fun _ _ f => (h f).bf.symm⟩
  ses := .of_app fun i => (T i).ses
  mono := (NatTrans.mono_iff_mono_app _).mpr fun i => (T i).mono

@[simp] lemma gather_app i : (gather T h).app i = T i := rfl
end

instance (priority := 100) child_additive (t : FTag X) [Preadditive I] [X.Additive] (p) : (t.child p).Additive where
  map_add {_ _} f g := (t.relates_map (f+g)).unique ((t.relates_map f).add (t.relates_map g))
    (X.map_add ..) p

end FTag
end Functor

section Complex

abbrev CTags [Preadditive C] (E : C ⥤ D) [E.Additive] {c : ComplexShape I}
    (X : HomologicalComplex C c) := FTag ((E.mapHomologicalComplex c).obj X)


namespace FTag
open _root_.HomologicalComplex HomologicalComplex

variable {c : ComplexShape I} {X Y : HomologicalComplex D c}
    {t : FTag X} {u : FTag Y} {g : X ⟶ Y} {d : ∀ p, t.child p ⟶ u.child p}

abbrev term (t : FTag X) (i : I) : FTag (X.X i) where
  child p := (t.child p).X i
  kb := t.kb.f i
  ba := t.ba.f i
  bf := t.bf.f i
  ses := t.ses.f i
  mono := inferInstance

lemma relates_d (t : FTag X) (i j) :
    (t.term i).Relates (t.term j) (X.d i j) (fun p => (t.child p).d i j) :=
  ⟨t.kb.comm i j,(t.ba.comm i j).symm,t.bf.comm i j⟩

lemma maps_d (t : FTag X) (i j) : (t.term i).Maps (t.term j) (X.d i j) :=
  (t.relates_d i j).maps

lemma child_d (t : FTag X) (i j p) :
    (t.maps_d i j).child p = (t.child p).d i j :=
  (t.relates_d i j).child p


lemma Relates.term (r : t.Relates u g d) (i) :
    (t.term i).Relates (u.term i) (g.f i) (fun p => (d p).f i) :=
  ⟨congr_hom r.kb i,congr_hom r.ba i,congr_hom r.bf i⟩

lemma Relates.of_term (h : ∀ i, (t.term i).Relates (u.term i) (g.f i)
    (fun p => (d p).f i)) :
    t.Relates u g d :=
  ⟨by ext i; exact (h i).kb,by ext i; exact (h i).ba,by ext i; exact (h i).bf⟩

lemma Maps.term (h : t.Maps u g) (i) : (t.term i).Maps (u.term i) (g.f i) :=
  (h.relates.term i).maps

lemma Maps.child_term (h : t.Maps u g) (i p) :
    (h.term i).child p = (h.child p).f i :=
  (h.relates.term i).child p

lemma Maps.of_term (h : ∀ i, (t.term i).Maps (u.term i) (g.f i)) : t.Maps u g := by
  let d (p) : t.child p ⟶ u.child p :=
    ⟨fun i => (h i).child p, fun i j _ =>
      ((h i).relates.comp (u.relates_d i j)).unique ((t.relates_d i j).comp (h j).relates)
        (g.comm i j) p⟩
  exact (Relates.of_term (d := d) (fun i => (h i).relates)).maps


section
variable (T : ∀ i, FTag (X.X i))
    (h : ∀ i j, (T i).Maps (T j) (X.d i j))

abbrev assembleChild (p : Child) : HomologicalComplex D c where
  X i := (T i).child p
  d i j := (h i j).child p
  shape i j hj := (h i j).relates.unique (.zero ..) (X.shape _ _ hj) p
  d_comp_d' i j l _ _ := ((h i j).relates.comp (h j l).relates).unique (.zero ..)
    (X.d_comp_d ..) p

/-- Pointwise construction. -/
abbrev assemble : FTag X where
  child := assembleChild T h
  kb := ⟨fun i => (T i).kb, fun i j _ => (h i j).kb⟩
  ba := ⟨fun i => (T i).ba, fun i j _ => (h i j).ba.symm⟩
  bf := ⟨fun i => (T i).bf, fun i j _ => (h i j).bf⟩
  ses := .of_f fun i => (T i).ses
  mono := mono_of_mono_f _ fun i => (T i).mono

@[simp] lemma assemble_term i : (assemble T h).term i = T i := rfl
end

end FTag
end Complex


namespace FTag
variable [Preadditive C] {X Y : C ⥤ D} [X.Additive] [Y.Additive]
    {t : FTag X} {u : FTag Y} {g : X ⟶ Y}

/-- Apply a tagged functor to complexes. -/
abbrev chains (t : FTag X) (c : ComplexShape I) :
    FTag (X.mapHomologicalComplex c) where
  child p := (t.child p).mapHomologicalComplex c
  kb := NatTrans.mapHomologicalComplex t.kb c
  ba := NatTrans.mapHomologicalComplex t.ba c
  bf := NatTrans.mapHomologicalComplex t.bf c
  ses := .of_app fun A => .of_f fun i => t.ses.app (A.X i)
  mono := (NatTrans.mono_iff_mono_app _).mpr fun A =>
    HomologicalComplex.mono_of_mono_f _ (fun i => inferInstanceAs (Mono (t.ba.app (A.X i))))

lemma chains_app_term (t : FTag X) (c : ComplexShape I)
    (Z : HomologicalComplex C c) (i : I) :
    ((t.chains c).app Z).term i = t.app (Z.X i) := rfl

lemma Relates.chains {d} (r : t.Relates u g d) (c : ComplexShape I) :
    (t.chains c).Relates (u.chains c) (NatTrans.mapHomologicalComplex g c)
      (fun p => NatTrans.mapHomologicalComplex (d p) c) :=
  .of_app fun A => .of_term fun i => r.app (A.X i)

end FTag

section
namespace FTag
variable {x y : D} {t : FTag x} {u : FTag y} {g : x ⟶ y}
    {d : ∀ p, t.child p ⟶ u.child p}

lemma Relates.inv [IsIso g] [∀ p, IsIso (d p)] (r : t.Relates u g d) :
    u.Relates t (CategoryTheory.inv g) (fun p => CategoryTheory.inv (d p)) :=
  ⟨(IsIso.comp_inv_eq _).mpr (by rw [Category.assoc,r.kb]; simp),
    (IsIso.inv_comp_eq _).mpr (by rw [← Category.assoc,r.ba]; simp),
    (IsIso.comp_inv_eq _).mpr (by rw [Category.assoc,r.bf]; simp)⟩

lemma relates_onward_inv (t : FTag x) (g : x ⟶ y) [IsIso g] :
    (t.onward g).Relates t (inv g) (fun _ => 𝟙 _) :=
  ⟨by simp, by change 𝟙 _ ≫ _ = (_ ≫ _) ≫ _; simp, by simp⟩

lemma relates_nat [Abelian C] {F G : D ⥤ C} [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (t : FTag x) (τ : F ⟶ G) :
    (t.push F).Relates (t.push G) (τ.app x) (fun p => τ.app (t.child p)) :=
  ⟨τ.naturality _,(τ.naturality _).symm,τ.naturality _⟩

end FTag
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal
