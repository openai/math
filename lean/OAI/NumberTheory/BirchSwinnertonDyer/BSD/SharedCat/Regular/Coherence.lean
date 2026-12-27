module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Extend

/-!
# Monoidal structure on the extension

Lift the structural isomorphisms as isomorphisms of operations.
Coherence follows on epi probes using the calculus of squares.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.SharedCat.Regular

open scoped CategoryTheory.Prod

namespace Op

variable {E C E' D : Type*} [Category* E] [Category* C] [Category* E'] [Category* D]
  {J : E ⥤ C} {K : E' ⥤ D} {f g : E ⥤ E'} {F G : C ⥤ D}

structure Transport (O : Op J K f F) (P : Op J K g G) (e : ∀ A, f.obj A ≅ g.obj A) where
  iso : F ≅ G
  hom : ∀ {A X} (p : J.obj A ⟶ X),
    Sq K (O.p p) (P.p p) (e A).hom (iso.hom.app X)
  inv : ∀ {A X} (p : J.obj A ⟶ X),
    Sq K (P.p p) (O.p p) (e A).inv (iso.inv.app X)

def transport [Basis J] [LocalEpi C] [Abelian D] (O : Op J K f F) (P : Op J K g G)
    (e : ∀ A, f.obj A ≅ g.obj A)
    (nat : ∀ {A B} (a : A ⟶ B), f.map a ≫ (e B).hom = (e A).hom ≫ g.map a) :
    Transport O P e :=
  let i := NatIso.ofComponents e nat
  ⟨O.liftIso P i, O.lift_sq P i.hom, P.lift_sq O i.inv⟩

end Op

variable {E C : Type*} [Category* E] [Category* C]
  [MonoidalCategory E] [Abelian C] {J : E ⥤ C} [Basis J]

namespace Pairing

variable (T : Pairing J)

def lu :=
  Op.transport (((Op.const J J (𝟙_ E)).prod' (Op.id J)).comp T.o) (Op.id J)
    (fun X => λ_ X) (by
      intro X Y a
      change (𝟙 (𝟙_ E) ⊗ₘ a) ≫ (λ_ Y).hom = (λ_ X).hom ≫ a
      rw [id_tensorHom,leftUnitor_naturality])

def ru :=
  Op.transport (((Op.id J).prod' (Op.const J J (𝟙_ E))).comp T.o) (Op.id J)
    (fun X => ρ_ X) (by
      intro X Y a
      change (a ⊗ₘ 𝟙 (𝟙_ E)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ a
      rw [tensorHom_id,rightUnitor_naturality])

def ass :=
  let y := Op.snd J (J.prod J)
  let x := Op.fst J (J.prod J)
  let xy := (x.prod' (y.comp (Op.fst J J))).comp T.o
  Op.transport
    ((xy.prod' (y.comp (Op.snd J J))).comp T.o)
    ((x.prod' (y.comp T.o)).comp T.o)
    (fun S => α_ S.1 S.2.1 S.2.2)
    (fun a => associator_naturality a.1 a.2.1 a.2.2)

def br [BraidedCategory E] :=
  Op.transport T.o (((Op.snd J J).prod' (Op.fst J J)).comp T.o)
    (fun S => β_ S.1 S.2)
    (fun a => BraidedCategory.braiding_naturality a.1 a.2)

@[instance_reducible] def raw : MonoidalCategoryStruct C where
  tensorObj X Y := T.F.obj (X,Y)
  tensorHom f g := T.F.map (f ×ₘ g)
  whiskerLeft X _ _ f := T.F.map (𝟙 X ×ₘ f)
  whiskerRight f X := T.F.map (f ×ₘ 𝟙 X)
  tensorUnit := J.obj (𝟙_ E)
  associator X Y Z := T.ass.iso.app (X,Y,Z)
  leftUnitor := T.lu.iso.app
  rightUnitor := T.ru.iso.app

section

variable {A B S : E} {X Y Z : C}
  (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y) (r : J.obj S ⟶ Z)

lemma sl : letI := T.raw
    Sq J (T.pair (𝟙 _) p) p (λ_ A).hom (λ_ X).hom :=
  T.lu.hom p
lemma sr : letI := T.raw
    Sq J (T.pair p (𝟙 _)) p (ρ_ A).hom (ρ_ X).hom :=
  T.ru.hom p
lemma sa : letI := T.raw
    Sq J (T.pair (T.pair p q) r) (T.pair p (T.pair q r))
      (α_ A B S).hom (α_ X Y Z).hom :=
  T.ass.hom (A := (A,B,S)) (p ×ₘ q ×ₘ r)
lemma sai : letI := T.raw
    Sq J (T.pair p (T.pair q r)) (T.pair (T.pair p q) r)
      (α_ A B S).inv (α_ X Y Z).inv :=
  T.ass.inv (A := (A,B,S)) (p ×ₘ q ×ₘ r)

end

@[instance_reducible] def monoidal : MonoidalCategory C :=
  letI := T.raw
  MonoidalCategory.ofTensorHom
    (fun X Y => T.F.map_id (X,Y))
    (fun _ _ _ _ => rfl)
    (fun _ _ => rfl)
    (fun a b c d => (T.F.map_comp (a ×ₘ b) (c ×ₘ d)).symm)
    (fun a b c => T.ass.iso.hom.naturality (a ×ₘ b ×ₘ c))
    (fun a => T.lu.iso.hom.naturality a)
    (fun a => T.ru.iso.hom.naturality a)
    (by
      intro W X Y Z
      obtain ⟨_,p,hp⟩ := present J W
      obtain ⟨_,q,hq⟩ := present J X
      obtain ⟨_,r,hr⟩ := present J Y
      obtain ⟨_,s,hs⟩ := present J Z
      have left :=
        (T.sq (T.sa p q r) (Sq.id s)).comp
          ((T.sa p (T.pair q r) s).comp (T.sq (Sq.id p) (T.sa q r s)))
      have right := (T.sa (T.pair p q) r s).comp (T.sa p q (T.pair r s))
      exact left.eq right (by rw [tensorHom_id,id_tensorHom,pentagon])
        (T.epi _ _ (T.epi _ _ (T.epi _ _ hp hq) hr) hs))
    (by
      intro X Y
      obtain ⟨_,p,hp⟩ := present J X
      obtain ⟨_,q,hq⟩ := present J Y
      exact ((T.sa p (𝟙 _) q).comp (T.sq (Sq.id p) (T.sl q))).eq
        (T.sq (T.sr p) (Sq.id q))
        (by rw [tensorHom_id,id_tensorHom,triangle])
        (T.epi _ _ (T.epi _ _ hp (by infer_instance)) hq))

lemma sqL {A B S : E} {X Y Z : C}
    (p : J.obj A ⟶ X) {q : J.obj B ⟶ Y} {r : J.obj S ⟶ Z}
    {a f} (h : Sq J q r a f) :
    letI := T.monoidal
    Sq J (T.pair p q) (T.pair p r) (A ◁ a) (X ◁ f) := by
  have e := T.sq (Sq.id p) h
  rw [id_tensorHom] at e
  exact e

lemma sqR {A B S : E} {X Y Z : C}
    {p : J.obj A ⟶ X} {q : J.obj B ⟶ Y} {a f} (h : Sq J p q a f)
    (r : J.obj S ⟶ Z) :
    letI := T.monoidal
    Sq J (T.pair p r) (T.pair q r) (a ▷ S) (f ▷ Z) := by
  have e := T.sq h (Sq.id r)
  rw [tensorHom_id] at e
  exact e

variable [SymmetricCategory E]

def swap (X Y : C) : letI := T.monoidal
    X ⊗ Y ≅ Y ⊗ X :=
  T.br.iso.app (X,Y)

lemma sb {A B : E} {X Y : C} (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y) :
    Sq J (T.pair p q) (T.pair q p) (β_ A B).hom (T.swap X Y).hom :=
  T.br.hom (A := (A,B)) (p ×ₘ q)

open BraidedCategory SymmetricCategory in
@[instance_reducible] def symmetric : letI := T.monoidal; SymmetricCategory C :=
  letI := T.monoidal
  { braiding := T.swap
    braiding_naturality_right X _ _ f := T.br.iso.hom.naturality (𝟙 X ×ₘ f)
    braiding_naturality_left f X := T.br.iso.hom.naturality (f ×ₘ 𝟙 X)
    hexagon_forward X Y Z := by
      obtain ⟨_,p,hp⟩ := present J X
      obtain ⟨_,q,hq⟩ := present J Y
      obtain ⟨_,r,hr⟩ := present J Z
      have left := (T.sa p q r).comp ((T.sb p (T.pair q r)).comp (T.sa q r p))
      have right := (T.sqR (T.sb p q) r).comp
        ((T.sa q p r).comp (T.sqL q (T.sb p r)))
      exact left.eq right (hexagon_forward _ _ _) (T.epi _ _ (T.epi _ _ hp hq) hr)
    hexagon_reverse X Y Z := by
      obtain ⟨_,p,hp⟩ := present J X
      obtain ⟨_,q,hq⟩ := present J Y
      obtain ⟨_,r,hr⟩ := present J Z
      have left := (T.sai p q r).comp ((T.sb (T.pair p q) r).comp (T.sai r p q))
      have right := (T.sqL p (T.sb q r)).comp
        ((T.sai p r q).comp (T.sqR (T.sb p r) q))
      exact left.eq right (hexagon_reverse _ _ _) (T.epi _ _ hp (T.epi _ _ hq hr))
    symmetry X Y := by
      obtain ⟨_,p,hp⟩ := present J X
      obtain ⟨_,q,hq⟩ := present J Y
      exact ((T.sb p q).comp (T.sb q p)).eq (Sq.id _) (symmetry _ _) (T.epi _ _ hp hq) }

/-! ## Monoidal structure on the basis functor -/

def mu (A B : E) : letI := T.monoidal; J.obj A ⊗ J.obj B ≅ J.obj (A ⊗ B) :=
  (asIso (T.o.p (𝟙 ((J.prod J).obj (A,B))))).symm

local notation "ι" A:max => 𝟙 (J.obj A)

omit [SymmetricCategory E] in
lemma smu (A B : E) :
    Sq J (T.pair (ι A) (ι B)) (ι (A ⊗ B)) (𝟙 _) (T.mu A B).hom := by
  constructor
  rw [J.map_id,Category.id_comp]
  exact (T.mu A B).inv_hom_id.symm

omit [Abelian C] [Basis J] [MonoidalCategory E] [SymmetricCategory E] in
lemma sj (J : E ⥤ C) {A B} (a : A ⟶ B) : Sq J (𝟙 _) (𝟙 _) a (J.map a) :=
  ⟨by rw [Category.comp_id,Category.id_comp]⟩

omit [Abelian C] [Basis J] [SymmetricCategory E] in
lemma emu (A B : E) : Epi (T.pair (ι A) (ι B)) :=
  T.epi _ _ (by infer_instance) (by infer_instance)

def core : letI := T.monoidal; J.CoreMonoidal :=
  letI := T.monoidal
  { εIso := Iso.refl _
    μIso := T.mu
    μIso_hom_natural_left {A B} a S :=
      ((T.sqR (sj J a) (ι S)).comp (T.smu B S)).eq
        ((T.smu A S).comp (sj J (a ▷ S))) (by simp) (T.emu _ _)
    μIso_hom_natural_right {A B} S a :=
      ((T.sqL (ι S) (sj J a)).comp (T.smu S B)).eq
        ((T.smu S A).comp (sj J (S ◁ a))) (by simp) (T.emu _ _)
    associativity A B S :=
      ((T.sqR (T.smu A B) (ι S)).comp ((T.smu _ _).comp (sj J (α_ A B S).hom))).eq
        ((T.sa (ι A) (ι B) (ι S)).comp
          ((T.sqL (ι A) (T.smu B S)).comp (T.smu _ _)))
        (by simp)
        (T.epi _ _ (T.emu _ _) (by infer_instance))
    left_unitality A :=
      (T.sl (ι A)).eq
        ((T.sqR (Sq.id (ι (𝟙_ E))) (ι A)).comp ((T.smu _ _).comp (sj J (λ_ A).hom)))
        (by simp) (T.emu _ _)
    right_unitality A :=
      (T.sr (ι A)).eq
        ((T.sqL (ι A) (Sq.id (ι (𝟙_ E)))).comp ((T.smu _ _).comp (sj J (ρ_ A).hom)))
        (by simp) (T.emu _ _) }

@[instance_reducible] def braided :
    letI := T.monoidal
    letI := T.symmetric
    J.Braided :=
  letI := T.monoidal
  letI := T.symmetric
  letI := T.core.toMonoidal
  ⟨fun A B => ((T.smu A B).comp (sj J (β_ A B).hom)).eq
    ((T.sb (ι A) (ι B)).comp (T.smu B A)) (by simp) (T.emu _ _)⟩

theorem rightExact [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E] [J.Additive] :
    letI := T.monoidal; TensorRightExact C :=
  letI := T.monoidal
  letI := T.symmetric
  have r (X : C) : PreservesFiniteColimits (tensorRight X) := T.right_exact X
  ⟨fun X => preservesFiniteColimits_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight X).symm, r⟩

def extn [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E] [J.Additive] :
    Extension J :=
  @Extension.mk _ _ _ _ _ _ J T.monoidal T.symmetric T.rightExact T.braided

end Pairing
theorem make_extension [Preadditive E] [HasFiniteLimits E]
    [SymmetricCategory E] [MonoidalPreadditive E]
    (J : E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]
    (hs : Spans J) (ht : TensorCondition J) :
    Nonempty (Extension J) := by
  have := hs.basis
  obtain ⟨F, ⟨O⟩⟩ := extend_tensor J ht
  exact ⟨(Pairing.mk F O).extn⟩

end BSD.SharedCat.Regular

end OAI.NumberTheory.BirchSwinnertonDyer
