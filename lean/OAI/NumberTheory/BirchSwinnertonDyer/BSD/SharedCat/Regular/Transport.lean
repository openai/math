module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Coherence

/-!
# Monoidal compatibility of functors out of the extension

Suppose `F` preserves finite colimits, target tensor right exact,
and its restriction to the basis is monoidal. We lift this monoidal
structure along with the tensor product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.SharedCat.Regular

open Functor.LaxMonoidal
open scoped CategoryTheory.Prod

variable {E C D : Type*} [Category* E] [Category* C] [Category* D]
  [MonoidalCategory E] [SymmetricCategory E]
  [Abelian C] [Abelian D] [MonoidalCategory D] [SymmetricCategory D]
  [TensorRightExact D]

structure Agreement (J : E ⥤ C) (K : E ⥤ D) (F : C ⥤ D) where
  iso : ∀ A, K.obj A ≅ F.obj (J.obj A)
  nat : ∀ {A B} (a : A ⟶ B),
    K.map a ≫ (iso B).hom = (iso A).hom ≫ F.map (J.map a)

structure Plus (J : E ⥤ C) (K : E ⥤ D) [K.Braided]
    (F : C ⥤ D) (e : Agreement J K F) extends Extension J where
  [braidedF : F.Braided]
  unit :
    ε F ≫ F.map (ε J) = ε K ≫ (e.iso _).hom
  mul (A B : E) :
    ((e.iso A).hom ⊗ₘ (e.iso B).hom) ≫ μ F _ _ ≫ F.map (μ J A B) =
      μ K A B ≫ (e.iso _).hom

namespace Pairing

def canon : Op ((𝟭 D).prod (𝟭 D)) (𝟭 D) (tensor D) (tensor D) where
  good := good_tensor
  p _ _ p := (tensor D).map p
  unit A := by
    change IsIso ((tensor D).map (𝟙 A))
    infer_instance
  sq A B X Y u v a g h := by
    have w : a ≫ v = u ≫ g := h.w
    exact ⟨show (tensor D).map a ≫ _ = _ from by
      rw [← Functor.map_comp, w]; exact (tensor D).map_comp u g⟩

variable {J : E ⥤ C} [Basis J] (T : Pairing J)
    {K : E ⥤ D} [K.Braided] {F : C ⥤ D}

/-- Lift the μ-isomorphism. -/
def mulTrans (O : Op J (𝟭 D) K F) :=
  let L := ((Op.fst J J).comp O).prod' ((Op.snd J J).comp O)
  Op.transport (L.comp canon) (T.o.comp O)
    (fun S => Functor.Monoidal.μIso K S.1 S.2)
    (fun a => μ_natural K a.1 a.2)

variable (O : Op J (𝟭 D) K F)

/-- Square in the target. -/
structure SqD {A B X Y : D} (p : A ⟶ X) (q : B ⟶ Y) (a : A ⟶ B) (f : X ⟶ Y) : Prop where
  w : a ≫ q = p ≫ f

namespace SqD

variable {A B S X Y Z : D} {p : A ⟶ X} {q : B ⟶ Y}

omit [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [TensorRightExact D] in
theorem comp {r : S ⟶ Z} {a b f g} (h : SqD p q a f) (k : SqD q r b g) :
    SqD p r (a ≫ b) (f ≫ g) :=
  ⟨by rw [Category.assoc, k.w, ← Category.assoc, h.w, Category.assoc]⟩

omit [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [TensorRightExact D] in
theorem eq {a b f g} (h : SqD p q a f) (k : SqD p q b g) (e : a = b) [Epi p] : f = g :=
  (cancel_epi p).mp (by rw [← h.w, ← k.w,e])

omit [Abelian D] [TensorRightExact D]
section
omit [SymmetricCategory D]

lemma left (r : S ⟶ Z) {a f} (h : SqD p q a f) :
    SqD (r ⊗ₘ p) (r ⊗ₘ q) (S ◁ a) (Z ◁ f) :=
  ⟨by rw [← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h.w,Category.id_comp,Category.comp_id]⟩
lemma right {a f} (h : SqD p q a f) (r : S ⟶ Z) :
    SqD (p ⊗ₘ r) (q ⊗ₘ r) (a ▷ S) (f ▷ Z) :=
  ⟨by rw [← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h.w,Category.id_comp,Category.comp_id]⟩

variable (p q)

lemma associator (r : S ⟶ Z) :
    SqD ((p ⊗ₘ q) ⊗ₘ r) (p ⊗ₘ q ⊗ₘ r) (α_ A B S).hom (α_ X Y Z).hom :=
  ⟨(associator_naturality p q r).symm⟩

lemma lu :
    SqD (𝟙 (𝟙_ D) ⊗ₘ p) p (λ_ A).hom (λ_ X).hom :=
  ⟨by rw [id_tensorHom,leftUnitor_naturality]⟩

lemma ru :
    SqD (p ⊗ₘ 𝟙 (𝟙_ D)) p (ρ_ A).hom (ρ_ X).hom :=
  ⟨by rw [tensorHom_id,rightUnitor_naturality]⟩

end
variable (p q)
lemma braiding : SqD (p ⊗ₘ q) (q ⊗ₘ p) (β_ A B).hom (β_ X Y).hom :=
  ⟨(BraidedCategory.braiding_naturality p q).symm⟩

end SqD

variable {A B : E} {X Y : C}

def compLeg (p : J.obj A ⟶ X) : K.obj A ⟶ F.obj X := O.p p

def liftedMul (X Y : C) :
    letI := T.monoidal; F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y) :=
  (T.mulTrans O).iso.app (X,Y)

def liftedUnit :
    letI := T.monoidal; 𝟙_ D ≅ F.obj (𝟙_ C) :=
  have : IsIso (compLeg O (𝟙 (J.obj (𝟙_ E)))) := O.unit _
  Functor.Monoidal.εIso K ≪≫ (asIso (compLeg O (𝟙 (J.obj (𝟙_ E)))))

lemma lifted_mul (p : J.obj A ⟶ X) (q : J.obj B ⟶ Y) :
    SqD (compLeg O p ⊗ₘ compLeg O q) (compLeg O (T.pair p q))
      (μ K A B) (T.liftedMul O X Y).hom :=
  ⟨((T.mulTrans O).hom (A := (A,B)) (p ×ₘ q)).w⟩

omit [Abelian D] [TensorRightExact D] in
lemma lifted_unit :
    SqD (𝟙 _) (compLeg O (𝟙 _)) (ε K) (T.liftedUnit O).hom :=
  ⟨by rw [Category.id_comp]; rfl⟩

section

omit [MonoidalCategory E] [SymmetricCategory E] [Abelian C] [Abelian D]
  [MonoidalCategory D] [SymmetricCategory D] [TensorRightExact D] [Basis J] [K.Braided]

instance epi_leg (p : J.obj A ⟶ X) [Epi p] : Epi (compLeg O p) :=
  O.epi p inferInstance

lemma lifted_sq {p : J.obj A ⟶ X} {q : J.obj B ⟶ Y} {a f} (h : Sq J p q a f) :
    SqD (compLeg O p) (compLeg O q) (K.map a) (F.map f) :=
  ⟨(O.sq h).w⟩

end

lemma lifted_nat {Z W} (f : X ⟶ Z) (g : Y ⟶ W) :
    letI := T.monoidal
    (F.map f ⊗ₘ F.map g) ≫ (T.liftedMul O Z W).hom =
      (T.liftedMul O X Y).hom ≫ F.map (f ⊗ₘ g) :=
  (T.mulTrans O).iso.hom.naturality (f ×ₘ g)

def lifted_core : letI := T.monoidal; F.CoreMonoidal :=
  letI := T.monoidal
  { μIso := T.liftedMul O
    εIso := T.liftedUnit O
    μIso_hom_natural_left f X := by
      have e := T.lifted_nat O f (𝟙 X)
      rw [F.map_id, tensorHom_id, tensorHom_id] at e
      exact e
    μIso_hom_natural_right X f := by
      have e := T.lifted_nat O (𝟙 X) f
      rw [F.map_id, id_tensorHom, id_tensorHom] at e
      exact e
    associativity X Y Z := by
      obtain ⟨_,p,hp⟩ := present J X
      obtain ⟨_,q,hq⟩ := present J Y
      obtain ⟨_,r,hr⟩ := present J Z
      have left :=
        ((T.lifted_mul O p q).right (compLeg O r)).comp
          ((T.lifted_mul O _ r).comp (lifted_sq O (T.sa p q r)))
      have right := (SqD.associator (compLeg O p) (compLeg O q) (compLeg O r)).comp
        (((T.lifted_mul O q r).left _).comp (T.lifted_mul O p _))
      exact left.eq right (Functor.LaxMonoidal.associativity K _ _ _)
    left_unitality X := by
      obtain ⟨_,p,hp⟩ := present J X
      exact (SqD.lu (compLeg O p)).eq
        (((T.lifted_unit O).right _).comp
          ((T.lifted_mul O _ p).comp (lifted_sq O (T.sl p))))
        (left_unitality K _)
    right_unitality X := by
      obtain ⟨_,p,hp⟩ := present J X
      exact (SqD.ru (compLeg O p)).eq
        (((T.lifted_unit O).left _).comp
          ((T.lifted_mul O p _).comp (lifted_sq O (T.sr p))))
        (right_unitality K _) }

@[instance_reducible] def lifted_braided :
    letI := T.monoidal
    letI := T.symmetric
    F.Braided :=
  letI := T.monoidal
  letI := T.symmetric
  letI := (T.lifted_core O).toMonoidal
  ⟨fun X Y => by
    obtain ⟨_,p,hp⟩ := present J X
    obtain ⟨_,q,hq⟩ := present J Y
    exact ((T.lifted_mul O p q).comp (lifted_sq O (T.sb p q))).eq
      ((SqD.braiding _ _).comp (T.lifted_mul O q p)) (Functor.LaxBraided.braided _ _)⟩

theorem lifted_agree_mul (A B : E) :
    letI := T.monoidal
    (compLeg O (𝟙 _) ⊗ₘ compLeg O (𝟙 _)) ≫
      (T.liftedMul O (J.obj A) (J.obj B)).hom ≫ F.map (T.mu A B).hom =
    μ K A B ≫ compLeg O (𝟙 _) := by
  have h := ((T.lifted_mul O _ _).comp (lifted_sq O (T.smu A B))).w.symm
  rw [K.map_id, Category.comp_id] at h
  exact h

/-- Given a functor with agreement on basis, make the probe-lifting action. -/
def agree (hF : Good F) (e : Agreement J K F) : Op J (𝟭 D) K F where
  good := hF
  p A _ p := (e.iso A).hom ≫ F.map p
  unit A := by
    change IsIso ((e.iso A).hom ≫ F.map (𝟙 _))
    infer_instance
  sq A B _ _ p q a f h := by
    constructor
    change K.map a ≫ (e.iso B).hom ≫ F.map q = ((e.iso A).hom ≫ F.map p) ≫ F.map f
    rw [← Category.assoc,e.nat,Category.assoc, ← F.map_comp,h.w,F.map_comp,Category.assoc]

def plus [Preadditive E] [MonoidalPreadditive E] [HasFiniteLimits E] [J.Additive]
    (hF : Good F) (e : Agreement J K F) : Plus J K F e :=
  let L := agree hF e
  have hl (A : E) : compLeg L (𝟙 _) = (e.iso A).hom := by
    change (e.iso A).hom ≫ F.map (𝟙 _) = _
    rw [F.map_id,Category.comp_id]
  { toExtension := T.extn
    braidedF := T.lifted_braided L
    unit := by
      change (ε K ≫ compLeg L (𝟙 _)) ≫ F.map (𝟙 _) = ε K ≫ (e.iso _).hom
      rw [hl,F.map_id,Category.comp_id]
    mul A B := by
      rw [← hl, ← hl, ← hl]
      exact T.lifted_agree_mul L A B }

end Pairing

/-- Version of the extension theorem with simultaneous lift. -/
theorem lift_tensor [Preadditive E] [HasFiniteLimits E] [MonoidalPreadditive E]
    (J : E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]
    (K : E ⥤ D) [K.Braided]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] (e : Agreement J K F)
    (hs : Spans J) (ht : TensorCondition J) :
    Nonempty (Plus J K F e) := by
  have := hs.basis
  obtain ⟨T, ⟨o⟩⟩ := extend_tensor J ht
  exact ⟨(Pairing.mk T o).plus Good.of_finite e⟩

end BSD.SharedCat.Regular

end OAI.NumberTheory.BirchSwinnertonDyer
