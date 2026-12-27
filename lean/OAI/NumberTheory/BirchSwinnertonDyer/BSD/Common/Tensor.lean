module

public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Pushouts of rings

To work with arbitrary ring homomorphisms rather than algebra structure instances, we
provide a thin wrapper around categorical pushouts in commutative rings. `Weil.BC L f`
denotes a choice of pushout of K → L and an arbitrary f : K → S.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CommRingCat
open scoped TensorProduct

namespace BSD.Common

variable {R A B C X Y : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [CommRing X] [CommRing Y]

def RingPushout (f : R →+* A) (g : R →+* B) (i : A →+* C) (j : B →+* C) : Prop :=
  IsPushout (ofHom f) (ofHom g) (ofHom i) (ofHom j)

namespace RingPushout

variable {f : R →+* A} {g : R →+* B} {i : A →+* C} {j : B →+* C}
variable (h : RingPushout f g i j)

include h

lemma isPushout : IsPushout (ofHom f) (ofHom g) (ofHom i) (ofHom j) := h

lemma comm : i.comp f = j.comp g :=
  congrArg Hom.hom h.isPushout.w

lemma ext {a b : C →+* X} (h₁ : a.comp i = b.comp i) (h₂ : a.comp j = b.comp j) :
    a = b :=
  congrArg Hom.hom (h.isPushout.hom_ext (k := ofHom a) (l := ofHom b)
    (congrArg ofHom h₁) (congrArg ofHom h₂))

def desc (a : A →+* X) (b : B →+* X) (w : a.comp f = b.comp g) : C →+* X :=
  (h.isPushout.desc (ofHom a) (ofHom b) (congrArg ofHom w)).hom

variable {a : A →+* X} {b : B →+* X} {w : a.comp f = b.comp g}

@[simp] lemma desc_left : (h.desc a b w).comp i = a :=
  congrArg Hom.hom (h.isPushout.inl_desc (ofHom a) (ofHom b) (congrArg ofHom w))

@[simp] lemma desc_right : (h.desc a b w).comp j = b :=
  congrArg Hom.hom (h.isPushout.inr_desc (ofHom a) (ofHom b) (congrArg ofHom w))

lemma flip : RingPushout g f j i := h.isPushout.flip

lemma paste {a : A →+* X} {b : X →+* Y} {c : C →+* Y} (h' : RingPushout a i b c) :
    RingPushout (a.comp f) g b (c.comp j) :=
  h.isPushout.paste_horiz h'.isPushout

lemma ofEquiv (e : C ≃+* X) (ha : e.toRingHom.comp i = a) (hb : e.toRingHom.comp j = b) :
    RingPushout f g a b :=
  h.isPushout.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toCommRingCatIso rfl rfl
    (congrArg ofHom ha) (congrArg ofHom hb)

omit h

lemma id (f : R →+* A) : RingPushout f (.id R) (.id A) f := IsPushout.id_vert (ofHom f)

variable (R A B C)

lemma tensorProduct [Algebra R A] [Algebra R B] :
    RingPushout (algebraMap R A) (algebraMap R B) (algebraMap A (A ⊗[R] B))
      Algebra.TensorProduct.includeRight.toRingHom :=
  isPushout_tensorProduct R A B

lemma iff_algebra [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C] [Algebra B C]
    [IsScalarTower R A C] [IsScalarTower R B C] :
    RingPushout (algebraMap R A) (algebraMap R B) (algebraMap A C) (algebraMap B C) ↔
      Algebra.IsPushout R A B C :=
  isPushout_iff_isPushout

end RingPushout

namespace Weil

variable {K : Type} [CommRing K] (L : Type) [CommRing L] [Algebra K L] (f : K →+* A)

def BC := letI := f.toAlgebra; L ⊗[K] A

namespace BC

instance : CommRing (BC L f) :=
  letI := f.toAlgebra
  (inferInstance : CommRing (L ⊗[K] A))

def left : L →+* BC L f := letI := f.toAlgebra; algebraMap L (L ⊗[K] A)

def right : A →+* BC L f :=
  letI := f.toAlgebra
  (Algebra.TensorProduct.includeRight : A →ₐ[K] (L ⊗[K] A)).toRingHom

lemma push : RingPushout (algebraMap K L) f (left L f) (right L f) :=
  letI := f.toAlgebra
  RingPushout.tensorProduct K L A

variable {f} {g : K →+* B}

def map (i : A →+* B) (h : i.comp f = g) : BC L f →+* BC L g :=
  (push L f).desc (left L g) ((right L g).comp i) (by
    rw [RingHom.comp_assoc, h]
    exact (push L g).comm)

@[simp] lemma map_left {i : A →+* B} {h : i.comp f = g} :
    (map L i h).comp (left L f) = left L g :=
  (push L f).desc_left

@[simp] lemma map_right {i : A →+* B} {h : i.comp f = g} :
    (map L i h).comp (right L f) = (right L g).comp i :=
  (push L f).desc_right

end BC

end Weil

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
