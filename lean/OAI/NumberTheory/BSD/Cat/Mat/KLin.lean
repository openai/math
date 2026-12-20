module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Tensor-compatible scalars

`C.KLin K` is a scalar action on a tensor stage compatible with tensor.
It extends `C.Scalars K` by the law `map_tens`. Evaluation on the unit
classifies such actions. Construction `KLin.ofUnit` doesn't require
coherence bookkeeping: changing any of the structural isomorphisms after
transport only conjugates a central map by an automorphism, leaving it
unchanged.

`F.Linear S T` expresses that an additive functor respects the specified
scalar actions. If `F` is monoidal, `F.pushKLin` transports compatible scalars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D E : Stage} {K : Type*} [Semiring K]

lemma Scalars.ext {S T : C.Scalars K} (h : ∀ X r, S.map X r = T.map X r) :
    S = T := by
  have e : S.map = T.map := funext fun X => RingHom.ext (h X)
  cases S; cases T
  cases e
  rfl

namespace AddFun

/-- Linearity of an additive functor between two scalar stages. -/
def Linear (F : AddFun C D) (S : C.Scalars K) (T : D.Scalars K) : Prop :=
  ∀ X r, F.map (S.map X r) = T.map (F.obj X) r

namespace Linear

variable {S : C.Scalars K} {T : D.Scalars K} {U : E.Scalars K}
variable {F : AddFun C D} {G : AddFun D E}

lemma id : (AddFun.id C).Linear S S := fun _ _ => rfl

lemma comp (hg : G.Linear T U) (hf : F.Linear S T) :
    (G.comp F).Linear S U := by
  intro X r
  change G.map (F.map _) = _
  rw [hf, hg]
  rfl

lemma restrict {R : Type*} [Semiring R] (h : F.Linear S T) (φ : R →+* K) :
    F.Linear (S.restrict φ) (T.restrict φ) :=
  fun X r => h X (φ r)

lemma map_act (h : F.Linear S T) {X Y} (r : K) (f : X ⟶ₒ Y) :
    F.map (S.act r f) = T.act r (F.map f) := by
  unfold Scalars.act
  rw [F.map_comp, h]

lemma map_scalar (h : F.Linear S T) (X : C.Obj) (r : K) :
    F.map (S.map X r) = T.map (F.obj X) r :=
  h X r

lemma rel_scalar (h : F.Linear S T) {X x} (l : F.Link X x) (r : K) :
    l.relHom l (S.map X r) (T.map x r) := by
  unfold Link.relHom Link.map
  rw [h]
  ext a
  simp only [Hom.comp_apply, T.comm_apply]
  rw [Iso.hom_apply, Iso.hom_apply, l.iso.apply_symm_apply]

lemma of_natIso (h : F.Linear S T) {F' : AddFun C D} (e : F.NatIso F') :
    F'.Linear S T := by
  intro X r
  ext a
  obtain ⟨b,rfl⟩ := (e.app X).bijective.2 a
  have hn := DFunLike.congr_fun (e.naturality (S.map X r)) b
  rw [h] at hn
  exact hn.symm.trans (T.comm_apply _ _ _)

end Linear
end AddFun

/-- Scalar action compatible with tensor. -/
structure KLin (C : Stage) [C.Tensor] (K : Type*) [Semiring K] extends C.Scalars K where
  map_tens (X Y : C.Obj) (r : K) : map (X ⊗ₒ Y) r = map X r ⊗ₕ Y.id

section
variable [C.Tensor] [D.Tensor]

namespace KLin

lemma map_tens' (S : C.KLin K) (X Y : C.Obj) (r : K) :
    S.map (X ⊗ₒ Y) r = X.id ⊗ₕ S.map Y r := by
  have hb := braid_nat X.id (S.map Y r)
  rw [← S.map_tens, ← S.comm] at hb
  exact Hom.ext fun a => (braid X Y).injective (DFunLike.congr_fun hb.symm a)

lemma tensLeft_linear (S : C.KLin K) (X : C.Obj) :
    X.tensLeft.Linear S.toScalars S.toScalars :=
  fun Y r => (S.map_tens' X Y r).symm

lemma tensRight_linear (S : C.KLin K) (Y : C.Obj) :
    Y.tensRight.Linear S.toScalars S.toScalars :=
  fun X r => (S.map_tens X Y r).symm

lemma act_tens (S : C.KLin K) (r : K) {X Y Z W : C.Obj}
    (f : X ⟶ₒ Y) (g : Z ⟶ₒ W) :
    S.act r (f ⊗ₕ g) = S.act r f ⊗ₕ g := by
  unfold Scalars.act
  rw [S.map_tens, ← Hom.tens_comp]
  rfl

lemma act_tens' (S : C.KLin K) (r : K) {X Y Z W : C.Obj}
    (f : X ⟶ₒ Y) (g : Z ⟶ₒ W) :
    S.act r (f ⊗ₕ g) = f ⊗ₕ S.act r g := by
  unfold Scalars.act
  rw [S.map_tens', ← Hom.tens_comp]
  rfl

lemma ext_unit {S T : C.KLin K} (h : S.map C.unit = T.map C.unit) :
    S = T := by
  have hd : S.toScalars = T.toScalars := by
    apply Scalars.ext
    intro X r
    ext a
    obtain ⟨b,rfl⟩ := X.unitLeft.bijective.2 a
    rw [← S.comm_apply, ← T.comm_apply, S.map_tens, T.map_tens, h]
  cases S; cases T
  cases hd; rfl

def restrict {R : Type*} [Semiring R] (S : C.KLin K) (φ : R →+* K) : C.KLin R where
  toScalars := S.toScalars.restrict φ
  map_tens X Y r := S.map_tens X Y (φ r)

end KLin
end

/-! A local helper (so as not to depend on larger files about links). -/

section
variable {F : AddFun C D} {X : C.Obj} {x : D.Obj}

lemma klin_link_formula (l : F.Link X x) (f : X.End) (a : F.obj X) :
    l.map l f (l.iso a) = l.iso (F.map f a) := by
  simp only [AddFun.Link.map, Hom.comp_apply, Iso.hom_apply, Iso.symm_apply_apply]

def klinLinkRing (l : F.Link X x) : X.End →+* x.End :=
  { toFun := l.map l
    map_one' := by
      ext a
      obtain ⟨b,rfl⟩ := l.iso.surjective a
      rw [klin_link_formula, show (1 : X.End) = X.id from rfl, F.map_id]
      rfl
    map_mul' := by
      intro f g
      ext a
      obtain ⟨b,rfl⟩ := l.iso.surjective a
      rw [klin_link_formula, Hom.mul_apply, klin_link_formula, klin_link_formula,
          show f * g = f ∘ₒ g from rfl, F.map_comp]
      rfl
    map_zero' := by
      have z : F.map (0 : X.End) = 0 :=
        (add_right_cancel ((F.map_add 0 0).symm.trans (by simp)))
      ext a
      obtain ⟨b,rfl⟩ := l.iso.surjective a
      rw [klin_link_formula, z, Hom.zero_apply, Hom.zero_apply]
      exact map_zero l.iso.hom
    map_add' := by
      intro f g
      ext a
      obtain ⟨b,rfl⟩ := l.iso.surjective a
      rw [klin_link_formula, Hom.add_apply, klin_link_formula, klin_link_formula, F.map_add, Hom.add_apply]
      exact map_add l.iso.hom _ _ }

end

namespace KLin
variable [C.Tensor]
variable (ρ : K →+* C.unit.End)

def unitMap (X : C.Obj) : K →+* X.End :=
  (klinLinkRing (F := X.tensRight) (X := C.unit) ⟨X.unitLeft⟩).comp ρ

lemma unitMap_formula (X : C.Obj) (r : K) (a : C.unit ⊗ₒ X) :
    unitMap ρ X r (X.unitLeft.hom a) =
      X.unitLeft.hom ((ρ r ⊗ₕ X.id) a) :=
  klin_link_formula (F := X.tensRight) (x := X) ⟨X.unitLeft⟩ (ρ r) a

def unitScalars : C.Scalars K where
  map := unitMap ρ
  comm {X Y} f r := by
    have nat (a) :
        Y.unitLeft.hom ((C.unit.id ⊗ₕ f) a) = f (X.unitLeft.hom a) :=
      DFunLike.congr_fun (unitLeft_nat f) a
    ext a
    obtain ⟨b,rfl⟩ := X.unitLeft.bijective.2 a
    rw [Hom.comp_apply, Hom.comp_apply, unitMap_formula, ← nat, ← nat, unitMap_formula]
    have sq :
        C.unit.id ⊗ₕ f ∘ₒ ρ r ⊗ₕ X.id =
        ρ r ⊗ₕ Y.id ∘ₒ C.unit.id ⊗ₕ f := by
      rw [← Hom.tens_comp, ← Hom.tens_comp]
      rfl
    exact congrArg Y.unitLeft.hom (DFunLike.congr_fun sq b)

lemma unitScalars_tens (X : C.Obj) (r : K) :
    (unitScalars ρ).map (C.unit ⊗ₒ X) r = ρ r ⊗ₕ X.id := by
  ext a
  apply X.unitLeft.bijective.1
  rw [(unitScalars ρ).comm_apply]
  exact unitMap_formula ρ X r a

lemma unitScalars_assoc (X Y : C.Obj) (r : K) :
    (unitScalars ρ).map ((C.unit ⊗ₒ X) ⊗ₒ Y) r =
      (unitScalars ρ).map (C.unit ⊗ₒ X) r ⊗ₕ Y.id := by
  ext a
  apply (assoc C.unit X Y).bijective.1
  rw [(unitScalars ρ).comm_apply, unitScalars_tens, unitScalars_tens]
  have h := assoc_nat (ρ r) X.id Y.id
  rw [id_tens_id] at h
  exact DFunLike.congr_fun h.symm a

def ofUnit : C.KLin K where
  toScalars := unitScalars ρ
  map_tens X Y r := by
    ext a
    have s : Function.Surjective (X.unitLeft.hom ⊗ₕ Y.id) :=
      (X.unitLeft.tens (.refl Y)).bijective.2
    obtain ⟨b,rfl⟩ := s a
    rw [← (unitScalars ρ).comm_apply, unitScalars_assoc]
    have sq :
        X.unitLeft.hom ⊗ₕ Y.id ∘ₒ (unitScalars ρ).map (C.unit ⊗ₒ X) r ⊗ₕ Y.id =
        (unitScalars ρ).map X r ⊗ₕ Y.id ∘ₒ X.unitLeft.hom ⊗ₕ Y.id := by
      rw [← Hom.tens_comp, ← Hom.tens_comp, (unitScalars ρ).comm]
    exact DFunLike.congr_fun sq b

@[simp] lemma ofUnit_map : (ofUnit ρ).map C.unit = ρ := by
  change (unitScalars ρ).map C.unit = _
  ext r a
  obtain ⟨b,rfl⟩ := C.unit.unitRight.bijective.2 a
  rw [← (unitScalars ρ).comm_apply, unitScalars_tens]
  exact DFunLike.congr_fun (unitRight_nat (ρ r)) b

@[simp] lemma ofUnit_unit (S : C.KLin K) : ofUnit (S.map C.unit) = S :=
  ext_unit (ofUnit_map _)

end KLin

namespace AddFun
variable [C.Tensor] [D.Tensor]
variable (F : AddFun C D) [F.Monoidal]
variable (S : C.KLin K) (T : D.KLin K)

def pushKLin : D.KLin K :=
  KLin.ofUnit ((klinLinkRing F.unitLink).comp (S.map C.unit))

lemma linear_of_unit
    (h : ∀ r, F.map (S.map C.unit r) = T.map (F.obj C.unit) r) :
    F.Linear S.toScalars T.toScalars := by
  intro X r
  -- First compute at `unit ⊗ X`.
  have ten :
      F.map (S.map (C.unit ⊗ₒ X) r) = T.map (F.obj (C.unit ⊗ₒ X)) r := by
    rw [S.map_tens]
    have h' := F.tensIso_nat (S.map C.unit r) X.id
    rw [F.map_id, h, ← T.map_tens, ← T.comm] at h'
    exact Hom.ext fun a => (F.tensIso C.unit X).injective (DFunLike.congr_fun h' a)
  have s : Function.Surjective (F.map X.unitLeft.hom) :=
    (F.forTensorIso X.unitLeft).bijective.2
  ext a
  obtain ⟨b,rfl⟩ := s a
  have eq :
      F.map (S.map X r) ∘ₒ F.map X.unitLeft.hom =
      T.map (F.obj X) r ∘ₒ F.map X.unitLeft.hom := by
    rw [← F.map_comp, ← S.comm, F.map_comp, ten, T.comm]
  exact DFunLike.congr_fun eq b

lemma unit_pushKLin (r : K) :
    (F.pushKLin S).map D.unit r = F.unitLink.map F.unitLink (S.map C.unit r) := by
  unfold pushKLin
  rw [KLin.ofUnit_map]
  rfl

lemma linear_pushKLin : F.Linear S.toScalars (F.pushKLin S).toScalars := by
  apply F.linear_of_unit
  intro r
  ext a
  apply F.unitLink.iso.bijective.1
  rw [(F.pushKLin S).comm_apply, unit_pushKLin]
  exact (klin_link_formula F.unitLink (S.map C.unit r) a).symm

lemma pushKLin_eq (h : F.Linear S.toScalars T.toScalars) : F.pushKLin S = T := by
  apply KLin.ext_unit
  apply RingHom.ext
  intro r
  rw [unit_pushKLin]
  exact h.rel_scalar F.unitLink r

end AddFun
end OAI.NumberTheory.ShaFiniteness.Stage
