module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Affine schemes and the multiplicative group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

lemma spMap_injective : Function.Injective (spMap (R := R) (S := S)) := by
  intro f g h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

def spPreimage (u : Spec (.of S) ⟶ Spec (.of R)) : R →+* S :=
  (Spec.preimage u).hom

@[simp] lemma spMap_spPreimage (u : Spec (.of S) ⟶ Spec (.of R)) :
    spMap (spPreimage u) = u := Spec.map_preimage _

@[simp] lemma spPreimage_spMap (f : R →+* S) :
    spPreimage (spMap f) = f :=
  spMap_injective (spMap_spPreimage _)

def spOverEquiv (a : R →+* S) (f : R →+* T) :
    {i : S →+* T // i.comp a = f} ≃ (spOver f ⟶ spOver a) where
  toFun i := spOverMap i.val i.property
  invFun u := ⟨spPreimage u.left, by
    apply spMap_injective
    rw [spMap_comp, spMap_spPreimage]
    exact Over.w u⟩
  left_inv _ := Subtype.ext (spPreimage_spMap _)
  right_inv _ := by ext1; exact spMap_spPreimage _

/-- Build a model with affine underlying scheme. -/
def SchemeModel.affine
    {pt : {T : Type} → [CommRing T] → (R →+* T) → Type}
    {map : {T U : Type} → [CommRing T] → [CommRing U] → {f : R →+* T} → {g : R →+* U} →
      (j : T →+* U) → j.comp f = g → pt f → pt g}
    (a : R →+* S)
    (e : ∀ {T} [CommRing T] (f : R →+* T), pt f ≃ {i : S →+* T // i.comp a = f})
    (h : ∀ {T U} [CommRing T] [CommRing U] {f : R →+* T} {g : R →+* U}
      (j : T →+* U) (w : j.comp f = g) (x : pt f),
        (e g (map j w x)).val = j.comp (e f x).val) : SchemeModel (@pt) (@map) where
  obj := spOver a
  equiv f := (e f).trans (spOverEquiv a f)
  naturality j w x := by ext1; exact (congrArg spMap (h j w x)).trans (spMap_comp _ _)

namespace Sch

/-- The R-scheme Spec S. -/
@[instance_reducible]
def spec (a : R →+* S) : Sch R where
  pt {T} _ f := {i : S →+* T // i.comp a = f}
  map j h x := ⟨j.comp x.val, ringHom_triangle x.property h⟩
  representable := ⟨.affine a (fun _ => .refl _) (fun _ _ _ => rfl)⟩

def specModel (a : R →+* S) : (spec a).Model :=
  .affine a (fun _ => .refl _) (fun _ _ _ => rfl)

variable {a : R →+* S}

@[instance_reducible]
def specId (a : R →+* S) : (spec a).pt a :=
  ⟨RingHom.id _, rfl⟩

/-- Yoneda on an affine test scheme. -/
@[instance_reducible]
def ofPt (X : Sch R) (x : X.pt a) : spec a ⟶ X where
  app _ i := X.map i.val i.property x
  naturality j h i := (X.map_map _ i.property j h x).symm

@[simp] lemma ofPt_app (X : Sch R) (x : X.pt a) (f : R →+* T) (i : (spec a).pt f) :
    (X.ofPt x).app f i = X.map i.val i.property x := rfl

lemma ofPt_app_id (X : Sch R) (x : X.pt a) : (X.ofPt x).app a (specId a) = x :=
  X.map_id _

lemma ofPt_specId {X : Sch R} (u : spec a ⟶ X) : X.ofPt (u.app a (specId a)) = u := by
  ext T _ f i
  rw [ofPt_app, ← u.naturality]
  rfl

lemma ofPt_comp {X Y : Sch R} (u : X ⟶ Y) (x : X.pt a) :
    X.ofPt x ≫ u = Y.ofPt (u.app a x) := by
  ext T _ f i
  exact u.naturality _ i.property x

def ofPtEquiv (X : Sch R) (a : R →+* S) : X.pt a ≃ (spec a ⟶ X) where
  toFun := X.ofPt
  invFun u := u.app a (specId a)
  left_inv := X.ofPt_app_id
  right_inv := ofPt_specId

@[instance_reducible]
def specMap {b : R →+* T} (i : S →+* T) (h : i.comp a = b) : spec b ⟶ spec a :=
  (spec a).ofPt ⟨i, h⟩

lemma specMap_ofPt (X : Sch R) (x : X.pt a) {b : R →+* T}
    (i : S →+* T) (h : i.comp a = b) :
    specMap i h ≫ X.ofPt x = X.ofPt (X.map i h x) :=
  ofPt_comp (X.ofPt x) (show (spec a).pt b from ⟨i, h⟩)

end Sch

namespace GS

namespace Vector

open Polynomial

def ptEquiv (f : R →+* S) : S ≃ {i : R[X] →+* S // i.comp C = f} where
  toFun x := ⟨eval₂RingHom f x, by ext; simp⟩
  invFun i := i.val X
  left_inv _ := by simp
  right_inv i := by
    refine Subtype.ext (Polynomial.ringHom_ext (fun a => ?_) (by simp))
    simpa using (DFunLike.congr_fun i.property.symm a)

def model (R : Type) [CommRing R] :
    SchemeModel (fun {S} _ (_ : R →+* S) => S) (fun i _ x => i x) :=
  .affine C ptEquiv (by
    intro S T _ _ f g i w x
    subst g
    apply Polynomial.ringHom_ext <;> simp [ptEquiv])

end Vector

/-- The additive group scheme. -/
@[instance_reducible]
def Ga (R : Type) [CommRing R] : GS R where
  pt {S} _ _ := S
  group _ := inferInstance
  map i _ := i.toAddMonoidHom
  representable := ⟨Vector.model R⟩

namespace MultiplicativeGroup

open LaurentPolynomial

lemma ext_hom {i j : LaurentPolynomial R →+* S} (h : i.comp C = j.comp C)
    (e : i (LaurentPolynomial.T 1) = j (LaurentPolynomial.T 1)) : i = j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
  apply Polynomial.ringHom_ext
  · intro a
    simpa [algebraMap_eq_toLaurent] using DFunLike.congr_fun h a
  · simpa [algebraMap_eq_toLaurent] using e

def ptEquiv (f : R →+* S) :
    Sˣ ≃ {i : LaurentPolynomial R →+* S // i.comp C = f} where
  toFun x := ⟨eval₂ f x, by ext; simp⟩
  invFun i := ((isUnit_T 1).map i.val).unit
  left_inv x := Units.ext (by simp)
  right_inv i := by
    apply Subtype.ext
    exact ext_hom (by rw [i.property]; ext; simp) (by simp)

def map (i : S →+* T) : Additive Sˣ →+ Additive Tˣ :=
  MonoidHom.toAdditive (Units.map i.toMonoidHom)

def model (R : Type) [CommRing R] :
    SchemeModel (fun {S} _ (_ : R →+* S) => Additive Sˣ) (fun i _ => map i) :=
  .affine C (fun f => Additive.toMul.trans (ptEquiv f)) (by
    intro S T _ _ f g i w x
    subst g
    apply ext_hom
    · ext; simp [ptEquiv]
    · simp [ptEquiv]
      rfl)

end MultiplicativeGroup

/-- The multiplicative group scheme, written additively like all `GS`. -/
@[instance_reducible]
def Gm (R : Type) [CommRing R] : GS R where
  pt {S} _ _ := Additive Sˣ
  group _ := inferInstance
  map i _ := MultiplicativeGroup.map i
  representable := ⟨MultiplicativeGroup.model R⟩

def Gm.model (R : Type) [CommRing R] : (Gm R).Model := MultiplicativeGroup.model R
def Ga.model (R : Type) [CommRing R] : (Ga R).Model := Vector.model R

lemma Gm.bc (a : R →+* S) : (Gm R).bc a = Gm S := rfl
lemma Ga.bc (a : R →+* S) : (Ga R).bc a = Ga S := rfl

lemma Gm.map_val {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) (x : (Gm R).pt f) :
    ((Gm R).map i h x).toMul.val = i x.toMul.val := rfl

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
