module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import Mathlib.FieldTheory.Finite.Basic

/-!
q-power Frobenius.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable {k S : Type} [Field k] [CommRing S]

section

variable [Finite k]

/-- Raising to the residue-field size on any algebra. -/
def qfrob (f : k →+* S) : S →+* S :=
  letI := f.toAlgebra
  letI := Fintype.ofFinite k
  (FiniteField.frobeniusAlgHom k S).toRingHom

lemma qfrob_apply (f : k →+* S) (x : S) :
    qfrob f x = x ^ Nat.card k := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl

lemma qfrob_comp (f : k →+* S) : (qfrob f).comp f = f := by
  ext x
  simp only [RingHom.comp_apply, qfrob_apply]
  let := Fintype.ofFinite k
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

def Sch.frob (X : Sch k) : X ⟶ X where
  app f := X.map (qfrob f) (qfrob_comp f)
  naturality i h x := by
    rw [X.map_map, X.map_map]
    congr 1
    ext
    simp [qfrob_apply]

def GS.frob (G : GS k) : G ⟶ G where
  app f := G.map (qfrob f) (qfrob_comp f)
  naturality i h x := G.space.frob.naturality i h x

lemma Sch.frob_naturality {X Y : Sch k} (u : X ⟶ Y) :
    X.frob ≫ u = u ≫ Y.frob :=
  Sch.hom_ext fun f x => u.naturality (qfrob f) (qfrob_comp f) x

lemma GS.frob_naturality {X Y : GS k} (u : X ⟶ Y) :
    X.frob ≫ u = u ≫ Y.frob :=
  GS.hom_ext fun f x => u.naturality (qfrob f) (qfrob_comp f) x

lemma Sch.frob_app (X : Sch k) (f : k →+* S) :
    X.frob.app f = X.map (qfrob f) (qfrob_comp f) := rfl

lemma GS.frob_app (G : GS k) (f : k →+* S) :
    G.frob.app f = G.map (qfrob f) (qfrob_comp f) := rfl

@[simp] lemma GS.space_frob (G : GS k) :
    G.frob.space = G.space.frob := rfl

end

lemma qfrob_algebraMap [Fintype k] [Algebra k S] :
    qfrob (algebraMap k S) = (FiniteField.frobeniusAlgHom k S).toRingHom := by
  ext
  rw [qfrob_apply, Nat.card_eq_fintype_card]
  rfl

lemma GS.frob_onPts [Fintype k] [Algebra k S] (G : GS k) :
    G.frob.onPts S = G.mapPts (FiniteField.frobeniusAlgHom k S) := by
  ext x
  exact G.map_congr qfrob_algebraMap x

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
