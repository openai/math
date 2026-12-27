module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdCat

/-!
# Quasi-projective diagram syntax

Base change abbreviations, transport, products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

instance : ProdCat (QP R) where
  prod := QP.prod
  fst := QP.prodFst
  snd := QP.prodSnd
  fork := QP.prodLift
  fork_fst := QP.prodLift_fst
  fork_snd := QP.prodLift_snd
  ext := QP.prod_ext

namespace QP

lemma cmp_baseChange (a : R →+* S) (X Y : QP R) :
    ProdCat.cmp (baseChange a) X Y = 𝟙 ((X.bc a).prod (Y.bc a)) := rfl

lemma preserves_baseChange (a : R →+* S) : ProdCat.Preserves (baseChange a) :=
  fun X Y => (inferInstance : IsIso (𝟙 ((X.bc a).prod (Y.bc a))))

variable {a b c : R →+* S}

@[instance_reducible] def bcTr (X : QP R) (h : a = b) : X.bc a ⟶ X.bc b where
  hom :=
    { app := fun {T} _ f => X.space.map (.id T) (show f.comp a = f.comp b by rw [h])
      naturality := by subst b; intros; simp }

@[simp] lemma bcTr_rfl (X : QP R) : X.bcTr (a := a) rfl = 𝟙 (X.bc a) := by
  ext; exact X.space.map_id _

/-- Transport along an equality of ring homomorphisms, strictly compatible with further
base change. -/
@[instance_reducible] def bcTransport (X : QP R) (h : a = b) : X.bc a ≅ X.bc b where
  hom := X.bcTr h
  inv := X.bcTr h.symm
  hom_inv_id := by subst b; simp
  inv_hom_id := by subst b; simp

@[simp] lemma bcTransport_rfl (X : QP R) :
    X.bcTransport (a := a) rfl = Iso.refl (X.bc a) :=
  Iso.ext (bcTr_rfl X)

lemma bcTransport_comp (X : QP R) (h : a = b) (h' : b = c) :
    X.bcTransport h ≪≫ X.bcTransport h' = X.bcTransport (h.trans h') := by
  subst b c; simp

lemma bcTransport_symm (X : QP R) (h : a = b) :
    (X.bcTransport h).symm = X.bcTransport h.symm := rfl

lemma bcTransport_natural {X Y : QP R} (u : X ⟶ Y) (h : a = b) :
    u.bc a ≫ (Y.bcTransport h).hom = (X.bcTransport h).hom ≫ u.bc b := by
  subst b; simp

lemma bcTransport_hom_app (X : QP R) (h : a = b) (t : S →+* T) (x) :
    (X.bcTransport h).hom.hom.app t x =
      X.space.map (.id T) (show t.comp a = t.comp b by rw [h]) x := rfl

lemma bc_bcTransport (X : QP R) (h : a = b) (t : S →+* T) :
    (X.bcTransport h).hom.bc t =
      (X.bcTransport (show t.comp a = t.comp b by rw [h])).hom := rfl

lemma bcTransport_bc (X : QP T) (t : T →+* R) (h : a = b) :
    (X.bc t).bcTransport h =
      X.bcTransport (show a.comp t = b.comp t by rw [h]) := rfl

lemma bcTransport_prod (X Y : QP R) (h : a = b) :
    ((X.prod Y).bcTransport h).hom =
      (X.bcTransport h).hom.prod (Y.bcTransport h).hom := rfl

@[instance_reducible] def bcTransportIso (h : a = b) :
    baseChange a ≅ baseChange b where
  hom :=
    { app := fun X => (X.bcTransport h).hom
      naturality := fun _ _ u => bcTransport_natural u h }
  inv :=
    { app := fun X => (X.bcTransport h).inv
      naturality := fun _ _ u => bcTransport_natural u h.symm }
  hom_inv_id := NatTrans.ext (funext fun X => (X.bcTransport h).hom_inv_id)
  inv_hom_id := NatTrans.ext (funext fun X => (X.bcTransport h).inv_hom_id)

@[simp] lemma bcTransportIso_hom_app (h : a = b) (X : QP R) :
    (bcTransportIso h).hom.app X = (X.bcTransport h).hom := rfl

end QP

namespace Dia

variable {D E K : Dia (QP R)} {k l : ℤ}

/-- Base change of a quasi-projective diagram. -/
abbrev bc (D : Dia (QP R)) (a : R →+* S) : Dia (QP S) :=
  D.map (QP.baseChange a)

abbrev Hom.bc (f : D.Hom E k) (a : R →+* S) : (D.bc a).Hom (E.bc a) k :=
  f.map (QP.baseChange a)

abbrev Iso.bc (e : D.Iso E) (a : R →+* S) : (D.bc a).Iso (E.bc a) :=
  e.map (QP.baseChange a)

lemma bc_bc (D : Dia (QP R)) (a : R →+* S) (b : S →+* T) :
    (D.bc a).bc b = D.bc (b.comp a) := rfl

lemma Hom.bc_bc (f : D.Hom E k) (a : R →+* S) (b : S →+* T) :
    (f.bc a).bc b = f.bc (b.comp a) := rfl

lemma bc_identity (D : Dia (QP R)) : D.bc (.id R) = D := rfl
lemma Hom.bc_identity (f : D.Hom E k) : f.bc (.id R) = f := rfl

lemma bc_of (X : QP R) (a : R →+* S) :
    (of X).bc a = of (X.bc a) := rfl

lemma bc_ofHom {X Y : QP R} (u : X ⟶ Y) (a : R →+* S) :
    (ofHom u).bc a = ofHom (u.bc a) := rfl

variable {a b c : R →+* S}

@[instance_reducible] def bcTransport (D : Dia (QP R)) (h : a = b) :
    (D.bc a).Iso (D.bc b) :=
  D.natIso (QP.bcTransportIso h)

lemma bcTransport_mat (D : Dia (QP R)) (h : a = b) :
    (D.bcTransport h).hom.mat = DMat.diag (fun i => ((D.X i).bcTransport h).hom) := rfl

lemma bcTransport_of (X : QP R) (h : a = b) :
    (of X).bcTransport h = ofIso (X.bcTransport h) := rfl

@[simp] lemma bcTransport_rfl (D : Dia (QP R)) :
    D.bcTransport (a := a) rfl = Iso.refl (D.bc a) := by
  apply Iso.ext
  apply Hom.ext
  rw [bcTransport_mat]
  simp only [QP.bcTransport_rfl]
  rfl

lemma bcTransport_trans (D : Dia (QP R)) (h : a = b) (h' : b = c) :
    (D.bcTransport h).hom ≫ᵈ (D.bcTransport h').hom =
      (D.bcTransport (h.trans h')).hom := by
  subst b c; simp

@[simp] lemma bcTransport_inv (D : Dia (QP R)) (h : a = b) :
    (D.bcTransport h).inv = (D.bcTransport h.symm).hom := rfl

lemma bcTransport_natural (f : D.Hom E k) (h : a = b) :
    f.bc a ≫ᵈ (E.bcTransport h).hom = (f.bc b).pre (D.bcTransport h).hom := by
  subst b; simp

lemma bc_bcTransport (D : Dia (QP R)) (h : a = b) (t : S →+* T) :
    (D.bcTransport h).bc t = D.bcTransport (show t.comp a = t.comp b by rw [h]) := rfl

lemma bcTransport_bc (D : Dia (QP T)) (t : T →+* R) (h : a = b) :
    (D.bc t).bcTransport h = D.bcTransport (show a.comp t = b.comp t by rw [h]) := rfl

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
