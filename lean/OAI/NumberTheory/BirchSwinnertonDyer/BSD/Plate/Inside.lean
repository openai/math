module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP

/-!
# The interior of a diagram
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Dia

variable {R : Type} [CommRing R] {C D : Dia (SNC R)} {n : ℤ}

/-- The interior diagram. -/
abbrev inside (C : Dia (SNC R)) : Dia (QP R) :=
  C.map (SNC.inside R)

abbrev Hom.inside (f : C.Hom D n) :
    C.inside.Hom D.inside n :=
  f.map (SNC.inside R)

abbrev Iso.inside (e : C.Iso D) :
    C.inside.Iso D.inside :=
  e.map (SNC.inside R)

end Dia

open CategoryTheory

/-! ## Products, base change and transport

This construction mirrors the one for [quasi-projective diagrams](DiagramQP.lean).

Performance: strictness, e.g., cbc twice definitional cbc composite,
is convenient but rather expensive in the kernel on SNC. Take care
around towers and profile early. To avoid this strictness, use the
equalities here as rewrites, or use SNC only *before* forming towers,
switching to the interior (QP) for towers.
-/

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

instance : ProdCat (SNC R) where
  prod := SNC.prod
  fst := SNC.prodFst
  snd := SNC.prodSnd
  fork := SNC.prodLift
  fork_fst := SNC.prodLift_fst
  fork_snd := SNC.prodLift_snd
  ext := SNC.prod_ext

namespace SNC

lemma cmp_inside (X Y : SNC R) :
    ProdCat.cmp (inside R) X Y = 𝟙 (X.U.prod Y.U) := rfl

variable (R) in
lemma preserves_inside : ProdCat.Preserves (inside R) :=
  fun X Y ↦ (inferInstance : IsIso (𝟙 (X.U.prod Y.U)))

lemma cmp_outside (X Y : SNC R) :
    ProdCat.cmp (outside R) X Y = 𝟙 (X.X.prod Y.X) := rfl

variable (R) in
lemma preserves_outside : ProdCat.Preserves (outside R) :=
  fun X Y ↦ (inferInstance : IsIso (𝟙 (X.X.prod Y.X)))

lemma cmp_baseChange (a : R →+* S) (X Y : SNC R) :
    ProdCat.cmp (baseChange a) X Y = 𝟙 ((X.bc a).prod (Y.bc a)) := rfl

lemma preserves_baseChange (a : R →+* S) : ProdCat.Preserves (baseChange a) :=
  fun X Y => (inferInstance : IsIso (𝟙 ((X.bc a).prod (Y.bc a))))

variable {a b c : R →+* S}

@[instance_reducible] def bcTransport (X : SNC R) (h : a = b) : X.bc a ≅ X.bc b :=
  isoMk (X.X.bcTransport h) (X.U.bcTransport h) (QP.bcTransport_natural X.j h)

@[simp] lemma bcTransport_rfl (X : SNC R) :
    X.bcTransport (a := a) rfl = Iso.refl (X.bc a) :=
  Iso.ext (ext_inner (QP.bcTr_rfl X.U))

lemma bcTransport_natural {X Y : SNC R} (u : X ⟶ Y) (h : a = b) :
    u.bc a ≫ (Y.bcTransport h).hom = (X.bcTransport h).hom ≫ u.bc b := by
  subst b; simp

lemma bcTransport_inner (X : SNC R) (h : a = b) :
    (X.bcTransport h).hom.inner = (X.U.bcTransport h).hom := rfl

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

@[simp] lemma bcTransportIso_hom_app (h : a = b) (X : SNC R) :
    (bcTransportIso h).hom.app X = (X.bcTransport h).hom := rfl

end SNC

namespace Dia

variable {D E K : Dia (SNC R)} {k l : ℤ}

/-- Base change of an SNC diagram. -/
abbrev cbc (D : Dia (SNC R)) (a : R →+* S) : Dia (SNC S) :=
  D.map (SNC.baseChange a)

abbrev Hom.cbc (f : D.Hom E k) (a : R →+* S) : (D.cbc a).Hom (E.cbc a) k :=
  f.map (SNC.baseChange a)

abbrev Iso.cbc (e : D.Iso E) (a : R →+* S) : (D.cbc a).Iso (E.cbc a) :=
  e.map (SNC.baseChange a)

lemma cbc_cbc (D : Dia (SNC R)) (a : R →+* S) (b : S →+* T) :
    (D.cbc a).cbc b = D.cbc (b.comp a) := rfl

lemma cbc_identity (D : Dia (SNC R)) : D.cbc (.id R) = D := rfl

lemma cbc_of (X : SNC R) (a : R →+* S) :
    (of X).cbc a = of (X.bc a) := rfl

lemma cbc_ofHom {X Y : SNC R} (u : X ⟶ Y) (a : R →+* S) :
    (ofHom u).cbc a = ofHom (u.bc a) := rfl

variable {a b c : R →+* S}

@[instance_reducible] def cbcTransport (D : Dia (SNC R)) (h : a = b) :
    (D.cbc a).Iso (D.cbc b) :=
  D.natIso (SNC.bcTransportIso h)

lemma cbcTransport_mat (D : Dia (SNC R)) (h : a = b) :
    (D.cbcTransport h).hom.mat = DMat.diag (fun i => ((D.X i).bcTransport h).hom) := rfl

lemma cbcTransport_of (X : SNC R) (h : a = b) :
    (of X).cbcTransport h = ofIso (X.bcTransport h) := rfl

@[simp] lemma cbcTransport_rfl (D : Dia (SNC R)) :
    D.cbcTransport (a := a) rfl = Iso.refl (D.cbc a) := by
  apply Iso.ext
  apply Hom.ext
  rw [cbcTransport_mat]
  simp only [SNC.bcTransport_rfl]
  rfl

lemma cbcTransport_trans (D : Dia (SNC R)) (h : a = b) (h' : b = c) :
    (D.cbcTransport h).hom ≫ᵈ (D.cbcTransport h').hom =
      (D.cbcTransport (h.trans h')).hom := by
  subst b c; simp

@[simp] lemma cbcTransport_inv (D : Dia (SNC R)) (h : a = b) :
    (D.cbcTransport h).inv = (D.cbcTransport h.symm).hom := rfl

lemma cbcTransport_natural (f : D.Hom E k) (h : a = b) :
    f.cbc a ≫ᵈ (E.cbcTransport h).hom = (f.cbc b).pre (D.cbcTransport h).hom := by
  subst b; simp

lemma inside_cbc (D : Dia (SNC R)) (a : R →+* S) :
    (D.cbc a).inside = D.inside.bc a := rfl

lemma Hom.inside_cbc (f : D.Hom E k) (a : R →+* S) :
    (f.cbc a).inside = f.inside.bc a := rfl

lemma inside_cbcTransport (D : Dia (SNC R)) (h : a = b) :
    (D.cbcTransport h).inside = D.inside.bcTransport h := rfl

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
