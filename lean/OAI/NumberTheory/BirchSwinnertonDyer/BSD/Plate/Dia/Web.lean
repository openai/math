module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EtaleGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Web

/-!
# Web on cohomology of a diagram

Definition for finite or adic coefficients; compatible with base change.
For its arithmetic representability with finite coefficients see
`WebRep`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K] [IsAlgClosed K]
  {b c : R →+* ℂ}
  (D : Dia (QP R)) (w : D.Woven)
  (A : Type) [CommRing A] [GalTag A]

/-- Web on cohomology: transport by `motion` and `gal`. -/
abbrev web : Web R where
  F b := (D.pt b).B A
  tr p := {
    toFun := D.motion (.universal R) A p
    invFun := D.motion (.universal R) A p.symm
    left_inv := w.universal.motionQ_symm_motionQ A (.mk p)
    right_inv := w.universal.motionQ_motionQ_symm A (.mk p) }
  tr_refl := (w.transport A).along_refl
  tr_trans p q := (w.transport A).along_trans (.mk p) (.mk q)
  tr_homotopic h x := DFunLike.congr_fun (w.universal.motion_homotopic A _ _ h) x
  gal r σ τ := {
    toFun := D.gal A r σ τ
    invFun := D.gal A r τ σ
    left_inv := D.gal_inverse r σ τ A
    right_inv := D.gal_inverse r τ σ A }

lemma web_bc (a : R →+* S) :
    (D.bc a).web (w.bc a) A = (D.web w A).bc a :=
  rfl

lemma web_tr (p : Path b c) (x) :
    (D.web w A).tr p x = D.motion (.universal R) A p x :=
  rfl

lemma web_tr_map {B : Type} [TopologicalSpace B] {s t : B}
    (σ : Param R B) (p : Path s t) (x) :
    (D.web w A).tr (p.map σ.continuous_val) x = D.motion σ A p x :=
  rfl

lemma web_sys : (D.web w A).sys = w.transport A := by
  ext b c p x
  induction p using Path.Homotopic.Quotient.ind
  rfl

lemma web_gal (r : R →+* K) (σ τ : K →+* ℂ) (x) :
    (D.web w A).gal r σ τ x = D.gal A r σ τ x :=
  rfl

lemma web_cast (h : b = c) (x) :
    (D.web w A).cast h x = (D.ptTransport h).inv.B A x := by
  subst c
  rw [Web.cast_refl]
  simp [Hom.B]

lemma web_cast_symm (h : b = c) (x) :
    (D.web w A).cast h.symm x = (D.ptTransport h).hom.B A x :=
  D.web_cast w A h.symm x

/-- Addition in the web. -/
@[instance_reducible]
def webAdd : (D.web w A).prod (D.web w A) ⟶ D.web w A where
  app b p := (p.1 + p.2 : (D.pt b).B A)
  tr p x := (map_add (D.motion (.universal R) A p) x.1 x.2).symm
  gal r σ τ x := (map_add (D.gal A r σ τ) x.1 x.2).symm

/-- Part projection in the web. -/
@[instance_reducible]
def webPart (i : ℤ) : D.web w A ⟶ D.web w A where
  app b := ((D.pt b).B A).part i
  tr p x := (D.motion (.universal R) A p).part_apply₀ i x
  gal r σ τ x := (D.gal A r σ τ).part_apply₀ i x

variable {A}

/-- Scalar action. -/
@[instance_reducible]
def webSMul (a : A) : D.web w A ⟶ D.web w A where
  app b x := (a • x : (D.pt b).B A)
  tr p x := (D.motion_linear (.universal R) A A p a x).symm
  gal r σ τ x := (D.gal_linear r σ τ A a x).symm

/-- Coefficient change in webs. -/
@[instance_reducible]
def webExt {B : Type} [CommRing B] [GalTag B] (u : A →+* B) :
    D.web w A ⟶ D.web w B where
  app b := (D.pt b).extB u
  tr p x := (w.universal.motionQ_extB u (.mk p) x).symm
  gal r σ τ x := D.extB_gal r σ τ u x

variable {D}

/-- Diagram pull as a web morphism. -/
@[instance_reducible]
def Hom.web {E : Dia (QP R)} {n : ℤ}
    (f : D.Hom E n) (h : D.Woven) (h' : E.Woven)
    (A : Type) [CommRing A] [GalTag A] :
    E.web h' A ⟶ D.web h A where
  app b := (f.pt b).B A
  tr p x := (h.universal.motionQ_natural h'.universal A f (.mk p) x).symm
  gal r σ τ x := (gal_naturality r σ τ f A x).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
