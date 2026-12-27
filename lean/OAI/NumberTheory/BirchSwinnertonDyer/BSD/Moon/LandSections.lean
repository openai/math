module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandCore

/-!
# Global sections and affine targets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

open AlgebraicGeometry

namespace Land

variable {X Y Z : Land}

/-- Global functions. -/
abbrev Sec (X : Land) : Type := Γ(X.scm, ⊤)

/-- Pullback of global functions. -/
def Arrow.res (f : X ⟶ Y) : Y.Sec →+* X.Sec :=
  f.scm.appTop.hom

theorem id_res : (𝟙 X : X ⟶ X).res = .id _ := by
  unfold Arrow.res; rw [id_scm]; rfl

@[simp] theorem id_res_apply (s : X.Sec) : (𝟙 X : X ⟶ X).res s = s := by rw [id_res]; rfl

theorem comp_res (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).res = f.res.comp g.res := by
  unfold Arrow.res; rw [comp_scm]; rfl

@[simp] theorem comp_res_apply (f : X ⟶ Y) (g : Y ⟶ Z) (s : Z.Sec) :
    (f ≫ g).res s = f.res (g.res s) := by rw [comp_res]; rfl

theorem ext_res [IsAffine Y.scm] {f g : X ⟶ Y} (h : f.res = g.res) : f = g :=
  arrow_ext (ext_of_isAffine (CommRingCat.hom_ext h))

end Land

variable {X Y : Land}
variable {R S T : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
  [CommRing S] [IsNoetherianRing S] [Countable S]
  [CommRing T] [IsNoetherianRing T] [Countable T]

variable (R) in
/-- Functions on an affine. -/
def specEquiv : (spec R).Sec ≃+* R :=
  (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv

namespace Land

/-- Pullback with affine target (source arbitrary). -/
def Arrow.resSpec (f : X ⟶ spec R) : R →+* X.Sec :=
  f.res.comp (specEquiv R).symm.toRingHom

@[simp] theorem comp_resSpec (f : X ⟶ Y) (g : Y ⟶ spec R) (r : R) :
    (f ≫ g).resSpec r = f.res (g.resSpec r) := by
  simp [Arrow.resSpec]

theorem ext_resSpec {f g : X ⟶ spec R} (h : f.resSpec = g.resSpec) :
    f = g := by
  have : IsAffine (spec R).scm := inferInstanceAs (IsAffine (Spec _))
  refine ext_res (RingHom.ext fun s => ?_)
  obtain ⟨r,rfl⟩ := (specEquiv R).symm.surjective s
  exact DFunLike.congr_fun h r

end Land

open Land

/-- Map to affine given by function values. -/
def toSpec (f : R →+* X.Sec) : X ⟶ spec R :=
  arrow (X.scm.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f))

@[simp] theorem toSpec_resSpec (f : R →+* X.Sec) : (toSpec f).resSpec = f := by
  ext r
  change (((Scheme.ΓSpecIso _).inv ≫ (toSpec f).scm.appTop)) r = _
  rw [toSpec, arrow_scm, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

@[simp] theorem toSpec_of_resSpec (f : X ⟶ spec R) : toSpec f.resSpec = f :=
  ext_resSpec (toSpec_resSpec _)

theorem comp_toSpec (f : X ⟶ Y) (g : R →+* Y.Sec) :
    f ≫ toSpec g = toSpec (f.res.comp g) := by
  refine ext_resSpec (RingHom.ext fun r => ?_)
  simp

namespace Land

/-- Evaluation at an R-valued point. -/
def Arrow.eval (f : spec R ⟶ X) : X.Sec →+* R :=
  (specEquiv R).toRingHom.comp f.res

@[simp] theorem comp_eval (f : spec R ⟶ X) (g : X ⟶ Y) (s : Y.Sec) :
    (f ≫ g).eval s = f.eval (g.res s) := by
  simp [Arrow.eval]

theorem ext_eval [IsAffine X.scm] {f g : spec R ⟶ X} (h : f.eval = g.eval) : f = g :=
  ext_res (RingHom.ext fun s => (specEquiv R).injective <|
    DFunLike.congr_fun h s)

/-- Ring map given by arrow of affines. -/
def Arrow.ring (f : spec R ⟶ spec S) : S →+* R :=
  (specEquiv R).toRingHom.comp f.resSpec

theorem ext_ring {f g : spec R ⟶ spec S} (h : f.ring = g.ring) : f = g :=
  ext_resSpec (RingHom.ext fun s => (specEquiv R).injective <|
    DFunLike.congr_fun h s)

theorem eval_resSpec (f : spec R ⟶ X) (g : X ⟶ spec S) (s : S) :
    f.eval (g.resSpec s) = (f ≫ g).ring s := by
  rw [Arrow.ring, RingHom.comp_apply, comp_resSpec]
  rfl

theorem comp_ring (f : spec R ⟶ spec S) (g : spec S ⟶ spec T) :
    (f ≫ g).ring = f.ring.comp g.ring := by
  ext t; rw [← eval_resSpec]
  simp [Arrow.eval, Arrow.ring, Arrow.resSpec]

@[simp] theorem comp_ring_apply (f : spec R ⟶ spec S) (g : spec S ⟶ spec T) (t : T) :
    (f ≫ g).ring t = f.ring (g.ring t) := by rw [comp_ring]; rfl

@[simp] theorem id_ring : (𝟙 (spec R) : spec R ⟶ spec R).ring = .id _ := by
  ext; simp [Arrow.ring, Arrow.resSpec]

end Land

def specMap (f : R →+* S) : spec S ⟶ spec R :=
  arrow (Spec.map (CommRingCat.ofHom f))

@[simp] theorem specMap_scm (f : R →+* S) :
    (specMap f).scm = Spec.map (CommRingCat.ofHom f) :=
  arrow_scm _

@[simp] theorem specMap_ring (f : R →+* S) : (specMap f).ring = f := by
  ext r
  change ((Scheme.ΓSpecIso _).inv ≫ (specMap f).scm.appTop ≫ (Scheme.ΓSpecIso _).hom) r = _
  rw [specMap_scm, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

@[simp] theorem specMap_of_ring (f : spec S ⟶ spec R) : specMap f.ring = f :=
  ext_ring (specMap_ring _)

@[simp] theorem specMap_id : specMap (.id R) = 𝟙 (spec R) := by
  apply ext_ring; simp

theorem specMap_comp (g : S →+* T) (f : R →+* S) :
    specMap (g.comp f) = specMap g ≫ specMap f := by
  apply ext_ring; simp [comp_ring]

namespace Land

theorem eval_comp (f : spec S ⟶ spec R) (g : spec R ⟶ X) (s : X.Sec) :
    (f ≫ g).eval s = f.ring (g.eval s) := by
  rw [comp_eval]
  simp [Arrow.ring, Arrow.eval, Arrow.resSpec]

@[simp] theorem eval_specMap_comp (g : spec R ⟶ X) (f : R →+* S) (s : X.Sec) :
    (specMap f ≫ g).eval s = f (g.eval s) := by rw [eval_comp, specMap_ring]

theorem resSpec_comp (f : X ⟶ spec S) (g : spec S ⟶ spec R) (r : R) :
    (f ≫ g).resSpec r = f.resSpec (g.ring r) := by
  rw [comp_resSpec]; simp [Arrow.resSpec, Arrow.ring]

@[simp] theorem resSpec_comp_specMap (f : X ⟶ spec S) (g : R →+* S) (r : R) :
    (f ≫ specMap g).resSpec r = f.resSpec (g r) := by rw [resSpec_comp, specMap_ring]

/-- Evaluation at a geometric point. -/
def Pt.eval (x : X.Pt) : X.Sec →+* Ω x.color :=
  x.asArrow.eval

@[simp] theorem eval_apply (f : X ⟶ Y) (x : X.Pt) (s : Y.Sec) :
    (f x).eval s = x.eval (f.res s) :=
  comp_eval x.asArrow f s

def Pt.ring (x : (spec R).Pt) : R →+* Ω x.color :=
  x.asArrow.ring

theorem ring_apply (f : X ⟶ spec R) (x : X.Pt) (r : R) :
    (f x).ring r = x.eval (f.resSpec r) :=
  (eval_resSpec _ _ _).symm

@[simp] theorem ring_specMap (g : R →+* S) (x : (spec S).Pt) (r : R) :
    (specMap g x).ring r = x.ring (g r) := by
  change (x.asArrow ≫ specMap g).ring r = _
  rw [comp_ring_apply, specMap_ring]
  rfl

/-- Arrow to absolute base. -/
def endpt (X : Land) : X ⟶ spec ℤ :=
  arrow (specZIsTerminal.from _)

instance : Subsingleton (X ⟶ spec ℤ) :=
  ⟨fun _ _ => arrow_ext (specZIsTerminal.hom_ext _ _)⟩

@[simp] theorem comp_endpt (f : X ⟶ Y) : f ≫ Y.endpt = X.endpt :=
  Subsingleton.elim _ _

@[simp] theorem endpt_scm :
    X.endpt.scm = specZIsTerminal.from X.scm :=
  specZIsTerminal.hom_ext _ _

end Land

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
