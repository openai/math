module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-! Relating HomOver to cartesian arrows. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {k l m R S T : Type} [CommRing k] [CommRing l] [CommRing m]
    [CommRing R] [CommRing S] [CommRing T]
    {A : AGp (Sp k)} {B : AGp (Sp l)} {C : AGp (Sp m)} {s : k →+* R} {t : l →+* R} {u : m →+* R}

variable {X Y Z : AGp (Sp R)}

namespace HomOver

/-! First handle both base maps identity. -/

lemma extend_pi {α β : Sort*} (e : α ≃ β) (P : β → Sort*) (x : ∀ a, P (e a)) :
    ∃ y : ∀ b, P b, ∀ a, y (e a) = x a :=
  ⟨Equiv.piCongrLeft P e x, Equiv.piCongrLeft_apply_apply P e x⟩

lemma asPts_exists (f : HomOver X (.id R) Y (.id R)) :
    ∃ a : ∀ z : (Sp R).pt S, X.pt z →+ Y.pt z, ∀ i, a (Sp.pt i) = f.pt i :=
  extend_pi Sp.ptEquiv.symm (fun z => X.pt z →+ Y.pt z) f.pt

def asPtsPre (f : HomOver X (.id R) Y (.id R)) : ∀ z : (Sp R).pt S, X.pt z →+ Y.pt z :=
  f.asPts_exists.choose

lemma asPtsPre_eq (f : HomOver X (.id R) Y (.id R)) (i : R →+* S) :
    f.asPtsPre (Sp.pt i) = f.pt i :=
  f.asPts_exists.choose_spec i

def asHom (f : HomOver X (.id R) Y (.id R)) : X ⟶ Y where
  pt z := f.asPtsPre z
  naturality := by
    intro S T _ _ z z' φ h x
    obtain ⟨i, rfl⟩ := Sp.ptEquiv.symm.surjective z
    change (Sp.pt i).map φ = z' at h
    obtain rfl : z' = Sp.pt (φ.comp i) := h.symm.trans (Sp.pt_map ..)
    change f.asPtsPre (Sp.pt _) _ = Y.map _ _ (f.asPtsPre (Sp.pt i) x)
    rw [asPtsPre_eq, asPtsPre_eq]
    exact f.naturality i φ x

lemma asHom_pt (f : HomOver X (.id R) Y (.id R)) (i : R →+* S) :
    f.asHom.pt (Sp.pt i) = f.pt i :=
  f.asPtsPre_eq i

@[simp] lemma asHom_atOver (f : HomOver X (.id R) Y (.id R)) :
    f.asHom.atOver (.id R) = f := by
  apply ext; intros
  simp only [Hom.atOver_pt, asHom_pt]; rfl

end HomOver

lemma Hom.ext_atPt {f g : X ⟶ Y}
    (h : ∀ {S : Type} [CommRing S] (i : R →+* S) (x : X.atPt i),
      f.pt (Sp.pt i) x = g.pt (Sp.pt i) x) : f = g := by
  apply Hom.ext
  intro S _ z
  obtain ⟨i,rfl⟩ := Sp.ptEquiv.symm.surjective z
  exact h i

@[simp] lemma Hom.atOver_asHom (f : X ⟶ Y) : (f.atOver (.id R)).asHom = f :=
  Hom.ext_atPt fun i x => by rw [HomOver.asHom_pt]; rfl

namespace Cart

variable (a : Cart (Sp.map s) X A)

def overPt (i : R →+* S) : X.atPt i ≃+ A.atPt (i.comp s) :=
  a.pt (by simp)

lemma overPt_eq (i : R →+* S) :
    a.overPt i = a.pt (by simp) := rfl

lemma overPt_map (i : R →+* S) (φ : S →+* T) (x : X.atPt i) :
    a.overPt (φ.comp i) (X.mapPt φ rfl x) =
      A.mapPt φ (RingHom.comp_assoc ..).symm (a.overPt i x) :=
  a.pt_map _ _ φ _ _ x

def toOver : HomOver X (.id R) A s :=
  ⟨fun i => (a.overPt i).toAddMonoidHom, fun i φ x => a.overPt_map i φ x⟩

def fromOver : HomOver A s X (.id R) :=
  ⟨fun i => (a.overPt i).symm.toAddMonoidHom, fun i φ x => by
    change (a.overPt (φ.comp i)).symm _ = X.mapPt (s' := φ.comp i) φ rfl ((a.overPt i).symm x)
    apply (a.overPt _).injective
    rw [AddEquiv.apply_symm_apply, a.overPt_map, AddEquiv.apply_symm_apply]⟩

lemma toOver_pt (i : R →+* S) (x : X.atPt i) : a.toOver.pt i x = a.overPt i x := rfl
lemma fromOver_pt (i : R →+* S) (x : A.atPt (i.comp s)) :
    a.fromOver.pt i x = (a.overPt i).symm x := rfl

@[simp] lemma toOver_fromOver :
    a.toOver.comp a.fromOver = HomOver.id A s :=
  HomOver.ext fun i x => (a.overPt i).apply_symm_apply x

@[simp] lemma fromOver_toOver :
    a.fromOver.comp a.toOver = HomOver.id X (.id R) :=
  HomOver.ext fun i x => (a.overPt i).symm_apply_apply x

end Cart

namespace HomOver

variable (a : Cart (Sp.map s) X A) (b : Cart (Sp.map t) Y B) (c : Cart (Sp.map u) Z C)

def toHom (f : HomOver A s B t) : X ⟶ Y :=
  (b.fromOver.comp (f.comp a.toOver)).asHom

def ofHom (f : X ⟶ Y) : HomOver A s B t :=
  b.toOver.comp ((f.atOver (.id R)).comp a.fromOver)

lemma toHom_apply (f : HomOver A s B t) (i : R →+* S) (x : X.atPt i) :
    (f.toHom a b).pt (Sp.pt i) x = (b.overPt i).symm (f.pt i (a.overPt i x)) := by
  rw [toHom, asHom_pt, comp_pt, comp_pt]
  rfl

@[simp] lemma overPt_toHom (f : HomOver A s B t) (i : R →+* S) (x : X.atPt i) :
    b.overPt i ((f.toHom a b).pt (Sp.pt i) x) = f.pt i (a.overPt i x) := by
  rw [toHom_apply, AddEquiv.apply_symm_apply]

lemma ofHom_apply (f : X ⟶ Y) (i : R →+* S) (x : A.atPt (i.comp s)) :
    (ofHom a b f).pt i x = b.overPt i (f.pt (Sp.pt i) ((a.overPt i).symm x)) := rfl

@[simp] lemma ofHom_toHom (f : HomOver A s B t) : ofHom a b (f.toHom a b) = f := by
  refine ext fun i x => ?_
  rw [ofHom_apply, overPt_toHom, AddEquiv.apply_symm_apply]

@[simp] lemma toHom_ofHom (f : X ⟶ Y) : (ofHom a b f).toHom a b = f := by
  refine Hom.ext_atPt fun i x => ?_
  apply (b.overPt i).injective
  rw [overPt_toHom, ofHom_apply, AddEquiv.symm_apply_apply]

lemma toHom_add (f g : HomOver A s B t) :
    (f+g).toHom a b = f.toHom a b + g.toHom a b := by
  refine Hom.ext_atPt fun i x => ?_
  apply (b.overPt i).injective
  simp

def equiv : HomOver A s B t ≃+ (X ⟶ Y) where
  toFun := toHom a b
  invFun := ofHom a b
  left_inv := ofHom_toHom a b
  right_inv := toHom_ofHom a b
  map_add' := toHom_add a b

lemma equiv_apply (f : HomOver A s B t) : equiv a b f = f.toHom a b := rfl
lemma equiv_symm_apply (f : X ⟶ Y) : (equiv a b).symm f = ofHom a b f := rfl

lemma toHom_comp (g : HomOver B t C u) (f : HomOver A s B t) :
    (g.comp f).toHom a c = f.toHom a b ≫ g.toHom b c := by
  refine Hom.ext_atPt fun i x => ?_
  apply (c.overPt i).injective
  simp

end HomOver
end OAI.NumberTheory.Transcendence.AGp
