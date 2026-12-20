module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Hor
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-!
# Models

A `Model A X` identifies the generic fiber of X with A.
`AH S A` denotes generic-fiber maps from S to A, hence
equivalent to `Hor S X` once a model is given.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT

variable {B : Base} {A : AGp (Sp B.K)} {X Y S : SFT B.X}
variable {R R' : Type} [CommRing R] [CommRing R']
variable {s : B.X.pt R} {t : B.X.pt R'}

namespace Horiz

def center (hs : Horiz s) : (Sp B.K).pt R := hs.choose

lemma center_spec (hs : Horiz s) : B.η.hom.pt hs.center = s := hs.choose_spec

lemma center_map (hs : Horiz s) (φ : R →+* R') (h : s.map φ = t)
    (ht : Horiz t) : hs.center.map φ = ht.center :=
  B.η.hom.pt_injective (by rw [Scheme.pt.pt_map,center_spec,center_spec,h])

end Horiz

structure Model (A : AGp (Sp B.K)) (X : SFT B.X)
    extends Cart B.η.hom A.alg X

namespace Model

def rd (m : Model A X) (hs : Horiz s) : X.pt s ≃ A.pt hs.center :=
  ((A.rawEquiv _).trans (m.ptEquiv' hs.center_spec)).symm

lemma symm_val (m : Model A X) (hs : Horiz s) (x : A.pt hs.center) :
    ((m.rd hs).symm x).val = m.hom.pt x.val := rfl

@[simp]
lemma rd_val (m : Model A X) (hs : Horiz s) (x : X.pt s) :
    m.hom.pt (m.rd hs x).val = x.val :=
  congrArg Subtype.val ((m.rd hs).symm_apply_apply x)

lemma rd_mv (m : Model A X) (φ : R →+* R') (h : s.map φ = t)
    (hs : Horiz s) (ht : Horiz t) (x : X.pt s) :
    m.rd ht (mv φ h x) = A.map _ (hs.center_map φ h ht) (m.rd hs x) := by
  apply (m.rd ht).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [symm_val, AGp.val_map, Scheme.pt.pt_map, rd_val]
  rfl

end Model

variable [IsLocalRing R] [IsLocalRing R']

/-- Map to A on horizontals. -/
structure AH (S : SFT B.X) (A : AGp (Sp B.K)) where
  app {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}
    (hs : Horiz s) : S.pt s → A.pt hs.center
  natural {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : B.X.pt R} {t : B.X.pt R'} (φ : R →+* R') (h : s.map φ = t)
    (hs : Horiz s) (ht : Horiz t) (x : S.pt s) :
    app ht (mv φ h x) = A.map _ (hs.center_map φ h ht) (app hs x)

namespace AH

instance : Add (AH S A) where
  add f g := {
    app hs x := f.app hs x + g.app hs x
    natural φ h hs ht x := by rw [f.natural φ h hs, g.natural φ h hs, map_add] }

instance : Neg (AH S A) where
  neg f := {
    app hs x := -f.app hs x
    natural φ h hs ht x := by rw [f.natural φ h hs, map_neg] }

def pre (f : AH X A) (p : S ⟶ X) : AH S A where
  app hs x := f.app hs (p.pt x)
  natural φ h hs ht x := by rw [pt_mv, f.natural φ h hs]

@[simp]
lemma add_app (f g : AH S A) (hs : Horiz s) (x : S.pt s) :
    (f+g).app hs x = f.app hs x + g.app hs x := rfl

@[simp]
lemma neg_app (f : AH S A) (hs : Horiz s) (x : S.pt s) :
    (-f).app hs x = -f.app hs x := rfl

@[simp]
lemma pre_app (f : AH X A) (p : S ⟶ X) (hs : Horiz s) (x : S.pt s) :
    (f.pre p).app hs x = f.app hs (p.pt x) := rfl

def land (f : AH S A) (m : Model A X) : Hor S X where
  app hs x := (m.rd hs).symm (f.app hs x)
  natural φ h hs ht x := (m.rd ht).injective (by rw [
    Equiv.apply_symm_apply, m.rd_mv _ _ hs, Equiv.apply_symm_apply, f.natural φ h hs])

@[simp]
lemma rd_land (f : AH S A) (m : Model A X) (hs : Horiz s) (x : S.pt s) :
    m.rd hs ((f.land m).app hs x) = f.app hs x :=
  (m.rd hs).apply_symm_apply _

lemma surjective (m : Model A X) (g : Hor S X) : ∃ f : AH S A, f.land m = g := by
  let f : AH S A := {
    app hs x := m.rd hs (g.app hs x)
    natural φ h hs ht x := by rw [g.natural φ h hs, m.rd_mv φ h hs] }
  exact ⟨f, Hor.ext fun hs _ => (m.rd hs).symm_apply_apply _⟩

end AH

namespace Model

def self (m : Model A X) : AH X A where
  app hs := m.rd hs
  natural := m.rd_mv

@[simp]
lemma self_app (m : Model A X) (hs : Horiz s) (x : X.pt s) :
    m.self.app hs x = m.rd hs x := rfl

/-- Translation by a horizontal parameter f, on S×X. -/
def translate (m : Model A X) (f : AH S A) : Hor (S.prod X) X :=
  ((m.self.pre (snd ..)) + f.pre (fst ..)).land m

@[simp]
lemma rd_translate (m : Model A X) (f : AH S A) (hs : Horiz s)
    (z : (S.prod X).pt s) :
    m.rd hs ((m.translate f).app hs z) =
      m.rd hs ((snd _ _).pt z) + f.app hs ((fst _ _).pt z) :=
  AH.rd_land _ m hs z

end Model
end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
