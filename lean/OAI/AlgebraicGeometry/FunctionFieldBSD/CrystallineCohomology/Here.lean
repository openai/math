module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomFrob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.MapOver
/-!
# Action on points without further base change
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {k l m R S : Type} [CommRing k] [CommRing l] [CommRing m]
  [CommRing R] [CommRing S]
  {A : AGp (Sp k)} {B : AGp (Sp l)} {C : AGp (Sp m)}
  {s : k →+* R} {t : l →+* R} {u : m →+* R}

namespace HomOver
variable (f : HomOver A s B t)

/-- Action on points of R. -/
def here : A.atPt s →+ B.atPt t :=
  f.pt (.id R)

@[simp] lemma comp_here (g : HomOver B t C u) :
    (g.comp f).here = g.here.comp f.here := rfl

@[simp] lemma id_here : (id A s).here = .id _ := rfl

@[simp] lemma zero_here : (0 : HomOver A s B t).here = 0 := rfl
@[simp] lemma add_here (g : HomOver A s B t) :
    (f + g).here = f.here + g.here := rfl
@[simp] lemma sub_here (g : HomOver A s B t) :
    (f - g).here = f.here - g.here := rfl
@[simp] lemma nsmul_here (n : ℕ) : (n • f).here = n • f.here := rfl
@[simp] lemma zsmul_here (n : ℤ) : (n • f).here = n • f.here := rfl

lemma bc_here {s' : k →+* S} {t' : l →+* S}
    (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') :
    (f.bc i hs ht).here = f.pt' i hs ht := by
  subst s' t'; rfl

lemma mapPt_here {s' : k →+* S} {t' : l →+* S}
    (i : R →+* S) (hs : i.comp s = s') (ht : i.comp t = t') (x : A.atPt s) :
    B.mapPt i ht (f.here x) =
      (f.bc i hs ht).here (A.mapPt i hs x) := by
  subst s' t'
  exact (f.naturality (.id R) i x).symm

variable {p : ℕ} [Fact p.Prime] {h : (p : R) = 0} {s' : k →+* R}

@[simp] lemma fr_here (e : (fro p h).comp s = s') :
    (fr A p h e).here = A.mapPt _ e := rfl

lemma versch_here (e : (fro p h).comp s = s') :
    (versch A p h e).here = A.versch p h 1 (fro_sp e) := rfl

end HomOver

@[simp] lemma Hom.atOver_here {A B : AGp (Sp k)} (f : A ⟶ B) :
    (f.atOver s).here = f.pt (Sp.pt s) := rfl

namespace UVE
variable (U : A.UVE) (V : B.UVE) (f : HomOver A s B t)

@[simp] lemma p_mapOver_here (x : U.E.atPt s) :
    V.p.pt _ ((U.mapOver V f).here x) = f.here (U.p.pt _ x) :=
  U.p_mapOver V f (.id R) x

@[simp] lemma mapOver_here_i (v : Fin U.n → R) :
    (U.mapOver V f).here (U.i _ v) =
      V.i _ (U.onVecOver V f (.id R) v) :=
  U.mapOver_i V f (.id R) v

end UVE
end OAI.NumberTheory.Transcendence.AGp
