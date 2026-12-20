module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomTan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.FrameDerivative

/-!
# Lie rigidification of a biextension, via ink on local points
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y : AGp (Sp k)} {s : k →+* R} {t : k →+* S}

/-- Lie splitting over each point of the universal extension.
The linear form gives the infinitesimal ink needed in the chosen
(local-point) frames. -/
structure InkNote (B : Biext X Y) (U : X.UVE) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}
    (e : U.E.atPt s) : Y.TanAt s →ₗ[R] R
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : k →+* R} {t : k →+* S} (φ : R →+* S) (h : φ.comp s = t)
    (e : U.E.atPt s) (v : Y.TanAt s) :
    val (U.E.mapPt φ h e) (Y.tanMapPt φ h v) =
      Ink.tick (gap B.L (mapCoeff φ) (X.liftDual _ (U.p.pt _ e)) v.pt) + φ (val e v)
  add {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}
    (e e' : U.E.atPt s) (v : Y.TanAt s) :
    val (e+e') v = Ink.tick (B.l (X.liftDual _ (U.p.pt _ e))
      (X.liftDual _ (U.p.pt _ e')) v.pt) + val e v + val e' v

structure LieNote (B : Biext X Y) (U : X.UVE) extends InkNote B U where
  basis : Y.TanBasis (Fin U.n)
  vec {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}
    (w : Fin U.n → R) (v : Y.TanAt s) :
    val (U.i _ w) v = dotProduct w (basis.coord s v)

namespace InkNote

variable [IsLocalRing R] {B : Biext X Y} {U : X.UVE} (n : InkNote B U)

@[simp] lemma zero (v : Y.TanAt s) :
    n.val 0 v = 0 := by
  simpa using (n.add 0 0 v).symm

lemma add_vec (e : U.E.atPt s) (w : Fin U.n → R) (v : Y.TanAt s) :
    n.val (e + U.i _ w) v = n.val e v + n.val (U.i _ w) v := by
  rw [n.add]; simp

end InkNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
