module

public import OAI.NumberTheory.Langlands.ED.Realize
public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.Entry

/-! # Geometric interpretation of framed points -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG Division LineData QC.Line.Frame

noncomputable section

/-- Twice-origin line. -/
abbrev thetaTwo [Curve] [OriginData] : QC.Line E := theta.mul theta

/-- First section. -/
abbrev twoS [Curve] [OriginData] : QC.unit E ⟶ thetaTwo.sheaf := thetaS

/-- Second section. -/
abbrev twoT [Curve] [OriginData] : QC.unit E ⟶ thetaTwo.sheaf := thetaT

/-- The ring for evaluating curve expressions. -/
abbrev overK0 (k : Type) [Field k] [Algebra K0 k] (R : Type) [CommRing R] [Algebra k R] :
    CommAlgCat.{0} K0 :=
  restrictAlg (algebraMap K0 k) (CommAlgCat.of k R)

namespace Framed

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]
variable {d : Type} [Fintype d]

/-- The framed point is evaluation of arrows in these bases. -/
def Matches (p : Framed k d R) (x : TE d (overK0 k R))
    (b : ∀ W : Width d, (L W).Frame x) : Prop :=
  ∀ ⦃W V : Width d⦄ (a : Arrow W V),
    p.eval a = entry (b W) (b V) (realize a)

end Framed

/-- Reconstruction and pencil laws. -/
class FramedLaw [Curve] [OriginData] [LineData] [Division] [Realize] : Prop where
  /-- Every framed point comes from a unique tower point, with some bases. -/
  reconstruction {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]
      {d : Type} [Fintype d] (p : Framed k d R) :
    ∃! x, ∃ b, p.Matches x b
  /-- A tower point with bases produces a framed point. -/
  exists_framed (k : Type) [Field k] [Algebra K0 k] (R : Type) [CommRing R] [Algebra k R]
      {d : Type} [Fintype d] (x : TE d (overK0 k R)) (b : ∀ W : Width d, (L W).Frame x) :
    ∃ p : Framed k d R, p.Matches x b
  /-- Pencil coefficients in any two bases are projective coordinates. -/
  coord {d : Type} [Fintype d] {A} (x : TE d A) (W : Width d) (u : d → GaussRat)
      (b : (L W).Frame x) (c : (L (W + twice u)).Frame x) :
    ∃ e : thetaTwo.Frame ((TE.eval u).app x),
      e.coeff (twoS.app _ 1) = entry b c (realize (sqS W u)) ∧
      e.coeff (twoT.app _ 1) = entry b c (realize (sqT W u))

namespace Framed

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]
variable {d : Type} [Fintype d]
variable [FramedLaw]

/-- Underlying division-tower point. -/
def point (p : Framed k d R) : TE d (overK0 k R) :=
  (FramedLaw.reconstruction p).exists.choose

theorem point_matches (p : Framed k d R) : ∃ b, p.Matches p.point b :=
  (FramedLaw.reconstruction p).exists.choose_spec

theorem Matches.point {p : Framed k d R} {x b} (h : p.Matches x b) : p.point = x :=
  (FramedLaw.reconstruction p).unique p.point_matches ⟨_,h⟩

/-- Evaluations on pencils are projective coordinates at the underlying point. -/
theorem point_coord (p : Framed k d R) (W : Width d) (u : d → GaussRat) :
    ∃ b : thetaTwo.Frame ((TE.eval u).app p.point),
      b.coeff (twoS.app _ 1) = p.eval (sqS W u) ∧
      b.coeff (twoT.app _ 1) = p.eval (sqT W u) := by
  obtain ⟨b,h⟩ := p.point_matches
  rw [h, h]
  exact FramedLaw.coord _ _ _ _ _

end Framed

end

end OAI.NumberTheory.Langlands.ED
