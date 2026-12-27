module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.WP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Touch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Collar
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (P Q : Pool C) (A : AV ℚ)
local notation "B" => A.dual
local notation "Y" => A.dual.primary
local notation "X" => A.primary
local notation "T" => Primary.tate
local notation "U" => Raw.unit C.R.A

structure Lyric where
  hd : Disjoint P.supp Q.supp
  m : Matrix (Q.D T).shape ((P.D Y).shape * (Q.D X).shape : Log.Shape) C.R.W.AQ
  n : Matrix ((P.D Y).shape * (Q.D X).shape : Log.Shape) (Q.D T).shape C.R.W.AQ
  pairing : P.IsCouple Q Y X T (cord A) m
  copairing : P.IsDecouple Q Y X T (coil A) n

namespace Lyric

variable {P Q A} (l : Lyric P Q A)

def e := (tone Q).inv.matrix * l.m
def d := l.n * (tone Q).hom.matrix

lemma e_fin (p y x) :
    l.e.map (C.R.af p) *
      mkron ((P.jetD Y p).col y).matrix ((Q.jetD X p).col x).matrix =
      pad (chord A p y x • 𝟙 ((U).finite p)).matrix := by
  rw [e, Matrix.map_mul, Matrix.mul_assoc, l.pairing.finite _ _ _ _
    (chord_combines A p y x)]
  change pad (((Q.jetD T p).col (chord A p y x • note p) ≫
    (tone Q).inv.toFinite p).matrix) = _
  have hi : (tone Q).hom.toFinite p ≫ (tone Q).inv.toFinite p = 𝟙 _ :=
    ((Raw.baseChange (C.R.af p)).mapIso (tone Q)).hom_inv_id
  rw [Columns.col_smul, ← (tone_ok Q).fin, Linear.smul_comp, hi]

lemma d_fin (p) {ι : Type} [Fintype ι] {y x}
    (h : Polar.Disperses Y X T p (coil A) (note p) (ι := ι) y x) :
    pad (l.d.map (C.R.af p)) =
      ∑ i, mkron ((P.jetD Y p).col (y i)).matrix ((Q.jetD X p).col (x i)).matrix := by
  rw [d, Matrix.map_mul, ← l.copairing.finite p _ _ _ h, ← (tone_ok Q).fin]
  rfl

variable (P A)

def input (v : (B).Lie) :=
  (P.lie (B).emptyMotive).col v ≫ (P.incJ Y).rational

def output (w : Desk A) :=
  (P.projJ Y).rational ≫ (P.lie (B).emptyMotive).row w

lemma proj_unit (C : Context) :
    (Raw.unit C.R.A).rational.proj = 1 :=
  Matrix.ext (fun _ _ => map_one C.R.W.aAQ)

variable {P A}

/-- Insert the lift of a dual-variety Lie vector; restrict the second input to Fil. -/
def row (v : (B).Lie) : (Q.F X).rational ⟶ (U).rational :=
  Raw.hom (tap l.e (input P A v).matrix * (Q.incF X).rational.matrix)
    (by rw [Matrix.mul_assoc, Proj.Hom.right_matrix])
    (by rw [proj_unit, Matrix.one_mul])

/-- Apply a covector to inverse tensor; project to Fil. -/
def col (w : Desk A) : (U).rational ⟶ (Q.F X).rational :=
  Raw.hom ((Q.projF X).rational.matrix * liftCol l.d (output P A w).matrix)
    (by rw [proj_unit, Matrix.mul_one])
    (by rw [← Matrix.mul_assoc, Proj.Hom.left_matrix])


end Lyric
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
