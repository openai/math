module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Comparison diagrams for §L8

Following the Zilber–Pink manuscript (in particular the data for diagrams in §L8).
Abstracting framed snapshots of fibers at different embeddings.
Compare `OAI.NumberTheory.Transcendence.Groups.RSys` on comparison systems; we need a
diagram over varying fields. We record only the first Hodge grading;
and rather than logarithms of monodromy, directly include the twisted
nilpotent orbit action and the turn-adjusted translation matrices.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

structure Diagram where
  K : Type
  [fieldK : Field K]
  C : Type
  [fieldC : Field C]
  [charC : CharZero C]
  D : Type
  [fieldD : Field D]
  [charD : CharZero D]
  Pick : Type
  Turn : Type
  σ : Pick → K →+* C

attribute [instance] Diagram.fieldK Diagram.fieldC Diagram.fieldD Diagram.charC Diagram.charD

/-- Comparison snapshot data, unconstrained. -/
@[ext]
structure ComparisonFamily (R : Diagram) (i : Type) [DecidableEq i] [Fintype i] where
  /-- de Rham → Betti -/
  P : R.Pick → GL i R.C
  /-- Intended: first Hodge cocharacter μ at 2 -/
  H : R.Pick → GL i R.C
  /-- Intended: exp(τ N) -/
  spin : R.Pick → R.C → GL i R.C
  /-- Intended: arithmetic move, corrected by turn number -/
  move : R.Pick → R.Turn → GL i R.D

namespace ComparisonFamily
variable {R : Diagram}
variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

def unit (R : Diagram) : ComparisonFamily R Unit := ⟨1,1,1,1⟩

variable (X : ComparisonFamily R i) (Y : ComparisonFamily R j)

def sum : ComparisonFamily R (i ⊕ j) where
  P p := glSum (X.P p, Y.P p)
  H p := glSum (X.H p, Y.H p)
  spin p τ := glSum (X.spin p τ, Y.spin p τ)
  move p n := glSum (X.move p n, Y.move p n)

def tensor : ComparisonFamily R (i × j) where
  P p := glTens (X.P p, Y.P p)
  H p := glTens (X.H p, Y.H p)
  spin p τ := glTens (X.spin p τ, Y.spin p τ)
  move p n := glTens (X.move p n, Y.move p n)

def dual : ComparisonFamily R i where
  P p := glDual (X.P p)
  H p := glDual (X.H p)
  spin p τ := glDual (X.spin p τ)
  move p n := glDual (X.move p n)

/-- No cusp monodromy. -/
structure Still : Prop where
  spin (p τ) : X.spin p τ = 1
  move (p m n) : X.move p m = X.move p n

/-- Commutative squares. Witnesses: rational matrix at each pick;
common matrix in reference dyadic coordinates. -/
structure Realizes (f : Matrix j i R.K) (b : R.Pick → Matrix j i ℚ) (d : Matrix j i R.D) : Prop where
  P (p) : ((b p).map (Rat.castHom R.C)) * (X.P p).val =
    (Y.P p).val * f.map (R.σ p)
  H (p) : ((b p).map (Rat.castHom R.C)) * (X.H p).val =
    (Y.H p).val * ((b p).map (Rat.castHom R.C))
  spin (p τ) : ((b p).map (Rat.castHom R.C)) * (X.spin p τ).val =
    (Y.spin p τ).val * ((b p).map (Rat.castHom R.C))
  move (p n) : ((b p).map (Rat.castHom R.D)) * (X.move p n).val =
    (Y.move p n).val * d

/-- Allowed map between comparison diagrams. -/
def GoodMap (f : Matrix j i R.K) : Prop := ∃ b d, X.Realizes Y f b d

/-- Betti matrix in complex coordinates. -/
def betti (f : Matrix j i R.K) (p : R.Pick) : Matrix j i R.C :=
  (Y.P p).val * f.map (R.σ p) * (X.P p)⁻¹.val

/-- Betti matrix in rational coordinates (only valid for GoodMap). -/
def rat (f : Matrix j i R.K) : R.Pick → Matrix j i ℚ :=
  Classical.epsilon fun b => ∃ d, X.Realizes Y f b d

end ComparisonFamily
end OAI.AlgebraicGeometry.ZilberPink.Availability
