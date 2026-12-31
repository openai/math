module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Fidelity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI

/-! # Concentration of slopes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable [Division] {d : Type} [Fintype d]

local notation "e" => Pi.basisFun ℂ d

def traceWidth (B : Matrix d d ℝ) (W : Width d) : ℝ :=
  ∑ i, ∑ j, B i j * (W.mat j i).re

section

variable {R : Arith} (s : Scalar R) (A : Diagram d R.B)

def inside : Matrix d d ℝ :=
  Matrix.of fun i j => (gram A (e i) (e j)).re

def DefiniteMark (x : d → ℂ) : Prop :=
  (gram A x x).re = ‖s.vec A x‖ ^ 2

def Definite : Prop :=
  ∀ i, DefiniteMark s A (e i)

structure Solo : Prop where
  valid : s.Valid
  horizontal : s.Horizontal A
  rank : brank (A 0) = 1

def deviation [R.Coherent] (W : Width d) (x : ℝ) : ℝ :=
  ∫ t, |t - x| ∂(A W : R.Bundle).slope

end

/-- Base slope deviation tends to zero; internal (real) Gram converges,
and limit diagonal agrees with that of the external (real) Gram. -/
structure Singing {I : Type} (l : Filter I) {R : I → Arith} [∀ i, Coherent (R i)]
    (s : ∀ i, Scalar (R i)) (A : ∀ i, Diagram d (R i).B) (B : Matrix d d ℝ) : Prop where
  solo (n) : Solo (s n) (A n)
  slopes : Tendsto (fun n => deviation (A n) 0 0) l (𝓝 0)
  matrix (i j) : Tendsto (fun n => inside (A n) i j) l (𝓝 (B i j))
  diagonal (i) : Tendsto (fun n => ‖(s n).vec (A n) (e i)‖ ^ 2) l (𝓝 (B i i))

structure Unison (d : Type) [Fintype d] : Prop where
  song
      {I : Type} {l : Filter I}
      {R : I → Arith} [∀ i, Compatible (R i)]
      {s : ∀ i, Scalar (R i)} {A : ∀ i, Diagram d (R i).B} {B : Matrix d d ℝ}
      (h : Singing l s A B) (W : Width d) (hw : ∀ i j, (W.mat i j).im = 0) :
    Tendsto (fun n => deviation (A n) W (traceWidth B W)) l (𝓝 0)
  definite {R : Arith} [R.Compatible] {s : Scalar R} {A : Diagram d R.B}
      (hs : s.Valid) (ha : s.Horizontal A) (hd : Definite s A) :
    ∀ x y, DefiniteMark s A x ∧ gram A x y = ⟪s.vec A y, s.vec A x⟫_ℂ
  steady {R : Arith} [R.Compatible] {s : Scalar R} {A : Diagram d R.B}
      (h : Solo s A) (hd : Definite s A) (hn : (A 0 : R.Bundle).Neutral)
      (W : Width d) (hw : ∀ i j, (W.mat i j).im = 0) :
    (A W : R.Bundle).slope = Measure.dirac (traceWidth (inside A) W)


end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
