module

public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark

/-!
# Scene description of diagonal windows

A `shutter` is a negative label for a loss in just one direction.
`shade` and addition of a saturation will describe loss and section
cuts identifying the diagonal window.

Cf. AJ:diag. We characterize the H⁰ prescription in terms of the
`wCut` from the window theorem, directly on a wire. Use the lift
of a torsion subquotient above the wire loss.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


open Classical in
def shutter (L : T.Level) (i : Side y) (f : Profile L.K) : Label y L .loss :=
  let g (j : Side y) := if j = i then f else 0
  Label.loss
    { val := fun j z => -((g j).pull L.proj z)
      good := fun j => ((g j).pull L.proj).isSignal.neg }
    (fun j _ _ e => congrArg (fun z => -(g j z)) e)
    (fun j z => neg_nonpos.mpr (((g j).pull L.proj).nonneg z))

/-- Z: inclusion of the negative line on a wire. -/
def shade (S : Scene y L .loss) (i : Side y) (f : Profile L.K) (X) : Sb (S.bundle X).obj :=
  (S.bundle X).dark (S.line (shutter L i f))

abbrev Looking (A : T.Atlas) [A.Valid] (S : Scene y L .loss) :=
  ∀ {X} (w : NNReal), Sb (S.bundle X).obj → (T.prod ι).pred (X ⊗ₒ A.tapeWire w)

variable (A : T.Atlas) [A.Valid] (S : Scene y L .loss)

/-- `q` should be the **H⁰** reading. Then
* H⁰ of Z = denominator K
* H¹ of Z = 0 by RR and no shortfall
* H⁰ of the sum of Z and saturated x = lifted diagonal window cut.
-/
structure Slice (q : Looking A S) : Prop where
  denominator (i : Side y) (f : Profile L.K) {w : NNReal} (hw : f.mass < w) (X) :
    q w (shade S i f X) = (A.arc y i).den w (f.pull L.proj) X
  complete (i : Side y) (f : Profile L.K) {w : NNReal} (hw : f.mass < w) (X) :
    S.R.capacity w (shade S i f X).obj = S.R.chi w (shade S i f X).obj
  window (i : Side y) (f : Profile L.K) {w : NNReal} (hw : f.mass < w)
      {X} {x : (S.bundle X).Cut} (hx : (S.bundle X).Rational x) :
    q w (shade S i f X ⊔ (S.bundle X).sat x) =
      (A.arc y i).wCut w (f.pull L.proj) (S.see x)

structure Receives (q : Looking A S) : Prop where
  mono {w : NNReal} (hw : 0 < (w : ℝ)) (X) : Monotone (q (X := X) w)
  meet {w : NNReal} (hw : 0 < (w : ℝ)) {X} (d e : Sb (S.bundle X).obj) :
    q w (d ⊓ e) = q w d ⊓ q w e
  rank {w : NNReal} (hw : 0 < (w : ℝ)) {X} (e : Sb (S.bundle X).obj) :
    rk (q w e) = S.R.capacity w e.obj
  radix {w v : NNReal} (hw : 0 < (w : ℝ)) (hu : w < v) (p) {X} (e : Sb (S.bundle X).obj) :
    (T.prod ι).map (X ◁ₐ A.rad p w.property v.property) (q w e) ≤ q v e
  sections {w : NNReal} (hw : 0 < (w : ℝ)) {X} {x : (S.bundle X).Cut}
      (hx : (S.bundle X).Rational x) :
    q w ((S.bundle X).sat x) = A.sections y w.property (S.see x)
  loss {w : NNReal} (hw : 0 < (w : ℝ)) (p : Label y L .loss) (X) :
    q w ((S.bundle X).dark (S.line p)) =
      (T.prod ι).ten.lcyl X (mask A w.property p.pat.loss)

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
