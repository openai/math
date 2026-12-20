module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Grid
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Bound

/-!
# Price tests

Numerical requirements for full restriction systems are bundled
as upper bounds on prices indexed by fixed tests.
We need to track entire price vectors when passing to associated
graded and optimizing with scalarized objectives; in particular
the prices are relevant also for systems that do **not** satisfy
these bounds.

This file defines the index and target. The target shown is per unit
wall factor; the actual prices are absolute.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

@[ext] structure GridTest (E : Curve) where
  A : HMat ℕ
  B : Box
  I : Finset ℕ
  v : ℕ → QRow ℕ
  n : ℕ
  cells : Set (I → E.grid (2 ^ n))

namespace GridTest
variable {E : Curve} (r : GridTest E)

/-- Valid test for axes `s`. At diagonal widths can use
any family of distinct axes, indexed by an arbitrary finite set
of naturals (including empty). At any PD width can use
a single column. -/
structure Valid (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : r.A.PosDefOn s
  row (i) : i ∈ r.I → PacketRow s (r.v i)
  shape : r.I.card = 1 ∨ r.A.Diagonal ∧ ∃ f : ℕ → ℕ,
    Set.MapsTo f r.I s ∧ Set.InjOn f r.I ∧
    ∀ i ∈ r.I, r.v i = QMat.unitRow (f i)
  pos : 0 < r.n

/-- Spans. -/
def a (s : Finset ℕ) (i : ℕ) : ℝ := r.A.span s (r.v i)

/-- Target bound per unit wall factor, with constant `K`. -/
def target (s : Finset ℕ) (K : ℝ) : ℝ :=
  (r.A.restr s).detP * r.B.mass * PacketGrid.bound r.B K (r.a s) r.I r.n

end GridTest

/-- A diagonal estimate test. Uses the stronger `DiagBound`
formulation with suffixes and anchors. -/
@[ext] structure DBTest (E : Curve) where
  A : HMat ℕ
  B : Box
  w : ℝ
  v : QRow ℕ
  c : ℝ
  u : ℝ
  t : ℝ
  anchors : Finset E.dyadic
  d : E.dyadic → ℝ
  tests : Finset (DiagBound.Test E.dyadic)

namespace DBTest
variable {E : Curve} (r : DBTest E)

/-- Validity. The horizontal width must be rational; there is no
rationality requirement on packet depths. -/
structure Valid (s : Finset ℕ) : Prop where
  valid : (WallDom.rat s).Valid r.A
  pd : r.A.PosDefOn s
  row : PacketRow s r.v
  pos : 0 < r.c
  rat : RatReal r.c
  diag : DiagBound.Valid r.B (r.A.span s r.v) r.c r.u r.t r.anchors r.d
  allowed : ∀ x ∈ r.tests, DiagBound.Allowed r.B (fun _ => True) r.u r.t r.anchors r.d x

/-- Target bound per unit wall factor. -/
def target (s : Finset ℕ) : ℝ :=
  (r.A.restr s).detP * r.B.mass * r.c *
    DiagBound.frac r.B (r.A.span s r.v) r.c r.u r.t r.anchors r.d

end DBTest

/-- All price tests. -/
inductive PRTest (E : Curve)
  | grid : GridTest E → PRTest E
  | db : DBTest E → PRTest E

namespace PRTest
variable {E : Curve}

def Valid (r : PRTest E) (s : Finset ℕ) : Prop :=
  match r with
  | .grid g => g.Valid s
  | .db d => d.Valid s

def target (r : PRTest E) (s : Finset ℕ) (K : ℝ) : ℝ :=
  match r with
  | .grid g => g.target s K
  | .db d => d.target s

end PRTest

end OAI.NumberTheory.BSD.RADCOM
