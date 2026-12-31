module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLedger

/-!
# Tuning variables and readings

ADS jbelt. Tuning after station training is a correction process
including a continuous linear solve and discrete digit choices. Here
we set up coordinates on both sides of the linear solve.

* Unknowns X: changes in power, changes in velocity, changes in
  phase (at locks, scaled by a lock payment), and script.
* Equations Y: even payments (scaled), projected Ward moments,
  odd lock payments, and high jump.

Both live in `Halves b` with conditions and rates given respectively
by `ValidX`/`xCost` and `ValidY`/`yCost`. The leading map X to Y will
have a controlled right inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Pod
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom]

inductive Channel (b : Book)
  | E (i : b.Wave)
  | W (i : b.Wave)
  | L (h : b.Lock)
  | Z (a : Soft.Mark)

abbrev Slice (b : Book) := Channel b → KC

abbrev Halves (b : Book) := Beat → Slice b

variable {b : Book}

namespace Halves

variable (x : Halves b) (u : Beat)

abbrev power (i : b.Wave) := x u (.E i)
abbrev vel (i : b.Wave) := x u (.W i)
abbrev phase (h : b.Lock) := x u (.L h)
abbrev script (a : Soft.Mark) := x u (.Z a)

end Halves

structure Smooth (x : Halves b) : Prop where
  E : Lifts (Function.uncurry x.power)
  W : Lifts (Function.uncurry x.vel)
  L : Lifts (Function.uncurry x.phase)
  Z : Lifts (Function.uncurry x.script)

/-- Apply the projection removing the lock and root components. -/
def cut (k : b.Net) (w : b.Wave → KC) (i : b.Wave) : KC :=
  ∫ᶻ j, k.N i j • w j ∂tabZ b.Wave

/-- The leading operator at one beat. The projected Ward reading
omits DC (and on valid variables automatically vanishes at fast beats). -/
def lop (m : b.Wave → K) (k : b.Net) (u : Beat) (ξ : Slice b) : Slice b
  | .E i => m i • ξ (.E (b.bond i)) + ξ (.W i)
  | .W i => if u = 0 then 0 else cut k (fun j => ξ (.E j)) i
  | .L h => ξ (.L h)
  | .Z a => ξ (.Z a)

abbrev Lop (m : b.Wave → K) (k : b.Net) (x : Halves b) : Halves b :=
  fun u => lop m k u (x u)

variable [Request] [Design] [Forecast]

open Classical in
/-- Rows obtained from the actual readings. -/
def row (s : Stage) (k : b.Net) (A : b.Wave → K) (u : Beat) (p : Path b → KC) : Slice b
  | .E i => (p (.pay (1,i)) + p (.pay (-1,i))) / (2 * (A i : KC)^2)
  | .W i => if u = 0 then 0 else cut k (fun j => p (.ww (k.N j))) i
  | .L h => ∫ᶻ i, k.dual (.inl h) i • ((p (.pay (1,i)) - p (.pay (-1,i))) / 2) ∂tabZ b.Wave
  | .Z a => if a ∈ LowMark s then 0 else p (.jump a)

abbrev rows (s : Stage) (k : b.Net) (A : b.Wave → K) (P : Bill b) : Halves b :=
  fun u => row s k A u (P u)

structure ValidBase (s : Stage) (w : ℝ) (x : Halves b) : Prop extends Smooth x where
  band (u c) : x u c ≠ 0 → s.Allows w u
  high (u) : HighNote s u (x.script u)
  bar_E (u i) : x.power (-u) i = conj (x.power u i)
  bar_W (u i) : x.vel (-u) i = conj (x.vel u i)
  bar_L (u h) : x.phase (-u) h = -conj (x.phase u h)
  bar_Z (u a) : x.script (-u) a = conj (x.script u a)
  fast_E (u i) : u.1 ≠ 0 → x.power u i = 0
  fast_W (u i) : u.1 ≠ 0 → x.vel u i = 0
  fast_L (u h) : u.1 ≠ 0 → x.phase u h = 0
  dc (i) : x.vel 0 i = 0

structure ValidX (s : Stage) (w : ℝ) (x : Halves b) : Prop extends ValidBase s w x where
  ann (u) : Annihilates b (x.vel u)

structure ValidY (s : Stage) (k : b.Net) (w : ℝ) (y : Halves b) : Prop extends ValidBase s w y where
  trimmed (u i) : cut k (y.vel u) i = y.vel u i

variable (s : Stage)

def xCost : Channel b → ℝ
  | .E i => -s.reward (b.side i) + s.pole .tanPort
  | .W i => -s.reward (b.side i) + s.pole .tanPort - s.pole .tanNode
  | .L _ => 0
  | .Z _ => -s.fy (s.v 220)

def yCost : Channel b → ℝ
  | .E i => -s.reward (b.side i)
  | .W i => -s.reward (b.side i) + s.pole .tanNode
  | .L _ => 0
  | .Z _ => -s.fy (s.v 220)

def BallX (p : ℝ) (x : Halves b) :=
  ∀ u c, Price (p + xCost s c) (x u c)

def BallY (p : ℝ) (y : Halves b) :=
  ∀ u c, Price (p + yCost s c) (y u c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune
