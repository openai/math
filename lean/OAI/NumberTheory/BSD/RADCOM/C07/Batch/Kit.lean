module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Service
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Stone
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Spin
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Turn

/-!
# Constructing trial engines

`Kit`: parameters which can be fixed before any vertical systems
(but after choosing tests). Here we define the engine proper
and the pencil systems on which finite runs compute.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]

/-- Parameters, in particular tests. -/
structure Kit (T : Tower) (W : Coh) [W.Coords] (P : GoodSet) where
  K : ℝ
  good : ∀ p ∈ P, T.E.Good p
  Y : Tests T W.N
  tests : Y.Good
  tag : Y.Tagged

namespace Draw
def yProbe (t : Draw) (i : Fin 4) (s : Bool) : Probe := (t, true, i, s)
def zProbe (t : Draw) (i : Fin 4) : Probe := (t, false, i, true)
end Draw

namespace Arena
variable (L : Arena T W P) (D : Finset Draw)

/-- Widths for field pencil. -/
abbrev fieldDom := tail (fieldAxes L.v.y D) (fieldBase L.A D)

/-- Base point for field pencil. -/
abbrev fieldPt := fieldBase L.A D

/-- Base point for run. -/
abbrev anchor := batchBase L.A D

/-- Standalone loom for the run. -/
abbrev desk := L.v.loom L.A (scan D)

/-- Generic net. -/
abbrev net := (L.desk D).net L.B L.w

variable [T.CoreBridge]

/-- Joint marker and literal pen in RF sheet over the field domain. -/
def fieldRF := (L.v.joint (legs D)).over (L.fieldDom D)

/-- Field pen on slot. -/
def fieldPen := (L.v.slot (legs D) L.B L.w).over (L.fieldDom D)

/-- Field event cut. -/
def eventKer :=
  L.v.eventKer (legs D) L.B L.w (batchPair D)

end Arena

def Probe.sections (p : Probe) (T : Tower) : T.A × T.A :=
  Classical.epsilon fun st => T.Pencil p.d st.1 st.2

theorem Probe.pencil [T.Laws] (p : Probe) :
    T.Pencil p.d (p.sections T).1 (p.sections T).2 := by
  obtain ⟨a,b,h⟩ := T.exists_pencil p.step
  exact Classical.epsilon_spec (p := fun st => T.Pencil p.d st.1 st.2) ⟨(a,b),h⟩

namespace Kit
variable (k : Kit T W P)

/-- Readiness predicate. -/
abbrev ready := Armed (T := T) (W := W) (P := P) k.K

variable (L : Arena T W P) (D : Finset Draw)

abbrev Active := Engine.Active L D k.ready

/-- Tests, in bundle sheet. -/
abbrev testPen : Pen T W.C := k.Y.c (edges D)

/-- Test object at base. -/
abbrev testSeat : W.C.Ob := (k.testPen D).obj (pinBase D)

/-- Passive object at base. -/
def passive := k.testSeat D * spin W D

/-- All literal factors. -/
def litSeat (T : Tower) (W : Coh) [W.Coords] (D : Finset Draw) :=
  W.horiz T.E (scan D)

/-- External factors of a run. -/
def ext := litSeat T W D * k.passive D

variable [T.CoreBridge]

/-- Field and tests together, in RF. Domain is the product domain, hull
of field widths plus test widths. -/
def benchRF := (L.fieldRF D).prodAct (k.Y (edges D)) (W.ract P)

/-- Field and tests. -/
def bench : Pen T W.C :=
  (k.benchRF L D).push (W.vertex P (.slot L.B L.w))

/-- All factors. -/
def rig := (k.bench L D).tensR (spin W D)

/-- One turn of the gear pencil. -/
def turn (p : Probe) : Turn T W.C where
  d := p.d
  s := (p.sections T).1
  t := (p.sections T).2
  g U := (spinGear W D p).before ((k.bench L D).obj U)

/-- Generic plus kernel at base. -/
def plus (p : Probe) : W.G.Cut :=
  ((k.turn L D p).push W.η).plus (k.rig L D).gen (L.anchor D)

/-- Kernel for just the cone. -/
def cone (a : Ask) : W.G.Cut :=
  (L.net D).event L.B (batchPair D) a.cone * (W.η.ob (k.passive D)).full

open Classical in
/-- Win kernel in this run (including invalid queries). -/
def fire (a : Ask) (i : Fin 4) (s : Bool) : W.G.Cut :=
  if a.Live L.B D then
    k.cone L D a ⊔ k.plus L D (a.t.yProbe i s) ⊔ k.plus L D (a.t.zProbe i)
  else (W.η.ob (L.slot * k.ext D)).full

/-- Our trial engine. Uses singleton kernels only.
We will show they fuse appropriately for any run. -/
def engine : Engine T W P where
  ext := k.ext
  win M t e l := k.fire M {t} ⟨t,e,l⟩

abbrev host := k.engine.host L D
abbrev ghost := k.engine.ghost L D
abbrev mult := k.engine.mult L D

theorem fire_live {a} (h : Ask.Live a L.B D) (i s) :
    k.fire L D a i s =
      k.cone L D a ⊔ k.plus L D (a.t.yProbe i s) ⊔ k.plus L D (a.t.zProbe i) := ite_eq_left h

theorem fire_dead {a} (h : ¬ Ask.Live a L.B D) (i s) :
    k.fire L D a i s = (k.ghost L D).full := ite_eq_right h

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
