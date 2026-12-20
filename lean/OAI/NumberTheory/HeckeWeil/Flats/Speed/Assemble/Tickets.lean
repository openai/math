module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Deal

/-!
# Issuing new public tickets

One bundle (dealt column of grids) per destination block.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Compile
-- large instance terms with the new key bank
set_option synthInstance.maxSize 512

variable {c : Scale} (s : Stage c) (r : Rep s.src)

def clock : Row c × s.Pos × s.src.Time ≃ s.dst.Time :=
  Fintype.equivOfCardEq (by oom)

/-- The new key contains the cell scores and keys to run each grid
in the bundle. -/
@[oom_inline] abbrev key : Bank :=
  { α := Row c → s.Descriptor × (s.Pos → r.key.α) }

lemma size_key : width (key s r).α ≤ s.dst.knob := by oom

/-- Command for destination block b -/
def command (p : Ticket s.src r.key) (a : s.Report) (b : s.dst.Block) :
    Command s.dst (key s r) :=
  let row : Row c → s.Descriptor × (s.Pos → Command s.src r.key) :=
    let plan : s.Grid → _ := fun j => (a j, fun h => p.cmd (s.cell (j, h)))
    fun i => plan (s.deal a b i)
  {
    knob := fun i => ((row i).1, fun h => ((row i).2 h).knob)
    read := fun tick =>
      let q := (clock s).symm tick
      ((row q.1).2 q.2.1).read q.2.2
  }

@[wire_rule] lemma command_gates :
    Gates (fun q : Ticket s.src r.key × s.Report => command s r q.1 q.2)
      (c.T ^ ⌜200⌝) := by
  have dealAt (b : s.dst.Block) (i : Row c) :
      Gates (fun a : s.Report => s.deal a b i) (c.T ^ 32) := by
    change Gates (fun a : s.Report => s.rank a (finProdFinEquiv (i, b))) _
    wire [s.rank_gates]
    oom
  wire [command, dealAt]
  oom

/-- New ticket given old one and report. Skip also on non-retention;
otherwise use summed exponent. -/
def ticket (p : Ticket s.src r.key) (a : s.Report) :
    Ticket s.dst (key s r) :=
  let k := s.total a
  {
    ok := decide (s.Keep k) && p.ok
    exp :=
      if h : s.Keep k then
        ⟨p.exp.val + k.exp.val, total_exp_safe p k h.1⟩
      else default
    cmd := command s r p a
  }

def issue (i : s.Index r) : Ticket s.dst (key s r) :=
  let p := r.issue i.1
  ticket s r p i.2

lemma gates_issue : Gates (issue s r) s.dst.admin := by
  wire [issue, ticket]; oom

/-- Input assembly, for a hardwired grid position in the bundle -/
@[wire_rule] def gather (y : Frame s.dst (key s r)) (i : Row c) : s.GridInput r :=
  fun h => ((y.1 i).2 h, fun t => y.2 (clock s (i, h, t)))

lemma gather_frame (p : Ticket s.src r.key) (a : s.Report) (b : s.dst.Block)
    (x : Tape c) (i : Row c) :
    gather s r ((command s r p a b).frame x) i =
      (fun h => (p.cmd (s.cell (s.deal a b i, h))).frame x) := by
  funext h
  refine Prod.ext rfl (funext fun t => ?_)
  simp [gather, Command.frame, command]

end Compile
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
