module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkRender

/-!
# A screen over the reals

Replay an entire plan (no tone), prescribing a screen over ℝ
from ordinary input data. This is like the solver `screen` over K,
but uses real implementations of the pen devices and score
algorithms. It also takes a pair of cost scales.

As with the K solver, the functions themselves are defined without
licensing or validation data: for example this gives a single rule
that can apply at multiple zooms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Score Pen ZoomCalc Ultra

structure SingleR (keys payments : ℕ) where
  pipe : ScoreR.Pipe (Fin keys)
  seed : Fin payments → MPR (Fin keys)

section
variable [Request] [Design] [Forecast] {p : Plan} {σ : Type}

abbrev VisitorR (p : Plan) := p.visits → SingleR p.cameo.keys p.cameo.colors

namespace SingleR

open Classical in
def emit {k n : ℕ} (g : SingleR k n) (stamp : Fin n → σ) (d : MI σ) : MPR (Fin k) :=
  ∑ j, if MI.basis (stamp j) = d then g.seed j else 0

def thread (p : Plan) (g : SingleR p.cameo.keys p.cameo.colors) (h : p.visits)
    (stamp : Fin p.cameo.colors → σ) : Logic.MeterR σ p.tune.key :=
  ⟨fun d z => g.emit stamp d (z.1 (p.guestNote h), z.2)⟩

end SingleR

namespace Card
variable [Press] (c : Card p ℝ ℂ) (render : Pen.Render) (h : ¬p.rings)
variable (menus : p.Leaf → Menu) (guest : VisitorR p)

abbrev deviceR (i : p.Leaf) :=
  render _ ((c.stage i).snap (menus i) i.cell)

abbrev drumR (i : p.Leaf) :=
  (c.stage i).leaflet.drumR (menus i) i.cell

def scoreR : ScoreR p.tune where
  Λ := c.Λ
  pipe := p.noteCases _
    (fun i => (c.deviceR render menus i).pipe i.seat)
    (fun v _ => (guest v).pipe)
    (fun e => (h e).elim)

theorem pipe_pen (i : p.Leaf) (j : Fin 3) :
    (c.scoreR render h menus guest).pipe (i.seat.note j) =
      (c.deviceR render menus i).pipe i.seat j :=
  p.noteCases_pen ..

theorem pipe_guest (v : p.visits) :
    (c.scoreR render h menus guest).pipe (p.guestNote v) =
      fun _ => (guest v).pipe :=
  p.noteCases_guest ..

variable (s : Stamps p menus σ) (g : MFR)

def inkR : ScoreR.Ink p.tune σ where
  bed := Series.single 0 g
  seed := p.noteCases _
    (fun i => (c.deviceR render menus i).seed i.seat (c.drumR menus i)
      (fun _ => c.pen i) (s.pen i))
    (fun v => (guest v).thread p v s.guest)
    (fun e => (h e).elim)

theorem seed_pen (i : p.Leaf) (j : Fin 3) :
    (c.inkR render h menus guest s g).seed (i.seat.note j) =
      (c.deviceR render menus i).seed i.seat (c.drumR menus i)
        (fun _ => c.pen i) (s.pen i) j :=
  p.noteCases_pen ..

theorem seed_guest (v : p.visits) :
    (c.inkR render h menus guest s g).seed (p.guestNote v) = (guest v).thread p v s.guest :=
  p.noteCases_guest ..

end Card

def replyR {t : Tune} [Finite σ] (cost : RenderCost) (depth : ℕ) (s : ScoreR t)
    (k : ScoreR.Ink t σ) : MFR × OHR :=
  (fun x => (s.e cost k Set.univ).eval depth (0,x),
   fun z => (s.ham cost k Set.univ).eval depth (0,z))

def screenR [Press] (render : Pen.Render) (cost : RenderCost)
    (h : ¬p.rings) (menus : p.Leaf → Menu) (depth : ℕ)
    (c : Card p ℝ ℂ) (guest : VisitorR p) (g : MFR) : MFR × OHR :=
  replyR cost depth (c.scoreR render h menus guest)
    (c.inkR render h menus guest (Stamps.badge ..) g)

/-! ### Representation conditions -/

variable [Zoom] {β ρ : Type} {a : Agency p σ β ρ} {h : p.visits}

structure Agency.Guest.Shows (g : a.Guest h) (b : Cases β ρ)
    (r : Hy (SingleR p.cameo.keys p.cameo.colors)) : Prop where
  pilot (θ) : (g.line.pilot b θ).Runs (a.Ω b) r.pipe
  seed (j) : Models ((g.single b).seed j) (r.seed j)

def Hosts (Ω : Avg.Port) (s : MF × OH) (r : Hy (MFR × OHR)) : Prop :=
  Models s.1 r.1 ∧ ModelsOn s.2 r.2 Ω

end

/-- Rendering theorem for staged solves. -/
class Display [Request] [Design] [Forecast] [Press] [Chief] : Prop where
  hosts [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
      {a : Agency p σ β ρ} {u : User a} {G} {c : Screenplay p β ρ} {b : Cases β ρ}
      {render : Pen.Render} {cost : Hy RenderCost} (h : ¬p.rings)
      {r : Hy (Card p ℝ ℂ)} {visitor : Hy (VisitorR p)} {g : Hy MFR} :
    u.Built 0 G → a.stamps.Badged → u.Use c.plays → u.WellPaid c.plays b →
    render.Valid → RenderCost.Clean cost (max a.meter.w a.meter.ow) a.meter.gain →
    (c.card a b).Link r → (∀ v, (u.guest v).Shows b (visitor v)) → Models (c.bed b) g →
    Hosts (a.Ω b) (screen h a.m (c.card a b) (u.tape b).guest (c.bed b))
      (screenR render cost h (p.menus a.m) a.cap r visitor g)

namespace User.Built
export Display (hosts)
end User.Built

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
