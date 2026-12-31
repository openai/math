module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison

/-!
# Continuation of bridge graphs

Transfer of the graph dynamics, isolation and markings (Hb5, Hc3;
Nm and Ho). Throughout, the period and radius are fixed, as is the circuit.

* `GraphNeighbor` is the basic comparison, at the ultrafilter. For
  weak transfer we ask for Lite comparison through the chamber and
  improved (Weak) comparison around the sheet, including tracking this
  sheet through one derivative in corrected coordinates.
  For a strong-data neighbor one can simply use C² metric convergence through
  the chamber and C¹ sheet convergence.
* An additional local test at bridges (`LocalBridge`, from Basic)
  suffices for graph continuation. This test is automatic with enough
  metric derivatives near the bridges.
* `GraphTrial` packages inputs for the continuation.
* `MovesMarks` and `MovesPoles` specify convergence of rays of the
  marked configuration and of the poles. The marked geometry then
  persists as well. For projection regularity at crossings we ask
  additionally for strong data at bridges and C² along the crossing
  paths.
* `GraphStrong`: classical strong transfer using high metric
  convergence through the chamber. For any filter.
* Also included are lemmas connecting the graph geometry requirements
  to calibration (`IsMarked`).

See contract `GraphPersistenceAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar hiding Phase
open Code Geometry Ultra Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Environment and convergence of marked data -/

structure GraphSetup (P R : ℝ) (g : Met) (h : Sheet) : Prop where
  setting : h.Setting g P 0 R
  gentle : ∃ ξ, h.Gentle g (-1) ξ

theorem DAG.setup {c P R g h B} (d : DAG c P R g h B) : GraphSetup P R g h :=
  ⟨d.setting, d.gentle⟩

variable {ι : Type}

/-- Near returns for bridges. -/
structure MovesBridges (c : Circuit) (P : ℝ) (B : Node → Bichar.Phase)
    (l : Filter ι) (g' : ι → Met) (B' : ι → Node → Bichar.Phase) : Prop where
  trip : ∀ᶠ i in l, ∀ x ∈ c.nodes, RoundTrip P (g' i) (B' i x)
  bridge : ∀ x ∈ c.nodes, Tendsto (fun i => B' i x) l (𝓝 (B x))

structure MovesPoles (P : ℝ) (src sink : ℝ → V 3)
    (l : Filter ι) (g' : ι → Met) (h' : ι → Sheet) (src' sink' : ι → ℝ → V 3) : Prop where
  poles : ∀ᶠ i in l, TwoPoles P (g' i) (h' i) (src' i) (sink' i)
  src_zero : Tendsto (fun i => src' i 0) l (𝓝 (src 0))
  sink_zero : Tendsto (fun i => sink' i 0) l (𝓝 (sink 0))

/-- For transferring marked geometry we require nearby marks at the
level of rays. No convergence of jets is needed. -/
structure MovesMarks (c : Circuit) (P : ℝ) (p : Program)
    (l : Filter ι) (g' : ι → Met) (p' : ι → Program) : Prop where
  marks : ∀ᶠ i in l, RayMarks c P (g' i) (p' i)
  source : Tendsto (fun i => (p' i).source) l (𝓝 p.source)
  bridge : ∀ x ∈ c.nodes, Tendsto (fun i => (p' i).bridge x) l (𝓝 (p.bridge x))
  time : ∀ w ∈ c.cords, Tendsto (fun i => (p' i).time w) l (𝓝 (p.time w))
  ray : ∀ w ∈ c.cords, Tendsto (fun i => (p' i).ray w) l (𝓝 (p.ray w))

namespace MovesMarks

variable {c : Circuit} {P : ℝ} {p : Program} {l : Filter ι} {g' : ι → Met} {p' : ι → Program}

theorem bridges (h : MovesMarks c P p l g' p') :
    MovesBridges c P p.bridge l g' (fun i => (p' i).bridge) :=
  ⟨h.marks.mono fun _ hm => hm.trip, h.bridge⟩

theorem of_tendsto (hp : Tendsto p' l (𝓝 p))
    (hm : ∀ᶠ i in l, RayMarks c P (g' i) (p' i)) :
    MovesMarks c P p l g' p' := by
  obtain ⟨hk, hb, hr, hs⟩ := Program.tendsto_iff.mp hp
  refine ⟨hm, hs, fun x _ => hb x, ?_, fun w _ => hr w⟩
  rintro (a|e) -
  · exact hk (.gateTime a.gate)
  · exact hk (.linkTime e)

end MovesMarks

/-- Conclusions for the marked geometry. -/
structure GeoContinues (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet) (p : Program)
    (l : Filter ι) (g' : ι → Met) (h' : ι → Sheet)
    (src' sink' : ι → ℝ → V 3) (p' : ι → Program) : Prop where
  geo : ∀ᶠ i in l, MarkedGeo c P R (g' i) (h' i) (src' i) (sink' i) (p' i)
  crossTime : ∀ a ∈ c.terms, Tendsto (fun i => (p' i).crossTime (g' i) (h' i) a)
    l (𝓝 (p.crossTime g h a))
  crossing : ∀ a ∈ c.terms,
    Tendsto (fun i => (p' i).along (g' i) (inCord a) ((p' i).crossTime (g' i) (h' i) a))
      l (𝓝 (p.along g (inCord a) (p.crossTime g h a)))
  socket : ∀ x ∈ c.sockets, Bundle P x.side l g'
    (fun i => (p' i).time x.cord) (fun i => (p' i).ray x.cord)
    (p.bridge (x.bridge c))

theorem GeoContinues.programBundle {j : Job} {l : Filter ι} {R g h p g' h' src' sink' p'}
    (t : GeoContinues j.c j.P R g h p l g' h' src' sink' p') :
    ProgramBundle j l g' p' p :=
  t.socket

/-! ## Comparisons -/

/-- Weak regime at the ultrafilter. -/
def DAGWeak (P R : ℝ) (g : Met) (h : Sheet) (g' : Hy Met) (h' : Hy Sheet) : Prop :=
  (∃ U, shell 0 R ⊆ U ∧ Lite uf @g' g U) ∧
  ∃ (c : Hy Corr) (U : Set (V 4)),
    (∀ z, z ∈ U ↔ z + tx P 0 ∈ U) ∧ h.InRegion U ∧
    Weak uf @g' @c g U ∧ Ev (c.shift P = c) ∧ Sheet.Tracks 1 (h'.corrected c) 0 h

/-- Basic comparison required at the ultrafilter. -/
structure GraphNeighbor (P R : ℝ) (g : Met) (h : Sheet) (g' : Hy Met) (h' : Hy Sheet) :
    Prop where
  base : GraphSetup P R g h
  setup : Ev (GraphSetup P R g' h')
  comparison : DAGWeak P R g h g' h' ∨
    (TendsCOn 2 uf @g' g (shell 0 R) ∧ Sheet.Tracks 1 h' 0 h)

/-- High metric convergence on a bridge neighborhood (one period). -/
def BridgeHigh (P : ℝ) (g : Met) (b : Bichar.Phase) (g' : Hy Met) : Prop :=
  ∃ U, Through g (interior U) 0 b P ∧ TendsCOn 65 uf @g' g U

/-- Through each logic input ray as far as crossing. -/
def LogicStrong (c : Circuit) (g : Met) (h : Sheet) (p : Program) (g' : Hy Met) : Prop :=
  ∀ i ∈ c.terms, i.gate.Emits → ∀ t ≤ p.crossTime g h i,
    TendsCAt 2 uf @g' g (tx t (p.along g (inCord i) t).1)

/-- Hypotheses for transferring the graph at the ultrafilter. -/
structure GraphTrial (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet) (B : Node → Bichar.Phase)
    (g' : Hy Met) (h' : Hy Sheet) (B' : Hy (Node → Bichar.Phase)) : Prop where
  dag : DAG c P R g h B
  boxed : Boxed c P g B
  neighbor : GraphNeighbor P R g h g' h'
  moves : MovesBridges c P B uf @g' @B'
  test : ∀ x ∈ c.nodes, LocalBridge P R g (B x) g' (B' x)

/-- Classical strong convergence. -/
structure GraphStrong (P R : ℝ) (g : Met) (h : Sheet)
    (l : Filter ι) (g' : ι → Met) (h' : ι → Sheet) : Prop where
  setup : ∀ᶠ i in l, GraphSetup P R (g' i) (h' i)
  metric : TendsCOn 65 l g' g (shell 0 R)
  sheet : TendsCOn 1 l (fun i => (h' i).state) h.state {v | rad v.2 = 1}

theorem GraphStrong.neighbor {P R g h} {g' : Hy Met} {h' : Hy Sheet}
    (m : GraphStrong P R g h uf @g' @h') (s : GraphSetup P R g h) :
    GraphNeighbor P R g h g' h' := by
  refine ⟨s, m.setup, .inr ⟨fun _ hx => (m.metric _ hx).of_le (by decide), ?_⟩⟩
  unfold Sheet.Tracks
  have he : ∀ s : Sheet, s.shift 0 = s := fun s =>
    Sheet.ext (by funext x; simp [Sheet.shift])
  simpa only [he] using m.sheet

/-! ## The contract -/

class GraphPersistenceAPI : Prop where
  /- Elementary limits at the ultrafilter -/
  through {P R g h} {g' : Hy Met} {h' : Hy Sheet}
      (n : GraphNeighbor P R g h g' h')
      {t u : ℝ} {e : Bichar.Phase} {t' u' : Hy ℝ} {e' : Hy Bichar.Phase}
      (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) u') (he : Near (𝓝 e) e')
      (hs : Ev (e' ∈ seamSet R)) (hp : Ev (Through g' (shell 0 R) t' e' u')) :
    Through g (shell 0 R) t e u ∧ Near (𝓝 (pRay g t e u)) (pRay g' t' e' u')

  approaches {P R g h} {g' : Hy Met} {h' : Hy Sheet}
      (n : GraphNeighbor P R g h g' h')
      {t : ℝ} {e : Bichar.Phase} {t' : Hy ℝ} {e' : Hy Bichar.Phase}
      (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
      (hs : Ev (e' ∈ seamSet R)) (ha : h.Approaches g t e) :
    Ev (h'.Approaches g' t' e') ∧ Near (𝓝 (h.label g t e)) (h'.label g' t' e')

  /-- Alignment: any projectively periodic ray near the source phase. -/
  source {P R g h} {g' : Hy Met} {h' : Hy Sheet}
      (n : GraphNeighbor P R g h g' h')
      {src sink : ℝ → V 3} {src' sink' : Hy (ℝ → V 3)}
      (hp : TwoPoles P g h src sink)
      (hp' : MovesPoles P src sink uf @g' @h' @src' @sink')
      {e' : Hy Bichar.Phase}
      (he : Near (𝓝 (h.phase 0 (src 0))) e')
      (hr : Ev (rad e'.2 = 1 ∧ Lives g' 0 e' P ∧ pRay g' 0 e' P = e')) :
    Ev (e' = h'.phase 0 (src' 0))

  /- Verifying local tests -/

  cells {P R g h} {g' : Hy Met} {h' : Hy Sheet}
      (n : GraphNeighbor P R g h g' h')
      {b : Bichar.Phase} {b' : Hy Bichar.Phase} {C : Cell} {C' : Hy Cell}
      (hc : C.About P g b) (hc' : Ev (C'.About P g' b')) (ht : TendsBox 2 uf @C' C) :
    LocalBridge P R g b g' b'

  high {c P R g h B x} {g' : Hy Met} {h' : Hy Sheet}
      (n : GraphNeighbor P R g h g' h')
      (d : DAG c P R g h B) (hb : Boxed c P g B) (hx : x ∈ c.nodes)
      (high : BridgeHigh P g (B x) g')
      {b' : Hy Bichar.Phase} (hr : Ev (RoundTrip P g' b')) (ht : Near (𝓝 (B x)) b') :
    LocalBridge P R g (B x) g' b' ∧
      ∃ (C : Cell) (C' : Hy Cell), C.About P g (B x) ∧ Ev (C'.About P g' b') ∧
        TendsBox 2 uf @C' C

  trial {c P R g h B} (d : DAG c P R g h B)
      (hb : Boxed c P g B) :
    GraphTrial c P R g h B g h B

  trial_strong {c P R g h B}
      {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
      (d : DAG c P R g h B) (hb : Boxed c P g B)
      (m : GraphStrong P R g h uf @g' @h')
      (moves : MovesBridges c P B uf @g' @B') :
    GraphTrial c P R g h B g' h' B'

  /- Persistence at the ultrafilter -/

  persist {c P R g h B} {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
      (a : GraphTrial c P R g h B g' h' B') :
    Ev (DAG c P R g' h' B')

  isolation {c P R g h B} {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
      (a : GraphTrial c P R g h B g' h' B') (hiso : Isolated c g B) :
    Ev (Isolated c g' B')

  past {c P R g h B} {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
      (a : GraphTrial c P R g h B g' h' B')
      {t : ℝ} {e : Bichar.Phase} {t' : Hy ℝ} {e' : Hy Bichar.Phase}
      (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
      {x} (hx : x ∈ c.nodes) (hp : Ev (EndsAt g' .unstable (B' x) t' e')) :
    ∃ y ∈ c.nodes, c.Reaches x y ∧ EndsAt g .unstable (B y) t e

  future {c P R g h B} {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
      (a : GraphTrial c P R g h B g' h' B')
      {t : ℝ} {e : Bichar.Phase} {t' : Hy ℝ} {e' : Hy Bichar.Phase}
      (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
      {x} (hx : x ∈ c.nodes) (hf : Ev (EndsAt g' .stable (B' x) t' e')) :
    h.defect t e = 0 ∨ ∃ y ∈ c.nodes, c.Reaches y x ∧ EndsAt g .stable (B y) t e

  connector {c P R g h B} {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
      (a : GraphTrial c P R g h B g' h' B')
      {t : ℝ} {e : Bichar.Phase} {t' : Hy ℝ} {e' : Hy Bichar.Phase}
      (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
      {x y} (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
      (hp : Ev (EndsAt g' .unstable (B' x) t' e'))
      (hf : Ev (EndsAt g' .stable (B' y) t' e')) :
    e = pRay g 0 (B x) t ∨ e = pRay g 0 (B y) t ∨
      (EndsAt g .unstable (B x) t e ∧ EndsAt g .stable (B y) t e)

  bundle {c P R g h B} {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
      (a : GraphTrial c P R g h B g' h' B')
      {t : ℝ} {e : Bichar.Phase} {t' : Hy ℝ} {e' : Hy Bichar.Phase}
      (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
      {x s} (hx : x ∈ c.nodes)
      (hp : Ev (EndsAt g' s (B' x) t' e')) (h₀ : EndsAt g s (B x) t e) :
    Bundle P s uf @g' @t' @e' (B x)

  move {c P R g h src sink p}
      {g' : Hy Met} {h' : Hy Sheet} {src' sink' : Hy (ℝ → V 3)} {p' : Hy Program}
      (d : MarkedGeo c P R g h src sink p)
      (b : Boxed c P g p.bridge)
      (n : GraphNeighbor P R g h g' h')
      (poles : MovesPoles P src sink uf @g' @h' @src' @sink')
      (marks : MovesMarks c P p uf @g' @p')
      (test : ∀ x ∈ c.nodes, LocalBridge P R g (p.bridge x) g' (p'.bridge x)) :
    GeoContinues c P R g h p uf @g' @h' @src' @sink' @p'

  move_high {c P R g h src sink p}
      {g' : Hy Met} {h' : Hy Sheet} {src' sink' : Hy (ℝ → V 3)} {p' : Hy Program}
      (d : MarkedGeo c P R g h src sink p)
      (b : Boxed c P g p.bridge)
      (n : GraphNeighbor P R g h g' h')
      (poles : MovesPoles P src sink uf @g' @h' @src' @sink')
      (marks : MovesMarks c P p uf @g' @p')
      (high : ∀ x ∈ c.nodes, BridgeHigh P g (p.bridge x) g') :
    GeoContinues c P R g h p uf @g' @h' @src' @sink' @p' ∧
      (ClearCrossing c P g h p → LogicStrong c g h p g' →
        Ev (ClearCrossing c P g' h' p'))

  /- Classical strong transfer -/

  strong {ι : Type} {c P R g h B} {l : Filter ι} {g' h' B'}
      (d : DAG c P R g h B)
      (b : Boxed c P g B)
      (m : GraphStrong P R g h l g' h')
      (hb : MovesBridges c P B l g' B') :
    (∀ᶠ i in l, DAG c P R (g' i) (h' i) (B' i)) ∧
      (∀ᶠ i in l, Boxed c P (g' i) (B' i)) ∧
      (Isolated c g B → ∀ᶠ i in l, Isolated c (g' i) (B' i))

  move_strong {ι : Type} {c P R g h src sink p} {l : Filter ι} {g' h' src' sink' p'}
      (d : MarkedGeo c P R g h src sink p)
      (b : Boxed c P g p.bridge)
      (m : GraphStrong P R g h l g' h')
      (poles : MovesPoles P src sink l g' h' src' sink')
      (marks : MovesMarks c P p l g' p') :
    GeoContinues c P R g h p l g' h' src' sink' p' ∧
      (ClearCrossing c P g h p → ∀ᶠ i in l, ClearCrossing c P (g' i) (h' i) (p' i))

  /- Working with calibration -/

  boxed {j g p} (hm : IsMarked j g p) : Boxed j.c j.P g p.bridge
  rayMarks {j g p} (hm : IsMarked j g p) : RayMarks j.c j.P g p
  protected_gap {c P R g h src sink p} (d : MarkedGeo c P R g h src sink p)
      {y} (hy : y ∈ protectedRays c g p) :
    h.gap y ≤ 0

  /- Projection regularity -/

  rep {c P g h p} (hc : ClearCrossing c P g h p)
      (hv : c.Valid) {m : ℕ} (hm : 0 < m)
      (hb : Boxed c (m * P) g p.bridge) :
    ClearCrossing c (m * P) g h p

  /-- All representations are visible. Includes write gates by calibration. -/
  visible {j : Job} {g h p R src sink} (hc : ClearCrossing j.c j.P g h p)
      (d : MarkedGeo j.c j.P R g h src sink p)
      (hm : IsMarked j g p)
      {i} (hi : i ∈ j.c.terms)
      {C a} (hb : Cell.About C j.P g (p.bridge (j.c.tip i)))
      (hv : Address.Valid a C j.P g .unstable)
      (ht : a.x.1 = p.crossTime g h i)
      (he : a.direction C j.P g .unstable = p.along g (inCord i) (p.crossTime g h i)) :
    a.Visible C j.P g .unstable

  /-- Any cell, all late seam choices. -/
  late_visible {j : Job} {g h p R src sink} (hc : ClearCrossing j.c j.P g h p)
      (d : MarkedGeo j.c j.P R g h src sink p)
      (hm : IsMarked j g p)
      {i} (hi : i ∈ j.c.terms)
      {C} (hb : Cell.About C j.P g (p.bridge (j.c.tip i))) :
    let t := p.crossTime g h i
    let e := p.along g (inCord i) t
    ∀ᶠ k in (atBot : Filter ℤ),
      let a := C.decode j.P g .unstable k t e
      a.Visible C j.P g .unstable ∧ a.direction C j.P g .unstable = e

namespace GraphNeighbor
export GraphPersistenceAPI (through approaches source cells high)
end GraphNeighbor

namespace GraphTrial
export GraphPersistenceAPI (persist isolation past future connector bundle)
end GraphTrial

namespace DAG
export GraphPersistenceAPI (trial trial_strong strong)
end DAG

namespace MarkedGeo
export GraphPersistenceAPI (protected_gap move move_high move_strong)
end MarkedGeo

namespace IsMarked
export GraphPersistenceAPI (boxed rayMarks)
end IsMarked

namespace ClearCrossing
export GraphPersistenceAPI (rep visible late_visible)
end ClearCrossing

variable [GraphPersistenceAPI]

theorem DAG.trial_high {c P R g h B}
    {g' : Hy Met} {h' : Hy Sheet} {B' : Hy (Node → Bichar.Phase)}
    (d : DAG c P R g h B)
    (hb : Boxed c P g B)
    (n : GraphNeighbor P R g h g' h')
    (moves : MovesBridges c P B uf @g' @B')
    (high : ∀ x ∈ c.nodes, BridgeHigh P g (B x) g') :
    GraphTrial c P R g h B g' h' B' := by
  refine ⟨d, hb, n, moves, fun x hx => ?_⟩
  have hr : Ev (RoundTrip P g' (B' x)) := moves.trip.mono fun _ hm => hm x hx
  exact (n.high d hb hx (high x hx) hr (moves.bridge x hx)).1

theorem MovesMarks.of_marked {j : Job} {p} {l : Filter ι}
    {g' : ι → Met} {p' : ι → Program}
    (hp : Tendsto p' l (𝓝 p)) (hm : ∀ᶠ i in l, IsMarked j (g' i) (p' i)) :
    MovesMarks j.c j.P p l g' p' :=
  .of_tendsto hp (hm.mono fun _ h => h.rayMarks)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
