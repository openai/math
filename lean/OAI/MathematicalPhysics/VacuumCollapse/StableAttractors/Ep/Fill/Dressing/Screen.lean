module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.ChannelDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Screening the host-response tapes

This is the API for EXLow tape supply.
We issue full tape data for each trial host of the X construction,
with exactly the same seed and incoming fields as the interior U
construction (uncut). We ask for:

* assembly data for each trial
* stability and retarded agreement as the trial varies
* retarded agreement with the incoming tapes at the initial trial

The API does **not** include Lipschitz in Eulerian coordinates,
rather only on individual tapes at fixed tube coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open ER Ribbon Cyl Set

variable [Epoch]

/-- Supply of raw tapes. -/
structure Screen where
  loom : Trial → ℋ Loom
  fields : Trial → ℋ (Kit.Lens → Fields)

namespace Screen

variable (S : Screen)

def tape (w : Trial) : ℋ (Kit.Lens → Tube) :=
  fun l => (xRail l).build (S.loom w) (uSeedOn tuned l)

def reed (w : Trial) : Reed 0 where
  L _ := S.loom w
  p := 0
  R := H.val ^ w.slope
  pc := 1

def test (w : Trial) (l : ℋ Kit.Lens) :=
  (S.reed w).test (xRail l)

/-- Rig data required for an X trial (orders follow its slope). -/
structure Rig (w : Trial) (l : ℋ Kit.Lens) : Prop where
  outer : (S.reed w).Outer (xRail l)
  loaded : (S.reed w).Loaded (xRail l) (fun _ => uSeedOn tuned l)
  incoming : (S.test w l).IncomingOK (S.reed w).p (fun _ => uIncOn tuned l)
  graph : (S.test w l).Graph (S.reed w).p
    (fun _ => S.tape w l) (fun _ => uIncOn tuned l) (fun _ => S.fields w l)
  dispersed : (S.test w l).Dispersed (S.tape w l)
    ((S.tape w l).chief (xAlbum l).s (uIncOn tuned l))

structure Runs (T : ℋ ℝ) (w : Trial) : Prop where
  rig (l : ℋ Kit.Lens) : Ev l.Ok → S.Rig w l
  pose : Ev ((S.loom w).pose = (uLoomOn tuned).pose)
  /-- On the required cylindrical portion, through the endpoints. -/
  link (s : Side) : Ev (∀ x ∈ quay s, maps s x →
    w.g s x = pullTen (toMaster s) (S.loom w).G x ∧
    (stationX s).a x = pullAux (toMaster s) (S.loom w).a x)
  echo : Ev (∀ j k : ℤ, j * Δ = k * T → ∀ l : Kit.Lens, l.Ok →
    S.tape w (l.shift j) = S.tape w l ∧ S.fields w (l.shift j) = S.fields w l)

/-- Queries: at fixed tube coordinates in the pocket, any fast phase.
Only the portion from the waist on is needed. -/
structure Ticket (l : ℋ Kit.Lens) (x : ℋ (X 4)) : Prop where
  ok : Ev l.Ok
  box : Ev (x ∈ (xAlbum l).box)
  pos : Ev (0 ≤ x 3)

structure Match (x : ℋ (X 4)) (g : ℋ Tube) (q : ℋ Fields)
    (g' : ℋ Tube) (q' : ℋ Fields) : Prop where
  emb : Ev (g'.emb x = g.emb x)
  frame : Ev (g'.frm x = g.frm x)
  field (ψ : ℋ ℝ) : H.Negl (q'.q x ψ - q.q x ψ)

structure StableAt (c : ℝ) (x : ℋ (X 4)) (g : ℋ Tube) (q : ℋ Fields)
    (g' : ℋ Tube) (q' : ℋ Fields) : Prop where
  emb : H.Bd (c+0.005) (g'.emb x - g.emb x)
  frame : H.Bd (c+0.005) ((g'.frm x).inv - (g.frm x).inv)
  field (ψ : ℋ ℝ) : H.Bd (c-0.6) (q'.q x ψ - q.q x ψ)
  noise : H.Bd (c-0.6) (q'.η x - q.η x)

structure Good : Prop where
  run {T : ℋ ℝ} {w : Trial} : TrialOK T w → S.Runs T w
  stable {T : ℋ ℝ} {w w' : Trial} (hw : TrialOK T w) (hw' : TrialOK T w')
      (c : ℝ) (hc : c ≤ -0.04) (hb : w.slope ≤ w'.slope)
      (step : ∀ s, (View.all H _).Band 0 w'.slope c (w'.g s - w.g s))
      (l : ℋ Kit.Lens) (x : ℋ (X 4)) (hx : Ticket l x) :
    StableAt c x (S.tape w l) (S.fields w l) (S.tape w' l) (S.fields w' l)
  retarded {T : ℋ ℝ} {w w' : Trial} (hw : TrialOK T w) (hw' : TrialOK T w')
      (s : Side) (a : ℋ ℝ) (ha : Ev (a ∈ Icc 1 30))
      (late : Ev (Late s a (w'.g - w.g)))
      (l : ℋ Kit.Lens) (x : ℋ (X 4)) (hx : Ticket l x)
      (b t : ℋ ℝ) (cut : Cut s l b t) (gap : Gap b a) (before : Gap (x 3) t) :
    Match x (S.tape w l) (S.fields w l) (S.tape w' l) (S.fields w' l)
  collar (l : ℋ Kit.Lens) (x : ℋ (X 4)) (hx : Ticket l x)
      (t : ℋ ℝ) (cut : Cut .inner l 31 t) (before : Gap (x 3) t) :
    Match x (uTubeOn tuned l) (uFieldsOn tuned l) (S.tape first l) (S.fields first l)

end Screen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
