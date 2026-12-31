module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IZ
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack Pointwise

variable [Scale]

section

variable [Capacity] [Challenge]

/-- The small outer perturbations, also the variables for the final feedback
fixed point around the cylinder release solver (Paper II, A12 and A16).
Here `ip`, `op` are corrections to inner and outer reduced vacuum pressures;
`jet` is an adjustment to the jet target. `marks` corrects the lane
geometry and pressure along each strip, and in the broad case it can
inject a small source into the evolution equations themselves. -/
abbrev Source := Duo Marks × Duo Skt × Duo Skt × Duo Cap.Goal

namespace FastPack

fast_stage Source

end FastPack

namespace Source

abbrev marks (x : Source) := x.1
abbrev ip (x : Source) := x.2.1
abbrev op (x : Source) := x.2.2.1
abbrev jet (x : Source) := x.2.2.2

abbrev rad : ℝ := Real.exp (-1e23)

/-- Admissible source box. -/
structure Good (x : Source) : Prop where
  marks (w : World) : Marks.Good w.width (x.marks w)
  ip : Packet.Fits x.ip rad
  op : Packet.Fits x.op rad
  jet : x.jet ∈ duoSet (fun w => cpowN (-1e23) • Cap.goalBox w)

end Source

/-- Release solver to construct. -/
class Release where
  solve : Source → Duo Scene

namespace Source

variable [AxisymmetricTransport] [Vacuum] [Spool]
variable (x : Source) (s : Duo Scene)

/-- Input for each horizontal solver: common scene, lane-specific scratch. -/
def post (b : Block) (i : Strip) : Post :=
  (s, fun w => x.marks w b i)

/-- Changes in moments from the contributing strips of the block. -/
def rows (w : World) (b : Block) : Mom :=
  ∑ i, if awake b i then Spool.returnMom b i (x.post s b i) w else 0

/-- Specification of release given the outer perturbations. -/
structure Result [SceneRule] [ElasticDrive.Playbook] (x : Source) (s : Duo Scene) : Prop where
  test : SceneRule.test s
  ip : ∀ w, (s w).ipCorr = x.ip w
  op : ∀ w, (s w).opCorr = x.op w
  released : ∀ w, (s w).Released (x.rows s w)
  request : ∃ q : ElasticDrive.Request, q.OK ∧
    ElasticDrive.run q = (fun w => (s w).engine) ∧ (∀ w, (q w).2 = x.jet w)

end Source

/-- **Wall release** (variant of Paper II A12). -/
class Release.Law [AxisymmetricTransport] [Vacuum] [SceneRule] [Spool]
    [ElasticDrive.Playbook] [Release] : Prop where
  rig : RigOn Release.solve {x : Source | x.Good}
  result : ∀ {x : Source}, x.Good → x.Result (Release.solve x)

end

/-! ## Raw pressure mismatch -/

section

open Packet

variable [Vacuum]

/-- In release we make the wall gap zero identically as packets, while as
in the Engine, for the bore mismatch it suffices that it vanishes upon
physical restoration (at dummy phase zero). We record this in raw,
not just reduced, convention. -/
def Scene.raw (s : Scene) := rawK s.engine.mismatch

variable [Challenge] [SceneRule]

/-- Bore cancellation for every admissible scene. -/
class SceneRawLaw : Prop where
  rig : RigOn (fun (s : Duo Scene) w => (s w).raw) {s | SceneRule.test s}
  good : ∀ {s}, SceneRule.test s → ∀ w : World, Good w.width (s w).raw
  eq : ∀ {s}, SceneRule.test s → ∀ w, red (s w).raw = (s w).engine.mismatch
  norm : ∀ {s}, SceneRule.test s → ∀ w, ‖(s w).raw‖ ≤ 1
  play : ∀ {s}, SceneRule.test s → ∀ w, ∀ x ∈ physS.dom,
    x.2 = 0 → playS (s w).raw x = 0

end

/-! ## The admissible source box -/

lemma Scratch.box (w s) : IsBox {x | Scratch.Good w s x} := by
  let b (r) := {f | TrackFit w s f r ∧ TrigonometricField.Silent f}
  have hb {r} (hr : 0 ≤ r) : IsBox (b r) := (TrackFit.box w s hr).inter_closed
    ⟨TrigonometricField.Silent.zero, fun _ _ => TrigonometricField.Silent.add,
     fun _ _ _ hf => TrigonometricField.Silent.smul hf _⟩ TrigonometricField.isClosed_silent
  have byp := hb (r := scratchRadius) (Real.exp_pos _).le
  have bm := hb (r := continuityRadius) (Real.exp_pos _).le
  have bz := hb (r := forceRadius) (Real.exp_pos _).le
  have e : {x | Scratch.Good w s x} = (b scratchRadius ×ˢ b scratchRadius) ×ˢ
      ((b forceRadius ×ˢ (b forceRadius ×ˢ b continuityRadius)) ∩
        {t | w = .narrow → t = 0}) := by
    ext x
    exact ⟨fun h =>
      ⟨⟨⟨h.Y, h.sil_Y⟩, ⟨h.p, h.sil_p⟩⟩,
        ⟨⟨h.fz, h.sil_z⟩, ⟨h.fa, h.sil_a⟩, h.fm, h.sil_m⟩, h.dry⟩,
      fun ⟨⟨y, p⟩, ⟨z, a, m⟩, d⟩ =>
        ⟨y.1, p.1, z.1, a.1, m.1, y.2, p.2, z.2, a.2, m.2, d⟩⟩
  rw [e]
  refine (byp.prod byp).prod ((bz.prod (bz.prod bm)).inter_closed ?_ ?_)
  · exact ⟨fun _ => rfl, by simp +contextual, by simp +contextual⟩
  · rw [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_singleton)

lemma Marks.box (w) : IsBox {x | Marks.Good w x} :=
  IsBox.pi' fun _ => IsBox.pi' fun _ => Scratch.box _ _

variable [Capacity] [Challenge]

lemma Source.box : IsBox {x | Source.Good x} := by
  let p := {f : Duo Skt | Packet.Fits f Source.rad}
  have e : {x | Source.Good x} =
      {m | ∀ w : World, Marks.Good w.width (m w)} ×ˢ (p ×ˢ (p ×ˢ
        duoSet (fun w => cpowN (-1e23) • Cap.goalBox w))) :=
    Set.ext fun _ => ⟨fun h => ⟨h.marks, h.ip, h.op, h.jet⟩,
      fun ⟨m, i, o, j⟩ => ⟨m, i, o, j⟩⟩
  rw [e]
  have hp : IsBox p := Packet.isBox_fits (Real.exp_pos _).le
  exact (IsBox.pi' fun _ => Marks.box _).prod
    (hp.prod (hp.prod (isBox_duoSet fun w => (Cap.goal_box w).scale _)))

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
