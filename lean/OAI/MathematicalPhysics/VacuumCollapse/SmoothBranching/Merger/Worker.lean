module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RepairResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchIFacts

/-!
# Rowwise expansion requests and stability

Some applications need the passage of one *individual* late launch
to be reproducible as a limit under subsequent perturbations of that
launch. To this end:

* we arrange deterministic production of auxiliary E fields and of
  (in case A) the horizons;
* rather than needing a canonical passage, we arrange nonempty choices
  with a lower semicontinuity property as regards the fold data.

The workers are fixed before receiving any actual chamber-I solution.
Continuity guarantees are only on a set of good requests, later secured
by the full comparison argument. For sequences of launches, the guarantees
are eventually true. In the continuity arguments instead the sequence
index labels perturbations of **one** launch.

The providers also guarantee the `ETracks`, `ESuccess`, passage
geometry etc. for the actual sequences of launches arising from the
construction.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

class ModelOK [Closed.Helpers] [BaseStation] [ECore] [SceneData] [SceneRadius] : Prop where
  eq : Closed.Helpers.model = SceneData.model

structure ERequest where
  n : ℕ
  lambda : ℝ
  i : V 4 → Mat 4 4
  c : ℝ → ℝ

class EWorker where
  solve : ERequest → V 4 → Mat 4 4
  good : ERequest → Prop
  o : ℝ
  o_pos : 0 < o
  gate : RadGraph
  width : ℝ

def EWorker.phys [EWorker] (r : ERequest) : V 4 → Mat 4 4 :=
  expanding r.c (solve r)

section Continuity

variable [Target] [IZone]

structure EVary (s : ℕ → ERequest) (r : ERequest) : Prop where
  index : ∀ᶠ j in atTop, (s j).n = r.n
  lambda : Tendsto (fun j => (s j).lambda) atTop (𝓝 r.lambda)
  i {p : V 4} : -IZone.a < p 0 → rad (sp p) < 0.1302 →
    TendsCAt (reserve Target.r) atTop (fun j => (s j).i) r.i p
  c (t : ℝ) : TendsCAt (reserve Target.r) atTop (fun j => (s j).c) r.c t

open EWorker in
class EWorkerOK [EWorker] : Prop where
  continuous {s : ℕ → ERequest} {r} :
    good r → (∀ j, good (s j)) → EVary s r →
    ∀ p, TendsCAt (order Target.r) atTop (fun j => solve (s j)) (solve r) p

class AWorker where
  h : ERequest → Graph.Horizon
  good : ERequest → Prop
  allows : ERequest → Repair.FoldValue → Prop

structure HVaries (s : ℕ → Graph.Horizon) (r : Graph.Horizon) : Prop where
  tends {x : V 3} : rad x = 1 →
    TendsCAt (Target.r + 9990 : ℕ) atTop
      (fun j y => (s j).r (0, angle y)) (fun y => r.r (0, angle y)) x

open AWorker in
class AWorkerOK [EWorker] [AWorker] : Prop where
  e_good {r} : good r → EWorker.good r
  nonempty {r} : good r → ∃ f, allows r f
  continuous {s : ℕ → ERequest} {r} :
    good r → (∀ j, good (s j)) → EVary s r →
    HVaries (fun j => h (s j)) (h r)
  lower {s : ℕ → ERequest} {r} :
    good r → (∀ j, good (s j)) → EVary s r →
    ∀ {f}, allows r f →
    ∃ fj : ℕ → Repair.FoldValue, (∀ j, allows (s j) (fj j)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Repair.DataBall (Target.r + 10000 + 20) ((fj j).fold - f.fold) ε

end Continuity

variable [Run] [IField]

def request (n : ℕ) : ERequest :=
  ⟨n, Run.lambda n, IField.i n, IField.c n⟩

class EReady [EWorker] : Prop where
  often : ∀ᶠ n in atTop, EWorker.good (request n)

class AReady [AWorker] : Prop where
  often : ∀ᶠ n in atTop, AWorker.good (request n)

@[instance_reducible] def field [EWorker] : EField where
  e n := EWorker.solve (request n)
  o := EWorker.o
  o_pos := EWorker.o_pos
  gate := EWorker.gate
  width := EWorker.width

class Choices where
  val : ℕ → Repair.FoldValue

variable [AWorker]

class Allowed [Choices] : Prop where
  often : ∀ᶠ n in atTop, AWorker.allows (request n) (Choices.val n)

@[instance_reducible] def passage [Choices] : Closed.Passage where
  h n := AWorker.h (request n)
  repaired n := (Choices.val n).repaired
  fold n := (Choices.val n).fold

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Worker] attribute [instance] SmoothBranching.Merger.field SmoothBranching.Merger.passage

@[instance_reducible] def defaults : Choices where
  val n := Classical.epsilon (AWorker.allows (request n))

open scoped Assembly.Target in
theorem defaults_ok [IZone] [EWorker] [AWorkerOK] [AReady] :
    @Allowed _ _ _ defaults := by
  let := defaults
  constructor
  exact AReady.often.mono fun _ h => Classical.epsilon_spec (AWorkerOK.nonempty h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.DefaultChoices] attribute [instance] SmoothBranching.Merger.defaults SmoothBranching.Merger.defaults_ok

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
