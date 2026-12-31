module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.WaveDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe

/-!
# Local residual estimates: data for pointwise tests

ESlow.2–4. The low data on the regular part should have ordinary bounds
and compact margins; we want free shifts a little beyond the derivative
order of alignment. Test on the chord alone (for the regular fields) or
at the event alone (actual).

Closely related to Second.Source:

* `Desk`: working at a *fixed choice* of slots and settings, but able
  to compare different input metrics. Input field `g`: packed metric,
  function of aligned variables, but still in Eulerian components.
* `Cribs`: assumptions on background metric, slots and settings for
  the local estimates. (`Cradle` for assumptions on the test shell;
  think of housing the incoming cusp.)
* `DeskAPI`: general analytic toolkit (e.g. quadratic estimate).
* `LocalAPI`: precise local results and their interpretation on the shell,
  via DeskAPI and via cusp estimates from Second.Source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Accelerate

open ER Cyl

/-- Workstation for local operator, axis data, and cusp in the source chart. -/
structure Desk (c : Source.Config) where
  f : Frozen
  slots : ℝ → Source.Slots c

namespace Desk

variable {c : Source.Config} (D : Desk c)

def pose (t : ℝ) := (D.slots t).pose

/-- Chart aligned → Eulerian (`psi` inverse). -/
def phi := Source.chart D.pose
def psi := Source.unchart D.pose

variable (g : TenF)

/-- Geometrical pullback (components now in the aligned chart). -/
def geom : GField := pullMetric D.phi (tensor (g ∘ D.psi))

/-- Local reduced operator residual, in acceleration form. -/
def F : TenF := D.f.F (g ∘ D.psi) ∘ D.phi

/-- Local linearization, still in the fixed chart. -/
def linF (u : TenF) : TenF :=
  D.f.linF (g ∘ D.psi) (u ∘ D.psi) ∘ D.phi

/-- Wave operator on the gauge constraint (also fixed settings). -/
def cF (u : VecF) : VecF :=
  D.f.cF (g ∘ D.psi) (u ∘ D.psi) ∘ D.phi

/-- Wave coefficients for `linF` in aligned coordinates. -/
def eWave := (D.f.eWave (g ∘ D.psi)).align D.phi

/-- Wave coefficients for `cF` in aligned coordinates. -/
def cWave := (D.f.cWave (g ∘ D.psi)).align D.phi

def eAxis (t : ℝ) := D.eWave g (X.cons t focus)
def cAxis (t : ℝ) := D.cWave g (X.cons t focus)

/-- Cutoff cusp with scale amplitude 1, using metric values on the axis.
`φ` a single profile repeated at period `L`. -/
def cusp (b : Rates) (L : ℝ) (φ : Source.Profile) : TenF :=
  fun x ↦ Source.cusp (g (X.cons (x 0) focus)) (D.slots (x 0)) b L (fun _ ↦ φ) (x 0) (X.tail x)

/-- Frozen settings data at the corresponding Eulerian event. -/
def data := D.f.data ∘ D.phi

/-- Full slot equations with z=−dt at the source event.
With regularity and margins, gives the Conductor law at unit amplitude. -/
structure ExactAt (b : Rates) (t : ℝ) : Prop where
  slots : HasDerivAt D.slots
    (Source.velocity D.f (g ∘ D.psi) b t (D.slots t)) t
  scale : Raw.z (D.f.a ((D.pose t).event t)) = -dtCov

end Desk

/-- Unit-size regular estimates with l free shifts in the second slot.
`tame` requires ordinary bounds on the values of these derivatives. -/
structure Supplied {P ι E α F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Gauge) (l : ℕ) (u : ℋ (P → E → F)) (p : ℋ P) (x : ℋ E)
    (pc : ℋ (ι → ℝ)) (R : ℋ ℝ) (M : Mask ι) : Prop where
  sym (w : List α) (_ : w.length ≤ l) :
    G.Sym ⊤ (fun z : P × E ↦ pds w (u z.1) z.2)
      (p, x) (Sum.elim pc (fun _ ↦ R)) 1 M.left
  tame (w : List α) (_ : w.length ≤ l) :
    ordinary.Dom (pds w (u p) x) 1

namespace Shell

variable {n : ℕ} (T : Shell n)

/-- Test shell assumptions: depth small (`cold`, i.e., even with gauge
loss), bounds through ⊤, and comoving costs between R and R divided
by frame stretches `sVec` (up to gauge losses). -/
structure Cradle : Prop extends T.Ok where
  high : T.k = ⊤
  cold : ¬ T.Warm
  cap (i : Fin 4) : T.G.Dom (sVec T.b T.d i * T.cap i) T.R

/-- Angular comoving label also bounded below in gauge. So in message
estimates here with the support conditions below, each relevant pulse
has its own depth comparable with the test depth. -/
def Lit : Prop :=
  T.G.Dom (1 : ℋ ℝ) ‖X.tail (X.tail T.x)‖

open Filter Topology

/-- Regular background for local tests.

* At each point on the chord: free shifts through N+4 for slots and
  packed metric B, through 1 for data on settings.
* Compact margins on pose and metric.
* Slots exact as a joint germ — so we can differentiate guarantees
  (e.g. cusp cancellation) with parameters as well. -/
structure Cribs (D : ℋ (X n → Desk T.c)) (B : ℋ (X n → TenF)) : Prop where
  slots : Supplied T.G (T.c.N + 4) (fun p ↦ (D p).slots) T.p (T.x 0) T.pc T.R T.M
  fields (y : ℋ (X 4)) (_ : T.On y) :
    Supplied T.G (T.c.N + 4) B T.p y T.pc T.R T.M
  data (y : ℋ (X 4)) (_ : T.On y) :
    Supplied T.G 1 (fun p ↦ (D p).data) T.p y T.pc T.R T.M
  pose : ordinary.Safe {z | Source.Pose.Valid z} ((D T.p).pose (T.x 0))
  temporal (y : ℋ (X 4)) (_ : T.On y) :
    ordinary.Safe {g | Temporal (unpack g)} (B T.p y)
  germ : Ev (∀ᶠ z : X n × ℝ in 𝓝 (T.p, T.x 0),
    (D z.1).ExactAt (B z.1) T.b z.2)

/-- Profile tests (not to be confused with the slot law `Conductor.Plays`):
regular bounds; support range and period common near our parameter. -/
structure Plays (L : ℋ ℝ) (φ : ℋ (X n → Source.Profile)) : Prop where
  range : ∃ A : ℋ (Set (X 3)), Source.StageScale T.G T.c T.b L A ∧
    Ev (∀ᶠ q in 𝓝 T.p, tsupport (φ q) ⊆ A)
  sym (x : ℋ (X 3)) :
    T.G.Sym ⊤ (Function.uncurry φ) (T.p, x)
      (Sum.elim T.pc (fun _ ↦ T.R)) 1 T.M.left

/-- Estimate on aligned field, measured after composition to comoving. -/
def At {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (u : ℋ (X n → X 4 → E)) (s : ℋ ℝ) : Prop :=
  T.G.Sym k (fun z : X n × X 4 ↦ u z.1 (T.map z.2)) (T.p, T.x) T.costs s T.M.left

/-- With shifts in aligned spacetime derivatives through two. -/
structure Shifts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (u : ℋ (X n → X 4 → E)) (s : ℋ ℝ) : Prop where
  uc : UCAt (k+2) (Function.uncurry u) (T.p, T.y)
  bound (w : List (Fin 4)) (_ : w.length ≤ 2) :
    T.At k (fun p ↦ pds w (u p)) s

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
