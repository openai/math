module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicMake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Central
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine

/-!
# DAC payload contract

Each installed DAC provides:
* a program for a sequence of scalar payloads, used by delivery epoch modulo the batch;
* an effective linear readout ("token"), closely matched by actual execution on
  the low-cap LF regime.

The token also works at a larger LF radius, and even has good bounds on nonsmooth
payloads. For nominal calibration one can use the payload constantly 1.
All profiles here use socket labels.
See `Fifth.DAC.API` for the fulfillment.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

open Ep (K RefTime)
variable [Epoch]

/-- High width-label caps. -/
def High (d : ℝ) : Prop := Ep.m ≤ d ∧ d + Ep.a ≤ 0.051

/-- Low LF caps (in width units). -/
def Low (v : ℝ) : Prop := 0 ≤ v ∧ v ≤ Ep.m - 5 * Ep.ε

/-- LF regime for token estimates (relatively large ball for Taylor bounds). -/
abbrev SharpLF (v : ℝ) (f : ℋ LF) : Prop :=
  Ep.LFGood (v + Ep.a) 1.008 f

/-- LF regime for the full machine. -/
abbrev FullLF (d : ℝ) (f : ℋ LF) : Prop :=
  Ep.LFGood (d + Ep.a) (Zone.lfcost .dac) f

/-- Payload band condition. -/
def Payload (F : ℋ Scalar) : Prop :=
  ∀ x : ℋ (X 3), K.Sym M 0 F x

/-- Linear response profile of the DAC to payload, at given LF and delivery epoch. -/
abbrev Token := LF → ℤ → Scalar →ₗ[ℂ] Profile

/-- Cut-data programmer for payload synthesis. -/
abbrev Program := (ℤ → Scalar) → Witness

/-- Properties of the linear readout: cost and polarization bounds;
locality on the blur scale; compatibility with plots and, for payloads
with a band condition, even plots with moving frames (at shifts finer
than LF width); LF synchrony; nonzero nominal response in positive helicity. -/
structure GoodToken (s : ℋ Socket) (T : ℋ Token) : Prop where
  fit {v c : ℝ} {f : ℋ LF} (hv : Low v) (hf : SharpLF v f)
      (n : ℋ ℤ) {F : ℋ Scalar} (hF : K.Pays c F) :
    Fit s 0.95 M c (T f n F)
  local_zero {v c : ℝ} {f : ℋ LF} (hv : Low v) (hf : SharpLF v f)
      (n : ℋ ℤ) {F : ℋ Scalar} (hF : K.Pays c F) (x : ℋ (X 3))
      (h : ∀ y : ℋ (X 3), K.Bd (-M) (y - x) → K.Negl (F y)) :
    K.Negl (T f n F x)
  plot {k : PlotKind} {v c : ℝ} {f : ℋ (ℝ → LF)} (hv : Low v)
      (hf : ∀ t : ℋ ℝ, K.PlotDom k t → SharpLF v (f t)) (hfp : Ep.lfView.Plot k f)
      (n : ℋ ℤ) {F : ℋ (ℝ → Scalar)}
      (hF : ∀ t : ℋ ℝ, K.PlotDom k t → K.Pays c (F t))
      (x : ℋ (X 3)) (h : ∀ y : ℋ (X 3), K.Bd (-M) (y - x) → K.Plot k (fun t => F t y)) :
    K.Plot k (fun t => T (f t) n (F t) x)
  translate {v b : ℝ} {f : ℋ (ℝ → LF)} (hv : Low v)
      (hf : ∀ t : ℋ ℝ, K.Bd 0 t → SharpLF v (f t)) (hfp : Ep.lfView.Plot .arc f)
      (n : ℋ ℤ) {F : ℋ (ℝ → Scalar)}
      (hF : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ (X 3), K.Sym M b (F t) x)
      (d : ℋ (X 3)) (hd : K.Fine v d)
      (h : K.Plots .arc (fun t x => F t (x + t • d))) :
    K.Plots .arc (fun t x => T (f t) n (F t) (x + t • d))
  sync {v c : ℝ} {f g : ℋ LF} (hv : Low v) (hf : SharpLF v f) (hg : SharpLF v g)
      (τ : RefTime) (he : τ.Agrees Ep.lfView f g) (n : ℋ ℤ) (hn : τ.has (Ep.mark n))
      {F : ℋ Scalar} (hF : K.Pays c F) :
    K.Similar (T f n F) (T g (n + τ.epochs) F)
  nonzero (n : ℋ ℤ) (x : ℋ (X 3)) (hx : Cv x 0) :
    Ev (1 / 2 ≤ ‖s.pos (T 0 n 1) x‖)

/-- The cut data for payloads `F` are certified, and the output in runs
with these cut data has cap control and (in low-cap regime) matches
the fundamental predicted by the token, to cost `100 * Ep.s`. -/
structure Works (l : ℋ Layout) (s : ℋ Socket) (T : ℋ Token)
    (F : ℋ (ℤ → Scalar)) (w : ℋ Witness) : Prop where
  cert : Cert l w
  caps {d : ℝ} {r : ℋ Run} (hd : High d) (hr : HasSupply l w r) (hf : FullLF d r.lf) :
    TapeOK (d + Ep.a) (-runBudget) (r.give s)
  matches_ {v : ℝ} {r : ℋ Run} (hv : Low v) (hr : HasSupply l w r) (hf : FullLF v r.lf)
      (n : ℋ ℤ) :
    K.TrPays (100 * Ep.s) (r.give s n - fundamental (T r.lf n (F (n % Ep.B))))

/-- A suitable token and programmer for the layout `make r id`. -/
structure Solution (r id : ℋ Addr) (T : ℋ Token) (P : ℋ Program) : Prop where
  good : GoodToken (output id) T
  works (F : ℋ (ℤ → Scalar)) (h : ∀ n : ℋ ℤ, Payload (F n)) :
    Works (make r id) (output id) T F (P F)

/-- A solution family for all installed DACs at once. -/
def Solutions (tp : ℋ (Addr → Addr → Token × Program)) : Prop :=
  ∀ r id : ℋ Addr, Installed (make r id) → Solution r id (tp r id).1 (tp r id).2

@[no_expose] private def chosen : ℋ (Addr → Addr → Token × Program) :=
  @Classical.epsilon (ℋ (Addr → Addr → Token × Program)) _ Solutions

/-- Effective linear readout. -/
@[no_expose] def token : ℋ (Addr → Addr → Token) :=
  fun r id => (chosen r id).1

/-- Prescribe oscillator-cut data (delivery epochs read modulo batch). -/
@[no_expose] def program : ℋ (Addr → Addr → Program) :=
  fun r id => (chosen r id).2

theorem solution_of_exists (h : ∃ tp : ℋ (Addr → Addr → Token × Program), Solutions tp)
    (r id : ℋ Addr) (hi : Installed (make r id)) :
    Solution r id (token r id) (program r id) :=
  Classical.epsilon_spec h r id hi

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
