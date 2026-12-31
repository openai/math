module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvarianceStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deck
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ResponseSwitch

open PacketExpression LocalizedVorticity SDK

/-- Finite-dimensional input parameters. -/
structure Budget where
  pages : ℝ
  /-- Vox and post tolerance. -/
  δ : ℝ
  /-- Output tolerance for leading gains and anchors. -/
  ε : ℝ
  /-- Intentional scale on static. -/
  static : ℝ
  /-- Intentional scale on controller. -/
  ctrl : ℝ
  /-- Intentional scale on actuator matrix. -/
  launch : ℝ

variable {m : Dim} {p : Phase}

def gainOK (m : Dim) (a : ℝ) : Prop :=
  a ∈ Set.Icc (2 ^ m.K : ℝ)⁻¹ (2 ^ m.K : ℝ)

/-- Sufficient budgets. `ctrlY`, `ctrlU` and `launch` include
amplification from means to sums. -/
structure Ready (m : Dim) (B : Budget) : Prop where
  digits : 10 ^ 4 * (m.d + 1) ≤ m.K
  pages {p : Phase} (b : m.Book p) : (Fintype.card b.Page : ℝ) ≤ B.pages
  pos : 0 < B.δ
  small : B.ε ≤ 1 / 1000
  room : 10 ^ 200 * m.K * B.δ ≤ B.ε
  tail : m.tail ≤ B.ε / 2
  static : gainOK m B.static
  ctrlY : gainOK m (B.ctrl * m.y)
  ctrlU : gainOK m (B.ctrl * m.u)
  launch : gainOK m (B.launch * m.u)

/-- Pages whose post-script gains are included in console calibration. -/
def Dim.Terminal (m : Dim) : Phase → Type
  | .late => Fin 3 × m.J
  | .early => m.Z

/-- Candidate voxel and final public gains. -/
structure Wind (f : Frame m) (p : Phase) extends Vox (f.ctx p) where
  post : m.Terminal p → ℂ

variable {f : Frame m} {B : Budget}

namespace Wind

/-- Admissible even with fallible bits up to tolerance δ. -/
structure Safe (B : Budget) (w : Wind f p) (σ : m.Setting p) : Prop where
  close : w.toVox.Close B.δ
  plus : ‖w.bit (f.plus p) () - 1‖ ≤ B.δ
  bits (b : m.Book p) (j : b.Page) : ‖w.bit (f.priv p b) j - sign (b.bit σ j)‖ ≤ B.δ
  post i : ‖w.post i - 1‖ ≤ B.δ

/-- Public parameters agreement. -/
structure Same (w w' : Wind f p) : Prop where
  air : w.toAir = w'.toAir
  plus : w.bit (f.plus p) () = w'.bit (f.plus p) ()
  post : w.post = w'.post

/-- Agreement of private multiplier data for one book
(no condition on any other book). -/
def Twin (w w' : Wind f p) (b : m.Book p) :=
  w.multi (f.priv p b) = w'.multi (f.priv p b)

/-- Voxels for every setting, with common public parameters and
sheet locality of the private multipliers. -/
structure Ensemble (B : Budget) (w : m.Setting p → Wind f p) : Prop where
  safe σ : (w σ).Safe B σ
  same σ σ' : (w σ).Same (w σ')
  twin σ σ' (b : m.Book p) :
    σ b.sheet = σ' b.sheet → (w σ).Twin (w σ') b

end Wind

/-- Public readouts: menu, targets and public gains.
The two gains are for the late phase; harmless in the early phase. -/
structure Public (m : Dim) (p : Phase) where
  table : m.Entry p → m.Menu → ℂ
  target : m.Row p → m.Menu → ℂ
  dr : m.Y → ℂ
  dv : m.U → ℂ

/-- Readouts including private coefficient and knob arrays. -/
structure Bill (m : Dim) (p : Phase) extends Public m p where
  lit : m.Entry p → ℂ
  knob : m.Row p → ℂ

namespace Bill

/-- Sharp coefficient, anchor, and gain estimates. -/
structure Bounds (B : Budget) (q : Bill m p) : Prop where
  table e j : ‖q.table e j‖ ≤ 4
  target r j : ‖q.target r j‖ ≤ 2
  dr i : ‖q.dr i - 1‖ ≤ B.ε
  dv i : ‖q.dv i - 1‖ ≤ B.ε
  lit e : ‖q.lit e‖ ≤ 10 ^ 8
  knob r : ‖q.knob r‖ ≤ 4
  anchor c : |c| ≤ 1 → ∀ e, ‖q.table e (m.anchor c) - c‖ ≤ B.ε

/-- Conditions for the Deck comparison on a bill.
Satisfied for instance on real-test families. -/
structure RealBits (q : Bill m p) : Prop where
  target r j : (q.target r j).im = 0
  knob r : (q.knob r).im = 0

end Bill

structure TestWind (mode : Mode) (w : ℂ → Wind f p) : Prop
    extends vox : TestVox mode (fun z => (w z).toVox) where
  post i : Test mode (fun z => (w z).post i)

structure TestPublic (mode : Mode) (q : ℂ → Public m p) : Prop where
  table e j : Test mode (fun z => (q z).table e j)
  target r j : Test mode (fun z => (q z).target r j)
  dr i : Test mode (fun z => (q z).dr i)
  dv i : Test mode (fun z => (q z).dv i)

structure TestBill (mode : Mode) (q : ℂ → Bill m p) : Prop
    extends pub : TestPublic mode (fun z => (q z).toPublic) where
  lit e : Test mode (fun z => (q z).lit e)
  knob r : Test mode (fun z => (q z).knob r)

lemma TestBill.realBits {q : ℂ → Bill m p} (h : TestBill .real q) {z} (hz : z ∈ disk) :
    (q z).RealBits :=
  ⟨fun r j => h.target r j z hz, fun r => h.knob r z hz⟩

/-- Calibration properties for bill functions in either phase. -/
structure Calibrated (B : Budget) (q : Wind f p → Bill m p) : Prop where
  bounds {w : Wind f p} {σ} : w.Safe B σ → (q w).Bounds B
  same {w w' : Wind f p} : w.Same w' → (q w).toPublic = (q w').toPublic
  twin {w w' : Wind f p} : w.Same w' → (∀ b, w.Twin w' b) → q w = q w'
  test {mode : Mode} {w : ℂ → Wind f p} : TestWind mode w →
    (∀ z ∈ disk, ∃ σ, (w z).Safe B σ) →
    TestBill mode (fun z => q (w z))
  deck {w : m.Setting p → Wind f p} : Wind.Ensemble B w → (∀ σ, (q (w σ)).RealBits) →
    ∀ σ₀, Deck (fun e j => (q (w σ₀)).table e j |>.re)
      (fun r j => (q (w σ₀)).target r j |>.re)
      (fun σ e => (q (w σ)).lit e |>.re)
      (fun σ r => (q (w σ)).knob r |>.re)

/-! ### Script wiring -/

def InCost (B : Budget) {A} (e : Expr (f.ctx p) A) : Prop :=
  e.Fits B.pages ∧ e.cost ≤ m.K

def OutCost (B : Budget) {A} (e : Expr (f.ctx p) A) : Prop :=
  e.Fits B.pages ∧ e.cost ≤ (m.K : ℝ) ^ 200

/-- Early expressions and bill. -/
structure Early (f : Frame m) where
  z : Expr (f.ctx .early) f.Z
  bill : Wind f .early → Bill m .early

structure Early.Spec (B : Budget) (a : Expr (f.ctx .early) f.U) (o : Early f) : Prop where
  cost : OutCost B o.z
  calibrated : Calibrated B o.bill
  launch {w : Wind f .early} {σ} : w.Safe B σ → ∀ s (i : m.Z),
    w.post i * o.z.eval w.toVox s i =
      B.launch * (∑ j : m.U, (o.bill w).lit (.matrix i j) * a.eval w.toVox s j) +
      2 * (o.bill w).lit (.bias i)

/-- Late script inputs. Queue tape oldest Y entry not needed here. -/
structure Tape (f : Frame m) where
  r : Expr (f.ctx .late) f.Y
  qy : Fin m.d → Expr (f.ctx .late) f.Y
  qu : m.Lag → Expr (f.ctx .late) f.U

structure Tape.Cost (B : Budget) (a : Tape f) : Prop where
  r : InCost B a.r
  qy t : InCost B (a.qy t)
  qu t : InCost B (a.qu t)

/-- Y inputs of the controller: current readings followed by queue. -/
def Tape.ry (a : Tape f) (y : Expr (f.ctx .late) f.Y) :
    m.Lag → Expr (f.ctx .late) f.Y :=
  Fin.cons y a.qy

/-- Late expressions and bill.
`y` and `u` can also be sent to queue outputs,
which may have additional final gains.
`v` has no post gain included in the coefficients.
`e` has post gain included. -/
structure Late (f : Frame m) where
  y : Expr (f.ctx .late) f.Y
  u : Expr (f.ctx .late) f.U
  v : Expr (f.ctx .late) f.U
  e : Fin 3 → Expr (f.ctx .late) f.J
  bill : Wind f .late → Bill m .late

namespace Late

structure Eval (B : Budget) (a : Tape f) (o : Late f)
    (w : Wind f .late) (s : Value f.signals) : Prop where
  read (i : m.Y) :
    o.y.eval w.toVox s i = (1 / 100) * (o.bill w).dr i * a.r.eval w.toVox s i +
      ∑ c : Fin 3, (o.bill w).lit (.tune c i)
  controller (i : m.U) :
    o.u.eval w.toVox s i = B.ctrl *
      ((∑ t : m.Lag, ∑ j : m.Y, (o.bill w).lit (.ctrlY t i j) * (a.ry o.y t).eval w.toVox s j) +
       (∑ t : m.Lag, ∑ j : m.U, (o.bill w).lit (.ctrlU t i j) * (a.qu t).eval w.toVox s j))
  actuator (i : m.U) :
    o.v.eval w.toVox s i = (o.bill w).dv i * o.u.eval w.toVox s i +
      B.static * (o.bill w).lit (.static i)
  emitter (c : Fin 3) (i : m.J) :
    w.post (c, i) * (o.e c).eval w.toVox s i = (o.bill w).lit (.emit c i)

structure Spec (B : Budget) (a : Tape f) (o : Late f) : Prop where
  cost_y : OutCost B o.y
  cost_u : OutCost B o.u
  cost_v : OutCost B o.v
  cost_e c : OutCost B (o.e c)
  calibrated : Calibrated B o.bill
  eval {w : Wind f .late} {σ} : w.Safe B σ → ∀ s, o.Eval B a w s

end Late

/-- Compile either console once given input expressions.
This chooses no menu settings. -/
class Synthesis : Prop where
  early {m : Dim} {B : Budget} (r : Ready m B) {f : Frame m}
      {a : Expr (f.ctx .early) f.U} (ha : InCost B a) :
      ∃ o : Early f, o.Spec B a
  late {m : Dim} {B : Budget} (r : Ready m B) {f : Frame m}
      {a : Tape f} (ha : a.Cost B) : ∃ o : Late f, o.Spec B a

end StableCascade.ResponseSwitch

/-!
## Console reservation (Paper IV GS)

Budgets common to both chambers. Actual depth, width and replication
are set externally (`MemoryGeometry`). One-bit-per-page packing is fine:
there is room even with the small power replication. We reserve
both enough redundancy for GS replay-preserving programming
and enough digit depth for arbitrary precision.
-/

namespace StableCascade

open Analysis.AsymptoticField

namespace MemoryGeometry.Root

/-- Console budget at either forge. -/
abbrev consoleBudget (x : Root) (E : ℝ) : ResponseSwitch.Budget where
  pages := x.D .ord
  δ := E ^ (-0.012 : ℝ)
  ε := E ^ (-0.011 : ℝ)
  static := x.power (-(@Expo.visc x.p * x.p.B 936 / 2))
  ctrl := x.high 939
  launch := x.big 910

structure ConsoleOK (x : Root) (d : Dim) : Prop where
  minus : ResponseSwitch.Ready d.toDim (x.consoleBudget x.Em)
  main : ResponseSwitch.Ready d.toDim (x.consoleBudget x.Eo)
  slack : x.V ≤ (1.001 : ℝ) ^ d.K
  pages {p : ResponseSwitch.Phase} (b : d.Book p) : Fintype.card b.Page ≤ x.D .spec
  books (p : ResponseSwitch.Phase) : Fintype.card (d.Book p) ≤ x.e 289

end MemoryGeometry.Root

namespace ResponseSwitch

class Stocked [Scale] [Params] [Width] : Prop where
  ok : Ev i, (MemoryGeometry.Root.system i).ConsoleOK (Width.table i)
  tail : Rapid fun i => (Width.panel i).tail
  feasible p : (bank p Width.panel).Feasible (0.004 * Expo.visc) (0.004 * Expo.visc)

end ResponseSwitch
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
