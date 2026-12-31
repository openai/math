module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Chamber
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
public import OAI.NumberTheory.Langlands.EN.Screen.Keys
public import OAI.NumberTheory.Langlands.PassiveLine
public import OAI.NumberTheory.Langlands.PagesBasic
public import OAI.NumberTheory.Langlands.LabelScale
public import OAI.NumberTheory.Langlands.PieceReading

/-!
# Cabinets: passive alphabet views

`sys` is the grading of the BT screen.
`bank` is the passive analytic cuts, addressed by `Probe`.
`signals` is the page cuts and gate relabelling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Piece

variable {A B : Lab finiteKit}

/-- The piece scored ±1, with the rest zero. -/
def pagePoint (q : Piece A B) : Polarity → BookPoint A
  | .pos => q.reading.point
  | .neg => q.compl.reading.negPoint

end OAI.NumberTheory.Langlands.EN.Piece

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN ArithmeticGeometry.Langlands.Adic

variable [Env] (Ω : Type) [Finite Ω] [Nonempty Ω] (p : ℕ) [Fact p.Prime] (ρ : ℝ)

/-- Geo and chips at passive alphabet, plus screen. -/
structure Cabinet where
  G : Geo finiteKit
  [control : Control G]
  [split : Split G]
  rate (A) : G.rate A = ρ * logCard A
  chip (s : ℝ) : WChip G p .base s
  X : BTProb
  screen : Screen G (.ofFinite Ω) X
  keys : screen.Keys
  solid : screen.Solid

attribute [instance] Cabinet.control Cabinet.split

namespace Cabinet

variable {Ω p ρ} (C : Cabinet Ω p ρ)

/-- Passive grade system. -/
abbrev sys : GradeSys := BTWin.system (0 : C.X)

@[simp] theorem mass : C.sys.mass = 1 := C.X.mass

variable {d : Drift p}

def ray (k : Probe Ω d) (x : d.T.X) : ℝ → State C.G (.ofFinite Ω) :=
  k.ray (C.chip _) x

/-- The probe as seen on screen. -/
def path (k : Probe Ω d) (x : d.T.X) : ℝ → C.X :=
  fun t => C.screen.view (C.ray k x t)

/-- Flag of direction. -/
def flag (k : Probe Ω d) (x : d.T.X) (w : PosReal) : Score2 (C.sys.win w) :=
  rayFlag 0 w (C.path k x)

/-- Passive analytic cuts, smoothed at fraction of window. -/
def bank : Bank C.sys (Probe Ω (p := p)) where
  cut k x w t s := BTWin.clip 0 w (shift (C.path k x (t * w.val)) (w.val / 2 - s * w.val))

/-- Passive marks for page cuts, plus gate action. -/
def signals : Signals Ω C.sys where
  pull e w := C.keys.win ⟨e.symm, trivial⟩ w
  mark z t w r := ∃ a B, ∃ q : Piece (.ofFinite Ω) B,
    z = q.pagePoint a ∧ r = (C.screen.lineFlag a q w).ge t

theorem mark (a) {B} (q : Piece (.ofFinite Ω) B) (t w) :
    C.signals.mark (q.pagePoint a) t w ((C.screen.lineFlag a q w).ge t) :=
  ⟨a, B, q, rfl, rfl⟩

end Cabinet

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-! ## Probe and cabinet API -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN ArithmeticGeometry.Langlands.Adic

section

variable [Env] {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime] {ρ : ℝ}

structure Probe.Straight {d : Drift p} (k : Probe Ω d) {G : Geo finiteKit}
    [Control G] [Split G] (chip : WChip G p .base k.level) (x : d.T.X) : Prop where
  start : k.ray chip x 0 = 0
  speed {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (k.ray chip x t) (k.ray chip x u) = |t-u| * √(G.rate (.ofFinite k.T))
  normal {X : BTProb} {s : Screen G (.ofFinite Ω) X}
    (hs : s.Solid) {t : ℝ} (ht : 0 ≤ t) : s.Normal (k.ray chip x t)

/-- Limit identification at the level of windows. -/
structure Cabinet.Limit (C : Cabinet Ω p ρ)
    {I : Type} (U : UFrame I) (Cs : I → Cabinet Ω p ρ) where
  lim (w) : RankLimit U (fun i => (Cs i).sys.win w) 1 (C.sys.win w)
  surj (w) : Function.Surjective (lim w)
  pref (w a) : lim w (fun i => (Cs i).sys.pref w a) = C.sys.pref w a
  layer {w} (a v) (x : ∀ i, (Cs i).sys.win w) :
    lim v (fun i => (Cs i).sys.layer a v (x i)) = C.sys.layer a v (lim w x)
  pull (e w) (x : ∀ i, (Cs i).sys.win w) :
    lim w (fun i => (Cs i).signals.pull e w (x i)) = C.signals.pull e w (lim w x)
  key {d : Drift p} (k : Probe Ω d) (x w) {t} (ht : 0 ≤ t) (a) :
    lim w (fun i => (Cs i).bank.cut k x w t a) = C.bank.cut k x w t a
  mark {z t w x} (h : C.signals.mark z t w x) :
    ∃ xs, lim w xs = x ∧ ∀ i, (Cs i).signals.mark z t w (xs i)

end

/-- Passive rays are straight, with normal displacement. -/
class ProbeAPI : Prop where
  straight [Env] {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime]
    {d : Drift p} (k : Probe Ω d) {G : Geo finiteKit} [Control G] [Split G]
    (chip : WChip G p .base k.level) (x : d.T.X) :
    k.Straight chip x

/-- Passive cabinets pass to ultralimits. -/
class CabinetAPI : Prop where
  limit [Env] {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime] {ρ : ℝ}
    {I : Type} (U : UFrame I) [U.CI] (Cs : I → Cabinet Ω p ρ) :
    ∃ C, Nonempty (Cabinet.Limit C U Cs)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
