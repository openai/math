module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs

/-!
# Phases and fields of a mixed source

Slot = beam × fast-bit. No list ordering conventions. The L-scale
modulation here is **signed** (i.e., already conjugated if applied
to a negative-charge slot).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open ER
open Ep (K)

abbrev Slot := Bool × Bool

structure Polar where
  eye : Bool → Sight
  positive : Bool → Bool
  L : ℝ
  beta : Bool → X 3 → ℝ

def ex (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

namespace Polar

variable (p : Polar)

/-- Charge sign. `true` for the positive slot. -/
def pos (i : Slot) : Bool := i.2 == p.positive i.1

def modPhase (a : Bool) (x : X 4) : ℝ := p.L * p.beta a ((p.eye a).Y x)
def total (x : X 4) : ℝ := p.modPhase false x + p.modPhase true x

def freq (a : Bool) : X 4 → X 4 :=
  grad4 fun x => p.beta a ((p.eye a).Y x)

variable [Epoch] [Cur]

def carrier (i : Slot) (x : X 4) : ℝ :=
  (if p.pos i then K.val else -K.val) * (p.eye i.1).phi x

def phase (s : Finset Slot) (x : X 4) : ℝ :=
  ∑ i ∈ s, (p.carrier i x + if i.2 then p.modPhase i.1 x else 0)

end Polar

abbrev CT := X 4 → Ten ℂ

/-- A mixed field and its force. Only `mid` entries of wave are used,
with metric displacement in unscaled units including the factor K⁻¹
for a single. `force` in same units: negative acceleration coefficient
with all top fields set to zero. All include full oscillations.
-/
structure Burst where
  b : Base
  wave : Finset Slot → CT
  force : CT

def mid (s : Finset Slot) : Prop :=
  s ≠ ∅ ∧ s ≠ Finset.univ

def Polar.strip {ι : Type} (p : Polar) (h : X 4 → ι → ℂ) (x : X 4) : ι → ℂ :=
  ex (-p.total x) • h x

def Burst.stripped [Epoch] [Cur] (u : Burst) (p : Polar) (s : Finset Slot) (x : X 4) :
    Ten ℂ :=
  ex (-p.phase s x) • u.wave s x

/-- Single, stripping the carrier only, K⁻¹ removed. -/
def Burst.face [Epoch] [Cur] (u : Burst) (p : Polar) (i : Slot) (x : X 4) : Ten ℂ :=
  ((K.val : ℂ) * ex (-p.carrier i x)) • u.wave {i} x

def gradY (f : X 3 → ℝ) (y : X 3) : X 3 := fun i => pd i f y

variable [Epoch]

structure Polar.Ok (e d : ℝ) (n : ℋ Base) (p : ℋ Polar) : Prop where
  slow : Ep.l ≤ d
  gap : 100*d ≤ e
  hi : e ≤ Ep.p
  reg : Base.Regular n
  freq : K.Mag e p.L
  eye : ∀ a, Sight.Ok (p.eye a) n
  drift (a : Bool) (x : ℋ (X 4)) (hx : World x) :
    K.g.Drift ⊤ (p.beta a) ((p.eye a).Y x)
      (fun _ => K.val ^ d) (K.val ^ (-d))
  cross (x : ℋ (X 4)) (hx : World x) :
    K.Lo 0 ((tensor n.g x).inv.bil ((p.eye false).cov x) ((p.eye true).cov x))
  self (a : Bool) (x : ℋ (X 4)) (hx : World x) :
    K.Lo 0 ((tensor n.g x).inv.bil (p.freq a x) (p.freq a x))
  across (a : Bool) (x : ℋ (X 4)) (hx : World x) :
    K.Lo 0 ((tensor n.g x).inv.bil (p.freq a x) ((p.eye (!a)).cov x))

structure Burst.Shape (e d : ℝ) (p : ℋ Polar) (u : ℋ Burst) (h : ℝ) : Prop where
  single (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Sym d (-1+h) (u.stripped p {i}) x
  coarse : ∃ c m, c < e ∧ ∀ s, mid s → ∀ x : ℋ (X 4), World x →
    K.Sym c m (u.stripped p s) x
  force : ∃ c m, ∀ x : ℋ (X 4), World x →
    K.Sym c m u.force x

/-- Vanishing jet of one slot along its beam ray through x. -/
def Burst.Mute (p : ℋ Polar) (u : ℋ Burst) (i : Slot) (x : ℋ (X 4)) : Prop :=
  ∀ v : ℋ ℝ, K.Bd (-0.8 * Ep.l) v →
    ∀ w : List (Fin 4),
      K.Negl (pds w (u.wave {i}) ((p.eye i.1).atV x v))

/-- Plot through tiny shifts of the normalized low-frequency covectors.
Their *physical* versions need not be close, as L can vary (particularly
on radial Laurent segments). Slot signs, chart data stay fixed.
-/
structure Polar.Path (m : PlotKind) (p : ℋ (ℝ → Polar)) : Prop where
  same (t : ℋ ℝ) (ht : K.PlotDom m t) :
    Ev ((p t).eye = (p 1).eye ∧ (p t).positive = (p 1).positive)
  freq : K.Plot m (fun t => (p t).L)
  inv : K.Plot m (fun t => (p t).L⁻¹)
  plot (a : Bool) (x : ℋ (X 4)) (hx : World x) :
    K.Plot m (fun t => (p t).freq a x)
  close (a : Bool) (x : ℋ (X 4)) (hx : World x)
      (t : ℋ ℝ) (ht : K.PlotDom m t) :
    K.Fine 0 ((p t).freq a x - (p 1).freq a x)

structure Burst.Path (m : PlotKind) (p : ℋ (ℝ → Polar)) (u : ℋ (ℝ → Burst)) :
    Prop where
  fixed (t : ℋ ℝ) (ht : K.PlotDom m t) : Ev ((u t).b = (u 1).b)
  single (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Plot m (fun t => (u t).stripped (p t) {i} x)

/-- Calibration variation inputs, fixed when varying a frequency
parameter. Face rows **can** differ by slot on an actuator; in this case
we use zero variation. -/
structure Window where
  chart : GFix
  reset : ℝ
  row : Slot → Face
  dRow : Slot → FaceCoef

structure Window.Ok (p : ℋ Polar) (b δ : ℋ Base) (w : ℋ Window) : Prop where
  reset : K.Bd 1.06 w.reset
  clean : Clean b δ w.chart
  row (i : Slot) : Face.Ok (w.row i) b (p.eye i.1)
  dRow (i : Slot) : Face.OkVar (w.row i) (w.dRow i)
  frames : Ev (∀ a, (w.row (a, true)).frame = (w.row (a, false)).frame)
  agree : Ev ((∀ a, w.row (a, true) = w.row (a, false) ∧
                    w.dRow (a, true) = w.dRow (a, false))
             ∨ (δ = 0 ∧ w.chart = 0 ∧ w.reset = 0 ∧ w.dRow = 0))

abbrev Payload := Slot → X 3 → ℂ

/-- Program in signed convention. i.e., value after conjugation
for a negative slot. -/
def Polar.program (p : Polar) (t : Payload) (i : Slot) (y : X 3) : ℂ :=
  if i.2 then ex (p.L * p.beta i.1 y) * t i y else t i y

def turn {R : Type} [Star R] (pos : Bool) (v : R) : R :=
  if pos then v else star v

def Reads (p : ℋ Polar) (d : ℋ FaceCoef) (u : ℋ Burst) (t : ℋ Payload) (i : Slot) :
    Prop :=
  ∀ x : ℋ (X 4), World x → K.Bd (-8) (turn (p.pos i) (faceJet (u.face p i) x) -
    d.eval (p.eye i.1) x (turn (p.pos i) (p.program t i)))

structure Fits (d : ℝ) (p : ℋ Polar) (u v : ℋ Burst) (w : ℋ Window)
    (t : ℋ Payload) : Prop where
  cost (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Sym d 0 (t i) ((p.eye i.1).Y x)
  nominal (i : Slot) : Reads p (w.row i).coef u t i
  variation (i : Slot) : Reads p (w.dRow i) v t i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
