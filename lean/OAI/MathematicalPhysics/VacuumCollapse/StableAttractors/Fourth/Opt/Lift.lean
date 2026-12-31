module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sheaf
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Seal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillEquipment

/-!
# Placement certificate for a straight panel

At points seeing an installed tape, the panel chart locates a
position on that tape via `read`. This file records the transition
estimates sufficient for lifting the ribbon structure of the tape:

* Given `Found` (and the other conditions of `Prepared`), we can
  solve the optical problem, by lifting estimates through the
  aperture. See `AssemblyAPI` and files under `Lift/`.
* In turn, to obtain `Found` it suffices to provide a good axis-match;
  see `Pass`, `PassAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K shutter)
open scoped Accelerate

/-- A ledger at the working scale. We expose a copy with definitionally the
working gauge, to simplify applying this interface and the estimates in it. -/
structure Bill [Epoch] where
  data : Ledger
  agrees : data.g = K.g

abbrev Bill.book [Epoch] (b : Bill) : Ledger :=
  { b.data with
    g := K.g
    paid := b.agrees ▸ b.data.paid
    wide := b.agrees ▸ b.data.wide
    rich := b.agrees ▸ b.data.rich }

namespace Lift

open Warp Sheaf ER Axial Ribbon Set
open Kit (Lens)

variable [Epoch]

def loss [Cur] (R : Region) : ℝ := K.val ^ R.soft

section
variable [Cur]

/-- Physical transverse coordinate, in original angular units. -/
def transverse (p : Panel) (x : X 4) : X 2 :=
  p.χ * (X.tail (X.tail x) - p.mid)

/-- Label mismatch at the level of tape phase coordinates. -/
def phase (ν : ℝ) (ξ : X 4 → X 4) (x : X 4) :=
  ξ x 0 - ν * x 0

variable (R : Region) (p : Panel) (l : Lens)

def read (x : X 4) : X 4 :=
  (R.tapes l).back (R.master (p.host.y x) - (R.roster l).offset)

def hit (x : X 4) : Prop := p.host.y x ∈ R.seen

/-- Portion where we include the physical tape estimate. -/
def focus (x : X 4) : Prop :=
  hit R p x ∧ |read R p l x 0| ≤ 7.2 * (R.roster l).s.r ∧
    ‖xx (read R p l x)‖ ≤ 0.95 * (R.roster l).s.width

def ratio : ℝ := p.Ω * (R.roster l).s.lam

end

section
variable (B : Ledger) (p : ℋ Panel)

open Opt.Frame (b)

/-- Stripe estimates required at the reading points. In particular,
with effective width `b`:

* The phase mismatch is quadratic in `b` and its gradient is order `b`.
* The tape transverse coordinates are of size `b`; positive
  derivatives gain in addition a tape unit.

Here sizes include all symbol costs in `Ink`, `Stroke`. Costs
in `note` are parabolic. We also have a unit-cost bound, and
some low estimates even without the ledger fee. -/
structure Stripe (ti : ℋ (X 2)) (ν : ℋ ℝ) (ξ : ℋ (X 4 → X 4))
    (x : ℋ (X 4)) : Prop where
  width : K.g.Dom (transverse p x) (p.ℓ + ‖xx (ξ x)‖)
  first (i) : K.g.Dom (pd (screen i) ξ x) 1
  ratio : K.Mag 0 ν
  raw : B.Ink 34 600 ξ x (fun _ => 1) 1
  phase : B.Ink 34 620 (phase ν ξ) x (note p x) (b p x ^ 2)
  pd (j) : B.Ink 34 620 (pd j (Lift.phase ν ξ)) x (note p x) (b p x)
  transverse (i) : B.Ink 34 620 (fun z => ξ z (tx i)) x (note p x) (b p x)
  stripe (i) : B.Stroke 34 620 (fun z => ξ z (tx i)) x (note p x) (b p x * ti i)

end

/-- Visibility and placement at a point. -/
structure Spot [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) : Prop where
  visible : p.host.y x ∈ R.visible
  projects : R.projects (p.host.y x)
  smooth : CAt ⊤ R.master (p.host.y x)
  det : (jac R.master (p.host.y x)).det ≠ 0
  dry : ¬hit R p x → x ∈ interior {z | ¬hit R p z}
  foot : hit R p x →
    let w := read R p l x
    let c := R.roster l
    l.Ok ∧ p.ℓ = c.s.ℓ ∧ |x 0| ≤ p.w ∧ w ∈ c.box ∧
    w 3 ∈ Ioo c.s.lo (c.hi - c.s.width) ∧
    R.roster.place R.tapes l w = R.master (p.host.y x)

section
variable (B : Ledger) (R : Region) (p : ℋ Panel) (l : ℋ Lens)

/-- Placement certificate. One assigned tape controls every hit. -/
structure Found : Prop where
  host : Ev (p.host.g = R.host)
  act : Ev (p.act.g = R.actual)
  room : Ev (∀ x ∈ p.dom, Spot R p l x)
  master (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    K.g.Sym ⊤ (jac R.master) (p.host.y x) (fun _ => 1) 1 ∧
    K.g.Sym ⊤ (fun y => (jac R.master y).inv) (p.host.y x) (fun _ => 1) 1
  patch (x : ℋ (X 4)) : Ev (x ∈ p.dom) → Ev (focus R p l x) →
    let s : ℋ Span := (R.roster l).s
    let t : ℋ ℝ := read R p l x 3
    K.g.Dom (s.d t) (p.d x) ∧ K.g.Dom (p.d x) (s.d t) ∧
    Stripe B p (s.ti t) (ratio R p l) (read R p l) x

end

section
variable (B : Ledger) (R : Region)

/-- Rate used in the shifted panel/frame input. -/
abbrev rate : ℋ ℝ := B.loss .sharp 990

/-- Price margins. -/
structure Fees : Prop where
  tape : K.g.Dom R.reed.R (B.loss .sharp 0)
  profile : K.g.Dom profileCap (B.loss .sharp 0)
  moderate (tier i) : K.Modt (B.loss tier i)
  large (tier i) : Ev (1 ≤ B.loss tier i) ∧ ¬K.Bd 0 (B.loss tier i)
  budget : K.g.Dom (B.loss .sharp 1200 ^ (10^50 : ℝ)) (loss R)
  loss_ge : Ev (1 ≤ loss R)

end

/-- Waist close encounter, in a real crossing. -/
def close [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) : Prop :=
  focus R p l x ∧
  ‖xx (read R p l x)‖ < p.ℓ ^ (0.995 : ℝ) ∧
  |read R p l x 3| < shutter ^ 20

/-- Region flagged for possible strong transverse force on the shifted panel. -/
def strong [Cur] (R : Region) (p : Panel) (l : Lens) (F : Move) : Set (X 4) :=
  {x | x ∈ p.target ∧ |x 0| ≤ p.w ∧ close R p l (F.shift x)}

end Lift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
