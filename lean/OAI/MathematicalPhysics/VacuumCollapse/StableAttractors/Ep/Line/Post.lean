module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Cast

-- internal

/-!
# Post: long-flight propagation of a packet

Launch at an allowed time (early or actuator) with a packet profile in
normalized branch coordinates. This produces:

* the propagated profile at later launch times (`step`);
* mail, i.e. an acceleration profile on the designated slot (`post`);
* a long wave from launch to slot (`swell`).

Everything is for the branch at **negative** longitudinal frequency.
Variables in branch coordinates are normalized by removing
`d ^ (m - 1/2)`, the displacement weight times the nominal cost of
the half-order read operation.

An additional interface uses the nominal beam associated to the packet,
including reading its branch profile at the early launch epoch.
We formulate a prescription for launching it, with physical correction
consisting of the high reset and a frame term. Linearizing the associated
mail will give the engine prescription.

API: `PostKit`; see `PostAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false

public section
noncomputable section

open Packet Fifth ER
open scoped Matrix.Norms.Elementwise

@[expose] section

abbrev Bundle := BIndex → ℂ
abbrev Script := X 3 → Bundle

/-- Physical component. -/
def phy (f : Script) : CMsg := fun x k => f x (BIndex.y k)

/-- Constraint component. -/
def test (f : Script) : X 3 → Fin 4 → ℂ := fun x k => f x (BIndex.c k)

/-- Physical insertion. -/
def fill (f : CMsg) : Script := fun x => BIndex.build 0 (f x) 0

end

/-- Mail. Includes depth weight `d^(m-1)`. Eulerian components; comoving argument. -/
def post [Epoch] : ℋ (BID → ℝ → LF → Script → CLight) := /-impl-/
  open Flight in fun i t l f => blink (birth i) l (journey i t l f)

/-- Long wave (with slot cutoff). Also tapered before launch.
Eulerian components, comoving argument. -/
def swell [Epoch] : ℋ (BID → ℝ → LF → Script → CLight) := /-impl-/
  open Flight in fun i t l f => sailWave (birth i) t l (journey i t l f)

/-- Propagation of launch data. -/
def step [Epoch] : ℋ (BID → ℝ → LF → Script → ℝ → Script) := /-impl-/
  open Flight in fun i t l f u => berth u (journey i t l f)

/-- Nominal beam’s early data. -/
def home [Epoch] : ℋ (BID → Script) := /-impl-/
  open Flight in fun i => berth (birth i).early (record (birth i) 0 (baseBeam i))

variable [Epoch]

@[expose] section

/-- Power of depth multiplying the branch data. -/
def index : ℝ := Source.m rates - 0.5

/-- From absolute slice phase coordinates to centered. -/
def center (z : PS.Z3) : PS.Z3 := (z.1 - Cyl.focus, z.2)

/-- And inclusion into spacetime slice at time zero. -/
def rootZ (z : PS.Z3) : PS.Z4 := (X.cons 0 (center z).1, z.2)

/-- Action of a frame in absolute slice coordinates. -/
def frame (F : FVec) (z : PS.Z3) : Matrix (Fin 2) (Fin 2) ℂ :=
  F.lo 0 (center z)

section
variable [Cur]

/-- Physical correction symbol (ordinary left symbol, on the early slice):
order-one back action with the low reset replaced by a frame parameter.
Thus no need for a separate bias input. -/
def cue (j : ℤ) (l : LF) (F : FVec) (z : PS.Z3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let G := printGlass false 0 0
  let W := printChange j l
  pScope.back G W 1 (rootZ z) - frame (FVec.back G W 0) z + frame F z

/-- Early launch data for a perturbed flight. -/
def ticket (i : BID) (l : LF) (F : FVec) : Script :=
  let b := birth i
  home i + fill (cpOp b b.early (cue i.1 l F) (phy (home i)))

/-- Corresponding mail. -/
def stamp (i : BID) (l : LF) (F : FVec) : CLight :=
  post i (birth i).early l (ticket i l F)

/-- From comoving profile to Eulerian real field. -/
def arrive (i : BID) (f : CLight) : TenF :=
  fun x => realPair (f ((birth i).uncom (chartInv x)))

/-- Remove acceleration depth weight. -/
def bill (i : BID) (y : X 4) : ℝ :=
  (birth i).d (y 0) ^ (1 - Source.m rates)

/-- Centered chart at launch time t. -/
def atTime (t : ℝ) (x : X 4) : X 4 :=
  chart (x + axisEvent t)

/-- In absolute slice coordinates, the lift symbol from that chart. -/
def put (t : ℝ) (l : LF) (z : PS.Z3) : Matrix IdS BIndex ℂ :=
  pScope.lift ((glass l).move (axisEvent t)) 1 (rootZ z)

/-- And velocity symbol. -/
def fly (t : ℝ) (l : LF) (z : PS.Z3) : Matrix IdS IdS ℂ :=
  pScope.vel ((glass l).move (axisEvent t)) 1 (rootZ z)

def slicePt (i : BID) (t : ℝ) (y : X 3) : X 4 :=
  X.cons 0 ((birth i).pos t y - Cyl.focus)

/-- Allowed launch times. -/
def times (b : Birth) : Set ℝ :=
  Set.Icc b.early (b.early + 0.1 * slotLag)

/-- Slot interval. -/
def window (b : Birth) : Set ℝ :=
  Set.Icc b.slot (b.slot + 1)

end

/-! ## Conditions and estimates -/

def Start (i : ℋ BID) (t : ℋ ℝ) : Prop := Ev (t ∈ times (birth i))

/-- Admissible launch datum, with a generous ceiling. -/
abbrev Initial (i : ℋ BID) (f : ℋ Script) :=
  Packed (birth i).parcel f (K.val ^ (1e8 : ℝ))

/-- Value bound on initial-data box. -/
def Margin (i : ℋ BID) {E : Type} [Norm E] (r : ℝ) (f : ℋ (X 3 → E)) : Prop :=
  ∀ y : ℋ (X 3), Ev (y ∈ (birth i).parcel.box) → K.Bd r (f y)

/-- Local low input along the flight, with growth `r`. -/
def RangeLF (i : ℋ BID) (r : ℝ) (l : ℋ LF) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ seg (birth i)) →
    ∀ x : ℋ (X 4), AxisBox t x → K.Sym z r l (chart x)

abbrev Quiet (i : ℋ BID) (l : ℋ LF) := RangeLF i (-100*p) l

def LFPlots (i : ℋ BID) (l : ℋ (ℝ → LF)) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ seg (birth i)) → ∀ x : ℋ (X 4), AxisBox t x →
    K.Plot .arc (fun s => l s (chart x))

def LFEcho (i : ℋ BID) (j : ℋ ℤ) (l l' : ℋ LF) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ seg (birth i)) → ∀ x : ℋ (X 4), AxisBox t x →
    K.Negl (l (chart x) - l' (chart x + X.cons (mark j) 0))

abbrev Mail (i : ℋ BID) (r : ℝ) (f : ℋ CLight) :=
  CPAt (birth i) (Source.m rates - 1) (fun _ => K.val ^ r) f

/-- Cost bound for mail, at value level. -/
def Charge (i : ℋ BID) (r : ℝ) (f : ℋ CLight) : Prop :=
  ∀ y : ℋ (X 4), K.Bd r (bill i y • f y)

abbrev Calm :=
  EulerClean 20 (-50*theta) 0

/-- Ticket smallness regime. -/
structure Paid (i : ℋ BID) (l : ℋ LF) (F : ℋ FVec) : Prop where
  quiet : Quiet i l
  frame : K.Bd (-100*p) F

end

/-! ## API: per flight, per launch time, per birth, and general -/

/-- Cauchy conclusions at launch. -/
structure Docking (i : ℋ BID) (t : ℋ ℝ) (l : ℋ LF) (f : ℋ Script) : Prop where
  wave (x : ℋ (X 4)) (_ : Ev (t - 1 ≤ x 0)) :
    K.Negl ((frozen l).linF (metric l) (arrive i (swell i t l f)) x +
            arrive i (post i t l f) x)
  displacement (y : ℋ (X 3)) (_ : Ev (y ∈ (birth i).parcel.box)) :
    K.Negl (pullTen (atTime t) (arrive i (swell i t l f)) (slicePt i t y) -
      (birth i).d t ^ index • realPair (cpOp (birth i) t (put t l) f y))
  velocity (y : ℋ (X 3)) (_ : Ev (y ∈ (birth i).parcel.box)) :
    K.Negl (pd 0 (pullTen (atTime t) (arrive i (swell i t l f))) (slicePt i t y) -
      (birth i).d t ^ index • realPair
        (cpOp (birth i) t (fly t l) (cpOp (birth i) t (put t l) f) y))

/-- Estimates for a launch. -/
structure Posted (i : ℋ BID) (t : ℋ ℝ) (l : ℋ LF) (f : ℋ Script) (r : ℝ) : Prop where
  docking : Docking i t l f
  swell_supp : Ev (∀ y, swell i t l f y ≠ 0 →
    X.tail y ∈ (birth i).parcel.cage ∧ y 0 ∈ seg (birth i))
  swell_roll (u : ℋ ℝ) : Roll (birth i).parcel (swell i t l f) u fastT
    ((birth i).d u ^ Source.m rates * K.val ^ (r + 10*p))
  post_mail : Mail i (r + 10*p) (post i t l f)
  step_packed {u : ℋ ℝ} : Start i u → Ev (t ≤ u) →
    Packed (birth i).parcel (step i t l f u) (K.val ^ r)
  continues {u : ℋ ℝ} (_ : Start i u) (_ : Ev (t ≤ u)) (y : ℋ (X 4)) :
    K.Negl (post i t l f y - post i u l (step i t l f u) y)

/-- Echo covariance for arbitrary shifts and agreeing local inputs. -/
structure Echo (i : ℋ BID) (j : ℋ ℤ) (t : ℋ ℝ)
    (l l' : ℋ LF) (f f' : ℋ Script) : Prop where
  step {u : ℋ ℝ} (_ : Start i u) (_ : Ev (t ≤ u)) (y : ℋ (X 3))
      (_ : Ev (y ∈ (birth i).parcel.box)) :
    K.Negl (step i t l f u y -
      step (i.shift j) (t + mark j) l' f' (u + mark j) y)
  swell (y : ℋ (X 4)) :
    K.Negl (swell i t l f y -
      swell (i.shift j) (t + mark j) l' f' (y + X.cons (mark j) 0))
  post (y : ℋ (X 4)) :
    K.Negl (post i t l f y -
      post (i.shift j) (t + mark j) l' f' (y + X.cons (mark j) 0))

/-- Estimates and operations at any launch. -/
structure AtLaunch (i : ℋ BID) (t : ℋ ℝ) : Prop where
  put_sym {l : ℋ LF} : Quiet i l → SliceOK (birth i) t (put t l) 1
  fly_sym {l : ℋ LF} : Quiet i l → SliceOK (birth i) t (fly t l) 1
  frame_sym {r : ℝ} {F : ℋ FVec} :
    K.Bd r F → SliceOK (birth i) t (frame F) (r + 2*p)
  posted {l : ℋ LF} {f : ℋ Script} {r : ℝ} :
    Quiet i l → r ≤ 1e8 → Packed (birth i).parcel f (K.val ^ r) → Posted i t l f r
  echo (j : ℋ ℤ) {l l' : ℋ LF} {f f' : ℋ Script} :
    Quiet i l → Quiet (i.shift j) l' → Initial i f → Initial (i.shift j) f' →
    LFEcho i j l l' →
    (∀ y : ℋ (X 3), Ev (y ∈ (birth i).parcel.box) → K.Negl (f y - f' y)) →
    Echo i j t l l' f f'
  swell_echo (j : ℋ ℤ) {l l' : ℋ LF} {f f' : ℋ Script}
      (_ : Quiet i l) (_ : Quiet (i.shift j) l') (_ : Initial i f) (_ : Initial (i.shift j) f')
      (_ : ∀ z : ℋ (X 3), Ev (z ∈ (birth i).parcel.box) → K.Negl (f z - f' z))
      (y : ℋ (X 4)) (_ : Ev (t - 1 ≤ y 0))
      (_ : ∀ u : ℋ ℝ, Ev (u ∈ seg (birth i)) → Ev (u ≤ y 0 + 2) → ∀ x : ℋ (X 4), AxisBox u x →
        K.Negl (l (chart x) - l' (chart x + X.cons (mark j) 0))) :
    K.Negl (swell i t l f y -
      swell (i.shift j) (t + mark j) l' f' (y + X.cons (mark j) 0))
  swell_plot {l : ℋ (ℝ → LF)} {f : ℋ (ℝ → Script)}
      (_ : ∀ s : ℋ ℝ, K.Bd 0 s → Quiet i (l s))
      (_ : ∀ s : ℋ ℝ, K.Bd 0 s → Initial i (f s)) (_ : LFPlots i l)
      (_ : ∀ y : ℋ (X 3), Ev (y ∈ (birth i).parcel.box) → K.Plot .arc (fun s => f s y))
      (y : ℋ (X 4)) :
    K.Plot .arc (fun s => swell i t (l s) (f s) y)

  post_add {l : ℋ LF} {f g : ℋ Script}
      (_ : Quiet i l) (_ : Initial i f) (_ : Initial i g)
      (y : ℋ (X 4)) :
    K.Negl (post i t l (f + g) y - (post i t l f y + post i t l g y))
  post_smul {l : ℋ LF} {f : ℋ Script} {c : ℋ ℝ}
      (_ : Quiet i l) (_ : Initial i f) (_ : K.Bd 0 c) (y : ℋ (X 4)) :
    K.Negl (post i t l (c • f) y - c • post i t l f y)
  post_lip {l l' : ℋ LF} {f : ℋ Script} {r : ℝ} :
    Quiet i l → Quiet i l' → RangeLF i r (l - l') → Initial i f →
    Charge i (r + 1e9) (post i t l f - post i t l' f)
  step_c {f : ℋ Script} {u : ℋ ℝ} :
    Calm → Initial i f → Margin i (-10*b) (test f) → Start i u → Ev (t ≤ u) →
    Margin i (-9*b) (test (step i t 0 f u))
  /-- Sharp-input damping test. Only the constraint and physical
  data have to agree to get this precision. -/
  damp {l : ℋ LF} {f g : ℋ Script} {r : ℝ} :
    Quiet i l → EulerClean 20 (-1.80*b) l →
    Initial i f → Initial i g → -1.75*b ≤ r →
    Margin i r (test (f - g)) → Margin i r (phy (f - g)) →
    Charge i (r + 10*p) (post i t l f - post i t l g)

/-- Per birth. -/
structure Postage (i : ℋ BID) : Prop where
  launch {t : ℋ ℝ} : Start i t → AtLaunch i t

  home_packed : Packed (birth i).parcel (home i) (K.val ^ (10*p))
  home_c : Calm → Margin i (-10*b) (test (home i))
  home_echo (j : ℋ ℤ) (y : ℋ (X 3)) (_ : Ev (y ∈ (birth i).parcel.box)) :
    K.Negl (home i y - home (i.shift j) y)
  ticket_packed {l : ℋ LF} {F : ℋ FVec} :
    Paid i l F → Packed (birth i).parcel (ticket i l F) (K.val ^ (20*p))

  stamp_mail {l : ℋ LF} {F : ℋ FVec} :
    Paid i l F → Mail i (30*p) (stamp i l F)
  stamp_plot {l : ℋ (ℝ → LF)} {F : ℋ (ℝ → FVec)}
      (_ : ∀ s : ℋ ℝ, K.Bd 0 s → Paid i (l s) (F s)) (_ : LFPlots i l)
      (_ : K.Plot .arc F) (y : ℋ (X 4)) :
    K.Plot .arc (fun s => stamp i (l s) (F s) y)
  stamp_lip {l l' : ℋ LF} {F F' : ℋ FVec} {r : ℝ}
      (_ : Paid i l F) (_ : Paid i l' F')
      (y : ℋ (X 4))
      (_ : ∀ t : ℋ ℝ, Ev (t ∈ seg (birth i)) → Ev (t ≤ y 0) →
        ∀ x : ℋ (X 4), AxisBox t x → K.Sym z r (l - l') (chart x))
      (_ : K.Bd r (F - F')) :
    K.Bd (r + 200*p) (bill i y • (stamp i l F y - stamp i l' F' y))
  stamp_echo (j : ℋ ℤ) {l l' : ℋ LF} {F F' : ℋ FVec}
      (_ : Paid i l F) (_ : Paid (i.shift j) l' F') (_ : LFEcho i j l l')
      (_ : K.Negl (F - F'))
      (y : ℋ (X 4)) :
    K.Negl (stamp i l F y - stamp (i.shift j) l' F' (y + X.cons (mark j) 0))
  stamp_nom : Charge i (-9*theta) (stamp i 0 0 - spark i)

/-- Local flight results. Holds usually (`postKit`). -/
class PostKit : Prop where
  supp : Ev (∀ i t l f y, post i t l f y ≠ 0 → y 0 ∈ window (birth i))
  each {i : ℋ BID} : Born i → Postage i
  /-- From mail estimate to global value bounds. -/
  charge {i : ℋ BID} {f : ℋ CLight} {r : ℝ}
      (_ : Born i) (_ : Mail i r f)
      (_ : Ev (∀ y, f y ≠ 0 → y 0 ∈ window (birth i))) :
    Charge i r f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line
