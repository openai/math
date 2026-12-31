module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Seal

-- internal

/-!
# Optical charts on mild sectors

Interior region, comoving sectors of inverse-subpower angular width,
through depths down to H raised to a fixed negative power.

* Long version (`Plaza`): absolute time, optical transverse coordinates
  in the original angular units, through a whole such sector.
* Short version (`Short`): time relative to center, transverse coordinates
  in box units, through one box (`rect 0.5 1 shortTimes`).

Both use **wide** scaling à la EOpt.1: longitudinal width
`N = rimWidth`, box transverse scales including `√N`. For the
purposes here we also define *wide coordinates* of the same shape
as optical coordinates: longitudinal position in wide units, time,
transverse displacement from center in the respective units. Then
we ask for closeness of the two coordinate systems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild

set_option autoImplicit false

noncomputable section

open Set Wedge ER Axial Rough
open Ep (K H rates rimWidth)

@[expose] public section

/-- Comoving sector center: shell parameter `time` and angular `y`. -/
structure Center where
  time : ℝ
  y : X 2
  deriving Inhabited

variable [Epoch]

/-- Coarse price in `Table` for the short version. -/
def price [Cur] : ℝ := H.val ^ Epoch.big 47_200_000

/-- Coarse price in the long version. -/
def cost [Cur] : ℝ := H.val ^ Epoch.big 47_500_000

/-- Depth floor. -/
def threshold [Cur] : ℝ := H.val ^ (-Epoch.big 47_100_000)

/-- Soft cap. -/
def loss [Cur] : ℝ := K.val ^ Region.interior.soft

/-- Low budget in the long version (for `Rough.LowAt` with requested probes). -/
def A : ℝ := Epoch.big 47_800_000

namespace Center

variable [Cur] (c : Center)

def ok : Prop := rho rates c.y = 1

def d := depth rates c.time

/-- Transverse scales relative to the original angular units. -/
def T (s : ℝ) : X 2 :=
  fun i => Real.sqrt rimWidth * c.d s ^ (0.5 - αs rates i)

/-- Comoving event corresponding to wide coordinates given shift and transverse
scale (wide coordinates are always ordered longitudinal, time, transverse). -/
def point (a : ℝ) (S : X 2) (x : X 4) : X 4 :=
  X.cons (a + x 1) (X.cons (rimWidth * x 0) (fun i => c.y i + S i * x (screen i)))

def label (a : ℝ) (S : X 2) (p : X 4) : X 4 :=
  X.cons (p 1 / rimWidth) (X.cons (p 0 - a) (fun i => (p (screen i) - c.y i) / S i))

theorem labels (a : ℝ) (U : X 2) (n : rimWidth ≠ 0) (p : ∀ i, 0 < U i) :
    Function.LeftInverse (c.label a U) (c.point a U) ∧
      Function.RightInverse (c.label a U) (c.point a U) := /-impl-/ by
  constructor
  · intro x
    refine funext (Fin.cases ?_ (Fin.cases ?_ ?_))
    · exact mul_div_cancel_left₀ _ n
    · exact add_sub_cancel_left _ _
    · intro i
      simp only [label, point, X.cons, screen.eq_succ, Fin.cons_succ,
        add_sub_cancel_left, mul_div_cancel_left₀ _ (p i).ne']
  · intro y
    refine funext (Fin.cases ?_ (Fin.cases ?_ ?_))
    · exact add_sub_cancel _ _
    · exact mul_div_cancel₀ _ n
    · intro i
      simp only [label, point, X.cons, screen.eq_succ, Fin.cons_succ,
        add_sub_cancel, mul_div_cancel₀ _ (p i).ne']

/-- Wide to cylinder coordinates for a long corridor. -/
def longEvent : X 4 → X 4 :=
  Ep.chart ∘ com Cyl.focus rates c.time ∘ c.point 0 1

def longCoord : X 4 → X 4 :=
  c.label 0 1 ∘ uncom Cyl.focus rates c.time ∘ Ep.chartInv

/-- Wide to cylinder for a short crossing (use the smooth version). -/
def event (s : ℝ) : X 4 → X 4 :=
  Ep.chartNiceOn Ep.tuned ∘ com Cyl.focus rates c.time ∘ c.point s (c.T s)

def coord (s : ℝ) : X 4 → X 4 :=
  c.label s (c.T s) ∘ uncom Cyl.focus rates c.time ∘ Ep.chartInvNiceOn Ep.tuned

/-- Range of requested times for given threshold parameter η. -/
def range (η : ℝ) : Set ℝ := {t | threshold ≤ c.d t ∧ c.d t ≤ η}

end Center

/-- Rectangular domain in either wide or optical coordinates. -/
def rect (u w : ℝ) (I : Set ℝ) : Set (X 4) :=
  {x | |x 0| < u ∧ x 1 ∈ I ∧ ‖X.tail (X.tail x)‖ < w}

/-- The optical coordinates are close to wide coordinates at a given depth. -/
def Close (ν δ : ℝ) (x wide : X 4) : Prop :=
  |wide 0 - x 0| ≤ 0.0001 ∧ wide 1 = x 1 ∧
    ∀ i, |wide (screen i) - x (screen i)| ≤ δ ^ ν

/-- Data in the long corridor case. -/
structure Plaza where
  B : Box
  r : Radius
  deriving Inhabited

namespace Plaza

def times (s e : ℝ) : Set ℝ := Ioo (s-2) (e+2)

/-- Future directions move slowly in original angular units. -/
def Calm (B : Box) (x : X 4) (δ : ℝ) : Prop :=
  ∀ v : X 4, (B.metric x).bil v v ≤ 0 → 0 ≤ v 1 →
    0 ≤ v 0 ∧ ∀ i, |v (screen i)| ≤ δ ^ (0.2 : ℝ) * (v 1 + v 0)

/-- Internal requirements on a corridor of angular half-width `w`.
`times s e` pads the requested time interval. -/
structure Valid [Cur] (ps : List Probe) (w : ℝ) (c : Center) (s e : ℝ)
    (p : Plaza) : Prop where
  box : p.B.Valid
  taken : Taken .interior s Region.interior.actual p.B
  dom : p.B.dom = rect 0.5 w (times s e)
  time : ∀ x ∈ p.B.dom, p.B.y x 0 = x 1
  close : ∀ x ∈ p.B.dom, Close 0.6 (c.d (x 1)) x (c.longCoord (p.B.y x))
  cover : MapsTo c.longEvent (rect 0.49 (w/2) (times s e)) p.B.patch
  calm : ∀ x ∈ p.B.dom, Calm p.B x (c.d (x 1))
  temporal : ∀ x ∈ p.B.dom, cost⁻¹ ≤ p.B.L x 1
  low : ∀ x ∈ p.B.dom, LowAt ps p.B p.r A x

/-- Long corridor properties, including coarse cost growing
exponentially in derivative order. -/
structure Good (ps : List Probe) (w : ℋ ℝ) (c : ℋ Center)
    (s e : ℋ ℝ) (p : ℋ Plaza) : Prop where
  valid : Ev (Valid ps w c s e p)
  coarse (k : List (Fin 4)) : Ev (∀ x ∈ p.B.dom, CoarseAt p.B x k (cost ^ (k.length + 1)))

end Plaza

def shortTimes : Set ℝ := Ioo (-1) 1

/-- The geometry for each of a short deck's two boxes. -/
structure Size [Cur] (c : Center) (s : ℝ) (b : Box) : Prop where
  dom : b.dom = rect 0.5 1 shortTimes
  time : ∀ x ∈ b.dom, b.y x 0 = s + x 1
  close : ∀ x ∈ b.dom, Close 0.1 (c.d s) x (c.coord s (b.y x))
  cover : MapsTo (c.event s) (rect 0.49 0.5 shortTimes) b.patch

/-- Host bounds low and high. -/
def Mildly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℋ Box) (f : ℋ (X 4 → E)) (z : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ b.dom) →
    ordinary.Sym 4 f x 1 z tang ∧
    K.g.Sym ⊤ f x (fun _ => loss) 1

def wideJac [Cur] (c : Center) (s : ℝ) (b : Box) : X 4 → Mat 4 :=
  jac (c.coord s ∘ b.y)

/-- Additional host bounds in a wide box. -/
structure Wide (c : ℋ Center) (s : ℋ ℝ) (b : ℋ Box) : Prop where
  jac : Mildly b (wideJac c s b) 1
  jac_inv : Mildly b (fun x => (wideJac c s b x).inv) 1
  lapse : Mildly b b.lapse 1
  lapse_inv : Mildly b b.lapse⁻¹ 1
  gamma (i j) : Mildly b (b.gamma i j) 1
  ell : Elliptic ordinary b
  shift (i) : Mildly b (b.shift i) (c.d s ^ (0.1 : ℝ))
  v : Mildly b b.v (c.d s ^ (0.1 : ℝ))
  g (k : List (Fin 4)) (hk : k.length ≤ 2) : Mildly b (pds k b.g ∘ b.y) 1
  a (k : List (Fin 4)) (hk : k.length ≤ 2) : Mildly b (pds k b.a ∘ b.y) 1
  inv : Mildly b (fun x => (tensor b.g (b.y x)).inv) 1
  inv00 : Mildly b (fun x => ((tensor b.g (b.y x)).inv 0 0)⁻¹) 1

end

/-- Registration for variation estimates. -/
public def Registered [Epoch] (_d : ℋ Deck) : Prop := /-impl-/
  Transfers _d

@[expose] public section

variable [Epoch]

/-- Short deck properties about time `s`. -/
structure Short (c : ℋ Center) (s : ℋ ℝ) (d : ℋ Deck) : Prop
    extends Table K d loss price, Fast d where
  host : Ev (Taken .interior s Region.interior.host d.host)
  act : Ev (Taken .interior s Region.interior.actual d.act)
  size_host : Ev (Size c s d.host)
  size_act : Ev (Size c s d.act)
  wide : Wide c s d.host
  depth : Ev (∀ x ∈ d.dom, d.host.depth x = rimWidth * c.d (s + x 1) ∧
    d.act.depth x = rimWidth * c.d (s + x 1))
  registered : Registered d
  empty : Ev (d.strong = ∅)

/-- Common depth ceiling `η`, width `w`, and internal chart factories
(in both versions). Works for any center passing `ok` and times in range. -/
structure Both (ps : List Probe) (η w : ℋ ℝ)
    (short : ℋ (Center → ℝ → Deck)) (long : ℋ (Center → ℝ → ℝ → Plaza)) : Prop where
  pos : Ev (0 < η ∧ 0 < w ∧ η ≤ w^1000)
  mag : K.Mag 0 η ∧ K.Mag 0 w
  small : ¬ordinary.Dom (1 : ℋ ℝ) w
  crossing (c : ℋ Center) (s : ℋ ℝ)
      (h : Ev (c.ok ∧ s ∈ c.range η)) :
    Short c s (short c s)
  plaza (c : ℋ Center) (s e : ℋ ℝ)
      (h : Ev (c.ok ∧ s ∈ c.range η ∧ e ∈ c.range η ∧ s ≤ e)) :
    Plaza.Good ps w c s e (long c s e)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild
