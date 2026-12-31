module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Low junction ingress conditions

Inputs to the junction solve through recovery (before the rescue for higher
accuracy). Compare ADS `jbelt`, `dstations`. The terms here concern
eligibility, placement, and residuals. There will be other requirements
for carrying sharp spectral data, and for the neutral calculations.

At this step the load is evaluated with the *silent* WKB studio.
In particular we don't need to modify the program yet.

* `Ticket`: ingress conditions
* `Trail`: through-region near the gap
* `Doze` and `Sleep`: exit conditions (before rescue)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc D
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

/-- Period shifts after freezing the spectator. -/
def Period (s : Stage) (a : Sky) : Prop :=
  IntK (s.mesh * a 0 / (2 * K.pi)) ∧ IntK (s.axial * a 1 / (2 * K.pi))

variable (c : Chamber) (s : Stage)

/-- Width allowance for metrics (relevant also after rescue). -/
abbrev gauge : ℝ := c.z.x * (SmoothBranching.ADS.c 75)

/-- In Cartesian coordinates. -/
def Trail (φ : K) : Set K4 :=
  {X | Price (s.fy (0.333 * s.w)) (c.ann.level X) ∧ Fuzzy φ (c.ann.level X)}

/-- Depth at a point in the Penrose rectangle. -/
def depth (u : X4) := c.ann.level (c.pen s u)

/-- Station recovery zone (including halo). -/
def Cradle (φ : K) : Set X4 :=
  s.U ∩ (c.pen s ⁻¹' c.Trail s φ)

/-- Pull a through-residual to the Penrose rectangle. -/
def carry (T : MF) (u : X4) : KM := c.toPenD s u (T (c.pen s u))

/-- Metric eligibility after freezing the spectator. -/
structure Wears (g : MF) : Prop where
  sym : SymF g
  real (X : K4) (i j) : conj (g X i j) = g X i j
  wide : UniformZ c.gauge (fun q : Sky × K4 => q.1.turn.pull g q.2)
  price : Price (c.z.x * c.z.menu.v 225) (g - c.full.venue 0)
  periodic (a) : Period s a → a.turn.pull g = g

/-- Changes to the lead metric are confined to a sleeve. -/
def Changes (g : MF) : Prop :=
  ∀ X, g X ≠ c.lead.g 0 X →
    -2 * s.front ≤ c.ann.level X ∧ Price (s.fy (0.344 * s.w)) (c.ann.level X)

/-- Requirements on a silent call. -/
structure Dry {σ : Type} [Finite σ] (t : c.silent.Take σ) : Prop where
  sky : t.sky = 0
  fine : t.Fine
  sym : c.silent.Symm t.g
  warm : t.Warm c.z

/-- Conditions coming in. In particular,
* the pilot in the Penrose rectangle is given by `G` after dilation;
* `j` is the trained jump in the rig, before dilation;
* the leading wind agrees to high accuracy with the pilot plus jump from
  the active side to 0.8 times the junction depth;
* it earns vacuum there, in the sense of the silent effective equation. -/
structure Ticket (G : Rest) (w : ℝ) (j : Metric) : Prop where
  eligible : Trainer.Eligible s G w
  report : Trainer.Report s G w j
  currency : c.Currency s.toParams
  dial : c.dial = (Dial.fees false s.m c.y.x s.weight).atPrices
  proper : c.Proper s G
  whisper : Room.Whisper s G c.b c.shh
  lamp : Soft.Lamp s G c.eta (s.edge / s.α) c.b
  full : c.full.Mint c.z 0 ∅
  blank : c.silent.Mint c.z 0 ∅
  silent : c.silent.Silent
  venue_eq : c.silent.venue = c.full.venue
  lambda_eq : c.silent.Λ = c.full.Λ
  lambda : c.full.Λ = (((c.len ^ 2)⁻¹ * G.lam : K) : KC)
  venue (a : Sky) (X : K4) : Price (s.fy (0.3 * s.w)) (c.ann.level X) →
    c.full.venue a X = (c.ann.gCart X).map (algebraMap K KC)
  lead_sym (a : Sky) : SymF (c.lead.metric a)
  lead_real (a : Sky) (X : K4) (i j) : conj (c.lead.metric a X i j) = c.lead.metric a X i j
  lead_price (a : Sky) : Price (c.z.x * c.z.menu.v 225) (c.lead.metric a - c.full.venue a)
  lead_wide : UniformZ c.gauge (fun q : Sky × K4 => c.lead.metric q.1 q.2)
  wears : c.Wears s (c.lead.g 0)
  placement : ∀ u ∈ s.U, Price (s.fy (0.321 * s.w)) (c.depth s u) →
    0.8 * c.xJ ≤ c.depth s u →
    Price (s.fy (s.entry + 100)) (c.pullG s (c.lead.g 0) u -
      (dilate s.α (G.g + j) u).map (algebraMap K KC))
  entrance {σ : Type} [Finite σ] (t : c.silent.Take σ) :
    c.Dry t → t.g0 = c.lead.g 0 →
    Raw.PriceOn (c.Trail s (0.8 * c.xJ)) (40.95 * c.p) t.F
  window {σ : Type} [Finite σ] (t : c.silent.Take σ) :
    c.Dry t → t.Rec (c.Trail s (0.70 * s.front)) (110 * c.p) (Studio.gain c.z 0)

/-- Conditions at exit. Near the new front we want agreement with the
quiet extension. -/
structure Doze (G : Rest) (g : MF) : Prop where
  wears : c.Wears s g
  changes : c.Changes s g
  placed : ∀ u ∈ s.U, 0 ≤ c.depth s u → Price (s.fy (0.322 * s.w)) (c.depth s u) →
    Price (s.fy (0.82 * s.cost)) (c.pullG s g u - (G.pen s.α).gc u)
  tether : ∀ u ∈ s.U, 0 ≤ c.depth s u → c.depth s u ≤ 10 * s.front →
    Price (c.z.f * c.z.menu.v 233.985)
      (c.pullG s g u - (dilate s.α c.shh u).map (algebraMap K KC))

/-- At exit we want through-accuracy on the whole trail. -/
def Sleep (g : MF) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (t : c.silent.Take σ),
    c.Dry t ∧ t.g0 = g ∧ Raw.PriceOn (c.Trail s (0.70 * s.front)) (40.45 * c.p) t.F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
