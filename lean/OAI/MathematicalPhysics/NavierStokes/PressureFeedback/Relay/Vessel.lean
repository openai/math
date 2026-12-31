module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Master.PhasesForKStage
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.AsymptoticField.FrequencyDefs
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Relay

open Analysis.AsymptoticField Set MovingDomain PressureFeedback
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section Desk

/-!
## Desk for the cleared pressure response

Paper III RF.m: pressure candidate in hats. Momentum `m` and velocity
`v`, with the induced stress `S`. Its law is a predicate on
`tilt` (gradient of displacement variation) and `S`.

The *comparison* defect here is **primitive**, and measured in sup;
we do not differentiate the comparison error in time.
Everything is measured on the closed time span; we also get regularity
on an open collar.
-/

/-- Virtual time span. -/
structure Watch where
  start : 𝓡
  stop : 𝓡

namespace Watch

variable (w : Watch)

def span : Set 𝓡 := Icc w.start w.stop

/-- With collar. `b` is a temporal rate (log). May be arbitrarily large;
the rate itself is not charged in response-value estimates. -/
def sea (b : ℝ) : Set 𝓡 :=
  {t | ∃ s ∈ w.span, ‖t - s‖ < Real.exp (-b)}

end Watch

/-- Workspace for the pressure candidate. -/
structure Desk extends Watch where
  W : Set AsymptoticVector3
  core : Set AsymptoticVector3

abbrev Tx := 𝓡 × AsymptoticVector3

def Desk.zone (r : Desk) : Set Tx :=
  r.span ×ˢ r.W

def Desk.area (r : Desk) (b : ℝ) : Set Tx :=
  r.sea b ×ˢ r.W

/-- Emission, defined everywhere. The `Notice` will single out its
restriction to the exterior. -/
def send (W : Set AsymptoticVector3) (Y m : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → AsymptoticVector3 :=
  NearlyInternal.cLeray (𝕜 := ℝ) (MovingDomain.put W Y m)

/-- Incident and emission fields (relevant respectively on the image,
and on its complement). -/
structure Post where
  inc : Tx → AsymptoticVector3
  out : Tx → AsymptoticVector3

/-- Matching velocity, incident and emission.
Arguments in order: placement, momentum, velocity.
All three fields here on labels, but in physical components. -/
structure Notice (r : Desk) (p : Post) (Y m v : Tx → AsymptoticVector3) : Prop where
  velocity : ∀ t ∈ r.span, ∀ x ∈ r.W,
    v (t, x) = p.inc (t, Y (t, x)) + send r.W (freeze Y t) (freeze m t) (Y (t, x))
  exterior : ∀ t ∈ r.span, ∀ x ∉ freeze Y t '' r.W,
    send r.W (freeze Y t) (freeze m t) x = p.out (t, x)

/-! ### Theoretical propagation on the cleared base -/

def spin (Y : Tx → AsymptoticVector3) (z : Tx) : AsymptoticMatrix3 :=
  let F := frame Y z
  let F' := dirDerivWithin univ (1, 0) (frame Y) z
  Fᵀ * F' - (F')ᵀ * F

/-- $F^T\operatorname{div}^Y S$. -/
def force (Y : Tx → AsymptoticVector3) (S : Tx → AsymptoticMatrix3) (z : Tx) : AsymptoticVector3 :=
  (frame Y z)ᵀ *ᵥ sdivY Y S z

def shift (r : Desk) (Y v : Tx → AsymptoticVector3) (z : Tx) : AsymptoticVector3 :=
  intervalIntegral r.start z.1 (fun t => (frame Y (t, z.2))⁻¹ *ᵥ v (t, z.2))

/-- Gradient (physical coordinates) of the displacement variation. -/
def tilt (r : Desk) (Y v : Tx → AsymptoticVector3) (z : Tx) : AsymptoticMatrix3 :=
  jacY Y (fun x => frame Y x *ᵥ shift r Y v x) z

abbrev StressLaw := (Tx → AsymptoticMatrix3) → (Tx → AsymptoticMatrix3) → Prop

/-- Cleared response candidate. -/
structure Root where
  m : Tx → AsymptoticVector3
  v : Tx → AsymptoticVector3
  S : Tx → AsymptoticMatrix3

def Root.error (r : Desk) (Y : Tx → AsymptoticVector3) (u : Root) (z : Tx) : AsymptoticVector3 :=
  (frame Y z)ᵀ *ᵥ u.m z + spin Y z *ᵥ shift r Y u.v z +
    intervalIntegral r.start z.1 (fun t => force Y u.S (t, z.2))

def Desk.Le (r : Desk) (f : Tx → AsymptoticVector3) (X : ℝ) : Prop :=
  ∀ z ∈ r.zone, ‖f z‖ ≤ X

variable [param : Params]

/-- Log horizontal rate on hats. -/
abbrev horiz : ℝ := 0.995 * param.B 800

/-- Log vertical rate used during pressure comparison. -/
abbrev vert : ℝ := param.B 812

/-- Spacetime rate at log temporal frequency `b` and log vertical frequency `h`. -/
def dirs (b h : ℝ) : Set Tx :=
  {d | ‖d.1‖ ≤ Real.exp (-b) ∧
    ∀ j, ‖d.2 j‖ ≤ Real.exp (-(if j = 2 then h else horiz))}

structure Desk.Speed (r : Desk) (b : ℝ)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : Tx → E) : Prop where
  reg : RegularOn f (r.area b)
  jet : ∃ C, ∀ z ∈ r.area b, JetBound (dirs b vert) f z C

/-- Pressure candidate. The stress law argument will specify `S`
through the closed time span and on labels in W.
The comparison error is measured separately. -/
structure Response (r : Desk) (b : ℝ) (Y : Tx → AsymptoticVector3) (law : StressLaw)
    (p : Post) (u : Root) : Prop where
  m : r.Speed b u.m
  v : r.Speed b u.v
  S : r.Speed b u.S
  m_core : ∀ z ∈ r.area b, z.2 ∉ r.core → u.m z = 0
  note : Notice r p Y u.m u.v
  stress : law (tilt r Y u.v) u.S

end Desk

section Deck

/-!
## Reading a leaf

Interface from vertical-frequency analysis to the symbolic forward
calculation and to the pressure law (Paper III RR/RF).
-/

abbrev Index := Fin 19
abbrev probe : Index := 18
abbrev Ang := Index → 𝓡
abbrev Pt := 𝓡 × AsymptoticVector3 × Ang

/-- The geometric data kept at the leaf. -/
structure Deck extends Desk where
  /-- Angles are quiet outside these lanes. -/
  lanes : Set AsymptoticVector3
  /-- Carrier phases. -/
  phase : AsymptoticVector3 → Ang
  /-- Placement at the leaf. -/
  leaf : Pt → AsymptoticVector3
  /-- Label Jacobian on sections. -/
  F : Pt → AsymptoticMatrix3
  /-- Skew vorticity form. -/
  B : Pt → AsymptoticMatrix3
  /-- Price on probe oscillations
  ($\exp(\mathrm{rise} - \mathrm{gain}/2)$ in the full posture;
  1 on the short watch instead). -/
  delta : Tx → ℝ

namespace Deck

variable (g : Deck) {E : Type}

def labels (b : ℝ) : Set Pt := g.sea b ×ˢ (g.W ×ˢ univ)

/-- Angle independence off lanes. -/
def Blank (b : ℝ) (f : Pt → E) : Prop :=
  ∀ t ∈ g.sea b, ∀ x ∈ g.W \ g.lanes, ∀ θ η, f (t, x, θ) = f (t, x, η)

def cycle (f : Pt → E) (p : Pt) (ξ : 𝓡) : E :=
  f (p.1, p.2.1, p.2.2 + Pi.single probe ξ)

/-- Price of a field. -/
def Costs (f : Pt → AsymptoticVector3) (X : ℝ) : Prop :=
  ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ,
    let avg := intervalIntegral 0 1 (cycle f (t, x, θ))
    ‖avg‖ ≤ X ∧ ‖f (t, x, θ) - avg‖ ≤ g.delta (t, x) * X

/-- Read a section with offset `θ`. -/
def sect (θ : Ang) (f : Pt → E) (z : Tx) : E :=
  f (z.1, z.2, g.phase z.2 + θ)

section
variable [p : Params]

abbrev angleRate (i : Index) : ℝ :=
  if i.val < 17 then horiz else p.B 796.5

def cap (b h : ℝ) : Set Pt :=
  {d | (d.1, d.2.1) ∈ dirs b h ∧ ∀ i, ‖d.2.2 i‖ ≤ Real.exp (-angleRate i)}

structure Symbol (b h : ℝ) {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : Pt → E) : Prop where
  reg : RegularOn f (g.labels b)
  jet : ∃ C, ∀ z ∈ g.labels b, JetBound (cap b h) f z C
  periodic : ∀ i : Index, ∀ z ∈ g.labels b, f (z + (0, 0, Pi.single i 1)) = f z
  quiet : g.Blank b f

/-- Probe standard-frequency condition is stated for vectors coordinatewise. -/
structure Vector (b h : ℝ) (f : Pt → AsymptoticVector3) : Prop extends Symbol g b h f where
  tame : ∀ p ∈ g.labels b, ∀ i, StdBandR (fun ξ => cycle f p ξ i)
end
end Deck

/-- A leaf variation, storing momentum in *label-covector*
components and velocity as a Piola field. -/
structure Leaf where
  k : Pt → AsymptoticVector3
  a : Pt → AsymptoticVector3

namespace Leaf

variable (g : Deck) (l : Leaf)

def v (p : Pt) : AsymptoticVector3 :=
  g.F p *ᵥ l.a p

def m (p : Pt) : AsymptoticVector3 :=
  (g.F p).adjugateᵀ *ᵥ l.k p

def grad (p : Pt) : AsymptoticVector3 :=
  l.k p - (g.F p)ᵀ *ᵥ l.v g p

def defect (pulse : Pt → AsymptoticVector3) (p : Pt) : AsymptoticVector3 :=
  l.k p + g.B p *ᵥ intervalIntegral g.start p.1 (fun t => l.a (t, p.2)) - pulse p

def Costs (X : ℝ) : Prop :=
  g.Costs l.k X ∧ g.Costs l.a X

end Leaf

/-- Leaf constraints and velocity compatibility. -/
structure Candidate [Params] (g : Deck) (b h : ℝ) (p : Post) (l : Leaf) : Prop where
  k : g.Vector b h l.k
  a : g.Vector b h l.a
  core : ∀ z ∈ g.labels b, z.2.1 ∉ g.core → l.k z = 0
  div : ∀ θ, ∀ t ∈ g.sea b, ∀ x ∈ g.W, cdiv univ (MovingDomain.freeze (g.sect θ l.a) t) x = 0
  curl : ∀ θ, ∀ t ∈ g.sea b, ∀ x ∈ g.W,
    ccurl univ (MovingDomain.freeze (g.sect θ (l.grad g)) t) x = 0
  note : Notice g.toDesk p (g.sect 0 g.leaf) (g.sect 0 (l.m g)) (g.sect 0 (l.v g))

/-- Assigned pulse, weight, and requested stress law. -/
structure Call where
  pulse : Pt → AsymptoticVector3
  price : ℝ
  law : StressLaw

variable [param : Params]

/-- Readout property: given a candidate with defect bound `d`, produce
a pressure candidate (used on the same time collar). Estimates for
any `X` bounding its own velocity, the call price, and `loss * d`.
Pressure theory can then bound that velocity, and close.

`Y` is the cleared placement. -/
def Reads (g : Deck) (b h : ℝ) (Y : Tx → AsymptoticVector3) (c : Call) (loss : ℝ) : Prop :=
  ∀ ⦃p l⦄, Candidate g b h p l →
    ∀ ⦃d : ℝ⦄, 0 ≤ d → g.Costs (l.defect g c.pulse) d →
    ∃ u, Response g.toDesk b Y c.law p u ∧
      ∀ X, c.price ≤ X → loss * d ≤ X → g.Le u.v X →
        g.Le (u.error g.toDesk Y) (Real.exp (-param.B 815) * X) ∧
        l.Costs g (Real.exp (param.B 846) * X)

/-- Low-rate version, by forward stability. -/
abbrev Low (g : Deck) (b : ℝ) (Y : Tx → AsymptoticVector3) (c : Call) : Prop :=
  Reads g b vert Y c (Real.exp (param.B 847))

/-- Allowing vertical frequencies through `h`, by RR. -/
abbrev Rough (g : Deck) (b h : ℝ) (Y : Tx → AsymptoticVector3) (c : Call) : Prop :=
  Reads g b h Y c (Real.exp (param.B 878))

/-- Specialization after applying pressure theory to zero incident and
zero control (so, zero pulse but the **stress need not be zero**). -/
def Bare (g : Deck) (b h : ℝ) : Prop :=
  ∀ ⦃p l⦄, Candidate g b h p l → p.inc = 0 →
    ∀ ⦃d : ℝ⦄, 0 ≤ d → g.Costs (l.defect g 0) d →
      l.Costs g (Real.exp (param.B 879) * d)

end Deck

/-- Call for no pulse and zero stress. -/
def Call.hush (r : Desk) : Call where
  pulse := 0
  price := 0
  law _ s := Set.EqOn s 0 r.zone

section High

/-!
## Single-mode rough stability requirement

Paper III RR, the estimate needed for high-mode tests in the
viscous validation. Compare `PressureFeedback.Relay.Rough` for the tests involving
the effective pressure response.

The mode has already been reweighted. The defect used here is not
required to be pure: we test a pure mode even against coefficients
of a fully prepared nominal.
-/

/-- Real pair at frequency m. -/
def pureMode (m : 𝓡) (f : 𝓡 → 𝓡) : Prop :=
  ∃ c : 𝓒, ∀ x, f x = cre (c * cchar 1 m x)

namespace Deck

variable (g : Deck)

/-- Label-angle workspace through the closed interval. -/
def here : Set Pt :=
  g.span ×ˢ (g.W ×ˢ univ)

def Small (d : ℝ) (a : Pt → AsymptoticVector3) : Prop :=
  ∀ z ∈ g.here, ‖a z‖ ≤ d

variable [param : Params]

/-- Slice regularity through the span (no time derivative needed). -/
structure Weft (h : ℝ) (a : Pt → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn a g.here
  reg : ∀ t ∈ g.span, RegularOn (freeze a t) (g.W ×ˢ univ)
  jet : ∃ C, ∀ t ∈ g.span, ∀ x ∈ g.W ×ˢ (univ : Set Ang),
    JetBound {d | (0, d) ∈ cap 0 h} (freeze a t) x C
  periodic : ∀ i : Index, ∀ z ∈ g.here, a (z + (0, 0, Pi.single i 1)) = a z

structure Mode (h : ℝ) (m : 𝓡) (a : Pt → AsymptoticVector3) : Prop where
  sym : g.Weft h a
  mode : ∀ p ∈ g.here, ∀ i, pureMode m (fun ξ => cycle a p ξ i)
  inside : ∀ z ∈ g.here, z.2.1 ∉ g.lanes → a z = 0

structure Mono (h : ℝ) (m : 𝓡) (a q : Pt → AsymptoticVector3) : Prop where
  mode_a : g.Mode h m a
  mode_q : g.Mode h m q
  div : ∀ θ, ∀ t ∈ g.span, ∀ x ∈ g.W, cdiv univ (freeze (g.sect θ a) t) x = 0
  curl : ∀ θ, ∀ t ∈ g.span, ∀ x ∈ g.W, ccurl univ (freeze (g.sect θ q) t) x = 0

end Deck

variable [param : Params]

def discount (m f t s : 𝓡) : 𝓡 :=
  cexp (ShearAmplifier.Λ * (ShearAmplifier.bump m f t - ShearAmplifier.bump m f s))

def Deck.monoDefect (g : Deck) (focus : AsymptoticVector3 → 𝓡) (m : 𝓡)
    (a q : Pt → AsymptoticVector3) (p : Pt) : AsymptoticVector3 :=
  (g.F p)ᵀ *ᵥ (g.F p *ᵥ a p) + q p +
    g.B p *ᵥ intervalIntegral g.start p.1
      (fun t => discount m (focus p.2.1) p.1 t • a (t, p.2))

/-- Discounted stability for a single high mode. -/
def High (g : Deck) (focus : AsymptoticVector3 → 𝓡) (h : ℝ) : Prop :=
  ∀ m ∈ cInt, 2 ≤ m → m ≤ ShearAmplifier.sp 1.28 →
    ∀ a q, g.Mono h m a q →
    ∀ d, 0 ≤ d → g.Small d (g.monoDefect focus m a q) →
      g.Small (Real.exp (param.B 878) * d) a ∧
      g.Small (Real.exp (param.B 878) * d) q

end High

section Ship

/-!
## Vessel

The motion data used for response calculations.

* Cleared position CY and root position RY (true root beneath
  the angle layers).
* Virtual watch from launch through stop.
* Early watch (`skim`) with unit probe price.
* Carrier reed. Focus. Curl flux.

`Ready` records workspace and position requirements;
`Clearance` some resulting properties such as place and common image.
We charge no temporal rates in movement estimates;
the sea collar may shrink accordingly.
-/

open Real (exp log)

/-- Additional features of a deck. -/
structure Ship where
  reed : FinalInsertion.Master.Reed
  active : Set AsymptoticVector3
  focus : 𝓡 → 𝓡
  flux : AsymptoticVector3 × Ang → AsymptoticVector3
  early : 𝓡
  CY : Tx → AsymptoticVector3
  RY : Tx → AsymptoticVector3

def Deck.skim (g : Deck) (t : 𝓡) : Deck :=
  { g with stop := t, delta := fun _ => 1 }

variable [p : Params]

namespace Ship

variable (e : Ship) (g : Deck)

/-- Log rise, in natural (not box-normalized) coordinates. -/
def rise (t : 𝓡) (x : AsymptoticVector3) : ℝ :=
  log ‖ShearAmplifier.rise (e.focus (x 2)) t‖

/-- Log rate along vertical labels, strictly within `vert`. -/
abbrev boom : ℝ := p.B 811.85

/-- A region has margins including room for the low-pass cuts. -/
def Wide (S : Set AsymptoticVector3) : Prop :=
  ∀ x ∈ S, ∀ y : AsymptoticVector3, (0, y) ∈ dirs 0 boom → x+y ∈ S

/-- Static workspace. The rim condition gives extra room in the workspace;
other regions only need `Wide`. -/
structure Yard : Prop where
  reed : e.reed.Ready
  phase : g.phase = e.reed.phase
  ne : g.W.Nonempty
  space : OpenRep g.W
  rim : ∀ x ∈ g.W, ∀ y : AsymptoticVector3, (0, y) ∈ dirs 0 (p.B 811) → x+y ∈ g.W
  core : Wide g.core
  active : Wide e.active
  lanes : Wide g.lanes
  active_core : e.active ⊆ g.core
  lanes_core : g.lanes ⊆ g.core
  inset : Inset g.W g.core
  radius : ∀ x ∈ g.W, ‖x‖ ≤ exp (p.B 800)
  sector : ∀ x ∈ g.lanes, ∀ y, ‖y - x 2‖ ≤ exp (-boom) → e.reed.axis y = e.reed.axis (x 2)

/-- Focus plateau and prices. -/
structure Grows : Prop where
  start : g.start < e.early
  early : e.early ≤ g.stop
  short : ‖g.stop - g.start‖ ≤ 1
  level (x : AsymptoticVector3) : x ∈ g.lanes → ∀ y,
    ‖y - x 2‖ ≤ exp (-p.B 811.99) → e.focus y = e.focus (x 2)
  locality (x y : AsymptoticVector3) : ‖y 2 - x 2‖ ≤ exp (-p.B 811.99) → ∀ t, e.rise t y = e.rise t x
  low (x t) : t ≤ e.early → e.rise t x = 0
  delta (t x) : g.delta (t, x) = exp (e.rise t x - Expo.gain / 2)

/-- Geometry. Includes the leaf vorticity in labels: `g.B` agrees with
`spin` on each section and doesn't change in time. -/
structure Pose (b : ℝ) : Prop where
  cy : g.Speed b e.CY
  ry : g.Speed b e.RY
  cy_le : g.Le e.CY (exp vert)
  vel_le : g.Le (MovingDomain.dot e.CY) (exp vert)
  tiny : g.Le (e.RY - e.CY) (exp (-p.B 820))
  tiny_vel : g.Le (MovingDomain.dot e.RY - MovingDomain.dot e.CY) (exp (-p.B 820))
  place : ∀ t ∈ g.sea b, Place g.W (freeze e.CY t)
  vol : ∀ z ∈ g.area b, (frame e.RY z).det = 1
  leaf : g.Symbol b boom g.leaf
  F : g.Symbol b boom g.F
  B : g.Symbol b boom g.B
  jac (β : Ang) : EqOn (frame (g.sect β g.leaf)) (g.sect β g.F) (g.area b)
  det : ∀ q ∈ g.labels b, (g.F q).det = 1
  spin (β : Ang) : EqOn (spin (g.sect β g.leaf)) (g.sect β g.B) (g.area b)
  flux : ∀ q ∈ g.labels b, ∀ a, g.B q *ᵥ a = -crossProduct a (e.flux q.2)
  supported : ∀ x ∈ g.W \ e.active, ∀ θ, e.flux (x, θ) = 0
  agree : ∀ t ∈ g.sea b, ∀ x ∈ g.W \ g.lanes, ∀ θ,
    g.leaf (t, x, θ) = e.RY (t, x)

/-- Requirements on the ship. -/
structure Ready : Prop extends e.Yard g, e.Grows g where
  pose : ∃ b, e.Pose g b

structure Clearance (b : ℝ) : Prop extends e.Pose g b where
  volume : ∀ t ∈ g.sea b, ∀ β, Place g.W (freeze (g.sect β g.leaf) t)
  image : ∀ t ∈ g.sea b, ∀ β, freeze (g.sect β g.leaf) t '' g.W = freeze e.CY t '' g.W

end Ship

variable {e : Ship} {g : Deck} {x : AsymptoticVector3}

lemma Ship.Yard.normal (y : e.Yard g) (w : e.reed.Works) (hx : x ∈ g.lanes) (i) :
    FinalInsertion.Master.pitch i • e.reed.grad i x = e.reed.normal i (x 2) := by
  refine w.sector i x _ ?_
  filter_upwards [Metric.ball_mem_nhds (x 2) (Real.exp_pos (-Ship.boom))] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  exact y.sector x hx z hz.le

end Ship

/-- Virtual data in hats. Cleared and true root positions (`Ship`);
leaf position (`Deck`). -/
class Helm where
  deck : Deck
  ship : Ship

end PressureFeedback.Relay

end

end OAI.MathematicalPhysics.NavierStokes
