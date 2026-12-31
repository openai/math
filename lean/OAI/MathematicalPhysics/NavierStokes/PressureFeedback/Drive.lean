module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Account
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Attach
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField StressInverse MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale] [Params]

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.Climate.era_sheet
    {d : ProbeBudget} (c : d.Climate) :
    d.eraLedger.sheet.Sub d.L :=
  ⟨fun _ hp => (c.layout.increase _ hp.1 _ left_mem_uIcc).1 hp.2, fun _ => Subset.rfl⟩

/-- Relabeling estimates, also for use at another product workspace.
Here f := wind Y v, a small label displacement speed: the velocity
change multiplied by the inverse frame of Y. We flow along f to
get the small relabeling, and hence the new motion sail a Y v. The
money parameters are b (small), m (resolution). -/
structure Cruise (L : MovingDomain.Ledger AsymptoticVector3)
    (a : 𝓡) (K : Set ST) (Y v : Vec) (b m : ℝ) : Prop where
  wind_ok : Wind L a (wind Y v) (b * m ^ 2)
  drift : Drifts L a (wind Y v) (b * m ^ 2)
  holds : Holds a Y v K
  sails : Sails a Y v L.dom
  displacement : MovingDomain.LineExtensionBound L (Motor.drift a (wind Y v) - Prod.snd) (b * m)
  displacementBack : MovingDomain.LineExtensionBound L (back a (wind Y v) - Prod.snd) (b * m)
  position : MovingDomain.LineExtensionBound L (sail a Y v - Y) (b * m ^ 4)
  velocity : MovingDomain.LineExtensionBound L
    (MovingDomain.dot (sail a Y v) - MovingDomain.dot Y) (b * m ^ 4)
  relative_v : MovingDomain.LineExtensionBound L (v ∘ MovingDomain.along (Motor.drift a (wind Y v))) b

/-- Analytic-family version. -/
structure PulseCruise (S : Set ST) (a : 𝓡) (Y : Vec) (v : 𝓡 → Vec) : Prop where
  position : Pulse S (sail a Y ∘ v)
  velocity : Pulse S (MovingDomain.dot ∘ sail a Y ∘ v)
  relative_v : Pulse S (fun z => v z ∘ MovingDomain.along (drift a (wind Y (v z))))
  back : Pulse S (back a ∘ wind Y ∘ v)

section

variable (d : ProbeBudget) (v : Vec)

/-- The actual root motion on the original workspace. -/
def root := sail d.launch d.Y v

def relabel := drift d.launch (wind d.Y v)

/-- Relative velocity on the root (for relative deformation in K). -/
def relative : Vec := v ∘ MovingDomain.along (relabel d v)

/-- Moving sufficiently slowly: absolute size of velocity change.
Includes the auxiliary tests for the early pieces. -/
structure Mild (b : ℝ) : Prop where
  pos : 0 < b
  small : b * d.tier.speed ^ 4 ≤ 1
  loan : MovingDomain.LineExtensionBound d.L v b
  lit : d.Starry v

/-- Motion estimates on era. Invoice (and velocity change) is on a
potentially larger workspace, so too the vortex charge.
The quoted vortex estimate only needs support of curl. -/
structure Ride (b : ℝ) : Prop extends Cruise d.eraLedger d.launch
    (d.K ∩ d.eraLedger.dom) d.Y v b d.tier.resolution where
  lit : d.Starry (root d v) ∧ d.Starry (relative d v)
  litBack : d.Starry (back d.launch (wind d.Y v) - Prod.snd)
  vortex_raw : MovingDomain.Inside d.D d.K (MovingDomain.curlY d.Y v) →
    d.Raw (vortex d.Y v) (b ^ 2 * d.tier.speed)

end

variable [HarmonicTransfer.Return.Baseline]
variable {A : Type} [AddCommGroup A] [Module 𝓡 A] {d : ProbeBudget}

/-- Convenient standing hypothesis. -/
structure Account.Road (c : Account d A) (b : ℝ) : Prop extends c.OK where
  mild : Mild d c.center.1.v b
  speed : d.tier.speed * c.radius ≤ b

/-! ## Stress quotes -/
namespace Account

/-- Price the actual stress (slid back) against the leader. -/
structure Quote (c : Account d A) (S L : Candidate A → Stress) : Prop where
  listed : c.Listed L
  actual : ∀ x, c.Here x → RegularOn (S x) d.D
  coupon : c.Coupon True (fun x => d.stress (S x) - d.stress (L x))

/-- A quote and absolute coverage of the stress error at any candidate.
Useful to start a solve. -/
structure Offer (c : Account d A) (S L : Candidate A → Stress) (k : ℝ) :
    Prop extends c.Quote S L where
  covered : ∀ x, c.Here x → Covered d (d.stress (S x) - d.stress (L x)) k

variable {c g : Account d A}
variable {S T L M : Candidate A → Stress}

theorem Quote.within (h : g.Quote S L) (hc : c.OK) (hw : c.Within g) :
    c.Quote S L :=
  ⟨h.listed.within hc hw, fun _ hx => h.actual _ (hw.here hc hx), h.coupon.within hc hw⟩

theorem Quote.congr (hc : c.OK) (s : c.Quote S L) (e : ∀ x, c.Here x → EqOn (S x) (T x) d.D)
    (g : ∀ x, c.Here x → EqOn (L x) (M x) d.D) : c.Quote T M := by
  obtain ⟨_, l⟩ := s.listed.bound
  refine ⟨⟨⟨_, fun _ hx => (l _ hx).congr (g _ hx).symm⟩, ?_⟩,
    fun _ hx => (s.actual _ hx).congr (e _ hx).symm, s.coupon.congr ?_⟩
  · intro X hp p h
    exact (s.listed.pulse _ hp p h).congr fun z hz => g _ (hp.here z hz) h
  · intro x hx
    rw [hc.office.stress_congr (e _ hx), hc.office.stress_congr (g _ hx)]

end Account

/-! ## Toolkit -/

/-- The fees, including the Euler-nonlinearity coupon. -/
class Motorway : Prop where
  /-- All station motions. -/
  ride {d v b} : Mild d v b → d.Climate → Ride d v b
  pulse {d v b} : (∀ z : 𝓡, ‖z‖ < 1 → Mild d (v z) b) → Pulse d.D v → d.Climate →
    PulseCruise d.eraLedger.dom d.launch d.Y v

  vortex_coupon {A : Type} [AddCommGroup A] [Module 𝓡 A] {d} {c : Account d A} {b} :
    c.Road b → c.Coupon True (fun x => d.raw (vortex d.Y x.1.v))

alias Mild.ride := Motorway.ride
alias Account.Road.vortex_coupon := Motorway.vortex_coupon

variable {c : Account d A} {b : ℝ}

theorem Account.Road.calm (h : c.Road b) {x} (hx : c.Here x) : Mild d x.1.v b := by
  have p := hx.money.speed
  have g := (p.loan.add h.mild.loan).mono (max_le h.speed le_rfl)
  rw [← sub_add_cancel x.1.v c.center.1.v]
  exact ⟨h.mild.pos, h.mild.small, g, fun s hs => (p.lit s hs).add (h.mild.lit s hs)⟩

theorem Account.Road.ride [Motorway] (h : c.Road b) {x} (hx : c.Here x) :
    Ride d x.1.v b :=
  (h.calm hx).ride h.climate

theorem Account.Road.pulse [Motorway] (h : c.Road b) {X} (hp : c.Plot X) :
    PulseCruise d.eraLedger.dom d.launch d.Y (fun z => (X z).1.v) :=
  Motorway.pulse (fun z hz => h.calm (hp.here z hz)) hp.pose.v h.climate

theorem Account.Road.resize (h : c.Road b)
    {r} (hr : 0 < r) (hb : d.tier.speed * r ≤ b) : (c.resize r).Road b :=
  ⟨h.toOK.resize hr, h.mild, hb⟩

omit [HarmonicTransfer.Return.Baseline] in
theorem Ride.dot {v} (h : Ride d v b) :
    EqOn (MovingDomain.dot (root d v))
      (MovingDomain.dot d.Y ∘ MovingDomain.along (relabel d v) + relative d v) d.eraLedger.dom :=
  h.sails.dot

/-! ## The invoice -/

open Classical in
/-- Pull back by the sliding inverse, for billing something computed
at new motion labels on the original workspace (era). -/
def slide {E : Type} (d : ProbeBudget) (v : Vec) (f : ST → E) (q : ST) : E :=
  if q.2 ∈ d.era then f (MovingDomain.along (back d.launch (wind d.Y v)) q) else f q

/-- Standard target receipt. `F S` already at reference labels.
`τ` circle coefficient, `b` relative bridge bill with pin. A
settlement will be the literal equality of pose receipt to this. -/
def invoice (d : ProbeBudget) (v F : Vec) (S : Stress) (τ : 𝓡) (b : Repinning.Pack) : Receipt :=
  d.raw (vortex d.Y v) + d.read F τ b + d.stress S

section
omit [HarmonicTransfer.Return.Baseline] [Params]

variable {E : Type} (d : ProbeBudget) (v : Vec)

lemma slide_zero [Zero E] : slide d v (E := E) 0 = 0 := by
  funext p; simp [slide]

lemma slide_sub [Sub E] (f g) : slide d v (E := E) (f - g) = slide d v f - slide d v g := by
  funext p; simp only [Pi.sub_apply, slide]; split <;> rfl

lemma slide_smul [SMul 𝓡 E] (a : 𝓡) (f) : slide d v (E := E) (a • f) = a • slide d v f := by
  funext p; simp only [Pi.smul_apply, slide]; split <;> rfl

end

namespace Account

variable {analytic : Prop}

/-- Assembly of the station problem. -/
theorem Road.ready [Motorway] (hc : c.Road b)
    {L : A → Stress} {S : Candidate A → Stress} {r : Candidate A → Ports.Line}
    {w : Candidate A → Repinning.Bill} {M : Masks}
    (sale : d.Sale)
    (mask : d.Masked M)
    (broker : Broker d M c.dial c.center.2 c.radius L)
    (tray : c.Quote S (fun x => L x.2))
    (pin : c.Coupon analytic (fun x => (0, 0, r x, 0)))
    (cash : c.Coupon analytic (fun x => (0, 0, 0, w x))) (τ) :
    c.Ready analytic L (fun x => invoice d x.1.v 0 (S x) τ (r x, w x)) := by
  refine ⟨⟨hc.toOK, sale, ⟨_, mask, broker⟩, tray.listed⟩, ?_⟩
  have pin' := pin.add hc.toOK cash
  have pin'' := pin'.add hc.toOK (.const hc.toOK (0, τ, 0))
  refine ((hc.vortex_coupon.forget.add hc.toOK pin'').add hc.toOK tray.coupon.forget).congr ?_
  intro x _
  rw [invoice, read_eq, hc.office.raw_zero, zero_add, ← add_sub_assoc]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

end Account

omit [HarmonicTransfer.Return.Baseline] in
lemma slide_era {E : Type} {v} {f : ST → E} :
    EqOn (slide d v f) (f ∘ MovingDomain.along (back d.launch (wind d.Y v))) d.eraLedger.dom :=
  fun _ hp => ite_eq_left hp.2

/-- Sliding preserves even the launch fibre of the support marker. -/
lemma Mild.slide_inside [HarmonicTransfer.FarApart] [Motorway] {E : Type} [Zero E]
    {v} {f : ST → E} (c : d.Climate) (hv : Mild d v b)
    {Ω} (hs : d.era ⊆ Ω) (h : MovingDomain.Inside (d.U ×ˢ Ω)
      (d.U ×ˢ MovingDomain.fibre d.K d.launch) f) :
    MovingDomain.Inside (d.U ×ˢ Ω) (d.U ×ˢ MovingDomain.fibre d.K d.launch) (slide d v f) := by
  intro p hp hne
  by_cases he : p.2 ∈ d.era
  · have he' : p ∈ d.eraLedger.dom := ⟨hp.1, he⟩
    let r := hv.ride c
    let y := back d.launch (wind d.Y v) p
    have hy : (p.1, y) ∈ d.eraLedger.dom := r.drift.mapsBack he'
    rw [slide_era he'] at hne
    have hk : (d.launch, y) ∈ d.K := (h (show (p.1, y) ∈ _ from ⟨hp.1, hs hy.2⟩) hne).2
    have hb : ‖p.2 - y‖ ≤ d.tier.speed⁻¹ := by
      rw [norm_sub_rev]
      exact (r.displacementBack.bound he').trans (by ratify d.tier [hv.pos, hv.small])
    exact ⟨hp.1, show (d.launch, p.2) ∈ d.K from by simpa using c.layout.stable _ hk _ hb⟩
  rw [slide, ite_eq_right he] at hne
  exact h hp hne

end

/-! ## Settlement
Interpretation of an invoice. Used in both directions, including
to start the P call with a preexisting fully settled candidate. For
the main results see `Rental.linear_iff`, `Rental.station`.
-/

open NonlinearStack

variable [Scale] [Params] [HarmonicTransfer.Return.Baseline]

/-- Nondynamical side of the settlement, corresponding to
coefficient `τ` and request `p`. -/
structure Claim (d : ProbeBudget) (x : Pose) (τ : 𝓡) (p : Repinning.Pack) : Prop where
  alpha : x.α = τ
  r : x.b.r = p.r
  pin : Repinning.Pin d.dial x.b
  request : Repinning.request x.b = Repinning.emit (d.selfField x) + p.bill

section

variable (d : ProbeBudget) (x : Pose) (H : Vec) (a : AsymptoticVector3 → 𝓡)

/-- Active, with launch and incidence changes of the pose. -/
abbrev Running (S : Stress) (F : Vec) :=
  Glue.Active d.U d.era d.launch d.K
    (H + Function.uncurry x.b.incident) (root d x.v) S (vertical (a + x.p)) F

abbrev shine (Y v : Vec) (t : 𝓡) :=
  MovingDomain.glowAt d.era (MovingDomain.freeze Y t) (MovingDomain.freeze v t)

/-- Station laws (E/P). -/
structure Station : Prop where
  active_iff {S F τ p} : RegularOn S d.D → RegularOn F d.D →
    ((d.Valid x ∧ d.ρ x = invoice d x.v (slide d x.v F) (slide d x.v S) τ p) ↔
      (Running d x H a S F ∧ Claim d x τ p))
  exterior {S F} : RegularOn S d.D → RegularOn F d.D → Running d x H a S F →
    MovingDomain.Current d.D d.K d.Y d.circleV 0 →
    ∀ t ∈ d.U, ∀ y,
      d.fade t • shine d (root d x.v) (MovingDomain.dot (root d x.v)) t y =
        d.fade t • (shine d d.Y (MovingDomain.dot d.Y) t y + x.α • shine d d.Y d.circleV t y) +
        d.selfField x t y
  image : MovingDomain.along (root d x.v) '' d.D = MovingDomain.along d.Y '' d.D
  start : EqOn (MovingDomain.freeze (root d x.v) d.launch) (MovingDomain.freeze d.Y d.launch) d.era

end

end PressureFeedback.Motor

/-! ## Data for larger workspace in K -/

namespace PressureFeedback.FinalInsertion.Gap

open Analysis.AsymptoticField Set StressInverse MovingDomain Motor
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

abbrev tiny := Real.exp (-p.B 830)

/-- Small correction, ready to be ferried across.
The last three parameters describe the eventual workspace,
for now just the realm of stress and launch data. -/
structure Steers [HarmonicTransfer.Return.Baseline] (d : ProbeBudget) (x : Pose) (g : Stress)
    (U : Set 𝓡) (Ω M : Set AsymptoticVector3) : Prop where
  valid : d.Valid x
  settlement : ∃ b, d.ρ x = invoice d x.v 0 (slide d x.v g) 0 b
  mild : Mild d x.v tiny
  fee : Repinning.Fee d.dial x.b tiny tiny tiny
  reg : Regular x.p
  spark : Function.support (ccurl univ (vertical x.p)) ⊆ M
  grease : RegularOn g (U ×ˢ Ω)
  inside : MovingDomain.Inside (U ×ˢ Ω) (U ×ˢ M) g

variable (d : ProbeBudget)

/-- Extend the velocity change by glow plus incident, reading at R positions. -/
def extend (R : Vec) (x : Pose) : Vec :=
  (Function.uncurry x.b.incident + MovingDomain.glow d.D d.Y x.v) ∘ MovingDomain.along R

def ferry (R : Vec) (x : Pose) : Vec :=
  sail d.launch R (extend d R x)

end PressureFeedback.FinalInsertion.Gap

end

end OAI.MathematicalPhysics.NavierStokes
