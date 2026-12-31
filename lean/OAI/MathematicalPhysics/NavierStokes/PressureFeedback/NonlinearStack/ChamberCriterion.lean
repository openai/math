module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shield.CupMask


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField MovingDomain SymbolAlgebra DifferentialLayer Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

/-! ## Single slot -/

/-- Slot-supported vector. `Score.Here` with the calendar suppressed. -/
def Banner.Here (b : Banner I J) (i : Slot J) (a : I → 𝓡) : Prop :=
  ∀ k, b.slot k ≠ i → a k = 0

/-- Some slot-supported direction is outside its gate (`Score.Active`). -/
def Banner.Active (b : Banner I J) (i : Slot J) (z : Venue I) : Prop :=
  ∃ a, b.Here i a ∧ z ∉ b.gate i a

/-- Static slot setup, at unit depth normalization: ticking angle and voice,
phase activity covector and dual, projection mask and buffer,
and small precursor for β. See `Valid`, `Price` and `Permit`. -/
structure Booth (I : Type) where
  tick : I
  reed : Reed I
  k : Venue I → AsymptoticVector3
  r : Venue I → AsymptoticVector3
  mask : Knurl I
  buffer : Knurl I
  small : Venue I → AsymptoticMatrix3

namespace Booth
variable (s : Booth I) (b : Banner I J) (i : Slot J)

def dv : Knurl I :=
  dirDerivWithin univ (Banner.e s.tick) s.reed.v

/-- Angular launch derivative at this dial setting. -/
def g (x : Knurl I) (z : Venue I) : AsymptoticVector3 :=
  (s.reed.turn x z * s.dv z) • asymptoticUnitVec 2

/-- Static-slot checks. -/
structure Valid : Prop where
  slot : b.slot s.tick = i
  voice : b.Voice i s.reed.v
  k (j) : b.Ratchet i (s.k · j)
  r (j) : b.Ratchet i (s.r · j)
  small (j j') : b.Ratchet i (s.small · j j')
  mask : b.Ratchet i s.mask
  buffer : b.Nice s.buffer
  light {z} : z ∈ b.S → ‖s.mask z‖ ≤ 1
  onMask {z} : z ∈ b.S → s.mask z ≠ 0 → s.buffer z = 1
  onBuffer {z} : z ∈ b.S → s.buffer z = 1 → s.k z ≠ 0
  shield {z} : z ∈ b.S → b.Active i z → s.mask z = 1
  dual {z} : z ∈ b.S → b.Active i z → s.k z ⬝ᵥ s.r z = 1
  mode {z} : z ∈ b.S → b.Active i z →
    ∃ m, b.Here i m ∧ m s.tick = 1 ∧
      (∀ a, b.Here i a → m ⬝ᵥ a = 0 → z ∈ b.gate i a) ∧
      (b.ell i.castSucc • ∑ j, m j • b.grad j z.1) = s.k z

/-- Logarithmic prices. `p` for the carrier system, `c` cheaper for the wave,
`-10 * h` for the optional small wedge used in transverse clearance. -/
structure Price (p c h : ℝ) : Prop where
  da : ‖b.da s.tick‖ ≤ exp p
  k {z} : z ∈ b.S → ‖s.k z‖ ≤ exp p
  r {z} : z ∈ b.S → ‖s.r z‖ ≤ exp p
  horizontal {z} : z ∈ b.S → s.r z 2 = 0
  loud {z} : z ∈ b.S → ‖s.reed.v z‖ ≤ exp c
  chirp {z} : z ∈ b.S → ‖s.k z‖ * ‖s.dv z‖ ≤ exp c
  small {z} : z ∈ b.S → ‖s.small z‖ ≤ exp (-10 * h)
  block {z j j'} : z ∈ b.S → j ≠ 2 → j' ≠ 2 → s.small z j j' = 0

variable (l : Pantry w) (F : DifferentialLayer.Defo w.Sym)

/-- Lab-space covector (adjugate version to give meaning through
all sites). -/
def K (p : Pt I) : AsymptoticVector3 :=
  (w.pathM p.2 F.1 p.1).adjugate.transpose *ᵥ s.k p.2

/-- Lighting condition for the projector, in every auxiliary ledger. -/
def lights : Prop :=
  ∀ χ K, l.Ready χ → DifferentialLayer.VPred l.Ready K →
    (∀ p ∈ w.S, χ (w.here p) = s.mask p.2) →
    (∀ p ∈ w.S, Shield.atPt K p = s.K F p) →
    ∀ σ ∈ l.stars, Lit σ (Shield.mu χ K)

/-- Frame tests: precursor agrees with β on phase tangents on the active
aperture; projector denominator works on mask, with prices. -/
structure Permit (c : ℝ) : Prop where
  tangent {p u v} : p ∈ w.S → b.Active i p.2 →
    s.k p.2 ⬝ᵥ u = 0 → s.k p.2 ⬝ᵥ v = 0 →
    u ⬝ᵥ (s.small p.2 *ᵥ v) = u ⬝ᵥ (DifferentialLayer.beta (w.pathF p.2 F p.1) *ᵥ v)
  space {p} : p ∈ w.S → s.mask p.2 ≠ 0 → ∀ x ∈ (Ledger.pet l.ledger) p.1,
    ‖s.K F (p.1, p.2 + x)‖ ≤ ‖s.K F p‖
  time {p} : p ∈ w.S → s.mask p.2 ≠ 0 → ∀ a ∈ l.ledger.clock.width p.1,
    Shield.RayBound (fun t => s.K F (p.1 + t * a, p.2)) (exp c)
  lit : s.lights l F

def cup : SingleAngleGeometry w where
  tick := s.tick
  k j := w.printZ (s.k · j)
  r j := w.printZ (s.r · j)
  F := F
  P := Shield.project (w.printZ s.mask)
    (F.1.adjugate.transpose *ᵥ (fun j => w.printZ (s.k · j)))
  small j j' := w.printZ (s.small · j j')

def jar : Jar w := ⟨s.reed, s.cup F⟩

end Booth

/-! ## Through a cut -/

structure Chamber (w : World I) (J : ℕ) where
  start : Node J
  shore : Set AsymptoticVector3
  base : DifferentialLayer.Defo w.Sym
  booth : Slot J → Booth I

namespace Chamber
variable (c : Chamber w J)

/-- Slot checks and prices through the cut; no weak slot until possibly the last. -/
structure Ticket (b : Banner I J) (e a : ℝ) (n : Node J) : Prop where
  valid (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    (c.booth i).Valid b i
  price (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    (c.booth i).Price b e e a
  shore (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    ∀ z ∈ b.S, b.Active i z → z.1 ∈ c.shore
  terminal (i : Slot J) : c.start ≤ i.castSucc → i.succ < n →
    (c.booth i).reed.weak = false

/-- More general: allow differing slot prices, and earlier weak slots
if later apertures are inactive on any earlier active weak aperture. -/
structure Pass (b : Banner I J) (t : Terms J) (e a : ℝ) (n : Node J) : Prop where
  valid (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    (c.booth i).Valid b i
  price (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    ∃ p, tax p ≤ t.p i ∧ (c.booth i).Price b p e a
  shore (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    ∀ z ∈ b.S, b.Active i z → z.1 ∈ c.shore
  apart (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    ∀ z ∈ b.S, b.Active i z →
      ∀ k : Slot J, c.start ≤ k.castSucc → k < i →
        (c.booth k).reed.weak → ¬ b.Active k z

open Matrix in
/-- Compatibility of true and relative rates: a symmetric strain offset
does not change the skew. -/
lemma beta_rel (F a : AsymptoticMatrix3) {T : AsymptoticMatrix3} (h : Tᵀ = T) :
    DifferentialLayer.beta (F, a + T * F) = DifferentialLayer.beta (F, a) := by
  simp only [DifferentialLayer.beta, mul_add, transpose_add, transpose_mul, h, add_mul, mul_assoc,
    add_sub_add_right_eq_sub]

/-- Compatibility with true rates along a step. -/
lemma rate_rel {s : Stroke} {a : 𝓡} {ν ν' : 𝓡 → AsymptoticMatrix3} {t : 𝓡} {T : AsymptoticMatrix3}
    (e : ν' t = ν t + T * s.F t) :
    s.rate a ν' t = s.rate a ν t + T * s.child a t := by
  rw [Stroke.child, Stroke.rate, Stroke.rate, e, add_mul, mul_assoc, add_right_comm]

/-- Static recurrence of the frame. -/
@[irreducible] def rest : Node J → DifferentialLayer.Defo w.Sym :=
  Fin.induction c.base fun i F =>
    if c.start ≤ i.castSucc then F + ((c.booth i).jar F).offset 0
    else F

def isle : Isle w J :=
  ⟨c.start, c.base, c.shore, fun i => (c.booth i).jar (c.rest i.castSucc)⟩

section
variable (x : Rack I J)

abbrev frame (n : Node J) := c.isle.ref x n

abbrev path (n : Node J) (z : Venue I) := w.pathM z (c.frame x n).1

/-- Relative rate. -/
abbrev speed (n : Node J) (z : Venue I) := w.pathM z (c.frame x n).2

abbrev nField (i : Slot J) :=
  (c.isle.jar i).cup.n ((c.isle.jar i).m (x i))

/-- Stroke at current dial setting, applied to *zero-dial* pre-slot frame. -/
def stroke (i : Slot J) :=
  (c.isle.jar i).cup.stroke ((c.isle.jar i).m (x i))

end

/-- True and relative frames, differing by a rate with symmetric strain. -/
structure Follows (F : DifferentialLayer.Defo w.Sym) (T : Pt I → AsymptoticMatrix3) : Prop where
  symm : ∀ p ∈ w.S, (T p).transpose = T p
  det : ∀ p ∈ w.S, (w.pathM p.2 F.1 p.1).det = 1
  speed : ∀ p ∈ w.S, dirDerivWithin w.U 1 (w.pathM p.2 F.1) p.1 =
    w.pathM p.2 F.2 p.1 + T p * w.pathM p.2 F.1 p.1

/-! ## Following the leading frames -/

section

variable (b : Banner I J) (l : Pantry w) (T : Pt I → AsymptoticMatrix3) (x : Rack I J)

/-- Stroke instead starting at actual pre-slot frame. -/
def swipe (i : Slot J) (z : Venue I) :=
  { c.stroke x i z with F := c.path x i.castSucc z }

structure Advance (i : Slot J) (z : Venue I) (s : Stroke) : Prop where
  F : s.F = c.path x i.castSucc z
  k : s.k = (c.booth i).k z
  good : s.Good w.U
  tangent : s.Tangent w.U w.start (c.speed x i.castSucc z)
    (fun _ => (c.booth i).g (x i) z) s.n
  child : EqOn (c.path x i.succ z) (s.child w.start) w.U
  dormant : ¬ b.Active i z →
    EqOn s.n 0 w.U ∧ (c.booth i).g (x i) z = 0
  solver : b.Active i z →
    s.Solver w.U w.start (c.speed x i.castSucc z)
      ((c.isle.jar i).cup.pathSolve z)
  rate : EqOn (c.speed x i.succ z) (s.rate w.start (c.speed x i.castSucc z)) w.U
  rotation : ‖(c.booth i).reed.turn (x i) z‖ = 1

abbrev Step (i : Slot J) (z : Venue I) :=
  c.Advance b x i z (c.stroke x i z)

/-- Certificate the island really carries out the strokes on this dial setting:
for each slot use `swipe`, so we follow even through shuttered sites with
actual pre-slot frame. In particular records absolute and relative rates. -/
structure Procession (n : Node J) : Prop where
  legal : c.isle.Legal b n x
  follows (k) : c.start ≤ k → k ≤ n → Follows (c.frame x k) T
  nReady (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤
    n → DifferentialLayer.VPred l.Ready (c.nField x i)
  stride (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    ∀ z : Venue I, z.1 ∈ w.W → c.Advance b x i z (c.swipe x i z)

/-- A procession without prior disturbance of a pre-slot frame; then the
strokes work directly (`Walk.step`). -/
structure Walk (n : Node J) : Prop extends c.Procession b l T x n where
  rest (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n →
    c.rest i.castSucc = c.frame x i.castSucc

namespace Walk
variable {c b l T x} {n : Node J} (h : c.Walk b l T x n)
  (i : Slot J) (lo : c.start ≤ i.castSucc) (hi : i.succ ≤ n) (z : Venue I)
include h lo hi

theorem swipe_eq : c.swipe x i z = c.stroke x i z := by
  have F : (c.stroke x i z).F = c.path x i.castSucc z := by
    rw [path, ← h.rest i lo hi]
    rfl
  rw [swipe, ← F]

theorem step (hz : z.1 ∈ w.W) : c.Step b x i z := by
  rw [Step, ← h.swipe_eq i lo hi z]
  exact h.stride i lo hi z hz

end Walk
end

/-! ## Criterion -/

/-- Licenses Booth.Permit on each slot; to test the frame we may assume a
walk certificate up to that slot's start. At zero dials. -/
def Offers (b : Banner I J) (l : Pantry w)
    (T : Pt I → AsymptoticMatrix3) (e : ℝ) (n : Node J) : Prop :=
  ∀ i : Slot J, c.start ≤ i.castSucc → i.succ ≤ n →
    c.Walk b l T 0 i.castSucc → (c.booth i).Permit b i l (c.frame 0 i.castSucc) e

structure Credit (b : Banner I J) (l : Pantry w) (T : Pt I → AsymptoticMatrix3) (e : ℝ) : Prop where
  follows : Follows c.base T
  price : l.stock.F.B c.base e
  pref : DifferentialLayer.DPred ((b.staff w).stack.pref c.start) c.base

/-- Ambient pricing through a cut. -/
structure Quote (b : Banner I J) (l : Pantry w) (t : Terms J) (e a : ℝ) (n : Node J) : Prop where
  heading : b.Heading l
  q0 : l.q0 = 0
  tame (j) : j ≤ n → ∀ {f}, (b.staff w).Early j f → l.tame f
  pos : 0 < e
  tax : 1000000 ^ (J + 1) * e ≤ a
  p (i : Slot J) : c.start ≤ i.castSucc → i.succ ≤ n → a ≤ t.p i
  q : a ≤ t.q

structure Show (b : Banner I J) (l : Pantry w) (t : Terms J)
    (T : Pt I → AsymptoticMatrix3) (a : ℝ) (n : Node J) : Prop where
  ready : c.isle.Ready b l t a n
  walk {x} : c.isle.Legal b n x → c.Walk b l T x n

/-- Chamber criterion, homogeneous (`showpiece`) and heterogeneous (`parade`).

If static licenses and prices are in place and offers made, then through
this cut the island is ready; any legal change of dials gives a procession,
even a walk for `showpiece` (walk also at zero dials for `parade`). -/
class Theory : Prop where
  showpiece [Scale]
    {I : Type} [Fintype I] [DecidableEq I] {w : World I} {J} {b : Banner I J}
    {c : Chamber w J} {l : Pantry w} {t T e a n} :
    c.Quote b l t e a n →
    c.Ticket b e a n →
    c.Credit b l T e →
    c.Offers b l T e n →
    c.Show b l t T a n
  parade [Scale]
    {I : Type} [Fintype I] [DecidableEq I] {w : World I} {J} {b : Banner I J}
    {c : Chamber w J} {l : Pantry w} {t T e a n} :
    c.Quote b l t e a n →
    c.Pass b t e a n →
    c.Credit b l T e →
    c.Offers b l T e n →
    c.isle.Ready b l t a n ∧
      c.Walk b l T 0 n ∧
      ∀ x, c.isle.Legal b n x → c.Procession b l T x n

end Chamber
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
