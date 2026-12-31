module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.CompactKernelsForParametrix
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.LPStatement
public import OAI.Analysis.NormEstimates.Triangle
import OAI.Analysis.VectorCalculus.Complex


open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector
open VorticityPreparation.LocalizedVorticity

namespace VorticityPreparation.LayerGeneration.Purify

variable {p : TierBudgets}

/-! ## Identities on packets for the instantaneous shear -/

lemma mat_impulse (a : Setting p) (l : Shear) (x) :
    ofRealMat ℂ (l.mat a false x) =
      1 - outer (unitVec l.coord) (ofRealVec ℂ (l.slope a x)) := by
  change ofRealMat ℂ (transp (1 + (-1 : ℝ) • _)) = _
  apply mat_ext; intro i j
  simp [sub_eq_add_neg, eq_comm, mul_comm, apply_ite Complex.ofReal]

lemma mat_vortex (a : Setting p) (l : Shear) (x) :
    ofRealMat ℂ (l.mat a true x) =
      1 + outer (ofRealVec ℂ (l.slope a x)) (unitVec l.coord) := by
  change ofRealMat ℂ (1 + (1 : ℝ) • _) = _
  apply mat_ext; intro i j
  simp [apply_ite Complex.ofReal]

namespace Amp

/-! ## What to track -/

abbrev Packet := R3 → C3

def fence : Set ℝ := {y | ∃ b, ∃ j : ℤ, |y - j - pilotRow b| ≤ 0.02}

/-- Error budget as a ramp in the row phase. -/
def budget (p : TierBudgets) (x : R3) : ℝ :=
  max (p.D ^ (1.90 : ℝ)) (p.D ^ (0.96 : ℝ) - infDist (x 1 / p.stripe) fence)

/-- Index increment pays a power of `hard` per stage (an extremely mild loss). -/
def accrual (p : TierBudgets) (i : ℕ) : ℝ := p.hard ^ (10000 * i)

/-- Frame field after projection to carrier `k`, normalized by signal `a`. -/
def proj (p : TierBudgets) (k a : ℝ) (f : R3 → R3) : Packet :=
  a⁻¹ • p.px k (ofRealVec ℂ ∘ f)

lemma proj_one (p : TierBudgets) (k : ℝ) (f : R3 → R3) :
    proj p k 1 f = p.px k (ofRealVec ℂ ∘ f) := by
  rw [proj, inv_one, one_smul]

/-- Joint horizontal projection to `(k,0)`. -/
def pin (p : TierBudgets) (k : ℝ) (f : R3 → C3) : R3 → C3 :=
  p.py (p.px k f)

/-- The joint projection at doubled frequency, in weak-signal units. -/
def read (s : Setting p) (k : ℝ) (f : R3 → R3) : Packet :=
  s.μ⁻¹ • pin p (2 * k) (ofRealVec ℂ ∘ f)

/-- Pointwise invariant at one carrier, with nominal impulse `M`. -/
def TracksAt (p : TierBudgets) (k a : ℝ) (i : ℕ) (z : Pair) (M : Packet) (x : R3) : Prop :=
  ‖proj p k a z.m x - M x‖ ≤ accrual p i * budget p x / max 1 |k|

def signal (s : Setting p) (k : ℝ) (i : ℕ) :=
  if k = 0 then 1 else s.level i

/-! ## Nominal conditions -/

structure Regular (p : TierBudgets) (M : Packet) : Prop where
  smooth : ContDiff ℝ 1 M
  bound : ∀ x, ‖M x‖ ≤ p.D ^ (-0.001 : ℝ)

def Narrow (p : TierBudgets) (k : ℝ) (M : Packet) : Prop :=
  ∀ x, ‖p.px k M x - M x‖ ≤ p.D ^ 4

/-- Nominal vortex used in communication. -/
def recv (s : Setting p) (odd : Bool) (m : R3 → C3) : R3 → C3 :=
  s.relabel (.tilt odd) true
    (p.heatY (s.relabel .mask true (curl (p.scrub m))))

/-- Linear transmission of the zero frequency in a sort.
For the other frequencies the output should come from self-interaction
(`Coupling`), not this map. -/
def zeroLead (s : Setting p) (odd : Bool) (m : R3 → C3) : R3 → C3 :=
  p.heatY (s.relabel (.tilt odd) false (p.heatY (s.relabel .mask false (p.scrub m))))

/-- Linear transmission of any frequency in an amplifier module. -/
def moduleLead (s : Setting p) (odd : Bool) (m : R3 → C3) : R3 → C3 :=
  p.scrub (s.relabel (.amplify odd) false (p.scrub m))

/-- Transmitter plane wave profile on one orientation. -/
def broadcast (k : ℝ) (o : Bool) (d : R3 → ℂ) (x : R3) :=
  Complex.exp (Complex.I * (k * (x 0 + face o * x 1) : ℝ)) * d x

def received (p : TierBudgets) (k : ℝ) (o : Bool) (d : R3 → ℂ) (B : R3 → C3) :=
  pin p (2 * k) (fun x => cross (broadcast k o d x • ofRealVec ℂ (qaxis o)) (B x))

/-- The *z* component of the receiving packet `B`, modulo a derivative
along the long-range interaction direction. A derivative contributes little
to the nonlocal response. -/
structure Sender (p : TierBudgets) (k : ℝ) (B : Packet) (o : Bool) (d : R3 → ℂ) : Prop where
  small (x : R3) : ‖d x‖ ≤ p.hard / |k|
  broad (x y : R3) : ‖d x - d y‖ ≤ p.V ^ (-0.41 : ℝ) * ‖x - y‖
  sends : ∃ H : R3 → ℂ, Differentiable ℝ H ∧
    (∀ x, ‖H x‖ ≤ p.V ^ (0.252 : ℝ)) ∧
    ∀ x, ‖B x 2 - Complex.I * (Real.sqrt 2 * k : ℝ) * broadcast k o d x -
      fderiv ℝ H x (qaxis o)‖ ≤ p.hard * p.D ^ (0.96 : ℝ)

/-- In each talk orientation the broadcast encoded in the vortex
should induce the velocity to feed a source; adding up and heating
should give nominal output `N`. -/
structure Coupling (p : TierBudgets) (k : ℝ) (B N : Packet) : Prop where
  receiver (x : R3) : ‖B x‖ ≤ p.hard * budget p x / p.D ^ (0.96 : ℝ)
  transfer : ∃ d : Bool → R3 → ℂ, (∀ o, Sender p k B o (d o)) ∧
    ∀ x, ‖p.heatY (received p k false (d false) B +
      received p k true (d true) B) x - N x‖ ≤ p.D ^ 4

structure StorySort (s : Setting p) (odd : Bool) (k : ℝ) (M N : Packet) : Prop where
  regular : Regular p M
  zero : k = 0 → ∀ x, ‖zeroLead s odd M x - N x‖ ≤ p.D ^ 4
  high : k ≠ 0 → Narrow p k M ∧ Coupling p k (recv s odd M) N

structure StoryAmp (s : Setting p) (odd : Bool) (k : ℝ) (M N : Packet) : Prop where
  regular : Regular p M
  zero : k = 0 → Narrow p k M
  transfer : ∀ x,
    ‖(if k = 0 then 1 else s.A⁻¹) • moduleLead s odd M x - N x‖ ≤ p.D ^ 4

/-! ## Simplified parametrix records -/

def Close (A : Set R3) (f g : Packet) (r : ℝ) : Prop :=
  ∀ x ∈ A, ‖f x - g x‖ ≤ r

structure Shape (A : Set R3) (g : Packet) (C : ℝ) : Prop where
  cont : Continuous g
  small : ∀ y ∈ A, ‖g y‖ ≤ C
  lip : ∀ y ∈ A, ∀ z ∈ A,
    ‖g y - g z‖ ≤ C * ‖y - z‖

abbrev Test (p : TierBudgets) (x : R3) (g : Packet) :=
  Shape (closedBall x 1) g (p.D ^ (-0.02 : ℝ))

/-- Propagation relative to a tame test, with a mild loss on deviations.
Everything is already projected and normalized by the relevant signal here. -/
def Transmits (p : TierBudgets) (A : Set R3) (T : (R3 → C3) → (R3 → C3))
    (f g : Packet) : Prop :=
  ∀ x ∈ A, ∀ h : Packet, Test p x h → ∀ r : ℝ, 0 ≤ r →
    Close (closedBall x 1) f h r →
      ‖g x - T h x‖ ≤ p.hard * r + p.D ^ 5

/-- On each side of an exact shear, some losses are allowed in comparison
to any regular test. -/
def RawShear (s : Setting p) (A : Set R3) (kind : Shear) (vort : Bool)
    (f g : Packet) : Prop :=
  ∃ u v : Packet, Transmits p A id f u ∧
    (∀ x ∈ A, v x = s.relabel kind vort u x) ∧
    Transmits p A id v g

/-- Full scrub: output either projected impulse or vortex. Here we compare
against the corresponding ideal scrub on the actual packet, without having
to provide a regular test. -/
structure RawScrub (p : TierBudgets) (A : Set R3) (vort : Bool) (f g : Packet) : Prop where
  cont : Continuous f
  output (x) : x ∈ A → (∀ y ∈ closedBall x 1, ‖f y‖ ≤ p.D ^ (-0.02 : ℝ)) →
    ‖g x - (if vort then curl else id) (p.scrub f) x‖ ≤ p.D ^ 5

/-- Crude input (before projection) controlling leakage in Bernstein:
used in the zero-frequency amplifier estimate, and the
high-frequency curl comparison on sort. -/
structure Entrance (p : TierBudgets) (A : Set R3) (z : Pair) : Prop where
  smooth : ContDiff ℝ 1 z.m
  crude : ∀ x ∈ A, ‖z.m x‖ ≤ p.D⁻¹

/-- Records needed on one amplifier module. -/
structure RawAmp (s : Setting p) (A : Set R3) (odd : Bool) (k a : ℝ)
    (beginZ endZ : Pair) : Prop where
  entrance : Entrance p A beginZ
  runs : ∃ f g : Packet,
    RawScrub p A false (proj p k a beginZ.m) f ∧
    RawShear s A (.amplify odd) false f g ∧
    RawScrub p A false g (proj p k a endZ.m)

/-- Pre-communication part of a sort. We propagate the vortex at high k, or
the impulse at zero. -/
def RawStart (s : Setting p) (A : Set R3) (odd vort : Bool)
    (f g : Packet) : Prop :=
  ∃ a b c : Packet,
    RawScrub p A vort f a ∧
    RawShear s A .mask vort a b ∧
    Transmits p A p.heatY b c ∧
    RawShear s A (.tilt odd) vort c g

/-! ## Extra records for communication -/

open Lens

/-- Physical identities and estimates in a snapshot of talk.

* `W`: cell vorticity, pullback of physical vorticity divided by `p.a`.
* `u`: cell velocity, pullback of physical induced velocity.
* `v`: the same induced velocity, in physical coordinates composed with placement,
  in units `s.N0 / p.V`. (So `u = N₀ Y v`, with `Y` inverse Jacobian divided by V.)
* `vortex`: covector pullback (up to units) has the expected curl,
  with allowance for a small error e.g. from truncation.

Here “pullback” defaults to the vector field rule. See also
`Executive.Run.air`.

Importantly, **not yet projected**, though the pressure estimate will
eventually be for projected fields.
-/
structure Physics (s : Setting p) (β : ℝ) (Y : R3 → Mat 3 3) (A : Set R3)
    (W u v : R3 → R3) : Prop where
  smooth_u : ContDiff ℝ 1 u
  smooth_W : ContDiff ℝ 1 W
  smooth_v : ContDiff ℝ 1 v
  v_bound (y) : y ∈ A → max ‖v y‖ ‖fderiv ℝ v y‖ ≤ p.D ^ (-0.5 : ℝ) * β
  div (y) : y ∈ A → coordDivergence u y = 0
  W_bound (y) : y ∈ A → ‖W y‖ ≤ p.D⁻¹
  flow (y) : y ∈ A → u y = s.N0 • Y y (v y)
  vortex (y) : y ∈ A →
    ‖curl (fun z => transp (Y z).inverse (v z)) y - W y‖ ≤ p.V ^ (-0.001 : ℝ)

def left (a c : ℝ) (o : Bool) := if o then c else a
def right (c b : ℝ) (o : Bool) := if o then b else c

/-- Normalized response and budget densities for the orientation. -/
def response (s : Setting p) (F : Motion) (o : Bool) (x : R3) (t : ℝ) :=
  (cart p s.h).reading s (axisTalk o) F t x / s.μ

def power (s : Setting p) (F : Motion) (o : Bool) (x : R3) (t : ℝ) :=
  (cart p s.h).power s (axisTalk o) F t x / s.μ

/-- Quadratic part from two filtered packets. -/
def matchSource (s : Setting p) (k : ℝ) (u W : R3 → R3) : Packet :=
  s.μ⁻¹ • pin p (2 * k) (fun x => cross (proj p k 1 u x) (proj p k 1 W x))

/-- A special oracle form of the parametrix on the two communications.
With doubled packet tiny at entry, a tame test for the projected source can
be read at the end, using essentially no diffusion on the test, plus a
mild loss on deviations.

Uses arbitrary continuous rates to keep the record independent of geometry.
-/
def Duhamel (s : Setting p) (A : Set R3) (a c b k : ℝ)
    (Z : ℝ → Pair) (u : ℝ → R3 → R3) : Prop :=
  ∀ x ∈ A, Close (closedBall x 1) (read s k (Z a).m) 0 (p.D ^ 10) →
    ∀ h : Bool → Packet, (∀ o, Test p x (h o)) →
      ∀ e : ℝ, 0 ≤ e →
        (∀ o,
          let l := left a c o
          let r := right c b o
          ∃ g G : ℝ → ℝ, ContinuousOn g (Icc l r) ∧ ContinuousOn G (Icc l r) ∧
            |(∫ t in l..r, g t) - 1| ≤ p.D ^ 10 ∧ (∫ t in l..r, G t) ≤ p.hard ∧
            ∀ t ∈ Icc l r, |g t| ≤ G t ∧
              Close (closedBall x 1) (read s k (fun x => cross (u t x) ((Z t).W x)))
                (g t • h o) (G t * e + p.D ^ 9)) →
          ‖read s k (Z b).m x - (h false x + h true x)‖ ≤
            p.hard ^ 5 * e + p.D ^ 5

/-- Geometry and physics on talk. -/
structure Channel (s : Setting p) (A : Set R3) (a c b : ℝ)
    (Z : ℝ → Pair) (u : ℝ → R3 → R3) (F : Motion) : Prop where
  times : a ≤ c ∧ c ≤ b
  inside : A ⊆ (cart p s.h).dom
  geometry : ∀ o,
    (cart p s.h).Comm s (axisTalk o) F (left a c o) (right c b o)
  physics : ∀ t ∈ Icc a b, ∀ q,
    (cart p s.h).View p s.h F t q →
    ∃ v, Physics s (bleach p s.h q) ((cart p s.h).Y p F t) A (Z t).W (u t) v

/-- Talk record at high frequency. In particular:
* Duhamel-like transfer of the source (read at `(2k,0)`).
* Negligible mismatch replacing that source by `matchSource`,
  the interaction of two copies of the `k` packet.

Once we have these data we can estimate high-frequency doubling
without having to estimate the tracks on other carriers. -/
structure Air (s : Setting p) (A : Set R3) (a c b k : ℝ)
    (Z : ℝ → Pair) (u : ℝ → R3 → R3) (F : Motion) : Prop extends Channel s A a c b Z u F where
  raw : ∀ t ∈ Icc a b,
    Transmits p A id (proj p k 1 (Z a).W) (proj p k 1 (Z t).W)
  duhamel : Duhamel s A a c b k Z u
  inlet : Close A (read s k (Z a).m) 0 (p.D ^ 10)
  match_leak : ∀ t ∈ Icc a b,
    Close A (read s k (fun x => cross (u t x) ((Z t).W x)))
      (matchSource s k (u t) (Z t).W) (p.D ^ 10)

/-- Records needed on one sorting stage. -/
structure RawSort (s : Setting p) (A : Set R3) (odd : Bool) (k : ℝ)
    (beginZ endZ : Pair) : Prop where
  entrance : Entrance p A beginZ
  zero : k = 0 → ∃ f g : Packet,
    RawStart s A odd false (proj p k 1 beginZ.m) f ∧
    Transmits p A id f g ∧
    Transmits p A p.heatY g (proj p k 1 endZ.m)
  high : k ≠ 0 → ∃ (a c b : ℝ) (Z : ℝ → Pair) (u : ℝ → R3 → R3) (F : Motion),
    RawStart s A odd true (proj p k 1 beginZ.m) (proj p k 1 (Z a).W) ∧
    Air s A a c b k Z u F ∧
    Transmits p A p.heatY (read s k (Z b).m) (read s k endZ.m) ∧
    Close A (read s k endZ.m) (proj p (2 * k) s.μ endZ.m) (p.D ^ 10)

/-! ## Required margin for a one-stage theorem -/

def Near (p : TierBudgets) (A : Set R3) (x : R3) : Prop :=
  closedBall x (p.V ^ (0.40 : ℝ)) ⊆ A

/-! ## Budget knobs -/

open Analysis.AsymptoticField.Tropical.Trop

/-- Shared bounds on the setting and its shear profiles, with some
key consequences supplied to `payfund`. -/
class OK (s : Setting p) : Prop where
  legal : LegalPath s
  plates : Plates s p.hard

section
variable (s : Setting p) [OK s]

@[scoped trop_rule]
lemma h_price : Trigger s.h
    (p.V ^ (-2 / 3 : ℝ) * p.E / p.tierBudget 159000 ≤ s.h ∧
    s.h ≤ p.V ^ (-2 / 3 : ℝ) * p.E * p.tierBudget 159000) :=
  let h : LegalPath s := OK.legal
  ⟨h.hmin, h.hmax⟩

@[scoped trop_rule]
lemma mu_price : Trigger s.μ
    (s.N0 * p.b ^ 2 / p.tierBudget 130000 ≤ s.μ ∧ s.μ ≤ s.N0 * p.b ^ 2 * p.tierBudget 130000) :=
  let h : LegalPath s := OK.legal
  ⟨h.μmin, h.μmax⟩

@[scoped trop_rule]
lemma gain_price : Trigger s.A
    (p.κ ^ (0.1 : ℝ) ≤ s.A ∧ s.A ≤ p.κ ^ (0.2 : ℝ)) :=
  Tuned.gain OK.legal

end

/-! ## Error ramp -/

@[scoped trop_rule]
lemma budget_mem (p : TierBudgets) (x : R3) : Trigger (budget p x)
    (p.D ^ (1.90 : ℝ) ≤ budget p x ∧ budget p x ≤ p.D ^ (0.96 : ℝ)) :=
  ⟨le_max_left .., max_le (by payfund []) (sub_le_self _ infDist_nonneg)⟩

section
variable (p : TierBudgets)

lemma ramp_ratio {x y : R3} (h : |x 1 - y 1| ≤ 100) :
    budget p x ≤ 2 * budget p y := by
  have d : dist (y 1 / p.stripe) (x 1 / p.stripe) ≤ budget p y := by
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos (by payfund [] : 0 < p.stripe)]
    payfund [h]
  rw [budget, two_mul]
  apply max_le (by payfund [])
  refine le_trans ?_ (add_le_add (le_max_right ..) d)
  rw [sub_add, sub_le_sub_iff_left, sub_le_iff_le_add]
  exact infDist_le_infDist_add_dist

lemma pilot {b x} (hx : InRow p (pilotRow b) 0.02 x) :
    budget p x = p.D ^ (0.96 : ℝ) := by
  have : x 1 / p.stripe ∈ fence := ⟨b, hx⟩
  rw [budget, infDist_zero_of_mem this, sub_zero]
  exact max_eq_right (by payfund [])

lemma off {x} (hx : ∀ b, ¬ InRow p (pilotRow b) 0.03 x) :
    budget p x = p.D ^ (1.90 : ℝ) := by
  rw [budget, max_eq_left]
  refine (sub_nonpos.mpr ?_).trans (by payfund [])
  have h : fence.Nonempty := ⟨pilotRow true, true, 0, by norm_num⟩
  refine (le_infDist h).mpr ?_
  rintro z ⟨b, j, hj⟩
  by_contra! hd
  apply hx b
  refine ⟨j, ?_⟩
  rw [sub_sub] at hj ⊢
  exact ((abs_sub_le _ _ _).trans (add_le_add hd.le hj)).trans
    ((add_le_add_left (by payfund [] : p.D ^ (0.96 : ℝ) ≤ 0.01) _).trans (by norm_num))

lemma accrual_mem {i} (hi : i ≤ count p) :
    accrual p i ∈ Icc 1 (p.D ^ (-0.003 : ℝ)) := by
  rw [accrual, Nat.mul_comm, pow_mul]
  have hh : 1 ≤ p.hard := by payfund []
  refine ⟨one_le_pow₀ (one_le_pow₀ hh), ?_⟩
  payfund [one_le_pow₀ (n := i) hh, (pow_le_pow_right₀ hh hi).trans Tuned.hard_run]

end

/-! ## Boxes at a fixed point

One local step consumes a unit of margin. These are all small enough to use a
constant budget on the whole box. For nonlocal steps we will change centers.
-/

def box (p : TierBudgets) (x : R3) (n : ℕ) : Set R3 :=
  {y | dist y x ≤ (n : ℝ) * p.V ^ (0.26 : ℝ)} ∩ {y | |y 1 - x 1| ≤ (n : ℝ)}

variable {x y z : R3} {m n : ℕ}

lemma box_self : x ∈ box p x n := by
  have h : 0 ≤ p.V ^ (0.26 : ℝ) := by payfund []
  simp [box, mul_nonneg (Nat.cast_nonneg n) h]

lemma box_mono (h : m ≤ n) : box p x m ⊆ box p x n := by
  have hn : (m : ℝ) ≤ n := by exact_mod_cast h
  intro y hy
  exact ⟨hy.1.trans (mul_le_mul_of_nonneg_right hn (by payfund [])), hy.2.trans hn⟩

lemma box_budget (hy : y ∈ box p x n) (hn : n ≤ 100) :
    budget p y ≤ 2 * budget p x :=
  ramp_ratio p (hy.2.trans (show (n : ℝ) ≤ 100 by exact_mod_cast hn))

lemma box_convex : Convex ℝ (box p x n) :=
  (convex_closedBall x _).inter
    ((convex_closedBall (x 1) (n : ℝ)).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

lemma box_next (hy : y ∈ box p x n) (hd : dist z y ≤ p.V ^ (0.26 : ℝ))
    (hv : |z 1 - y 1| ≤ 1) : z ∈ box p x (n + 1) := by
  simp only [box, mem_inter_iff, mem_ofPred, Nat.cast_add, Nat.cast_one]
  rw [add_comm (n : ℝ), add_mul, one_mul]
  exact ⟨(dist_triangle z y x).trans (add_le_add hd hy.1),
    (abs_sub_le _ _ _).trans (add_le_add hv hy.2)⟩

lemma box_step (hy : y ∈ box p x n) : closedBall y 1 ⊆ box p x (n + 1) := by
  intro z hz
  rw [mem_closedBall] at hz
  exact box_next hy (hz.trans (by payfund [])) ((PiLp.dist_apply_le z y _).trans hz)

/-- Enough local margin at center x (whereas `Near`
gives also enough nonlocal margin). -/
def Room (p : TierBudgets) (A : Set R3) (x : R3) : Prop :=
  box p x 100 ⊆ A

variable {A : Set R3}

lemma Room.box_all (hx : Room p A x) (hn : n ≤ 100) :
    box p x n ⊆ A :=
  (box_mono hn).trans hx

lemma Room.self (hx : Room p A x) : x ∈ A :=
  hx box_self

lemma Near.room_of (hx : Near p A x) (hy : dist y x ≤ p.V ^ (0.35 : ℝ)) : Room p A y := by
  intro z hz
  apply hx
  rw [mem_closedBall]
  have : dist z y ≤ (100 : ℕ) * p.V ^ (0.26 : ℝ) := hz.1
  norm_num only [Nat.cast_ofNat] at this
  payfund [this, hy, dist_triangle z y x]

lemma Near.room (hx : Near p A x) : Room p A x :=
  hx.room_of (by rw [dist_self]; payfund [])

/-! ## One carried note -/

/-- For analysis of one stage and one carrier:
`i` is the stage index on entrance (its only role is pricing),
`k` the frequency on entrance. -/
structure Note (p : TierBudgets) where
  i : ℕ
  count_le : i ≤ count p
  k : ℝ
  size : Snapped p k

namespace Note

variable (n₀ : Note p)

/-- Frequency cost. -/
def K := max 1 |n₀.k|

/-- Local pointwise tolerance (before dividing by frequency). -/
def tol (x : R3) := accrual p n₀.i * budget p x

/-- Largest tolerance (on pilot rows). -/
def maxTol := accrual p n₀.i * p.D ^ (0.96 : ℝ)

end Note

@[scoped trop_rule]
lemma Note.K_price (n₀ : Note p) : Trigger n₀.K
    (1 ≤ n₀.K ∧ |n₀.k| ≤ n₀.K ∧ n₀.K ≤ p.tierBudget 170001) :=
  ⟨le_max_left .., le_max_right .., max_le (by payfund []) n₀.size.hi⟩

@[scoped trop_rule]
lemma Note.accrual_price (n₀ : Note p) : Trigger (accrual p n₀.i)
    (1 ≤ accrual p n₀.i ∧ accrual p n₀.i ≤ p.D ^ (-0.003 : ℝ)) :=
  accrual_mem p n₀.count_le

attribute [scoped trop_rule] Note.tol.eq_1 Note.maxTol.eq_1

namespace Note

variable (n₀ : Note p)

def High := n₀.K = |n₀.k| ∧ p.κ ^ 2 ≤ |n₀.k|

lemma high (h : n₀.k ≠ 0) : n₀.High :=
  ⟨max_eq_right (by payfund [n₀.size.lo h]), by payfund [n₀.size.lo h]⟩

lemma tol_next :
    accrual p (n₀.i + 1) * budget p x = p.hard ^ 10000 * n₀.tol x := by
  rw [tol, accrual, accrual, Nat.mul_add, mul_one, add_comm, pow_add, mul_assoc]

/-- Normalized projected input is on track. -/
structure Tracks (A : Set R3) (f M : Packet) : Prop where
  close (x : R3) : x ∈ A → ‖f x - M x‖ ≤ n₀.tol x / n₀.K
  reg : Regular p M

variable {n₀} {f M : Packet}

lemma Tracks.bound (h : n₀.Tracks A f M) (hx : x ∈ A) :
    ‖f x‖ ≤ p.D ^ (-0.002 : ℝ) := by
  exact norm_chain (h.close _ hx) (h.reg.bound x) (by payfund [])

lemma Tracks.near (h : n₀.Tracks A f M) (hx : Room p A x) (hn : n ≤ 100) :
    Close (box p x n) f M (2 * n₀.tol x / n₀.K) := by
  intro y hy
  payfund [h.close y (hx.box_all hn hy), box_budget hy hn]

end Note

/-! ## Local test fields and matching -/

/-- A raw field f matched with a regular leading term g in the current box,
to error e. -/
structure Match (p : TierBudgets) (A : Set R3) (x : R3) (n : ℕ) (f g : Packet)
    (C e : ℝ) : Prop where
  room : box p x n ⊆ A
  shape : Shape (box p x n) g C
  close : Close (box p x n) f g e

variable {f g g' : Packet} {C D e e' : ℝ}

lemma Shape.nonneg (hg : Shape (box p x n) g C) : 0 ≤ C :=
  (norm_nonneg _).trans (hg.small _ box_self)

lemma Shape.mono {B} (hg : Shape A g C) (hm : B ⊆ A) (hC : C ≤ D) :
    Shape B g D where
  cont := hg.cont
  small y hy := (hg.small y (hm hy)).trans hC
  lip y hy z hz := (hg.lip y (hm hy) z (hm hz)).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

lemma Shape.add (hg : Shape A g C) (hg' : Shape A g' D) :
    Shape A (g + g') (C + D) where
  cont := hg.cont.add hg'.cont
  small y hy := (norm_add_le ..).trans (add_le_add (hg.small y hy) (hg'.small y hy))
  lip := by
    intro y hy z hz
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans (add_le_add (hg.lip y hy z hz) (hg'.lip y hy z hz))

namespace Match

lemma relax (h : Match p A x n f g C e) (hC : C ≤ D) (he : e ≤ e') :
    Match p A x n f g D e' :=
  ⟨h.room, h.shape.mono le_rfl hC, fun y hy => (h.close y hy).trans he⟩

lemma center (h : Match p A x n f g C e) :
    ‖f x - g x‖ ≤ e :=
  h.close _ box_self

lemma nonneg (h : Match p A x n f g C e) : 0 ≤ e :=
  (norm_nonneg _).trans h.center

lemma transmit {f' : Packet} {T : Packet → Packet}
    (h : Match p A x (n + 1) f g C e) (ht : Transmits p A T f f')
    (hC : C ≤ p.D ^ (-0.02 : ℝ)) (hg : Shape (box p x n) (T g) D) :
    Match p A x n f' (T g) D (p.hard * e + p.D ^ 5) := by
  have hr := (box_mono (Nat.le_succ _)).trans h.room
  exact ⟨hr, hg, fun y hy => ht y (hr hy) g (h.shape.mono (box_step hy) hC) e h.nonneg
    (fun z hz => h.close z (box_step hy hz))⟩

lemma keep {f' : Packet}
    (h : Match p A x (n + 1) f g C e) (ht : Transmits p A id f f')
    (hC : C ≤ p.D ^ (-0.02 : ℝ)) :
    Match p A x n f' g C (p.hard * e + p.D ^ 5) :=
  h.transmit ht hC (h.shape.mono (box_mono (Nat.le_succ _)) le_rfl)

end Match

end Amp
end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
