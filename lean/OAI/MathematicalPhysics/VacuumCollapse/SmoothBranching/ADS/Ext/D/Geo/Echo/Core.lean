module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Moves in an annular chart: analytic width data

Treat one integration-along-rulings move of the effective calculus
(ADS bchirp; annulus geometry as in dann). We're interested in this operator
in a particular testing chamber of the exterior construction. Restrict
the **observation** point to a tube. We write the operator there as an integral
of a weight times the input at a **child**. It's a child in the calculation
of a field, not necessarily earlier in physical time.

Geometry-only information like this can serve many different calculations
with phases, spectra, fields constrained only somewhere, etc. It describes
analytic widths, and can also specify support relations and legal velocities.
The formulas are exact in K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] {B : Type}

/-- Testing a pose in annulus (pocket) coordinates T,Z,x,Y.
`x` and `y` center **x** and **Y**; test with T,Z centered anywhere.
Width costs (larger = narrower):
`t` for T,Z, `r` for x, `s` for Y. -/
structure Stool where
  x : K
  y : K
  t : ℝ
  r : ℝ
  s : ℝ

def Stool.rows (p : Stool) : Set K4 :=
  {a | a 2 ∈ disc p.r p.x ∧ a 3 ∈ disc p.s p.y}

def Stool.fee (p : Stool) : Fin 4 → ℝ := ![p.t, p.t, p.r, p.s]

def Stool.dress (p : Stool) (r s : ℝ) : Stool :=
  { p with r := r, s := s }

/-- Cue criterion at the given pose; `B` can be a set of spectator values.
It includes independence on the whole tube; analyticity is required with the
indicated widths in all four coordinates. -/
structure ClearTone (chart : K4 → K4) (p : Stool) (f : B → K4 → KC) : Prop where
  still (b b') {a} : a ∈ p.rows → f b (chart a) = f b' (chart a)
  hol (b) {a} : a ∈ p.rows → Hol (f b ∘ chart) (box p.fee a)

/-! ## Moves

A ping describes one move. It includes a scale H: the *price* of the
integration variable, thought of as a gap; it's fixed for this move.
`ζ` is some width overhead.
-/

abbrev Move (B : Type) := B → (K4 → KC) → K4 → KC

/-- Local integral representation, on the specified observation tube. -/
structure Ping where
  child : K4 → K → K4
  weight : K4 → K → KC

namespace Ping

/-- The integrand in the representation. -/
def integrand (m : Ping) (chart : K4 → K4) (f : K4 → KC) (a : K4) (h : K) : KC :=
  m.weight a h * f (chart (m.child a h))

def Awake (m : Ping) (p : Stool) : Prop :=
  ∃ a ∈ p.rows, ∃ h, m.weight a h ≠ 0

/-- Gap carrying nonzero weight somewhere, or at least nearby. -/
def Near (m : Ping) (p : Stool) (ζ H : ℝ) (h : K) : Prop :=
  ∃ a ∈ p.rows, ∃ k ∈ disc (H + ζ) h, m.weight a k ≠ 0

/-- `leg` is a suitably chosen endpoint relation for the application.
Weight analyticity can be required at *every* gap: where the gap costs aren't
appropriate the weight should vanish identically. -/
structure Spec (m : Ping) (chart : K4 → K4) (p : Stool) (ζ H : ℝ)
    (leg : K4 → K4 → Prop) (E : Move B) : Prop where
  eq (b) {f a} : Lifts f → a ∈ p.rows →
    E b f (chart a) = ∫ᶻ h, m.integrand chart f a h
  root_eq {a a'} : a ∈ p.rows → a 2 = a' 2 → a 3 = a' 3 → m.weight a = m.weight a'
  drift_eq {a a'} : a ∈ p.rows → a 2 = a' 2 → a 3 = a' 3 →
    ∀ h, m.child a h - a = m.child a' h - a'
  weight_lifts : LiftsOn (Function.uncurry m.weight) (p.rows ×ˢ Set.univ)
  child_lifts : LiftsOn (Function.uncurry m.child) (p.rows ×ˢ Set.univ)
  pos_lifts : m.Awake p → LiftsOn (chart ∘ Function.uncurry m.child) (p.rows ×ˢ Set.univ)
  exact_price {a h} : a ∈ p.rows → m.weight a h ≠ 0 → ExactPrice H h
  legal {a h} : a ∈ p.rows → m.weight a h ≠ 0 → leg a (m.child a h)
  weight_hol (h) : Hol (Function.uncurry m.weight) (p.rows ×ˢ disc (H + ζ) h)
  child_hol {h} : m.Near p ζ H h →
    Hol (Function.uncurry m.child) (p.rows ×ˢ disc (H + ζ) h)

/-- Velocity with respect to gap. -/
def velocity (m : Ping) (a : K4) (h : K) : K4 :=
  difZ (m.child a) h 1

/-! ### Short chords

For a short chord write ℓ for the **price** of its length. Relative to a launch
center we expect x at price 2ℓ, Y variation at price ℓ.

Use Y gap `h` as integration variable. The child is given by riding along
the chord by this amount. We want a description even of some rides when the
weight is zero.
-/

/-- Short rides. Typical costs `0 < ζ < ℓ, p.r ≥ 2ℓ+ζ, p.s ≥ ℓ+ζ`.
Some fields on a thicker germ, for variation estimates.
Velocity criterion `check` takes position and velocity as arguments. -/
structure Ride (m : Ping) (p : Stool) (ζ ℓ : ℝ) (check : K4 → K4 → Prop) : Prop where
  start {a} : a ∈ p.rows → m.child a 0 = a
  y {a h} : a ∈ p.rows → Price ℓ h → m.child a h 3 = a 3 + h
  flow {a h k} : a ∈ p.rows → Price ℓ h → m.child a h ∈ p.rows →
    Price ℓ k → m.child (m.child a h) k = m.child a (h + k)
  valid {a h} : a ∈ p.rows → Price ℓ h → check (m.child a h) (m.velocity a h)
  hol : Hol (Function.uncurry m.child) ((p.dress ζ ζ).rows ×ˢ disc ζ 0)
  drift {a h} : a ∈ (p.dress ζ ζ).rows →
    ∀ {q}, ℓ ≤ q → Price q h → Price q (m.child a h - a)
  x {a h} : a ∈ (p.dress (2*ℓ) ℓ).rows →
    ∀ {q}, ℓ ≤ q → Price q h → Price (q + ℓ) (m.child a h 2 - a 2)
  transverse {a} : a ∈ p.rows → High (2*ℓ) (a 2) → ExactPrice ℓ (m.velocity a 0 2)

/-- Short chord ping. `D` is the depth unit for the chord (exact price 2ℓ).
`check` constrains rides, `leg` constrains endpoints with nonzero weight.
Fields after `ride` describe behavior near small depths; the last says
all relevant gaps giving child depth near 0 agree to more than chord length. -/
structure Short (m : Ping) (chart : K4 → K4) (p : Stool) (ζ H ℓ : ℝ) (D : K)
    (leg check : K4 → K4 → Prop) (E : Move B) : Prop
    extends m.Spec chart p ζ H leg E where
  le_gap : ℓ ≤ H
  ride : m.Awake p → m.Ride p ζ ℓ check
  gap {a h} : a ∈ p.rows → m.weight a h ≠ 0 →
    (a 2 ≤ 1e-8*D ∨ m.child a h 2 ≤ 1e-8*D) →
    a 2 < m.child a h 2 ∧ ExactPrice (H + ℓ) (m.child a h 2 - a 2)
  slope {a h} : a ∈ p.rows → m.weight a h ≠ 0 →
    High (2*ℓ) (m.child a h 2) → ExactPrice ℓ (m.velocity a h 2)
  cross {a a' h h'} : a ∈ p.rows → m.weight a h ≠ 0 →
    High (2*ℓ) (m.child a h 2) → a' ∈ p.rows → m.weight a' h' ≠ 0 →
    High (2*ℓ) (m.child a' h' 2) → High ℓ (h - h')

/-! ### Longer arcs

In this case x is preserved exactly on the moves of interest.
`check` can for instance say the move is a certain glider trajectory.
-/

structure Long (m : Ping) (chart : K4 → K4) (p : Stool) (ζ H : ℝ)
    (leg : K4 → K4 → Prop) (check : K4 → K → K4 → Prop) (E : Move B) : Prop
    extends m.Spec chart p ζ H leg E where
  x {a h} : a ∈ p.rows → m.Near p ζ H h → m.child a h 2 = a 2
  y {a h} : a ∈ p.rows → m.Near p ζ H h → m.child a h 3 = a 3 + h
  valid {a h} : a ∈ p.rows → m.Near p ζ H h → check a h (m.child a h)
  variation {a a' h s} : a ∈ p.rows → a' ∈ p.rows → m.Near p ζ H h →
    High s (a' 2 - a 2) → High s (a' 3 - a 3) →
    High (s-ζ) ((m.child a' h - a') - (m.child a h - a))

end Ping

def Short (chart : K4 → K4) (p : Stool) (ζ H ℓ : ℝ) (D : K)
    (leg check : K4 → K4 → Prop) (E : Move B) : Prop :=
  ∃ m : Ping, m.Short chart p ζ H ℓ D leg check E

def Long (chart : K4 → K4) (p : Stool) (ζ H : ℝ)
    (leg : K4 → K4 → Prop) (check : K4 → K → K4 → Prop) (E : Move B) : Prop :=
  ∃ m : Ping, m.Long chart p ζ H leg check E

/-! ## Pose manipulation -/

namespace Stool

variable {p q : Stool} {a b : K4} {r s : ℝ}

def center (p : Stool) : K4 := ![0,0,p.x,p.y]

theorem mem_rows :
    a ∈ p.rows ↔ High p.r (a 2 - p.x) ∧ High p.s (a 3 - p.y) := Iff.rfl

theorem center_mem : p.center ∈ p.rows :=
  ⟨mem_disc_self, mem_disc_self⟩

theorem high_x (ha : a ∈ p.rows) (hb : b ∈ p.rows) : High p.r (a 2 - b 2) :=
  (mem_rows.mp ha).1.sub_trans (mem_rows.mp hb).1.sub_symm

theorem high_y (ha : a ∈ p.rows) (hb : b ∈ p.rows) : High p.s (a 3 - b 3) :=
  (mem_rows.mp ha).2.sub_trans (mem_rows.mp hb).2.sub_symm

theorem keep (ha : a ∈ p.rows) (hx : High p.r (b 2 - a 2))
    (hy : High p.s (b 3 - a 3)) : b ∈ p.rows :=
  ⟨hx.sub_trans ha.1, hy.sub_trans ha.2⟩

theorem box_subset (ha : a ∈ p.rows) : box p.fee a ⊆ p.rows :=
  fun _ h => keep ha (h 2) (h 3)

theorem wide_rows : WideZ p.rows :=
  ⟨max p.r p.s, fun _ ha _ hb => keep ha ((mem_disc.mp hb).apply 2 |>.mono (le_max_left ..))
    ((mem_disc.mp hb).apply 3 |>.mono (le_max_right ..))⟩

theorem fee_le (ht : p.t ≤ q.t) (hr : p.r ≤ q.r) (hs : p.s ≤ q.s) :
    p.fee ≤ q.fee := by
  intro i
  fin_cases i
  exacts [ht, ht, hr, hs]

theorem rows_subset (hc : q.center ∈ p.rows) (hr : p.r ≤ q.r) (hs : p.s ≤ q.s) :
    q.rows ⊆ p.rows :=
  fun _ ha => keep hc ((mem_rows.mp ha).1.mono hr) ((mem_rows.mp ha).2.mono hs)

theorem subset_dress (hr : r ≤ p.r) (hs : s ≤ p.s) : p.rows ⊆ (p.dress r s).rows :=
  rows_subset center_mem hr hs

theorem dress_subset_dress {r' s' : ℝ} (hsub : q.rows ⊆ p.rows)
    (hr : r ≤ p.r) (hs : s ≤ p.s) (hr' : r ≤ r') (hs' : s ≤ s') :
    (q.dress r' s').rows ⊆ (p.dress r s).rows :=
  rows_subset (subset_dress hr hs (hsub center_mem)) hr' hs'

end Stool

variable {chart : K4 → K4} {p q : Stool}

theorem ClearTone.mono {f : B → K4 → KC} (h : ClearTone chart p f)
    (hsub : q.rows ⊆ p.rows) (hle : p.fee ≤ q.fee) : ClearTone chart q f where
  still b b' _ ha := h.still b b' (hsub ha)
  hol b _ ha := (h.hol b (hsub ha)).mono (box_anti hle)

/-- Usual rates for short chords. -/
structure Rates (p : Stool) (ζ ℓ : ℝ) : Prop where
  nonneg : 0 ≤ ζ
  lt : ζ < ℓ
  r : 2*ℓ + ζ ≤ p.r
  s : ℓ + ζ ≤ p.s

variable {ζ Z H ℓ : ℝ}

namespace Rates

theorem pos (h : Rates p ζ ℓ) : 0 < ℓ := h.nonneg.trans_lt h.lt

theorem r₀ (h : Rates p ζ ℓ) : 2*ℓ ≤ p.r := le_trans (le_add_of_nonneg_right h.nonneg) h.r

theorem s₀ (h : Rates p ζ ℓ) : ℓ ≤ p.s := le_trans (le_add_of_nonneg_right h.nonneg) h.s

theorem le_r (h : Rates p ζ ℓ) : ζ ≤ p.r :=
  h.lt.le.trans ((le_mul_of_one_le_left h.pos.le one_le_two).trans h.r₀)

theorem le_s (h : Rates p ζ ℓ) : ζ ≤ p.s := h.lt.le.trans h.s₀

theorem wide (h : Rates p ζ ℓ) : p.rows ⊆ (p.dress ζ ζ).rows :=
  Stool.subset_dress h.le_r h.le_s

theorem chord (h : Rates p ζ ℓ) : p.rows ⊆ (p.dress (2*ℓ) ℓ).rows :=
  Stool.subset_dress h.r₀ h.s₀

end Rates

variable {m : Ping} {D : K}
  {leg leg' check check' : K4 → K4 → Prop}
  {test test' : K4 → K → K4 → Prop}
  {E : Move B}

namespace Ping

variable {a : K4} {h k : K}

theorem awake (ha : a ∈ p.rows) (hh : m.weight a h ≠ 0) : m.Awake p :=
  ⟨_, ha, _, hh⟩

theorem Awake.mono (w : m.Awake p) (hsub : p.rows ⊆ q.rows) : m.Awake q :=
  let ⟨a, ha, hh⟩ := w
  ⟨a, hsub ha, hh⟩

theorem weight_eq_zero (w : ¬m.Awake p) (ha : a ∈ p.rows) (h) : m.weight a h = 0 :=
  not_ne_iff.mp fun hh => w (awake ha hh)

theorem near (ha : a ∈ p.rows) (hh : m.weight a h ≠ 0) : m.Near p ζ H h :=
  ⟨_, ha, _, mem_disc_self, hh⟩

theorem Near.awake (n : m.Near p ζ H h) : m.Awake p :=
  let ⟨_, ha, _, _, hh⟩ := n
  Ping.awake ha hh

theorem Near.around (n : m.Near p ζ H h) (hk : k ∈ disc (H + ζ) h) : m.Near p ζ H k := by
  unfold Near
  rwa [disc_eq hk]

theorem Near.mono (n : m.Near p Z H h) (hsub : p.rows ⊆ q.rows)
    (hz : ζ ≤ Z) : m.Near q ζ H h :=
  let ⟨a, ha, k, hk, hw⟩ := n
  ⟨a, hsub ha, k, disc_anti (by gcongr) hk, hw⟩

theorem Spec.price_near (s : m.Spec chart p ζ H leg E) (hζ : 0 ≤ ζ)
    (n : m.Near p ζ H h) : ExactPrice H h := by
  obtain ⟨a, ha, k, hk, hw⟩ := n
  have hp := (s.exact_price ha hw).sub
    ((mem_disc.mp hk).mono (le_add_of_nonneg_right hζ))
  rwa [sub_sub_cancel] at hp

/-- Only the input values at children carrying nonzero weight matter. -/
theorem Spec.congr (s : m.Spec chart p ζ H leg E) (b b') (ha : a ∈ p.rows)
    {f g} (hf : Lifts f) (hg : Lifts g)
    (he : ∀ h, m.weight a h ≠ 0 → f (chart (m.child a h)) = g (chart (m.child a h))) :
    E b f (chart a) = E b' g (chart a) := by
  rw [s.eq b hf ha, s.eq b' hg ha]
  apply integralZ_congr'
  intro h _
  unfold integrand
  by_cases hh : m.weight a h = 0
  · rw [hh, zero_mul, zero_mul]
  · rw [he h hh]

theorem Spec.eq_zero (s : m.Spec chart p ζ H leg E) (b) (ha : a ∈ p.rows)
    {f} (hf : Lifts f) (he : ∀ h, m.weight a h ≠ 0 → f (chart (m.child a h)) = 0) :
    E b f (chart a) = 0 := by
  rw [s.eq b hf ha]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  intro h _
  unfold integrand
  by_cases hh : m.weight a h = 0
  · rw [hh, zero_mul]
  · rw [he h hh, mul_zero]

theorem Spec.exists_child (s : m.Spec chart p ζ H leg E) {b f} (ha : a ∈ p.rows)
    (hf : Lifts f) (hn : E b f (chart a) ≠ 0) :
    ∃ h, m.weight a h ≠ 0 ∧ f (chart (m.child a h)) ≠ 0 := by
  by_contra! h
  exact hn (s.eq_zero b ha hf h)

theorem Spec.integrand_boundSupport (s : m.Spec chart p ζ H leg E)
    (ha : a ∈ p.rows) (f) : BoundSupportZ (m.integrand chart f a) :=
  ⟨H, fun _ ht => (s.exact_price ha (left_ne_zero_of_mul ht)).price⟩

theorem Spec.integrand_lifts (s : m.Spec chart p ζ H leg E)
    (ha : a ∈ p.rows) {f} (hf : Lifts f) : Lifts (m.integrand chart f a) := by
  by_cases w : m.Awake p
  · have h := s.weight_lifts.mul (hf.comp (s.pos_lifts w) fun _ _ => trivial)
    exact h.comp ((LiftsOn.const a).pair LiftsOn.id) fun _ _ => ⟨ha, trivial⟩
  · refine (LiftsOn.const 0).congr fun h _ => ?_
    rw [integrand, weight_eq_zero w ha, zero_mul]

/-! ## Restricting the domain -/

theorem Spec.mono (s : m.Spec chart p ζ H leg E)
    (hsub : q.rows ⊆ p.rows) (hz : ζ ≤ Z) :
    m.Spec chart q Z H leg E where
  eq b := fun hf ha => s.eq b hf (hsub ha)
  root_eq := fun ha => s.root_eq (hsub ha)
  drift_eq := fun ha => s.drift_eq (hsub ha)
  weight_lifts := s.weight_lifts.mono (Set.prod_mono hsub (by rfl))
  child_lifts := s.child_lifts.mono (Set.prod_mono hsub (by rfl))
  pos_lifts w := (s.pos_lifts (w.mono hsub)).mono (Set.prod_mono hsub (by rfl))
  exact_price := fun ha => s.exact_price (hsub ha)
  legal := fun ha => s.legal (hsub ha)
  weight_hol h := (s.weight_hol h).mono (Set.prod_mono hsub (disc_anti (by gcongr)))
  child_hol := fun n =>
    (s.child_hol (n.mono hsub hz)).mono (Set.prod_mono hsub (disc_anti (by gcongr)))

theorem Ride.mono (r : m.Ride p ζ ℓ check) (rates : Rates p ζ ℓ)
    (hsub : q.rows ⊆ p.rows) (hz : ζ ≤ Z) : m.Ride q Z ℓ check :=
  have hw := Stool.dress_subset_dress hsub rates.le_r rates.le_s hz hz
  have hc := Stool.dress_subset_dress hsub rates.r₀ rates.s₀ le_rfl le_rfl
  { start := fun ha => r.start (hsub ha)
    y := fun ha => r.y (hsub ha)
    flow := fun ha hh hc => r.flow (hsub ha) hh (hsub hc)
    valid := fun ha => r.valid (hsub ha)
    hol := r.hol.mono (Set.prod_mono hw (disc_anti hz))
    drift := fun ha => r.drift (hw ha)
    x := fun ha => r.x (hc ha)
    transverse := fun ha => r.transverse (hsub ha) }

theorem Short.mono (s : m.Short chart p ζ H ℓ D leg check E)
    (rates : Rates p ζ ℓ) (hsub : q.rows ⊆ p.rows) (hz : ζ ≤ Z) :
    m.Short chart q Z H ℓ D leg check E where
  toSpec := s.toSpec.mono hsub hz
  le_gap := s.le_gap
  ride w := (s.ride (w.mono hsub)).mono rates hsub hz
  gap := fun ha => s.gap (hsub ha)
  slope := fun ha => s.slope (hsub ha)
  cross := fun ha hw hh ha' => s.cross (hsub ha) hw hh (hsub ha')

theorem Long.mono (s : m.Long chart p ζ H leg test E)
    (hsub : q.rows ⊆ p.rows) (hz : ζ ≤ Z) :
    m.Long chart q Z H leg test E where
  toSpec := s.toSpec.mono hsub hz
  x := fun ha n => s.x (hsub ha) (n.mono hsub hz)
  y := fun ha n => s.y (hsub ha) (n.mono hsub hz)
  valid := fun ha n => s.valid (hsub ha) (n.mono hsub hz)
  variation := fun ha ha' n hx hy =>
    (s.variation (hsub ha) (hsub ha') (n.mono hsub hz) hx hy).mono (by gcongr)

/-! ## Weakening leg and velocity criteria -/

theorem Spec.weaken (s : m.Spec chart p ζ H leg E)
    (hle : ∀ a ∈ p.rows, ∀ b, leg a b → leg' a b) :
    m.Spec chart p ζ H leg' E :=
  { s with legal := fun ha hw => hle _ ha _ (s.legal ha hw) }

theorem Ride.weaken (r : m.Ride p ζ ℓ check) (hle : check ≤ check') :
    m.Ride p ζ ℓ check' :=
  { r with valid := fun ha hh => hle _ _ (r.valid ha hh) }

theorem Short.weaken (s : m.Short chart p ζ H ℓ D leg check E)
    (hle : ∀ a ∈ p.rows, ∀ b, leg a b → leg' a b) (hc : check ≤ check') :
    m.Short chart p ζ H ℓ D leg' check' E :=
  { s with
    toSpec := s.toSpec.weaken hle
    ride := fun w => (s.ride w).weaken hc }

theorem Long.weaken (s : m.Long chart p ζ H leg test E)
    (hle : ∀ a ∈ p.rows, ∀ b, leg a b → leg' a b) (hc : test ≤ test') :
    m.Long chart p ζ H leg' test' E :=
  { s with
    toSpec := s.toSpec.weaken hle
    valid := fun ha n => hc _ _ _ (s.valid ha n) }

/-! ## Reindexing -/

variable {C : Type}

theorem Spec.reindex (s : m.Spec chart p ζ H leg E) (k : C → B) :
    m.Spec chart p ζ H leg (E ∘ k) :=
  { s with eq := fun c => s.eq (k c) }

theorem Short.reindex (s : m.Short chart p ζ H ℓ D leg check E) (k : C → B) :
    m.Short chart p ζ H ℓ D leg check (E ∘ k) :=
  { s with toSpec := s.toSpec.reindex k }

theorem Long.reindex (s : m.Long chart p ζ H leg test E) (k : C → B) :
    m.Long chart p ζ H leg test (E ∘ k) :=
  { s with toSpec := s.toSpec.reindex k }

/-! ## The sleeping ping -/

def asleep : Ping where
  child a _ := a
  weight _ _ := 0

theorem not_awake_asleep : ¬asleep.Awake p :=
  fun ⟨_, _, _, hw⟩ => hw rfl

theorem spec_asleep (he : ∀ b f, Lifts f → ∀ a ∈ p.rows, E b f (chart a) = 0) :
    asleep.Spec chart p ζ H leg E where
  eq b := by
    intro f a hf ha
    simp only [he b f hf a ha, integrand, asleep, zero_mul, integralZ_zero]
  root_eq := fun _ _ _ => rfl
  drift_eq := fun _ _ _ _ => (sub_self _).trans (sub_self _).symm
  weight_lifts := LiftsOn.const _
  child_lifts := LiftsOn.id.fst
  pos_lifts hw := (not_awake_asleep hw).elim
  exact_price := fun _ hw => (hw rfl).elim
  legal := fun _ hw => (hw rfl).elim
  weight_hol _ := Hol.const _
  child_hol := fun _ => Hol.id.fst

theorem short_asleep (hℓ : ℓ ≤ H)
    (he : ∀ b f, Lifts f → ∀ a ∈ p.rows, E b f (chart a) = 0) :
    asleep.Short chart p ζ H ℓ D leg check E where
  toSpec := spec_asleep he
  le_gap := hℓ
  ride hw := (not_awake_asleep hw).elim
  gap := fun _ hw => (hw rfl).elim
  slope := fun _ hw => (hw rfl).elim
  cross := fun _ hw => (hw rfl).elim

theorem long_asleep (he : ∀ b f, Lifts f → ∀ a ∈ p.rows, E b f (chart a) = 0) :
    asleep.Long chart p ζ H leg test E where
  toSpec := spec_asleep he
  x := fun _ n => (not_awake_asleep n.awake).elim
  y := fun _ n => (not_awake_asleep n.awake).elim
  valid := fun _ n => (not_awake_asleep n.awake).elim
  variation := fun _ _ n => (not_awake_asleep n.awake).elim

end Ping

/-! ## Without naming the ping -/

theorem Short.mono (h : Short chart p ζ H ℓ D leg check E)
    (rates : Rates p ζ ℓ) (hsub : q.rows ⊆ p.rows) (hz : ζ ≤ Z) :
    Short chart q Z H ℓ D leg check E :=
  let ⟨m, s⟩ := h
  ⟨m, s.mono rates hsub hz⟩

theorem Long.mono (h : Long chart p ζ H leg test E)
    (hsub : q.rows ⊆ p.rows) (hz : ζ ≤ Z) :
    Long chart q Z H leg test E :=
  let ⟨m, s⟩ := h
  ⟨m, s.mono hsub hz⟩

theorem Short.weaken (h : Short chart p ζ H ℓ D leg check E)
    (hle : ∀ a ∈ p.rows, ∀ b, leg a b → leg' a b) (hc : check ≤ check') :
    Short chart p ζ H ℓ D leg' check' E :=
  let ⟨m, s⟩ := h
  ⟨m, s.weaken hle hc⟩

theorem Long.weaken (h : Long chart p ζ H leg test E)
    (hle : ∀ a ∈ p.rows, ∀ b, leg a b → leg' a b) (hc : test ≤ test') :
    Long chart p ζ H leg' test' E :=
  let ⟨m, s⟩ := h
  ⟨m, s.weaken hle hc⟩

variable {C : Type}

theorem ClearTone.reindex {f : B → K4 → KC} (h : ClearTone chart p f) (k : C → B) :
    ClearTone chart p (f ∘ k) where
  still _ _ := h.still _ _
  hol _ := h.hol _

theorem Short.reindex (h : Short chart p ζ H ℓ D leg check E) (k : C → B) :
    Short chart p ζ H ℓ D leg check (E ∘ k) :=
  let ⟨m, s⟩ := h
  ⟨m, s.reindex k⟩

theorem Long.reindex (h : Long chart p ζ H leg test E) (k : C → B) :
    Long chart p ζ H leg test (E ∘ k) :=
  let ⟨m, s⟩ := h
  ⟨m, s.reindex k⟩

theorem Short.of_zero (hℓ : ℓ ≤ H)
    (he : ∀ b f, Lifts f → ∀ a ∈ p.rows, E b f (chart a) = 0) :
    Short chart p ζ H ℓ D leg check E :=
  ⟨_, Ping.short_asleep hℓ he⟩

theorem Long.of_zero (he : ∀ b f, Lifts f → ∀ a ∈ p.rows, E b f (chart a) = 0) :
    Long chart p ζ H leg test E :=
  ⟨_, Ping.long_asleep he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo
