module

public import OAI.MathematicalPhysics.NewtonianGravity.Recedes
public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Index
public import OAI.MathematicalPhysics.NewtonianGravity.One.Echo
public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import OAI.MathematicalPhysics.NewtonianGravity.VolumeDefs

/-!
# Transfer interface

Paper I §§ZD.1–3, M. Systems of links, with the local estimates we'll use for
propagating large sets forward and backward and reading the trajectories thus
obtained. Physical units at segments. In the oracle application of Paper IV, the limiting dither
on an infinite path selects a tape; see `Album`. In budgeting link-flux and timing errors in
this argument we need no accuracy exponential in the bit scale; we keep
inverse-power accuracy.

The mass bound in `Step.Valid.loss` is absolute, not relative. Through transfers
carry exact flux on their domain. Neither carries nor link-law estimates are
required uniformly after conditioning on processor observations. Likewise, in
the stopping application, we charge all exclusions once, not once per possible
first miss. Our construction of `Step.Valid` (including cost for splicing)
is in `Volume.Build`; `Volume.Quota` is where we accumulate losses.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Volume

section Transfers
open Set MeasureTheory Miss Filter
open scoped ENNReal

/-- Error tolerance at step-size index `h` (`c` plus distance from center). -/
def err (h : ℕ) : ℝ := ((h : ℝ) ^ 20)⁻¹

lemma err_anti {h h' : ℕ} (hh : 0 < h) (hle : h ≤ h') : err h' ≤ err h :=
  inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) 20)

/-- Estimates fixed as the central scale varies. Duration units are those on the
physical departure side, also for the negative half (see §ZD.3). -/
structure Table (r : ℕ) where
  /-- Exponent loss allowed in the recession conclusion. -/
  recession : ℝ
  C : ℝ
  one_le : 1 ≤ C
  /-- Reference duration by side, slot in block and entry. -/
  dur : Side → ℕ → Fin (r + 1) → ℝ
  dur_mem s i a : dur s i a ∈ Icc C⁻¹ C
  /-- Leading common link flux. -/
  flux : ℝ
  flux_pos : 0 < flux
  /-- Target χ (a support point in the limit model). -/
  center : ℝ
  center_pos : 0 < center
  /-- Asymptotic lower bound on mass in an interval around `center`. -/
  pad : ℝ → ℝ
  pad_pos ⦃δ : ℝ⦄ : 0 < δ → 0 < pad δ

variable {r : ℕ}

theorem Table.pos (tab : Table r) : 0 < tab.C :=
  lt_of_lt_of_le zero_lt_one tab.one_le

/-- All songs that may be played with this setup, indexed by dither
in [0,1]. On each outward path of through transfers, dither converges.
On a non-stopping end (and in the absence of collision), we will read
the entire trajectory from center outward to the song at that limit.

Includes the case of dither-independent schedule (in particular
for the results of Paper I). There all songs are the same. -/
structure Album (r : ℕ) extends Theme r where
  c : ℕ
  tapes : ℝ → Tape r

/-- Playback. Only the tape matters here, not label data in the
construction. -/
def Album.play (g : Album r) (ξ : ℝ) : Song r :=
  ⟨g.toTheme, g.c, g.tapes ξ, fun _ => []⟩

def Album.h (g : Album r) (k : ℤ) : ℕ :=
  g.c + k.natAbs

/-- Small dither drift per step. -/
def changeBound (h : ℕ) : ℝ := ((h : ℝ) ^ 40)⁻¹

/-- Bounds the remaining dither drift (at positive indices). -/
def tolerance (h : ℕ) : ℝ := 2 * ((h : ℝ) ^ 39)⁻¹

def Table.edgeDur (tab : Table r) (g : Song r) (e : Edge) : ℝ :=
  tab.dur e.side (e.i % g.K) (g.entry e)

/-- One link on a processor section (the departing side). -/
structure Link (ι : Type) (d : ℕ) (α : Type) [MeasurableSpace α] where
  cuts : Set α
  μ : Measure α
  /-- Physical cut projection. -/
  point : α → Phase ι d
  /-- Dither reading, normalized here to [0,1]. -/
  ζ : α → ℝ
  /-- Duration multiplier ($σ^{-3}$ times the unnormalized $ζ$). -/
  χ : α → ℝ

variable {ι : Type} {d : ℕ} {α : Type} [MeasurableSpace α]

def Link.band (L : Link ι d α) (S : Set ℝ) :=
  L.cuts ∩ L.ζ ⁻¹' S

/-- The parts of the full-link marginal estimate (§ZD.2) that we'll use:
near-uniform ζ marginal with the present choice of weights;
also (at center only, separately below) a lower bound near a support point in χ. -/
structure Link.Valid (L : Link ι d α) (tab : Table r) (ε : ℝ) : Prop where
  finite : L.μ L.cuts ≠ ⊤
  cuts_meas : MeasurableSet L.cuts
  zeta_meas : Measurable L.ζ
  zeta_mem ⦃a⦄ : a ∈ L.cuts → L.ζ a ∈ Icc 0 1
  chi_mem ⦃a⦄ : a ∈ L.cuts → L.χ a ∈ Icc tab.C⁻¹ tab.C
  error ⦃S : Set ℝ⦄ : MeasurableSet S → S ⊆ Icc 0 1 →
    |L.μ.real (L.band S) - tab.flux * volume.real S| ≤ ε

def Link.Window (L : Link ι d α) (tab : Table r) (ε : ℝ) : Prop :=
  ∀ ⦃δ : ℝ⦄, 0 < δ →
    tab.pad δ - ε ≤ L.μ.real (L.cuts ∩ {a | |L.χ a - tab.center| < δ})

namespace Link.Valid
variable {tab : Table r} {L : Link ι d α} {ε : ℝ}

lemma total (v : L.Valid tab ε) : |L.μ.real L.cuts - tab.flux| ≤ ε := by
  have h := v.error measurableSet_Icc Subset.rfl
  have : L.band (Icc 0 1) = L.cuts :=
    inter_eq_left.mpr (fun _ hx => v.zeta_mem hx)
  rwa [this, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] at h

lemma strip (v : L.Valid tab ε) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    L.μ.real (L.band (Icc a b)) ≤ tab.flux * (b - a) + ε := by
  have h := v.error measurableSet_Icc (Icc_subset_Icc ha hb)
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab)] at h
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

end Link.Valid

/-- One step, oriented forward in time (flight and processing at next encounter). -/
structure Step (α : Type) where
  /-- Successful through-transfer domain (virtual transfer at a past stop). -/
  through : Set α
  send : α → α
  /-- Successful future step ending in a deliberate miss at next encounter. -/
  miss : Set α

variable [Fintype ι]

/-- All bodies far from center; one pair close. -/
structure OnRoad (m : Mass ι) (ε : ℝ) (i j : ι) (δ : ℝ) (x : Phase ι d) : Prop where
  far (i : ι) : diameter x.1 ^ (1 - ε) ≤ ‖x.1 i - m.cm x.1‖
  pair : ‖x.1 i - x.1 j‖ ≤ δ

/-- Also near a line through center of mass. -/
structure OnLine (m : Mass ι) (ε : ℝ) (i j : ι) (δ : ℝ) (e : V d) (x : Phase ι d) :
    Prop extends OnRoad m ε i j δ x where
  transverse (k : ι) : ‖offLine e (x.1 k - m.cm x.1)‖ ≤ δ * diameter x.1

/-- A step of physical realization, read at one song. The tolerances
here use near edge indices; physical units use departure. -/
def Travels (m : Mass ι) (tab : Table r) (g : Song r) (e : Edge)
    (x y : Phase ι d) (χ : ℝ) (i j : ι) : Prop :=
  let T := g.T e.src
  let ε := err (g.c + e.i)
  (NoCollision m x ∨ NoCollision m y) →
  ∃ t ∈ Icc (T / tab.C) (tab.C * T), Segment m tab.C (g.D e.src) t x y ∧
    |t / T - χ * tab.edgeDur g e| ≤ ε ∧
    ∃ v : V d, ‖v‖ = 1 ∧ ∀ u ∈ Icc 0 t,
      OnLine m tab.recession i j ε v ((m.vf d).flow u x)

/-- Transfer estimates. At threshold zero no future stop is requested (in particular
on the past half). Otherwise successful processing either induces a future miss below
the threshold or has both scores above the threshold.
We don't need the readings to be a single fixed random variable along
the orbit.

At a deterministic past stop we still have a flux-preserving virtual
transfer. In place of a physical segment we have a past signal on arrival
cuts in the image.

Physical segments are required at every song visible within tolerance
of the departure dither value. For signals only the song at the
value itself is used. -/
structure Step.Valid (p : Step α) (m : Mass ι) (L L' : Link ι d α)
    (tab : Table r) (g : Album r) (e : Edge) (q : ℝ) (past : Bool) (i i' : ι)
    (fee : ℝ) : Prop where
  through_cuts : p.through ⊆ L.cuts
  maps : MapsTo p.send p.through L'.cuts
  miss_cuts : p.miss ⊆ L.cuts
  carries : Carries L.μ L'.μ p.send p.through
  loss : L.μ.real (L.cuts \ (p.through ∪ p.miss)) ≤ fee
  miss_below ⦃a⦄ : a ∈ p.miss → L.ζ a < q
  through_next ⦃a⦄ : a ∈ p.through → q < L.ζ a ∧ q < L'.ζ (p.send a)
  drift ⦃a⦄ : a ∈ p.through → |L'.χ (p.send a) - L.χ a| ≤ err (g.c + e.i)
  dither ⦃a⦄ : a ∈ p.through → |L'.ζ (p.send a) - L.ζ a| ≤ changeBound (g.c + e.i)
  segment ⦃a⦄ : a ∈ p.through → past = false →
    ∀ ξ ∈ Icc (0 : ℝ) 1, |ξ - L.ζ a| ≤ tolerance (g.c + e.i) →
    Travels m tab (g.play ξ) e (L.point a) (L'.point (p.send a)) (L.χ a) i i'
  signal ⦃a⦄ : a ∈ p.miss → NoCollision m (L.point a) →
    let s := g.play (L.ζ a)
    Signal m .future tab.C (s.T e.src) (s.V e.src) (L.point a)
  past_signal ⦃a⦄ : a ∈ p.through → past = true → NoCollision m (L'.point (p.send a)) →
    let s := g.play (L.ζ a)
    Signal m .past tab.C (s.T e.dst) (s.V e.dst) (L'.point (p.send a))

/-- Threshold used in processing at physical arrival. -/
def threshold (q : ℕ → ℝ) : Edge → ℝ
  | ⟨.future, i⟩ => q (i + 1)
  | ⟨.past, _⟩ => 0

/-- Past stop instruction at physical arrival. -/
def turn (past : ℕ → Bool) : Edge → Bool
  | ⟨.future, _⟩ => false
  | ⟨.past, i⟩ => past i

/-- Per-joint estimates (ν is the centered joint volume).

We don't store a hypothesis on the function `q` here; for the stopping estimate
we use monotone `q`, starting at 0 and bounded by 1. -/
structure System (m : Mass ι) (tab : Table r) (g : Album r)
    (q : ℕ → ℝ) (past : ℕ → Bool) (ν : Measure (Phase ι d)) (α : Type) [MeasurableSpace α] where
  link : ℤ → Link ι d α
  step : Edge → Step α
  valid k : (link k).Valid tab (err (g.h k))
  i : ι
  i' : ι
  ne : i ≠ i'
  visits (s : Side) (k : Stations i i') : ∃ᶠ n in atTop, ∀ a ∈ (link (s.enc n)).cuts,
    CallsAt i i' k (err (g.c + n)) (err (g.c + n))⁻¹ ((link (s.enc n)).point a).1
  transfer e : (step e).Valid m (link e.src) (link e.dst) tab g e
    (threshold q e) (turn past e) i i' (err (g.c + e.i))
  window : (link 0).Window tab (err g.c)
  sweep : CentralSweep m g.c tab.C ((g.play 0).T 0) ((g.play 0).D 0)
    (link 0).μ (link 0).cuts (link 0).point ν

def HasSystem (m : Mass ι) (tab : Table r) (g : Album r)
    (q : ℕ → ℝ) (past : ℕ → Bool) (ν : Measure (Phase ι d)) : Prop :=
  ∃ (α : Type) (_ : MeasurableSpace α), Nonempty (System m tab g q past ν α)

end Transfers

/-!
## Construction specification

Paper I §§ZD, M. Given palette and the constructed period/stride and prefix
length, **each** qualifying test receives estimates for all sufficiently
large scales, uniformly on bounded sets of levels at good inputs and valid quotas.

Thus all the `Table` data are fixed even as the levels vary, notably the
duration table and the χ support point for the lifetime-window argument.
-/

open Filter

def SystemsForTest {N d r : ℕ}
    (m : Mass (Fin N)) (theme : Theme r) (t : Test r) (ε : ℝ) : Prop :=
  ∃ tab : Table r, tab.recession = ε ∧ ∀ B : ℝ, ∀ᶠ c in atTop,
    ∀ (E : ℝ) (J : Biv d), ‖(E, J)‖ ≤ B →
      centeredInput E J ∈ t.good → Quota (t.stop (centeredInput E J) c) →
      HasSystem m tab ⟨theme, c, fun ξ =>
          t.sched (centeredInput E J) c (Echo.ghost m (centeredInput E J) ξ)⟩
        (t.stop (centeredInput E J) c) (t.past (centeredInput E J) c) (m.vol (.joint E J))

def Construction : Prop :=
  ∀ {N d} (m : Mass (Fin N)), 5 ≤ N → d = 2 ∨ d = 3 → m.Pos → m.total = 1 →
  ∀ {r} (pal : Palette r), pal.Good N d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
  ∃ l P J : ℕ, 0 < l ∧ 0 < P ∧
    ∀ t : Test r, t.Robust m J → t.Prefix pal J →
      SystemsForTest m (d := d) ⟨pal, l, P⟩ t ε

end OAI.MathematicalPhysics.NewtonianGravity.One.Volume
