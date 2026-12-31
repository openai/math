module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life

open scoped Names

open_stabilization_methods

/-!
# Locality on undetuned slabs

This is the Life API. It concerns *where* wave signals are felt by the
seam dynamics; in particular the lifetime arguments (H) and the finite
patching of small errors. The hypotheses always include a basic take with
frequency parameter zero: in particular there is no nonlocal detuning.

This file also houses the shared LC jet recursion results.

We use fields with two-sided jets right through the ends of slabs. For
the smallness conclusions on the edge of a region we use its interior
cone property; we do not need regularity of the edge. Small means
negligible against a budget. See `Stab.Life`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "Field" => Ground (Ten ℝ)
local notation "Pair" => Ground.Phase (Ten ℝ)

variable {θ : Turf}

/-- Basic take in the undetuned regime. -/
structure Clear [Cusp.Engine] (τ : Take θ) : Prop extends τ.Basic where
  off : τ.k = 0

/-! ## Regions -/

abbrev chamber : Set (V 4) := Geometry.shell 0 0.133

/-- Work right through the lateral edge of a past region. -/
structure Yard (τ : Take θ) (ε : ℝ) (U : Set (V 4)) (T : Set ℝ) : Prop where
  pos : 0 < ε
  roomy : Wedge.Roomy ε U
  inside : ∀ x ∈ closure U, x 0 ∈ T → x ∈ chamber
  step : ∀ x ∈ closure U, x 0 ∈ T → PDE.PastStep τ.I (closure U) x

def Hears (τ : Take θ) (U : Set (V 4)) (T : Set ℝ) : Prop :=
  ∀ x ∈ τ.setup.sensors, x 0 ∈ T → x ∈ closure U

def Sees (τ : Take θ) (U : Set (V 4)) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, τ.tip.tip t ∈ closure U

structure Ward (τ : Take θ) (ε : ℝ) (U : Set (V 4)) (T : Set ℝ) : Prop
    extends Yard τ ε U T where
  hears : Hears τ U T
  sees : Sees τ U T

theorem Yard.mono {τ : Take θ} {ε U T T'} (h : Yard τ ε U T) (s : T' ⊆ T) :
    Yard τ ε U T' :=
  ⟨h.pos, h.roomy, fun x hx ht => h.inside x hx (s ht), fun x hx ht => h.step x hx (s ht)⟩

theorem Ward.mono {τ : Take θ} {ε U T T'} (h : Ward τ ε U T) (s : T' ⊆ T) :
    Ward τ ε U T' :=
  ⟨h.toYard.mono s, fun x hx ht => h.hears x hx (s ht), fun t ht => h.sees t (s ht)⟩

/-- Any signal surviving this long must start here. -/
def Catch (τ : Take θ) (D : Set (V 3)) (N : ℕ) : Prop :=
  ∀ x y : V 4, x 0 = 0 → y 0 = N * τ.P →
    (Lor.ofSlice τ.I).Causal chamber x y → sp x ∈ D

def shore (U : Set (V 4)) (t : ℝ) : Set (V 3) :=
  {x | tx t x ∈ closure U}

/-- For projection arguments. -/
def Lifetime (τ : Take θ) (U : Set (V 4)) : Prop :=
  ∀ D, IsOpen D → shore U 0 ⊆ D → ∃ N, 0 < N ∧ Catch τ D N

/-! ## Silence -/

def PairZero (U : Set (V 4)) (t : ℝ) (p : Pair) : Prop :=
  ∀ x, tx t x ∈ closure U → p.1 x = 0 ∧ p.2 x = 0

def Blank (U : Set (V 4)) (t : ℝ) (s : State θ) : Prop :=
  s.slots = 0 ∧ PairZero U t s.pair

/-- The slot is zero and there's no cusp subtraction on this slice. -/
structure Bare [Cusp.Engine] [Tracks] (τ : Take θ) (s : Song θ) (t : ℝ) : Prop where
  slots : s.slots t = 0
  dcusp : (τ.dcusp s).pair t = 0
  pair : (τ.slice t s).pair = s.u.pair t

/-- Data being sent past the region. -/
structure Bypass (U : Set (V 4)) (T : Set ℝ) (s : Song θ) : Prop where
  rates : s.rates = 0
  tape : s.tape = 0
  force : ∀ x ∈ closure U, x 0 ∈ T → s.force.uncurry x = 0

/-- Exact silence in a region. -/
structure Silent [Cusp.Engine] [Tracks] (τ : Take θ)
    (U : Set (V 4)) (T : Set ℝ) (s : Song θ) : Prop where
  bare : ∀ t ∈ T, Bare τ s t
  jet : ∀ x ∈ closure U, x 0 ∈ T → s.u.j1.uncurry x = 0
  blank : ∀ t ∈ T, Blank U t (τ.slice t s)

/-! ## Negligible errors

All these definitions are **external**; in particular we are doing
standard finite order estimates. No logarithmically long times here.
-/

def TinyPair (b : Budget) (U : Hy (Set (V 4))) (t : Hy ℝ) (p : Hy Pair) : Prop :=
  ∀ x : Hy (V 3), Ev (tx t x ∈ closure U) → ‖p.1 x‖ ≺[b] 1 ∧ ‖p.2 x‖ ≺[b] 1

def TinyBlank (b : Budget) (U : Hy (Set (V 4))) (t : Hy ℝ) (s : Hy (State θ)) : Prop :=
  ‖s.slots‖ ≺[b] 1 ∧ TinyPair b U t s.pair

/-- Approximate wave on a patch. No periodicity or choice of extension
required, but we do assume baseline classical regularity. Includes
negligibility of the residual (values only). -/
structure Local (b : Budget) (τ : Hy (Take θ)) (fb : Bool)
    (U : Hy (Set (V 4))) (T : Set ℝ) (k : ℕ) (u : Hy Field) : Prop where
  smooth : Ev (u.Class k T)
  bound : ∀ x : Hy (V 4), Ev (x ∈ closure U) → Ev (x 0 ∈ T) →
    jnorm k u.uncurry x ≲[b] 1
  resid : ∀ x : Hy (V 4), Ev (x ∈ closure U) → Ev (x 0 ∈ T) →
    ‖(τ.linF fb u).uncurry x‖ ≺[b] 1

def TinyWave (b : Budget) (U : Hy (Set (V 4))) (T : Set ℝ) (k : ℕ) (u : Hy Field) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ closure U) → Ev (x 0 ∈ T) → jnorm k u.uncurry x ≺[b] 1

/-- Slot law, up to negligible error. -/
structure Ticks [Cusp.Engine] (b : Budget) (τ : Hy (Take θ)) (T : Set ℝ) (s : Hy (Song θ)) :
    Prop where
  rates : Ev (s.rates = 0)
  tape : Ev (s.tape = 0)
  slots : Ev (s.tip.QClass 1 T)
  law : ∀ t : Hy ℝ, Ev (t ∈ T) → ‖deriv s.slots t - τ.tip.dfield s.tip t‖ ≺[b] 1

/-- No significant slot or cusp response at this time. -/
structure Faint [Cusp.Engine] [Tracks] (b : Budget) (τ : Hy (Take θ)) (s : Hy (Song θ))
    (t : Hy ℝ) : Prop where
  slots : ‖s.slots t‖ ≺[b] 1
  dcusp : ∀ x : Hy (V 3),
    ‖τ.dcusp s t x‖ ≺[b] 1 ∧ ‖(τ.dcusp s).dt t x‖ ≺[b] 1
  pair : Ev ((τ.slice t s).pair = s.u.pair t - (τ.dcusp s).pair t)

/-! ## License for patching

`License b σ` records the availability of the patching estimates.
In particular this keeps all the details of the underlying price and
regularity estimates away from the users. One has such a license for
constant families in the Clear regime, and (as a separate result)
licenses can be obtained from the estimates for laser takes.

Tiny conclusions hold at all standard orders for which the corresponding
hypotheses are satisfied.

* `wave`: treat a raw wave with negligible residual.
* `faint`: local-in-time statement for slots/cusp subtraction, given
  negligible slot and negligible field jets at just this time.
* `song`: handle approximate solutions started from remainder data.
-/

structure License [Cusp.Engine] [Tracks] (b : Budget) (σ : Hy (Take θ)) : Prop where
  clear : Ev (Clear σ)
  wave {fb : Bool} {U : Hy (Set (V 4))} {ε a z : ℝ} {k : ℕ} {u : Hy Field}
    (az : a < z)
    (start : Ev (σ.Start fb a))
    (yard : Ev (Yard σ ε U (Icc a z)))
    (hears : fb = true → Ev (Hears σ U (Icc a z)))
    (high : 1000 ≤ k)
    (approx : Local b σ fb U (Icc a z) k u)
    (ic : TinyPair b U a (u.pair a)) :
    TinyWave b U (Icc a z) (k - 1) u

  faint {s : Hy (Song θ)} {a z : ℝ} {t : Hy ℝ}
    (az : a < z)
    (ticks : Ticks b σ (Icc a z) s)
    (smooth : Ev (s.u.Class (Cusp.buffer θ) (Icc a z)))
    (ht : Ev (t ∈ Icc a z))
    (slots : ‖s.slots t‖ ≺[b] 1)
    (jet : jnorm (Cusp.buffer θ) s.u.uncurry (σ.tip.tip t) ≺[b] 1) :
    Faint b σ s t

  song {fb : Bool} {U : Hy (Set (V 4))} {ε a z : ℝ} {s : Hy (Song θ)} {k : ℕ}
    (az : a < z)
    (start : Ev (σ.Start fb a))
    (yard : Ev (Yard σ ε U (Icc a z)))
    (hears : fb = true → Ev (Hears σ U (Icc a z)))
    (sees : Ev (Sees σ U (Icc a z)))
    (high : Cusp.buffer θ + 10 ≤ k)
    (approx : Local b σ fb U (Icc a z) k s.u)
    (ticks : Ticks b σ (Icc a z) s)
    (ic : TinyBlank b U a (σ.slice a s)) :
    TinyWave b U (Icc a z) (k - 1) s.u ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → Faint b σ s t ∧ TinyBlank b U t (σ.slice t s)

/-! ## API -/

class LifeAPI [Cusp.Engine] [Tracks] : Prop where
  license {θ : Turf} {τ : Take θ} (h : Clear τ) (b : Budget) : License b τ

  /-- Outflow at the chamber boundary. -/
  chamber_step {θ : Turf} {τ : Take θ} (h : Clear τ) :
    ∀ x ∈ chamber, PDE.PastStep τ.I chamber x

  /-- Causal predecessor in a closed region; `K` need not be roomy.
  E.g. apply with `K = chamber` using `chamber_step`.
  This strict alternative even works with “support” interpreted
  as the set of nonzero values, using first jets on the bottom. -/
  predecessor {θ : Turf} {τ : Take θ} {K : Set (V 4)} {a z : ℝ} {u : Field} {y : V 4}
    (h : Clear τ)
    (closed : IsClosed K)
    (inside : ∀ x ∈ K, x 0 ∈ Icc a z → x ∈ chamber)
    (step : ∀ x ∈ K, x 0 ∈ Ioc a z → PDE.PastStep τ.I K x)
    (smooth : u.Class 2 (Icc a z))
    (hy : y ∈ K)
    (ht : y 0 ∈ Icc a z)
    (nonzero : u.j1.uncurry y ≠ 0) :
    ∃ x ∈ K, x 0 ∈ Icc a z ∧
      (Lor.ofSlice τ.I).Causal {w | w ∈ K ∧ w 0 ∈ Icc a z} x y ∧
      ((τ.linF false u).uncurry x ≠ 0 ∨ (x 0 = a ∧ u.j1.uncurry x ≠ 0))

  /-- On an upper sub-slab whose causal predecessors see no initial data,
  a field is estimated by its residual on the whole slab. -/
  window {θ : Turf} {τ : Take θ} {m : ℕ} {a s z : ℝ}
    (h : Clear τ)
    (low : 1000 ≤ m)
    (high : m ≤ 1000000000)
    (start : a ≤ s)
    (sz : s < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Field} {δ : ℝ}, u.Class (m+100) (Icc a z) →
      (∀ x ∈ chamber, x 0 ∈ Icc a z →
        jnorm (m+50) (τ.linF false u).uncurry x ≤ δ) →
      (∀ y ∈ chamber, y 0 ∈ Icc s z → ∀ x ∈ chamber, x 0 = a →
        (Lor.ofSlice τ.I).Causal chamber x y → u.j1.uncurry x = 0) →
      ∀ y ∈ chamber, y 0 ∈ Icc s z → jnorm m u.uncurry y ≤ C * δ

  bare {θ : Turf} {τ : Take θ} {fb : Bool} {s : Song θ} {a z t : ℝ}
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (ht : t ∈ Icc a z)
    (slots : s.slots t = 0)
    (jet : jnorm (Cusp.buffer θ) s.u.uncurry (τ.tip.tip t) = 0) :
    Bare τ s t

  tail {θ : Turf} {τ : Take θ} {fb : Bool} {s : Song θ} {a z : ℝ}
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (ic : s.slots a = 0)
    (jets : ∀ t ∈ Icc a z, jnorm (Cusp.buffer θ) s.u.uncurry (τ.tip.tip t) = 0) :
    ∀ t ∈ Icc a z, Bare τ s t

  /-- Bare on the initial slice from zero data and a force-free
  neighborhood (both conditions need only hold through a region). -/
  source {θ : Turf} {τ : Take θ} {fb : Bool} {s : Song θ} {U : Set (V 4)} {ε a z : ℝ}
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (roomy : Wedge.Roomy ε U)
    (pos : 0 < ε)
    (tip : τ.tip.tip a ∈ closure U)
    (ic : Blank U a (τ.slice a s))
    (force : ∀ᶠ x in nhds (τ.tip.tip a),
      x ∈ closure U → x 0 ∈ Icc a z → s.force.uncurry x = 0) :
    Bare τ s a

  /-- Exact silence in a yard, starting from zero slice data there. -/
  silence {θ : Turf} {τ : Take θ} {fb : Bool} {U : Set (V 4)} {s : Song θ} {ε a z : ℝ}
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (yard : Yard τ ε U (Icc a z))
    (hears : fb = true → Hears τ U (Icc a z))
    (sees : Sees τ U (Icc a z))
    (flow : τ.FlowOn fb (Icc a z) s)
    (data : Bypass U (Icc a z) s)
    (ic : Blank U a (τ.slice a s)) :
    Silent τ U (Icc a z) s

  /-- Switch feedback on or off when measurements are silent. -/
  toggle {θ : Turf} {τ : Take θ} {fb : Bool} {s : Song θ} {a z : ℝ}
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start true a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (quiet : ∀ x ∈ τ.setup.sensors, x 0 ∈ Icc a z → s.u.j1.uncurry x = 0) (fb' : Bool) :
    τ.FlowOn fb' (Icc a z) s

  /-- Extinction by chamber lifetime. -/
  wipe {θ : Turf} {τ : Take θ} {U : Set (V 4)} {ε : ℝ} {N : ℕ} {x : State θ}
    (h : Clear τ)
    (ready : τ.Ready)
    (pos : 0 < N)
    (ward : Ward τ ε U (Icc 0 (N * τ.P)))
    (caught : Catch τ (shore U 0) N)
    (hx : (stGauge θ θ.bottom).mem x)
    (blank : Blank U 0 x) :
    (τ.A ^ N) x = 0

  /-- Dependence of finite-rank spectral readings. -/
  annihilate {θ : Turf} {τ : Take θ} {U : Set (V 4)} {ε r : ℝ} {x : State θ}
    (h : Clear τ)
    (ready : τ.Ready)
    (above : θ.frost < r)
    (gap : τ.Separated r)
    (ward : Ward τ ε U univ)
    (life : Lifetime τ U)
    (hx : (stGauge θ θ.mid).mem x)
    (blank : Blank U 0 x) :
    τ.proj r x = 0

  /-- Trim off negligible data to leave an exactly blank state. -/
  trim {θ : Turf} {b : Budget} {U : Hy (Set (V 4))} {ε j k : ℝ} {t : Hy ℝ} {x : Hy (State θ)}
    (roomy : Ev (Wedge.Roomy ε U))
    (pos : 0 < ε)
    (inside : Ev (shore U t ⊆ Ha.ki))
    (high : 100 ≤ j)
    (jk : j < k)
    (hx : x ≲g[b, stGauge θ k] 1)
    (small : TinyBlank b U t x) :
    ∃ y : Hy (State θ), Ev (Blank U t (x - y)) ∧ y ≲g[b, stGauge θ k] 1 ∧
      y ≺₀g[b, stGauge θ j] 1

section

/-! ## Consequences for the seam -/

variable {U : Set (V 4)} {T : Set ℝ} {t ε : ℝ}

theorem Bypass.of_zero {s : Song θ} (hs : s.drive = 0) : Bypass U T s := by
  constructor
  · rw [Song.rates, hs, map_zero]
  · rw [Song.tape, hs, map_zero]
  · rw [Song.force, hs, map_zero]
    exact fun _ _ _ => rfl

theorem Bypass.of_drive {s s' : Song θ} (h : Bypass U T s)
    (hs : s'.drive = s.drive) : Bypass U T s' where
  rates := by rw [Song.rates, hs]; exact h.rates
  tape := by rw [Song.tape, hs]; exact h.tape
  force := by rw [Song.force, hs]; exact h.force

theorem Blank.zero : Blank U t (0 : State θ) :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Blank.mono {V : Set (V 4)} {t' : ℝ} {x : State θ} (h : Blank U t x)
    (hs : shore V t' ⊆ shore U t) : Blank V t' x :=
  ⟨h.1, fun _ hx => h.2 _ (hs hx)⟩

variable [Cusp.Engine] [Tracks] {τ : Take θ}

variable [LifeAPI] {fb : Bool} {a z : ℝ} {s : Song θ}

theorem Silent.toggle (silent : Silent τ U (Icc a z) s) (h : Clear τ)
    (az : a < z) (start : τ.Start true a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (hears : Hears τ U (Icc a z))
    (fb' : Bool) : τ.FlowOn fb' (Icc a z) s :=
  LifeAPI.toggle h az start flow (fun x hx ht => silent.jet x (hears x hx ht) ht) fb'

variable [StateAPI]

/-- One period evolution supported off a ward. It is also an instantaneous
(no feedback) evolution. -/
theorem through {x : State θ} (h : Clear τ)
    (ready : τ.Ready)
    (ward : Ward τ ε U τ.slab)
    (hx : (stGauge θ θ.bottom).mem x)
    (blank : Blank U 0 x) :
    ∃ s : Song θ, (∀ fb, τ.FlowOn fb τ.slab s) ∧ s.drive = 0 ∧
      τ.slice 0 s = x ∧ τ.slice τ.P s = τ.A x ∧ Silent τ U τ.slab s := by
  obtain ⟨s, hs, hd, rfl⟩ := ready.ivp (fb := true) ready.pos .zero ready.bottom zero_lt_one
    ⟨_, Take.vol_valid.zero⟩ hx
  have quiet := LifeAPI.silence h ready.pos .zero ward.toYard (fun _ => ward.hears)
    ward.sees hs (.of_zero hd) blank
  refine ⟨s, quiet.toggle h ready.pos .zero hs ward.hears, hd, rfl, ?_, quiet⟩
  rw [ready.step hs, hd, map_zero, add_zero]

/-- Missing the ward, with no global drive wage assumption. -/
theorem kick_missing
    (h : Clear τ)
    (ready : τ.Ready)
    (ward : Ward τ ε U τ.slab)
    (flow : τ.FlowOn true τ.slab s)
    (data : Bypass U τ.slab s)
    (hx : (stGauge θ θ.bottom).mem (τ.slice 0 s)) :
    Blank U τ.P (τ.kick s.drive) := by
  obtain ⟨s', hs', hd', hx'⟩ := ready.ivp (fb := true) ready.pos .zero ready.bottom
    zero_lt_one ⟨_, Take.vol_valid.zero⟩ hx
  have both : τ.FlowOn true τ.slab (s - s') := (τ.flowSpace _ _).sub_mem flow hs'
  have hd : (s - s').drive = s.drive := by rw [map_sub, hd', sub_zero]
  have eq : τ.slice 0 (s - s') = 0 := by rw [map_sub, hx', sub_self]
  have quiet := LifeAPI.silence h ready.pos .zero ward.toYard (fun _ => ward.hears)
    ward.sees both (data.of_drive hd) (eq ▸ Blank.zero)
  have hb := quiet.blank τ.P (right_mem_Icc.mpr ready.pos.le)
  rwa [ready.step both, hd, eq, map_zero, zero_add] at hb

/-- Local-law recurrence for spectral data. -/
theorem projection [Green.Cold] [Green.Dichotomy]
    {r : ℝ} (h : Clear τ)
    (ready : τ.Ready)
    (above : θ.frost < r)
    (gap : τ.Separated r)
    (ward : Ward τ ε U univ)
    (life : Lifetime τ U)
    (repeatWard : shore U 0 ⊆ shore U τ.P)
    (flow : τ.FlowOn true τ.slab s)
    (data : Bypass U τ.slab s)
    (hx : (stGauge θ θ.mid).mem (τ.slice 0 s))
    (hy : (stGauge θ θ.mid).mem (τ.slice τ.P s)) :
    τ.proj r (τ.slice τ.P s) = τ.A (τ.proj r (τ.slice 0 s)) := by
  have hk : (stGauge θ θ.mid).mem (τ.kick s.drive) := by
    obtain ⟨_, hA⟩ := ready.A_bound ready.mid
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    have sub := st_valid.sub hy (hA.2 hx)
    rw [ready.step flow, add_sub_cancel_left] at sub
    exact ⟨_, sub⟩
  have hb := kick_missing h ready (ward.mono (subset_univ _)) flow data
    (mem_st_down hx ready.mid.1)
  have killed := LifeAPI.annihilate h ready above gap ward life hk (hb.mono repeatWard)
  rw [ready.step flow, map_add, killed, add_zero]
  obtain ⟨_, split⟩ := ready.split above gap
  exact split.comm (mem_st_down hx (by unfold Turf.mid Turf.readLevel; gcongr; norm_num))

end

/-! ## Convenience lemmas -/

section

variable {b : Budget} {U : Hy (Set (V 4))} {t : Hy ℝ} {p q : Hy Pair}

namespace Negligible

variable {x y : Hy ℝ}

theorem down (h : x ≲[b] y) (g : y ≺[b] 1) : x ≺[b] 1 := fun hx => g (hx.trans h)

theorem congr (h : Ev (x = y)) (g : y ≺[b] 1) : x ≺[b] 1 :=
  down (.of_abs_le (h.mono fun e => by rw [e])) g

theorem zero (h : Ev (x = 0)) : x ≺[b] 1 := by
  intro hx
  obtain ⟨_, h₁, h₂⟩ := (h.and (hx.nz (.of_forall one_ne_zero))).exists_point
  exact h₂ h₁

theorem of_le (hx : Ev (0 ≤ x)) (h : Ev (x ≤ y)) (g : y ≺[b] 1) : x ≺[b] 1 :=
  down (.of_le hx h) g

theorem add (h : x ≺[b] 1) (g : y ≺[b] 1) : x + y ≺[b] 1 :=
  (b.total x y).elim (fun l => down (l.add (.refl _)) g) (fun l => down (.add (.refl _) l) h)

variable {E : Type*} [SeminormedAddCommGroup E] {u v : Hy E}

theorem norm_add (h : ‖u‖ ≺[b] 1) (g : ‖v‖ ≺[b] 1) : ‖u + v‖ ≺[b] 1 :=
  of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)) (add h g)

theorem norm_sub (h : ‖u‖ ≺[b] 1) (g : ‖v‖ ≺[b] 1) : ‖u - v‖ ≺[b] 1 :=
  of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..)) (add h g)

end Negligible

theorem TinyPair.add (hp : TinyPair b U t p) (hq : TinyPair b U t q) :
    TinyPair b U t (p + q) :=
  fun x hx => ⟨Negligible.norm_add (hp x hx).1 (hq x hx).1,
    Negligible.norm_add (hp x hx).2 (hq x hx).2⟩

theorem TinyPair.sub (hp : TinyPair b U t p) (hq : TinyPair b U t q) :
    TinyPair b U t (p - q) :=
  fun x hx => ⟨Negligible.norm_sub (hp x hx).1 (hq x hx).1,
    Negligible.norm_sub (hp x hx).2 (hq x hx).2⟩

theorem TinyPair.congr (hp : TinyPair b U t p) (e : Ev (q = p)) : TinyPair b U t q :=
  fun x hx => ⟨Negligible.congr (e.mono fun h => by simp only [h]) (hp x hx).1,
    Negligible.congr (e.mono fun h => by simp only [h]) (hp x hx).2⟩

theorem TinyPair.of_zero (b : Budget) (hp : Ev (PairZero U t p)) : TinyPair b U t p := by
  intro x hx
  have e := (hp.and hx).mono (fun h => h.1 x h.2)
  exact ⟨Negligible.zero (e.left.mono fun h => by rw [h, norm_zero]),
    Negligible.zero (e.right.mono fun h => by rw [h, norm_zero])⟩

theorem TinyBlank.of_zero (b : Budget) {s : Hy (State θ)} (hs : Ev (Blank U t s)) :
    TinyBlank b U t s :=
  ⟨Negligible.zero (hs.left.mono fun h => by rw [h, norm_zero]),
    .of_zero b hs.right⟩

variable [Cusp.Engine] {σ : Hy (Take θ)} {s : Hy (Song θ)}

theorem Ticks.of_tune {fb : Bool} {T : Set ℝ} (b : Budget)
    (h : Ev (σ.TuneOn fb T s)) (hr : Ev (s.rates = 0)) (hp : Ev (s.tape = 0)) :
    Ticks b σ T s where
  rates := hr
  tape := hp
  slots := h.mono fun h => h.slots.of_le (by decide)
  law t ht := Negligible.zero (by
    filter_upwards [h, ht] with i a ti
    have e := (a.law t ti).deriv
    rw [Song.tip_q] at e
    rw [e, sub_self, norm_zero])

theorem Faint.blank_iff [Tracks] [LawAPI] (h : Faint b σ s t) :
    TinyBlank b U t (σ.slice t s) ↔ TinyPair b U t (s.u.pair t) := by
  have cusp : TinyPair b U t ((σ.dcusp s).pair t) := fun x _ => h.dcusp x
  constructor
  · intro hp
    refine (hp.2.add cusp).congr ?_
    exact h.pair.mono fun e => by simp only [e, sub_add_cancel]
  · intro hp
    exact ⟨by simpa only [LawAPI.slice_slots] using h.slots,
      (hp.sub cusp).congr h.pair⟩

end

end
end

/-!
# LC jet recursion

Pointwise, a spacetime jet of order `k+2` is controlled by

* spatial jets of orders `k+2` (value data) and `k+1` (time derivative data),
* the spacetime jet of order `k` of the local linear wave residual.

This is the step solving for second time derivatives. No loss (standard
finite order); just operations with the jets of coefficients through
order `k`, assuming the usual normalization on a neighborhood. We prove
it with budgets, then specialize to a vanishing criterion.
-/

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open _root_.Filter Topology SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {b : Budget} {A : Hy ℝ} {m : Hy ℕ} {k : ℕ}
variable {t : Hy ℝ} {x : Hy (V 3)} {y : Hy (V 4)}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bootstrapping a jet bound via partial derivatives
(cf. `jet_of_pd` in `Past.LR.Chart`). -/
lemma of_pd {f : Hy (V 4 → E)} (hd : Ev (ContDiffAt ℝ 1 f y)) (hv : ‖f y‖ ≲[b] A)
    (hj : ∀ i : Fin 4, JetAt b m A (pd i f) y) :
    JetAt b (m + 1) A f y := by
  let R (i : Fin 4) := ContinuousLinearMap.smulRightL ℝ (V 4) E (ContinuousLinearMap.proj i)
  have h : JetAt b m A (fun q => ∑ i, R i (pd i f q)) y :=
    JetAt.sum fun i _ => (hj i).map (R i)
  apply h.of_hasFDerivAt hv
  exact hd.mono fun he => (he.eventually (by decide)).mono fun q hq => by
    have eq : fderiv ℝ f q = ∑ i, R i (pd i f q) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [fderiv_apply_eq_sum_pd, _root_.sum_apply]
      rfl
    rw [← eq]
    exact (hq.differentiableAt (by decide)).hasFDerivAt

variable {f : Hy (V 4 → E)}

/-- Jets of Cauchy data at a base point through spatial order k+1,
including regularity of the field. -/
structure Data (b : Budget) (k : ℕ) (A t : Hy ℝ) (x : Hy (V 3)) (f : Hy (V 4 → E)) : Prop where
  cd : Ev (ContDiffAt ℝ (k+1 : ℕ) f (tx t x))
  val : JetAt b (k+1) A (f ∘ tx t) x
  dt : JetAt b k A (pd 0 f ∘ tx t) x

lemma Data.down (h : Data b (k+1) A t x f) : Data b k A t x f where
  cd := h.cd.mono fun hc => hc.of_le (Nat.cast_le.mpr (Nat.le_succ _))
  val := h.val.of_le (.of_forall (Nat.le_succ _))
  dt := h.dt.of_le (.of_forall (Nat.le_succ _))

lemma Data.cd1 (h : Data b k A t x f) : Ev (ContDiffAt ℝ 1 f (tx t x)) :=
  h.cd.mono fun hc => hc.of_le (Nat.one_le_cast.mpr (Nat.succ_pos k))

lemma Data.val_pd (h : Data b k A t x f) (i : Fin 3) :
    JetAt b k A (pd i.succ f ∘ tx t) x := by
  apply (h.val.pd i).congr
  exact h.cd1.mono fun hc =>
    ((continuous_const.tx continuous_id).continuousAt.eventually
      (hc.eventually (by decide))).mono fun z hz =>
      (pd_tx_right (hz.differentiableAt (by decide)) i).symm

lemma Data.cd2 (h : Data b (k+1) A t x f) : Ev (ContDiffAt ℝ 2 f (tx t x)) :=
  h.cd.mono fun hc => hc.of_le (by exact_mod_cast Nat.le_add_left 2 k)

lemma Data.space (h : Data b (k+1) A t x f) (i : Fin 3) :
    Data b k A t x (pd i.succ f) where
  cd := h.cd.mono fun hc => hc.pd _ (Nat.cast_succ _).ge
  val := h.val_pd i
  dt := (h.dt.pd i).congr (h.cd2.mono fun hc =>
    ((continuous_const.tx continuous_id).continuousAt.eventually
      (hc.eventually (by decide))).mono fun _ hz =>
        (pd_comm hz ..).trans
          (pd_tx_right ((hz.pd (m := 1) _ le_rfl).differentiableAt (by decide)) i).symm)

/-- First jet recovery (no equation). -/
lemma Data.first (h : Data b 0 A t x f) : JetAt b 1 A f (tx t x) := by
  refine of_pd (m := 0) h.cd1 h.val.val fun i => JetAt.of_order_zero
    (h.cd1.mono fun hc => hc.pd _ (by decide)) ?_
  cases i using Fin.cases with
  | zero => exact h.dt.val
  | succ i => exact (h.val_pd i).val

public lemma jet_j1 (h : JetAt b (m+1) A f y) : JetAt b m A (j1 f) y :=
  (h.of_le (.of_forall (Nat.le_succ _))).prodMk (JetAt.pi fun i => h.pd i)

public lemma jet_j2 (h : JetAt b (m+2) A f y) : JetAt b m A (j2 f) y :=
  (jet_j1 (h.of_le (.of_forall (Nat.le_succ _)))).prodMk
    (JetAt.pi fun i => JetAt.pi fun j => (h.pd j).pd i)

/-- If we know the previous order and jets after spatial differentiation,
all components except TT are controlled. -/
structure Rest (b : Budget) (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) (y : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ 2 f y)
  low : JetAt b (k+1) A f y
  space (i : Fin 3) : JetAt b (k+1) A (pd i.succ f) y

lemma Rest.mixed (h : Rest b k A f y) (i : Fin 3) :
    JetAt b k A (pd i.succ (pd 0 f)) y :=
  ((h.space i).pd 0).congr
    (h.cd.mono fun hc => (hc.eventually (by decide)).mono fun _ hz => pd_comm hz ..)

lemma Rest.rest (h : Rest b k A f y) : JetAt b k A (fun z => noTT (j2 f z)) y := by
  simp only [noTT_apply]
  refine (jet_j1 h.low).prodMk (JetAt.pi fun i => JetAt.pi fun j => ?_)
  cases j using Fin.cases with
  | succ j =>
    simp only [Fin.succ_ne_zero, and_false, ↓reduceIte]
    exact (h.space j).pd i
  | zero =>
    cases i using Fin.cases with
    | succ i =>
      simp only [Fin.succ_ne_zero, false_and, ↓reduceIte]
      exact h.mixed i
    | zero =>
      simp only [and_self, ↓reduceIte]
      exact JetAt.zero

lemma Rest.up (h : Rest b k A f y) (tt : JetAt b k A (pd 0 (pd 0 f)) y) :
    JetAt b (k+2) A f y := by
  apply of_pd (m := k+1) (h.cd.mono fun hc => hc.of_le (by decide)) h.low.val
  intro i
  cases i using Fin.cases with
  | succ i => exact h.space i
  | zero =>
    apply of_pd (h.cd.mono fun hc => hc.pd _ (by decide)) (h.low.pd 0).val
    intro i
    cases i using Fin.cases with
    | succ i => exact h.mixed i
    | zero => exact tt

end

/-! ## Using the equation -/

variable {I K : Type*} [Fintype I] [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
variable {f : Hy (V 4 → I → K)} {l : Hy (V 4 → LC I K)}

public lemma jet_resid {g : Hy (V 4 → Jet2 (I → K))}
    (cl : JetAt b k 1 l y)
    (cj : JetAt b k A g y) :
    JetAt b k A (fun z => (l z).resid (g z)) y := by
  simpa only [one_mul, LC.residL_apply] using JetAt.bilinear (LC.residL I K) cl cj (.const _)

/-- Equation recovers TT. -/
lemma Rest.solve (h : Rest b k A f y)
    (cl : JetAt b k 1 l y)
    (top : Ev (∀ᶠ z in 𝓝 y, (l z).a 0 0 = -1))
    (eqn : JetAt b k A (Laser.wc l f) y) :
    JetAt b (k+2) A f y := by
  apply h.up
  apply (eqn.sub (jet_resid cl h.rest)).congr
  exact top.mono fun e => e.mono fun z hz => by
    dsimp only
    rw [Laser.wc, LC.resid_noTT, hz, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel]
    rfl

/-- To apply induction to a differentiated equation we use the
previous-order bound, sufficient for the commutator. -/
lemma commuted (i : Fin 4)
    (cl : JetAt b (k+1) 1 l y)
    (cd : Ev (ContDiffAt ℝ 3 f y))
    (low : JetAt b (k+2) A f y)
    (eqn : JetAt b (k+1) A (Laser.wc l f) y) :
    JetAt b k A (Laser.wc l (pd i f)) y := by
  apply ((eqn.pd i).sub (jet_resid (cl.pd i) (jet_j2 low))).congr
  filter_upwards [cl.cd, cd] with _ c d
  have h : ContDiffAt ℝ 1 l y := c.of_le (Nat.one_le_cast.mpr (Nat.succ_pos k))
  filter_upwards [h.eventually (by decide), d.eventually (by decide)] with z hl hf
  change _ = _ - Laser.wc (pd i l) f z
  rw [Laser.pd_wc (hl.differentiableAt (by decide)) hf, add_sub_cancel_left]

lemma solve
    (cl : JetAt b k 1 l (tx t x))
    (top : Ev (∀ᶠ z in 𝓝 (tx t x), (l z).a 0 0 = -1))
    (data : Data b (k+1) A t x f)
    (eqn : JetAt b k A (Laser.wc l f) (tx t x)) :
    JetAt b (k+2) A f (tx t x) := by
  induction k generalizing f with
  | zero =>
    exact Rest.solve ⟨data.cd2, data.down.first, fun i => (data.space i).first⟩ cl top eqn
  | succ k ih =>
    have lc := cl.of_le (.of_forall (Nat.le_succ k))
    have low := ih lc data.down (eqn.of_le (.of_forall (Nat.le_succ k)))
    have cd : Ev (ContDiffAt ℝ 3 f (tx t x)) :=
      data.cd.mono fun hc => hc.of_le (by exact_mod_cast Nat.le_add_left 3 k)
    refine Rest.solve ⟨data.cd2, low, fun i => ?_⟩ cl top eqn
    exact ih lc (data.space i) (commuted _ cl cd low eqn)

public theorem lc_jet
    (cl : JetAt b k 1 l (tx t x))
    (top : Ev (∀ᶠ z in 𝓝 (tx t x), (l z).a 0 0 = -1))
    (cd : Ev (ContDiffAt ℝ (k+2 : ℕ) f (tx t x)))
    (ic : JetAt b (k+2) A (f ∘ tx t) x)
    (dt : JetAt b (k+1) A (pd 0 f ∘ tx t) x)
    (eqn : JetAt b k A (fun z => (l z).resid (j2 f z)) (tx t x)) :
    JetAt b (k+2) A f (tx t x) :=
  solve cl top ⟨cd, ic, dt⟩ eqn

/-! ## Forms using unbundled jnorms -/

public theorem lc_jnorm
    (cl : JetAt b k 1 l (tx t x))
    (top : Ev (∀ᶠ z in 𝓝 (tx t x), (l z).a 0 0 = -1))
    (cd : Ev (ContDiffAt ℝ (k+2 : ℕ) f (tx t x)))
    (ic : jnorm (k+2) (f ∘ tx t) x ≲[b] A)
    (dt : jnorm (k+1) (pd 0 f ∘ tx t) x ≲[b] A)
    (eqn : jnorm k (fun z => (l z).resid (j2 f z)) (tx t x) ≲[b] A) :
    jnorm (k+2) f (tx t x) ≲[b] A := by
  refine (lc_jet cl top cd ⟨?_, ic⟩ ⟨?_, dt⟩ ⟨?_, eqn⟩).bound
  · exact cd.mono fun h => h.comp _ (contDiffAt_const.tx contDiffAt_id)
  · exact cd.mono fun h =>
      (h.pd 0 (Nat.cast_succ _).ge).comp _ (contDiffAt_const.tx contDiffAt_id)
  · filter_upwards [cl.cd, cd] with _ c h
    exact Laser.wc_cd c h (by rw [Nat.cast_add, Nat.cast_ofNat])

lemma join {p q : Hy ℝ} (hp : p ≺[b] A) (hq : q ≺[b] A) :
    ∃ r : Hy ℝ, r ≺[b] A ∧ p ≲[b] r ∧ q ≲[b] r := by
  rcases b.total p q with h | h
  · exact ⟨_, hq, h, .rfl⟩
  · exact ⟨_, hp, .rfl, h⟩

public theorem lc_tiny
    (cl : JetAt b k 1 l (tx t x))
    (top : Ev (∀ᶠ z in 𝓝 (tx t x), (l z).a 0 0 = -1))
    (cd : Ev (ContDiffAt ℝ (k+2 : ℕ) f (tx t x)))
    (ic : jnorm (k+2) (f ∘ tx t) x ≺[b] A)
    (dt : jnorm (k+1) (pd 0 f ∘ tx t) x ≺[b] A)
    (eqn : jnorm k (fun z => (l z).resid (j2 f z)) (tx t x) ≺[b] A) :
    jnorm (k+2) f (tx t x) ≺[b] A := by
  obtain ⟨_, hp, hi, ht⟩ := join ic dt
  obtain ⟨_, hq, h, he⟩ := join hp eqn
  have low := lc_jnorm cl top cd (hi.trans h) (ht.trans h) he
  exact fun hz => hq (hz.trans low)

lemma exact_iff {c : ℝ} : c ≲[.base] 0 ↔ c = 0 := by
  rw [Budget.bound_base, bound_zero_iff, ev_const]

public theorem lc_zero {l : V 4 → LC I K} {f : V 4 → I → K} {t : ℝ} {x : V 3}
    (cl : ContDiffAt ℝ k l (tx t x))
    (top : ∀ᶠ z in 𝓝 (tx t x), (l z).a 0 0 = -1)
    (cd : ContDiffAt ℝ (k+2 : ℕ) f (tx t x))
    (ic : jnorm (k+2) (f ∘ tx t) x = 0)
    (dt : jnorm (k+1) (pd 0 f ∘ tx t) x = 0)
    (eqn : jnorm k (fun z => (l z).resid (j2 f z)) (tx t x) = 0) :
    jnorm (k+2) f (tx t x) = 0 :=
  exact_iff.mp (lc_jnorm (t := t) (x := x) (l := l) (f := f)
    ⟨.of_forall cl, .const _⟩ (.of_forall top) (.of_forall cd)
    (exact_iff.mpr ic) (exact_iff.mpr dt) (exact_iff.mpr eqn))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life
