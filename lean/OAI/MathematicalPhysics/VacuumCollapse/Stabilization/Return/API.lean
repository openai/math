module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Ordinary seam spectrum and continuation

The regular (as opposed to tape) return problem; cf. IV Ha2. Either
orientation, all three wave systems. Phase spaces are gauged subspaces
of one fixed ambient vector space; as usual maps are linearly extended,
identities only asserted on the regular subspace.

* `Return`: the data and a cut β (rate per unit time).
* `Base`: regular through level r+1.
* `Frozen`: microlocal decay beyond the cut.
* `gap`: no spectrum right on cut. `past`: total spectral space above.
* `Reads`: coordinates normalized by a fixed map R.
* `Limit`, `BoxLimit`: hypotheses on a varying Return.
* `Global`, `twists`: whole-line solutions and modes.

`Return.API` supplies the main results. No strict-proper-time
spacelikeness, vacuum, or any nonlinear estimates are needed here.
-/

set_option autoImplicit false

public section

noncomputable section

open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

@[ext] structure Return (I : Type) where
  m : Machine I
  c : Shop
  P : ℝ
  β : ℝ

namespace Return
open SmoothBranching

variable {I : Type} [Fintype I]

local notation "H" => Phase (I → ℝ)
local notation "W" => Ground (I → ℝ)

variable (x : Return I)

abbrev slab : Set ℝ := Icc 0 x.P
abbrev solve : H × W →ₗ[ℝ] W := x.m.solve x.c 0 x.P
abbrev X (s : ℝ) : Gauge H := x.c.state s 0

abbrev Y (s : ℝ) : Gauge W := x.c.force s x.slab

abbrev A : Module.End ℝ H := x.m.monoMap x.c x.P

@[expose] def kick : W →ₗ[ℝ] H :=
  Ground.trace x.P ∘ₗ x.solve ∘ₗ LinearMap.inr ℝ _ _

abbrev rate := x.β * x.P

abbrev gap : Prop := Green.Gap (x.X 32) x.A x.rate
abbrev past : Submodule ℝ H := Green.Past (x.X 32) x.A x.rate
abbrev proj : Module.End ℝ H := Green.proj (x.X 32) x.A x.rate
abbrev stable : Submodule ℝ H := Green.Stable (x.X 32) x.A x.rate

variable {n : ℕ}

/-- Coordinates on the continuing spectral space. We use only R
for normalization and not for projecting; in particular it can stay
fixed in a neighborhood despite the movement of the complementary space. -/
structure Reads (R : H →ₗ[ℝ] V n) : Prop where
  bound : ((x.X 32).op Gauge.ofNorm).mem R
  bij : BijOn R x.past univ

def emb (x : Return I) (R : H →ₗ[ℝ] V n) : V n →ₗ[ℝ] H :=
  Classical.epsilon fun l => ∀ a, l a ∈ x.past ∧ R (l a) = a

@[expose] def get (x : Return I) (R : H →ₗ[ℝ] V n) : H →ₗ[ℝ] V n := R.comp x.proj

@[expose] def action (x : Return I) (R : H →ₗ[ℝ] V n) : V n →L[ℝ] V n :=
  (R.comp (x.A.comp (x.emb R))).toContinuousLinearMap

def auto (x : Return I) (R : H →ₗ[ℝ] V n) : V n ≃ₗ[ℝ] V n :=
  Classical.epsilon fun B => ∀ a, B a = x.action R a

@[expose] def frame (x : Return I) (R : H →ₗ[ℝ] V n) : Green.Frame H n := ⟨x.emb R, x.get R, x.auto R⟩

/-! ## History -/

@[expose] def Global (s : ℝ) (f u : W) : Prop :=
  ∀ a b, a < b → x.m.Sol x.c s (Icc a b) f u

@[expose] def Force (s : ℝ) (f : W) : Prop :=
  ∀ a b, a < b → (x.c.force s (Icc a b)).mem f

@[expose] def twists {Z : Type} (S : Z → Z) (f : Z → W) : Prop :=
  ∀ z t, f z (t + x.P) = f (S z) t

/-- S grows at least at rate `α` (per step). -/
@[expose] def Grows {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : Z ≃ₗ[ℝ] Z) (α : ℝ) : Prop :=
  ∃ C, ∀ i : ℤ, i ≤ 0 → ∀ z, ‖(S ^ i) z‖ ≤ C * Green.weight α i * ‖z‖

@[expose] def Realizes (R : H →ₗ[ℝ] V n) (u : V n →ₗ[ℝ] W) : Prop :=
  x.twists (x.action R) u ∧ ∀ a, x.Global 32 0 (u a) ∧ (u a).pair 0 = x.emb R a

def mode (x : Return I) (R : H →ₗ[ℝ] V n) : V n →ₗ[ℝ] W :=
  Classical.epsilon (x.Realizes R)

/-! ## Hypotheses -/

structure Base (r : ℝ) : Prop where
  est : x.m.Established x.P r
  fit : x.m.Fit x.c
  periodic : x.c.Periodic x.P
  stencil : ∃ st, x.c.Accepts st

structure Frozen [DecidableEq I] (r : ℝ) : Prop extends x.Base r where
  low : x.m.Cold x.c x.P 1 x.β
  high : x.m.Cold x.c x.P (r+1) x.β

/-- Variation hypothesis; pair with the base hypothesis on x. -/
structure Limit (r : ℝ) (y : Hy (Return I)) : Prop where
  shop : Ev (y.c = x.c)
  period : Ev (y.P = x.P)
  rate : Ev (y.β = x.β)
  periodic : Ev (y.m.Periodic x.P)
  fit : Ev (y.m.Fit x.c)
  similar : x.m.Similar r y.m

structure BoxLimit (r : ℝ) (B : Hy Box) (y : HC (Return I)) : Prop where
  limit (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) : x.Limit r (vertex s y)
  sync : Machine.SyncActual .base B y.m x.c r x.slab

/-! ## Results -/

/-- Estimate on core data at state 32 measured at low level s. In
particular proj and powers extend by density in the completion. -/
structure Low (s C : ℝ) : Prop where
  projection : ∀ ⦃v : H⦄ ⦃D⦄, (x.X 32).mem v → Phase.gauge s v D →
    x.X 32 (x.proj v) (C * D)
  power : ∀ (k : ℕ) ⦃v : H⦄ ⦃D⦄, (x.X 32).mem v → Phase.gauge s v D →
    Phase.gauge s ((x.A ^ k) (v - x.proj v)) (C * Green.weight x.rate k * D)

structure FrameBound (s : ℝ) (R : H →ₗ[ℝ] V n) (C : ℝ) : Prop where
  emb : Gauge.ofNorm.op (x.X s) (x.emb R) C
  get : (x.X 32).op Gauge.ofNorm (x.get R) C

structure Static [DecidableEq I] (r : ℝ) : Prop where
  cold {s : ℝ} (lo : 1 ≤ s) (hi : s ≤ r+1) :
    x.m.Cold x.c x.P s x.β
  clean {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) :
    ∃ μ < x.rate, Green.Clean (x.X s) (x.X s) x.A μ

structure Split (r : ℝ) : Prop where
  split : ∃ M, Green.Split (x.X 32) (x.X 32) x.A x.rate M
  split_high {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) :
    ∃ M, Green.Split (x.X s) (x.X s) x.A x.rate M
  past_high {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) :
    Green.Past (x.X s) x.A x.rate = x.past
  proj_high {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1)
      {v} (hv : (x.X s).mem v) :
    Green.proj (x.X s) x.A x.rate v = x.proj v
  low {s : ℝ} (lo : 1 ≤ s) (hi : s ≤ 32) :
    ∃ C, x.Low s C
  reads : ∃ n : ℕ, ∃ R : H →ₗ[ℝ] V n, x.Reads R
  reads_of {n : ℕ} {f : Green.Frame H n} (hf : Green.Frames (x.X 32) x.A x.rate f) :
    x.Reads f.get ∧ x.emb f.get = f.emb

structure FrameFacts (r : ℝ) (R : H →ₗ[ℝ] V n) : Prop where
  read_emb (a) : R (x.emb R a) = a
  frames : Green.Frames (x.X 32) x.A x.rate (x.frame R)
  frames_high {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) :
    Green.Frames (x.X s) x.A x.rate (x.frame R)
  bound : ∃ C, x.FrameBound (r+1) R C
  auto (a) : x.auto R a = x.action R a
  grows : Grows (x.auto R) x.rate
  mode_twists : x.twists (x.action R) (x.mode R)
  mode_global (a) : x.Global (r+1) 0 (x.mode R a)
  mode_pair (a) : (x.mode R a).pair 0 = x.emb R a
  /-- Every twisted homogeneous solution of requisite backward rate arises this way. -/
  identify {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      {S : Z ≃ₗ[ℝ] Z} (hS : Grows S x.rate) {u : Z →ₗ[ℝ] W}
      (hu : x.twists S u) (hg : ∀ z, x.Global 32 0 (u z)) (z : Z) :
    u z = x.mode R (R ((u z).pair 0))

/-- The traces of a whole-line field along seams. -/
@[expose] def path (u : W) (i : ℤ) : H := u.pair (i * x.P)

structure Glue (r : ℝ) : Prop where
  step {f u : W} (hf : (x.Y 20).mem f) (hu : x.m.Sol x.c 20 x.slab f u) :
    u.pair x.P = x.A (u.pair 0) + x.kick f
  twisted {s : ℝ} (lo : 20 ≤ s) (hi : s ≤ r+1)
      {Z : Type} [AddCommGroup Z] [Module ℝ Z]
      {S : Z ≃ₗ[ℝ] Z} {f : Z →ₗ[ℝ] W} {v : Z →ₗ[ℝ] H}
      (hf : ∀ z, x.Force s (f z)) (ht : x.twists S f)
      (hv : ∀ z, (x.X s).mem (v z)) (he : ∀ z, x.A (v z) + x.kick (f z) = v (S z)) :
    ∃ u : Z →ₗ[ℝ] W, x.twists S u ∧
      ∀ z, x.Global s (f z) (u z) ∧ (u z).pair 0 = v z
  periodic {s : ℝ} (lo : 20 ≤ s) (hi : s ≤ r+1)
      {f : W} {v} (hf : (x.c.force s univ).mem f) (ht : Function.Periodic f x.P)
      (hv : (x.X s).mem v) (he : x.A v + x.kick f = v) :
    ∃ u : W, Function.Periodic u x.P ∧ x.m.Sol x.c s univ f u ∧ u.pair 0 = v
  past_iff {v} : v ∈ x.past ↔
    ∃ u : W, x.Global 32 0 u ∧ u.pair 0 = v ∧
      (Green.past (x.X 32) x.rate).mem (x.path u)
  path_iff : ¬x.gap ↔
    ∃ u : W, x.Global 32 0 u ∧ u.pair 0 ≠ 0 ∧
      (Green.full (x.X 32) x.rate).mem (x.path u)

structure Nearby (r : ℝ) (y : Hy (Return I)) : Prop where
  base : Ev (y.Base r)
  /-- Uniform energy estimate on the canonical slab, including solve. -/
  plan : Machine.Plan .base y.m x.c r 0 x.P
  solve_diff {s : ℝ} (lo : 22 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1))
      {v : Hy H} {f : Hy W}
      (hv : v ≲g[x.X (s+1)] 1) (hf : f ≲g[x.Y (s+1)] 1) :
    y.solve (v,f) - x.solve (v,f) ≺₀g[Wave s x.slab] 1
  solve {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1))
      {v : H} {f : W}
      (hv : (x.X s).mem v) (hf : (x.Y (s+1)).mem f) :
    y.solve (v,f) - x.solve (v,f) ≺₀g[Wave s x.slab] 1
  A {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1))
      {v : H} (hv : (x.X s).mem v) :
    y.A v - x.A v ≺₀g[x.X s] 1
  kick {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1))
      {f : W} (hf : (x.Y (s+1)).mem f) :
    y.kick f - x.kick f ≺₀g[x.X s] 1

structure FrozenNearby [DecidableEq I] (r : ℝ) (y : Hy (Return I)) : Prop where
  frozen : Ev (y.Frozen r)
  clean {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1)) :
    ∃ μ < x.rate, Green.CleanLimit (x.X s) (x.X s) x.A μ y.A

structure SplitNearby (r : ℝ) (y : Hy (Return I)) : Prop where
  split : Green.SplitLimit (x.X 32) (x.X 32) x.A x.rate y.A x.rate
  gap : Ev y.gap
  split_high {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1)
      (extra : s ≤ r ∨ x.Base (r+1)) :
    Green.SplitLimit (x.X s) (x.X s) x.A x.rate y.A x.rate
  low {s : ℝ} (lo : 1 ≤ s) (hi : s ≤ 32) :
    ∃ C : ℝ, Ev (y.Low s C)

structure FrameNearby (r : ℝ) (R : H →ₗ[ℝ] V n) (y : Hy (Return I)) : Prop where
  reads : Ev (y.Reads R)
  bound {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1)) :
    ∃ C : ℝ, Ev (y.FrameBound s R C)
  emb {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1))
      (a : V n) :
    y.emb R a - x.emb R a ≺₀g[x.X s] 1
  get {v : H} (hv : (x.X 32).mem v) : ‖y.get R v - x.get R v‖ ≺ 1
  action : ‖y.action R - x.action R‖ ≺ 1

structure BoxNearby (r : ℝ) (B : Hy Box) (y : HC (Return I)) : Prop where
  planned : Machine.Planned .base B y.m x.c r 0 x.P
  solve {s : ℝ} (lo : 20 ≤ s) {d : ℕ} (hi : s + d ≤ r+1)
      (hd : Ev (B.dim ≤ d)) {v : HC H} {f : HC W} {M : Hy ℝ}
      (hv : v ≲g[(x.X (s + d)).box B] M)
      (hf : f ≲g[(x.Y (s + d)).box B] M) :
    y.solve (v,f) ≲g[(Wave s x.slab).box B] M
  A {s : ℝ} (lo : 20 ≤ s) {d : ℕ} (hi : s + d ≤ r+1)
      (hd : Ev (B.dim ≤ d)) {v : HC H} {M : Hy ℝ}
      (hv : v ≲g[(x.X (s + d)).box B] M) :
    y.A v ≲g[(x.X s).box B] M
  kick {s : ℝ} (lo : 20 ≤ s) {d : ℕ} (hi : s + d ≤ r+1)
      (hd : Ev (B.dim ≤ d)) {f : HC W} {M : Hy ℝ}
      (hf : f ≲g[(x.Y (s + d)).box B] M) :
    y.kick f ≲g[(x.X s).box B] M

/-- Mixed difference estimates through level r−100 for boxes of
dimension ≤ 10. Only a modest regularity loss is necessary; the generous
allowance here lets us iterate without tracking optimal costs. -/
structure FrameBoxNearby (r : ℝ) (R : H →ₗ[ℝ] V n)
    (B : Hy Box) (y : HC (Return I)) : Prop where
  proj {s : ℝ} (lo : 32 ≤ s) (hi : s + 100 ≤ r)
      {v : HC H} {M : Hy ℝ} (hv : v ≲g[(x.X (s+100)).box B] M) :
    y.proj v ≲g[(x.X s).box B] M
  emb {a : HC (V n)} {M : Hy ℝ} (ha : a ≲g[Gauge.ofNorm.box B] M) :
    y.emb R a ≲g[(x.X (r-100)).box B] M
  get {v : HC H} {M : Hy ℝ} (hv : v ≲g[(x.X 132).box B] M) :
    y.get R v ≲g[Gauge.ofNorm.box B] M
  action : y.action R ≲g[Gauge.ofNorm.box B] 1

/-- Period multiple. -/
@[expose] def rep (x : Return I) (k : ℕ) : Return I := { x with P := k * x.P }

/-- We need no repeating cold hypothesis for repeating spectral data.
Rates are per unit time. -/
structure Reprise (r : ℝ) (k : ℕ) : Prop where
  base : (x.rep k).Base r
  A {v} (hv : (x.X 20).mem v) : (x.rep k).A v = (x.A ^ k) v
  gap : (x.rep k).gap
  past : (x.rep k).past = x.past
  stable : (x.rep k).stable = x.stable
  proj {v} (hv : (x.X 32).mem v) : (x.rep k).proj v = x.proj v
  frame {n : ℕ} {R : H →ₗ[ℝ] V n} (h : x.Reads R) :
    (x.rep k).Reads R ∧ (x.rep k).emb R = x.emb R ∧
      (x.rep k).action R = (x.action R)^k ∧ (x.rep k).mode R = x.mode R

structure Dynamics (r : ℝ) : Prop where
  glue : x.Glue r
  limit_self : x.Limit r x
  nearby {y : Hy (Return I)} (h : x.Limit r y) : x.Nearby r y
  box_nearby {B : Hy Box} {y : HC (Return I)}
      (h : x.BoxLimit r B y) : x.BoxNearby r B y

structure AtGap (r : ℝ) : Prop extends x.Split r where
  nearby {y : Hy (Return I)} (h : x.Limit r y) : x.SplitNearby r y
  frame {n : ℕ} {R : H →ₗ[ℝ] V n} (hR : x.Reads R) : x.FrameFacts r R
  frame_nearby {n : ℕ} {R : H →ₗ[ℝ] V n} (hR : x.Reads R)
      {y : Hy (Return I)} (h : x.Limit r y) : x.FrameNearby r R y
  frame_box_nearby {n : ℕ} {R : H →ₗ[ℝ] V n} (hR : x.Reads R)
      {B : Hy Box} {y : HC (Return I)} (h : x.BoxLimit r B y) (hd : Ev (B.dim ≤ 10)) :
    x.FrameBoxNearby r R B y
  reprise {k : ℕ} (hk : 0 < k) : x.Reprise r k

structure Spectral [DecidableEq I] (r : ℝ) : Prop extends x.Static r where
  nearby {y : Hy (Return I)} (h : x.Limit r y) : x.FrozenNearby r y
  atGap (hg : x.gap) : x.AtGap r
  /-- Solve twisted equations in a stable system at a cut strictly
  below the twist. -/
  twisted (depleted : x.past = ⊥)
      {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      {s α : ℝ} (lo : 32 ≤ s) (hi : s ≤ r+1)
      {S : Z ≃ₗ[ℝ] Z} (ha : x.rate < α) (hS : Grows S α)
      {f : Z →ₗ[ℝ] W} (hf : ∀ z, x.Force s (f z)) (ht : x.twists S f) :
    ∃ u : Z →ₗ[ℝ] W, x.twists S u ∧ ∀ z, x.Global s (f z) (u z)

class API : Prop where
  dynamics {I : Type} [Fintype I] {x : Return I} {r : ℝ} (h : x.Base r) : x.Dynamics r
  spectral {I : Type} [Fintype I] [DecidableEq I] {x : Return I} {r : ℝ} (h : x.Frozen r) :
    x.Spectral r

namespace Base

export API (dynamics)
end Base

namespace Frozen

export API (spectral)
end Frozen

/-! ## Basic operations -/

variable {x} {r r' : ℝ}

namespace Base

theorem pos (h : x.Base r) : 0 < x.P := zero_lt_one.trans_le h.est.one

theorem of_le (h : x.Base r) (lo : Machine.threshold ≤ r') (hi : r' ≤ r) :
    x.Base r' := { h with est := h.est.of_le lo hi }

theorem rep (h : x.Base r) {k : ℕ} (hk : 0 < k) : (x.rep k).Base r :=
  ⟨{ h.est with
      one := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) h.est.one
      period := by simpa only [Int.cast_natCast] using! h.est.period.int_mul k },
    h.fit,
    by simpa only [Int.cast_natCast] using! h.periodic.int_mul k,
    h.stencil⟩

theorem limit (h : x.Base r) : x.Limit r x :=
  ⟨.of_forall rfl, .of_forall rfl, .of_forall rfl,
    .of_forall h.est.period, .of_forall h.fit, h.est.similar⟩

theorem post [LabelAPI] (h : x.Base r) : x.m.Post x.c x.P r :=
  h.est.post h.fit h.periodic

end Base

namespace Limit
open scoped SmoothBranching.FilterAll

variable {y : Hy (Return I)}

theorem base (h : x.Limit r y) (hx : x.Base r) : Ev (y.Base r) :=
  have he := h.similar.established hx.est h.periodic
  filter_all _i => ⟨¡(h.period) ▸ ¡he, ¡(h.shop) ▸ ¡(h.fit),
    ¡(h.period) ▸ ¡(h.shop) ▸ hx.periodic, ¡(h.shop) ▸ hx.stencil⟩

theorem of_le (h : x.Limit r y) (hr : r' ≤ r) : x.Limit r' y :=
  { h with similar := h.similar.of_le hr }

theorem rep (h : x.Limit r y) (k : ℕ) : (x.rep k).Limit r (y.rep k) :=
  ⟨h.shop, h.period.mono fun e => congrArg ((k : ℝ) * ·) e, h.rate,
    h.periodic.mono fun h => by simpa only [Int.cast_natCast] using! h.int_mul k,
    h.fit, h.similar⟩

end Limit

theorem Frozen.of_le [API] [DecidableEq I] (h : x.Frozen r) (lo : Machine.threshold ≤ r')
    (hi : r' ≤ r) : x.Frozen r' :=
  ⟨h.toBase.of_le lo hi, h.low,
    h.spectral.cold
      ((le_add_iff_nonneg_left _).mpr ((show 0 ≤ Machine.threshold by
        norm_num [Machine.threshold]).trans lo))
      (add_le_add_left hi _)⟩

variable {R : Phase (I → ℝ) →ₗ[ℝ] V n}

theorem Reads.bijective (h : x.Reads R) : Function.Bijective (R.domRestrict x.past) := by
  refine ⟨fun u v e => Subtype.ext (h.bij.injOn u.property v.property e), fun a => ?_⟩
  obtain ⟨v, hv, rfl⟩ := h.bij.surjOn (mem_univ a)
  exact ⟨⟨v,hv⟩, rfl⟩

private theorem emb_ok (h : x.Reads R) :
    ∀ a, x.emb R a ∈ x.past ∧ R (x.emb R a) = a := by
  let e := LinearEquiv.ofBijective _ h.bijective
  exact Classical.epsilon_spec (p := fun l : V n →ₗ[ℝ] H => ∀ a, l a ∈ x.past ∧ R (l a) = a)
    ⟨x.past.subtype.comp e.symm.toLinearMap, fun a => ⟨(e.symm a).property, e.apply_symm_apply a⟩⟩

theorem Reads.emb_mem (h : x.Reads R) (a) : x.emb R a ∈ x.past := (emb_ok h a).1

theorem Reads.read_emb (h : x.Reads R) (a) : R (x.emb R a) = a := (emb_ok h a).2

theorem Reads.emb_read (h : x.Reads R) {v} (hv : v ∈ x.past) : x.emb R (R v) = v :=
  h.bij.injOn (h.emb_mem _) hv (h.read_emb _)

theorem auto_of_exists (h : ∃ B : V n ≃ₗ[ℝ] V n, ∀ a, B a = x.action R a) :
    ∀ a, x.auto R a = x.action R a :=
  Classical.epsilon_spec h

theorem mode_of_exists (h : ∃ u, x.Realizes R u) : x.Realizes R (x.mode R) :=
  Classical.epsilon_spec h

end Return

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
