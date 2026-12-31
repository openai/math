module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalCyl

/-!
# Earliest arrivals

`Cyl.Good k M` encodes cylinder regularity, including regularity after taking a
power `x=y^M` at scri. `Source` means a compact set of positive-depth points, for
example the closed cap. This file defines arrivals from such a source. `cut` is
the earliest arrival time for each reached generator; `Active` refers to terminal
covectors (slopes) of winning rays. `Single` and `Gap` are tests on active slopes.

See `API` for theorems.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

open SmoothBranching
open scoped Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

namespace Cyl

variable (c : Cyl)

/-- Cylinder regularity. -/
structure Good (k M : ℕ) : Prop where
  order : 2 ≤ k
  pos : 0 < M
  even : Even M
  closed : IsClosed c.times
  up : IsUpperSet c.times
  w_pos : 0 < c.w
  w_lt : c.w < 2
  sliced_near : ∀ z ∈ c.dom, ∀ᶠ p in 𝓝 z, Sliced (c.g p)
  smooth : ∀ z ∈ c.dom, Scri.Co k M c.g z
  forward : ∀ z ∈ c.dom, x z = 0 → 0 < Scri.normal c.g z 0
  null : ∀ z ∈ c.dom, x z = 0 → fderiv ℝ x z (Scri.normal c.g z) = 0
  wall : c.Outflow ∨ c.Inflow

def Nice : Prop := ∃ k M, c.Good k M

abbrev gen := Scri.gen c.g
abbrev face := Scri.toFace c.g

def label (s : ℝ) (Q : V 4) : V 3 := Scri.fly c.g (Q 0) s (ang Q)

/-- A compact set emitting light to scri. -/
structure Source (S : Set (V 4)) : Prop where
  compact : IsCompact S
  sub : S ⊆ c.dom
  positive : ∀ z ∈ S, 0 < x z

/-- Earliest arrival point along a generator. -/
structure Front (S : Set (V 4)) (Q : V 4) : Prop where
  x_eq : x Q = 0
  reached : Q ∈ c.future S
  not_chron : Q ∉ c.chronFuture S

def arrivals (S : Set (V 4)) (s : ℝ) (n : V 3) : Set ℝ :=
  {t ∈ c.times | c.face s t n ∈ c.future S}

/-- Reachability of the generator (`n` its label at time `s`). -/
def Reaches (S : Set (V 4)) (s : ℝ) (n : V 3) : Prop := (c.arrivals S s n).Nonempty

/-- Earliest arrival coordinate time, when the generator is reached. -/
def cut (S : Set (V 4)) (s : ℝ) (n : V 3) : ℝ := sInf (c.arrivals S s n)

def Full (S : Set (V 4)) : Prop :=
  ∀ s ∈ c.times, ∀ n, rad n = 1 → c.Reaches S s n

end Cyl

/-- Phase-space path on closed time interval. -/
structure Ray where
  a : ℝ
  b : ℝ
  f : ℝ → V 3 × V 3

namespace Ray

variable (r : Ray)

def pos (t : ℝ) : V 4 := tx t (r.f t).1
def mom (t : ℝ) : V 3 := (r.f t).2
def src : V 4 := r.pos r.a
def dst : V 4 := r.pos r.b

def sub (a b : ℝ) : Ray := ⟨a, b, r.f⟩

def scale (s : ℝ) : Ray := ⟨r.a, r.b, fun t => Bichar.rescale s (r.f t)⟩

/-- Agreement on the natural domain. -/
structure Same (r' : Ray) : Prop where
  a : r.a = r'.a
  b : r.b = r'.b
  f : EqOn r.f r'.f (Icc r.a r.b)

end Ray

namespace Cyl

variable (c : Cyl)

def wave (r : Ray) (t : ℝ) : V 4 := Bichar.wav (c.g (r.pos t)) (r.mom t)
def vel (r : Ray) (t : ℝ) : V 4 := Bichar.tang (c.g (r.pos t)) (r.mom t)
def weight (r : Ray) : ℝ := c.wave r r.b ⬝ᵥ c.gen r.dst
def endCov (r : Ray) : V 4 := (c.weight r)⁻¹ • c.wave r r.b

/-- Bicharacteristic in the cylinder. -/
structure IsRay (r : Ray) : Prop where
  le : r.a ≤ r.b
  maps : MapsTo r.pos (Icc r.a r.b) c.dom
  mom_ne : ∀ t ∈ Icc r.a r.b, r.mom t ≠ 0
  deriv : ∀ t ∈ Icc r.a r.b,
    HasDerivWithinAt r.f (Bichar.field c.g (t, r.f t)) (Icc r.a r.b) t

structure Ends (r : Ray) : Prop extends c.IsRay r where
  lt : r.a < r.b
  positive : ∀ t ∈ Ico r.a r.b, 0 < x (r.pos t)
  dst : x r.dst = 0

structure Winner (S : Set (V 4)) (r : Ray) : Prop extends c.Ends r where
  src : r.src ∈ S
  not_chron : r.dst ∉ c.chronFuture S

/-- Active spacetime covectors at an earliest arrival. The covector is a conormal of
the ray (kills the final velocity), normalized to 1 on the generator vector. -/
def Active (S : Set (V 4)) (Q p : V 4) : Prop :=
  ∃ r, c.Winner S r ∧ r.dst = Q ∧ c.endCov r = p

def Single (S : Set (V 4)) : Prop :=
  ∀ Q p p', c.Active S Q p → c.Active S Q p' → p = p'

/-- A gap internal to the active slopes after projection on one linear coordinate.
We only test restrictions of slopes to the tangent plane of scri. -/
def Gap (S : Set (V 4)) : Prop :=
  ∃ Q v, grad x Q ⬝ᵥ v = 0 ∧ ∃ a,
    (∀ p, c.Active S Q p → p ⬝ᵥ v ≠ a) ∧
    (∃ p, c.Active S Q p ∧ p ⬝ᵥ v < a) ∧
    (∃ p, c.Active S Q p ∧ a < p ⬝ᵥ v)

/-! ## Stability hypotheses -/

variable {ι : Type}

/-- Convergence of cylinders. -/
structure Tends (k M : ℕ) (l : Filter ι) (cs : ι → Cyl) (c : Cyl) : Prop where
  limit : c.Good k M
  eventually : ∀ᶠ i in l, (cs i).Good k M
  times : ∀ t ∈ c.times, ∀ᶠ i in l, t ∈ (cs i).times
  width : Tendsto (fun i => (cs i).w) l (𝓝 c.w)
  metric : ∀ a, Scri.OK M a → Scri.projects M a ∈ c.dom →
    TendsCAt k l (fun i => Scri.gw (cs i).g ∘ Scri.projects M)
      (Scri.gw c.g ∘ Scri.projects M) a

structure SourceTends (l : Filter ι) (cs : ι → Cyl) (c : Cyl)
    (Ss : ι → Set (V 4)) (S : Set (V 4)) : Prop where
  limit : c.Source S
  eventually : ∀ᶠ i in l, (cs i).Source (Ss i)
  upper : ∀ U, IsOpen U → S ⊆ U → ∀ᶠ i in l, Ss i ⊆ U
  lower : ∀ P ∈ S, ∃ Ps, Tendsto Ps l (𝓝 P) ∧ ∀ᶠ i in l, Ps i ∈ Ss i

structure EdgeTends (k : ℕ) (l : Filter ι) (cs : ι → Cyl) (c : Cyl)
    (fs : ι → V 3 → ℝ) (f : V 3 → ℝ) : Prop where
  limit : c.Edge k f
  eventually : ∀ᶠ i in l, (cs i).Edge k (fs i)
  smooth : ∀ n, rad n = 1 → TendsCAt k l fs f n

end Cyl

/-- Convergence along a filter, tested on intervals. Used for compactness along
ultrafilters. -/
structure Ray.Tends {ι : Type} (l : Filter ι) (rs : ι → Ray) (r : Ray) : Prop where
  a : Tendsto (fun i => (rs i).a) l (𝓝 r.a)
  b : Tendsto (fun i => (rs i).b) l (𝓝 r.b)
  f : ∀ {ts : ι → ℝ} {t}, Tendsto ts l (𝓝 t) →
      (∀ᶠ i in l, ts i ∈ Icc (rs i).a (rs i).b) →
    Tendsto (fun i => (rs i).f (ts i)) l (𝓝 (r.f t))

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
