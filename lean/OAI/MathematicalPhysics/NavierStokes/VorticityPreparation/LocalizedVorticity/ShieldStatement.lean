module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Caps
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TraceDefinition
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff FastVector Analysis.NormEstimates.FastNormed

namespace VorticityPreparation.LocalizedVorticity

namespace Shield

/-! ## Protection and capture -/

/-- Spatial buffer scale. -/
abbrev collar (c : Caps) := c.V ^ (-0.8 : ℝ)

/-- Tail tolerance; much tighter than SDK jump-size tolerances. -/
abbrev tiny (c : Caps) := Real.exp (-(c.V ^ (0.05 : ℝ)))

abbrev gainMax (c : Caps) := Real.exp (c.V ^ (0.01 : ℝ))

/-- Score assumptions throughout Shield. -/
structure Stage (c : Caps) (S : MotionSchedule) (A : Set R3) : Prop where
  performs : S.Performs (c.seated A)
  seat : A ⊆ closedBall 0 (c.L / 8)
  duration : S.b - S.a ≤ 1

/-- Ambient allowance. -/
abbrev Breeze (c : Caps) (I : Set ℝ) (e : Env) : Prop :=
  e.Charged c.toRoom univ (c.E0 ^ (-0.0001 : ℝ))
    (c.E0 ^ (-0.0001 : ℝ) / c.V) (c.V ^ (-0.3 : ℝ)) I

/-- Through budget. -/
abbrev Faint (c : Caps) : VF → Prop :=
  Through c.L (c.E0 ^ (-0.0001 : ℝ)) (c.E0 ^ (-0.0001 : ℝ) / c.V)
    (c.E0 ^ (-81 : ℝ) / c.V)

abbrev BareGain (c : Caps) (S : MotionSchedule) (e : Env) (f : VF) : ℝ → Prop :=
  Gain c.L e.ν (wind c.toRoom S e f) S.a S.b

/-- Uncut active trajectory hypotheses. -/
structure Solo (c : Caps) (S : MotionSchedule) (e : Env) (f : VF) : Prop where
  breeze : Breeze c S.I e
  plays : Plays c.toRoom S e f
  through : ∀ t ∈ S.I, Faint c (run c.toRoom S e f t)
  gain : BareGain c S e f (gainMax c)

/-- Same, with support condition at entry. -/
structure Busy (c : Caps) (S : MotionSchedule) (A : Set R3) (e : Env) (f : VF) : Prop
    extends Solo c S e f where
  supp : ∀ x ∈ perBox c.L, x ∉ A → f x = 0

/-- Passenger bounds at the end: local outside the seat, and on balls encompassing it. -/
structure InteriorLaw (c : Caps) (S : MotionSchedule) (A : Set R3) (e : Env) (f u : VF)
    (M : ℝ) : Prop where
  /-- Protected points. -/
  protect {x : R3} {m : ℝ} :
    x ∈ perBox c.L → (∀ y ∈ A, 10 * collar c ≤ dist x y) →
    (∀ y ∈ closedBall x (collar c), ‖u y‖ ≤ m) →
    ‖probe c.toRoom S e f u S.b x‖ ≤ 1.1 * m + tiny c * M
  /-- Capture: data small on a clean ball containing the seat. -/
  capture {p : R3} {a R m g : ℝ} :
    BareGain c S e f g →
    ‖p‖ ≤ c.L / 8 → 0 ≤ a →
    a + c.V ^ (-0.5 : ℝ) ≤ R → R ≤ c.L / 8 →
    A ⊆ closedBall p a →
    (∀ y ∈ closedBall p R, ‖u y‖ ≤ m) →
    ∀ x ∈ closedBall p a,
      ‖probe c.toRoom S e f u S.b x‖ ≤ g * c.V ^ (10 : ℝ) * m + tiny c * M

/-! ## Storage -/

structure Shape (c : Caps) (d : Port) (R : ℝ) : Prop where
  h : c.V ^ (-0.667 : ℝ) ≤ d.h ∧ d.h ≤ c.V ^ (-0.6666 : ℝ)
  rad : 1 ≤ R ∧ R ≤ c.V ^ (0.00001 : ℝ)
  center : ‖d.center‖ ≤ c.L / 8

structure Spare (c : Caps) (A : Set R3) (d : Port) (R : ℝ) : Prop
    extends Shape c d R where
  clear : ∀ x ∈ A, 4 ≤ dist d.center x

abbrev inflation (c : Caps) := 1 + c.E0 ^ (-0.0000001 : ℝ)

/-- Periodic tame frame. -/
structure Rail (c : Caps) (S : MotionSchedule) (G : Motion) : Prop where
  le : S.a ≤ S.b
  duration : S.b - S.a ≤ 1
  bound : G.Bound c.pay.P
  per : G.Per c.L
  start : G S.a = id
  stop : G S.b = id

/-- Periodic version of a tether; it agrees with the prescribed field off
the seat (in frame labels). -/
structure Follows (c : Caps) (S : MotionSchedule) (A : Set R3) (G : Motion) : Prop
    extends Rail c S G where
  onto (t) : SurjOn (G t) (perBox c.L) (perBox c.L)
  radial (t) (x) (hx : x ∈ perBox c.L) : |‖G t x‖ - ‖x‖| ≤ 1
  off {t} (ht : t ∈ S.I) {x} (hx : x ∈ perBox c.L) (hout : x ∉ A) :
    S.H t (G t x) = G.velocity t (G t x)

/-- Choose the same tether independently of the environment. -/
def companionFrame (c : Caps) (S : MotionSchedule) (A : Set R3) : Motion :=
  letI : Nonempty Motion := ⟨Motion.refl⟩
  Classical.epsilon (Follows c S A)

def vane (G : Motion) (t : ℝ) (x : R3) := ofRealVec ℂ (G.velocity t x)

/-- Replacement wind: the proxy `q` is supplied rather than induced here. -/
def surrogate (G : Motion) (e : Env) (q : ℝ → VF) : ℝ → VF :=
  vane G + e.w + q

abbrev shuttle (c : Caps) (S : MotionSchedule) (G : Motion) (e : Env) (q : ℝ → VF)
    (d : Port) (u : VF) : ℝ → VF :=
  vorts c.L e.ν (surrogate G e q) 0 S.a (d.packet c.toRoom u)

/-- Model storage. No `fee` multiplier; prescribe a proxy and replace the imposed
wind by the tether velocity everywhere. Defined even on ports inside the seat. -/
def saved (c : Caps) (S : MotionSchedule) (A : Set R3) (e : Env) (q : ℝ → VF)
    (d : Port) (R : ℝ) (u : VF) : VF :=
  d.extract (4 * R) (shuttle c S (companionFrame c S A) e q d u S.b)

/-- Actual storage compared with model storage. Conclusions given observed passenger
`X` and extraction `Y`; the kit guarantees these at the displayed defaults.
Here the port should indeed be outside the seat. -/
structure Stored (c : Caps) (S : MotionSchedule) (A : Set R3) (e : Env) (f : VF)
    (d : Port) (R : ℝ) (u : VF) (M : ℝ)
    (X : ℝ → VF := probe c.toRoom S e f (d.packet c.toRoom u))
    (Y : VF := d.extract (4 * R) (X S.b)) : Prop where
  sup : SupLe Y (inflation c * M)
  through : ∀ t ∈ S.I, SupLe (X t) (c.V ^ (10 : ℝ) * M)
  reassemble : SupLe (X S.b - d.packet c.toRoom Y) (tiny c * M)
  near :
    let q := c.proxyOf (run c.toRoom S e f)
    SupLe (Y - saved c S A e q d R u) (tiny c * M)

/-- Estimates per modelled stored packet. -/
structure Saved (c : Caps) (S : MotionSchedule) (e : Env) (q : ℝ → VF)
    (R : ℝ) (u v : VF) (M : ℝ) : Prop where
  packet : IsPacket (4 * R) v
  sup : SupLe v (inflation c * M)
  near {D} : Jets 2 D u → SupLe (v - u) (c.V ^ (-0.1 : ℝ) * D)
  silky {k : ℕ} {B : ℝ} : k ≤ c.depth → c.Length (S.b - S.a) → 1 ≤ B →
    Pace S.J k B e.w → Pace S.J k B q →
    Silky k 0.75 (c.tax k ^ (0.1 : ℝ) * B * M) v
  sharp {k : ℕ} {D : ℝ} : k + 1 ≤ c.depth → c.Length (S.b - S.a) →
    (∀ t ∈ S.J, JetBoundOn (k + 1) 2 (c.V ^ (-0.1 : ℝ)) (e.w t) univ
      (c.E0 ^ (-0.0001 : ℝ) / c.V)) →
    (∀ t ∈ S.J, JetBoundOn (k + 1) 2 (c.V ^ (-0.1 : ℝ)) (q t) univ
      (c.E0 ^ (-0.0001 : ℝ) / c.V)) →
    Jets (k + 1) D u → Jets k (c.N ^ (0.0001 : ℝ) * D) v

/-- A slightly bigger proxy allowance, so that one can use holomorphic
bounds in the given proxy region. -/
abbrev Wide (c : Caps) (I : Set ℝ) (q : ℝ → VF) : Prop :=
  c.IsProxy I q (c.E0 ^ (-4 : ℝ) / c.V)

open SDK in
/-- The model works, including linearity and tests. -/
structure SaveLaw (c : Caps) (S : MotionSchedule) (A : Set R3) (d : Port) (R : ℝ) : Prop where
  saves {e q u M} :
    Breeze c S.I e → Wide c S.I q →
    IsPacket R u → SupLe u M →
    Saved c S e q R u (saved c S A e q d R u) M
  add {e q u v} :
    Breeze c S.I e → Wide c S.I q → IsPacket R u → IsPacket R v →
    saved c S A e q d R (u + v) = saved c S A e q d R u + saved c S A e q d R v
  smul (z : ℂ) {e q u} :
    Breeze c S.I e → Wide c S.I q → IsPacket R u →
    saved c S A e q d R (z • u) = z • saved c S A e q d R u
  congr {e e' q q' u} :
    Breeze c S.I e → Wide c S.I q →
    Breeze c S.I e' → Wide c S.I q' →
    IsPacket R u → EqOn e.ν e'.ν S.J → EqOn e.w e'.w S.J → EqOn q q' S.J →
    saved c S A e q d R u = saved c S A e' q' d R u
  test {e q u m M} :
    (∀ z ∈ disk, Breeze c S.I (e z)) → (∀ z ∈ disk, Wide c S.I (q z)) →
    (∀ z ∈ disk, IsPacket R (u z)) → (∀ z ∈ disk, SupLe (u z) M) →
    TestEnv m S.I e → TestTape m S.I q → TestVF m u →
    TestVF m (fun z => saved c S A (e z) (q z) d R (u z))

open SDK in
/-- Spatial estimates and tests for long-range Biot–Savart projection. -/
structure ProxyLaw (c : Caps) : Prop where
  jet {f w} :
    SpatiallyPeriodic 0 c.L f → WeakSize c.L f w →
    ∀ k : ℕ, JetBoundOn k 2 (c.proxyRad / c.M) (c.project f) univ
      (c.E0 ^ (1e-20 : ℝ) * w)
  weak {I J w} :
    CxRPer ∞ c.L J I → (∀ t ∈ I, WeakSize c.L (J t) w) →
    c.IsProxy I (c.proxyOf J) (c.E0 ^ (1e-10 : ℝ) * w)
  sub {f g} :
    SpatiallyPeriodic 0 c.L f → SpatiallyPeriodic 0 c.L g →
    c.project (f - g) = c.project f - c.project g
  test {f m M} :
    (∀ z ∈ disk, SpatiallyPeriodic 0 c.L (f z)) → (∀ z ∈ disk, SupLe (f z) M) →
    TestVF m f → TestVF m (fun z => c.project (f z))

/-! ## Attaching storage -/

/-- Warehouse condition for a marked array of storage inputs.
`m` controls the actual inputs; the relative fields may be large. -/
structure Warehouse (c : Caps) (A : Set R3) {ι : Type}
    (B : Board ι) (α : ι → ℂ) (x : ι → VF) (m : ℝ) : Prop where
  ok : B.OK c
  clear : ∀ i y, y ∈ A → 4 ≤ dist (B.port i).center y
  has : B.Has x
  bound : ∀ i, SupLe ((α i * (B.fee i : ℂ)) • x i) m

/-- After cargo injection in environment `e`, we recover the wind in `e'`. -/
structure Attachment (c : Caps) (S : MotionSchedule) (e e' : Env) (f g : VF)
    (m s w : ℝ) : Prop where
  eq_of_zero : g = 0 → e' = e
  plays : Plays c.toRoom S e (f + g)
  eq : EqOn (wind c.toRoom S e (f + g)) (wind c.toRoom S e' f) S.I
  add : ∀ t ∈ S.I,
    run c.toRoom S e (f + g) t = run c.toRoom S e' f t + probe c.toRoom S e' f g t
  bias : ∀ t ∈ S.I, e'.w t - e.w t = biotSavart c.L (probe c.toRoom S e' f g t)
  through : ∀ t ∈ S.I, Through c.L m s w (probe c.toRoom S e' f g t)

abbrev BadgeBias (c : Caps) (S : MotionSchedule) (e : Env) (badge : Set R3) : Env → Prop :=
  e.Bias c.toRoom S.I badge (c.V ^ (-1.1 : ℝ)) (c.V ^ (-0.5 : ℝ))

structure Band (c : Caps) {ι : Type} (badge : Set R3) (B : Board ι) : Prop where
  closed : IsClosed badge
  periodic : IsPer c.L (· ∈ badge)
  contains : ∀ i x, |‖x‖ - ‖(B.port i).center‖| ≤ 4 → x ∈ badge

/-! ## Main laws -/

/-- Exterior estimates, storage and shielding. For attachment we ask
for an active solver on an entire ball of ambients. We conclude success
of the combined evolution, after injecting a warehouse, and identify the
biased ambient from the stored passengers; the solver can then be used
at this single bias. -/
structure Kit (c : Caps) : Prop where
  interior {S A e f u M} :
    Stage c S A → Solo c S e f →
    WellField c.L u → SupLe u M →
    InteriorLaw c S A e f u M
  outer {S A e f} :
    Stage c S A → Busy c S A e f →
    ∀ {R t x}, A ⊆ closedBall 0 R → t ∈ S.I → x ∈ perBox c.L → R + 2 ≤ ‖x‖ →
      ‖run c.toRoom S e f t x‖ ≤ tiny c
  proxy : ProxyLaw c
  save {S A d R} :
    Stage c S A → Shape c d R → SaveLaw c S A d R
  stored {S A d R e f u M} :
    Stage c S A → Busy c S A e f → Spare c A d R →
    IsPacket R u → SupLe u M →
    Stored c S A e f d R u M
  /-- Injection with uniform tiny relative bounds. -/
  attach_dark {ι : Type} [Finite ι] {S A} {e : Env} {f δ} {B : Board ι} {α x} :
    Stage c S A → e.Regular c.toRoom S.I →
    0 < δ → Warehouse c A B α x (δ * c.V ^ (-100 : ℝ)) →
    (∀ e', e.Nudge c.toRoom S.I δ e' → Busy c S A e' f) →
    ∃ e', e.Nudge c.toRoom S.I δ e' ∧
      Attachment c S e e' f (B.load c α x)
        (δ * c.V ^ (-70 : ℝ)) (δ * c.V ^ (-70 : ℝ)) (δ * c.V ^ (-70 : ℝ))
  /-- Larger storage, using packing and spatially dependent bias allowance. -/
  attach_badge {ι : Type} [Finite ι] {S A} {e : Env} {f badge} {B : Board ι} {α x} :
    Stage c S A → e.Regular c.toRoom S.I →
    Warehouse c A B α x (c.V ^ (-0.7556 : ℝ)) → B.Apart → Band c badge B →
    (∀ e', BadgeBias c S e badge e' → Busy c S A e' f) →
    ∃ e', BadgeBias c S e badge e' ∧
      Attachment c S e e' f (B.load c α x)
        (c.V ^ (-0.72 : ℝ)) (c.V ^ (-1.41 : ℝ)) (c.V ^ (-1.41 : ℝ))

/-! ## Tail prices -/

variable (c : Caps) [c.Funds]

open scoped Finance
open Trop

theorem tiny_le : tiny c ≤ (c.j 1000000)⁻¹ := by
  rw [tiny, Caps.j, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg (by pay []))

namespace Accounts

@[scoped trop_rule] theorem tail :
    Trigger (tiny c) (tiny c ≤ (c.j 1000000)⁻¹ ∧
      tiny c * gainMax c ^ (1e40 : ℝ) ≤ 1) := by
  refine ⟨tiny_le c, ?_⟩
  rw [tiny, gainMax, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_one_iff,
      neg_add_nonpos_iff]
  pay []

@[scoped trop_rule] theorem gain :
    Trigger (gainMax c) (c.V ^ (1e40 : ℝ) ≤ gainMax c) := by
  unfold Trigger
  rw [gainMax, Real.rpow_def_of_pos (by pay [] : 0 < c.V)]
  exact Real.exp_le_exp.mpr (by pay [])

end Accounts

end Shield

/-! ## Convenience lemmas -/

open scoped Finance

variable {c : Caps} {I J : Set ℝ} {q p : ℝ → VF} {δ ε : ℝ}

namespace Caps.IsProxy

theorem weaken (hq : c.IsProxy I q δ) (h : δ ≤ ε) :
    c.IsProxy I q ε :=
  ⟨hq.reg, hq.div, hq.bc.weaken h⟩

theorem mono (hq : c.IsProxy I q δ) (h : J ⊆ I) :
    c.IsProxy J q δ :=
  ⟨hq.reg.mono h, fun t ht => hq.div t (h ht), hq.bc.mono h⟩

theorem congr (hq : c.IsProxy I q δ) (h : EqOn p q I) :
    c.IsProxy I p δ :=
  ⟨hq.reg.congr h, fun t ht => (h ht).symm ▸ hq.div t ht, hq.bc.congr h⟩

theorem zero : c.IsProxy I 0 0 where
  reg := CxRPer.zero
  div _ _ := Sol.zero.div
  bc _ _ _ _ := JetBoundAt.zero

theorem indicator_Ico {a b : ℝ} (hq : c.IsProxy (Ico a b) q δ) (hδ : 0 ≤ δ) :
    c.IsProxy univ ((Ico a b).indicator q) δ where
  reg := hq.reg.indicator_Ico
  div t _ := by
    by_cases ht : t ∈ Ico a b
    · rw [indicator_of_mem ht]
      exact hq.div t ht
    · rw [indicator_of_notMem ht]
      exact Sol.zero.div
  bc t _ := by
    by_cases ht : t ∈ Ico a b
    · rw [indicator_of_mem ht]
      exact hq.bc t ht
    · rw [indicator_of_notMem ht]
      exact fun _ _ => JetBoundAt.zero.weaken hδ

theorem sol (hq : c.IsProxy I q δ) {t} (ht : t ∈ I) : Sol (q t) :=
  ⟨(hq.reg.slice t ht).smooth, hq.div t ht⟩

variable [c.Funds]

theorem smul (hq : c.IsProxy I q δ) (z : ℂ) :
    c.IsProxy I (z • q) (‖z‖ * δ) where
  reg := hq.reg.smul_time (BRCOn.const z) (by pay [])
  div t ht := ((hq.sol ht).smul z).div
  bc t ht := (hq.bc t ht).const_smul z

theorem neg (hq : c.IsProxy I q δ) : c.IsProxy I (-q) δ := by
  simpa using hq.smul (-1)

theorem add (hq : c.IsProxy I q δ) (hp : c.IsProxy I p ε) :
    c.IsProxy I (q + p) (δ + ε) where
  reg := hq.reg.add hp.reg (by pay [])
  div t ht := ((hq.sol ht).add (hp.sol ht)).div
  bc t ht := (hq.bc t ht).add (hp.bc t ht)

theorem sub (hq : c.IsProxy I q δ) (hp : c.IsProxy I p ε) :
    c.IsProxy I (q - p) (δ + ε) := by rw [sub_eq_add_neg]; exact hq.add hp.neg

end Caps.IsProxy

namespace Caps.Proxy

variable [c.Funds]

theorem wide (hq : c.Proxy I q) : Shield.Wide c I q :=
  hq.weaken (by pay [])

theorem zero : c.Proxy I 0 := IsProxy.zero.weaken (by pay [])

theorem indicator_Ico {a b : ℝ} (hq : c.Proxy (Ico a b) q) :
    c.Proxy univ ((Ico a b).indicator q) :=
  IsProxy.indicator_Ico hq (by pay [])

end Caps.Proxy

theorem Board.OK.shape {ι : Type} {B : Board ι} (hB : B.OK c) (i : ι) :
    Shield.Shape c (B.port i) (B.rad i) :=
  ⟨hB.h i, hB.rad i, hB.center i⟩

namespace Shield

variable {S : MotionSchedule} {A : Set R3} {e : Env} {u v : VF}

theorem Warehouse.spare {ι : Type} {B : Board ι} {α : ι → ℂ} {x : ι → VF} {m : ℝ}
    (h : Warehouse c A B α x m) (i : ι) : Spare c A (B.port i) (B.rad i) :=
  ⟨h.ok.shape i, h.clear i⟩

namespace SaveLaw

variable {d : Port} {R : ℝ} (h : SaveLaw c S A d R)
  (he : Breeze c S.I e) (hq : Wide c S.I q)
include h he hq

theorem neg (hu : IsPacket R u) :
    saved c S A e q d R (-u) = -saved c S A e q d R u := by
  simpa using h.smul (-1) he hq hu

theorem sub (hu : IsPacket R u) (hv : IsPacket R v) :
    saved c S A e q d R (u - v) = saved c S A e q d R u - saved c S A e q d R v := by
  rw [sub_eq_add_neg, h.add he hq hu hv.neg, h.neg he hq hv, ← sub_eq_add_neg]

theorem zero : saved c S A e q d R 0 = 0 := by
  simpa using h.smul 0 he hq (IsPacket.zero R)

/-- The store preserves packets close to a fixed smooth profile. -/
theorem near {M D} (hu : IsPacket R u) (hv : IsPacket R v)
    (hn : SupLe (u - v) M) (j : Jets 2 D v) :
    SupLe (saved c S A e q d R u - v) (inflation c * M + c.V ^ (-0.1 : ℝ) * D) := by
  have a := (h.saves he hq (hu.sub hv) hn).sup
  rw [h.sub he hq hu hv] at a
  exact a.trans ((h.saves he hq hv (fun x => (j x (mem_univ _)).norm_le)).near j)

end SaveLaw

theorem ProxyLaw.busy [c.Funds] (h : ProxyLaw c) (hb : Busy c S A e u) :
    c.Proxy S.I (c.proxyOf (run c.toRoom S e u)) :=
  (h.weak (hb.plays.reg.cxRPer (by pay []) isCompact_Icc)
    (fun _ ht => (hb.through _ ht).weak)).weaken (by pay [])

variable {E : ℝ}

theorem ProxyLaw.valid [c.Funds] (k : ProxyLaw c) {e J} (he : c.E0 ≤ E) (h : Radiant c E S e J) :
    c.Proxy S.I (c.proxyOf J) :=
  (k.weak h.reg (fun _ ht => (h.through _ ht).weak)).weaken (by pay [he])

open SDK in
theorem ProxyLaw.test_slice (k : ProxyLaw c) {m} {J : ℂ → ℝ → VF} {e : ℂ → Env} {t}
    (h : ∀ z ∈ disk, Radiant c E S (e z) (J z))
    (ht : t ∈ S.I) (hj : TestVF m (fun z => J z t)) :
    TestVF m (fun z => c.proxyOf (J z) t) :=
  k.test (fun z hz => ((h z hz).reg.slice t ht).of_le (by simp))
    (fun z hz => ((h z hz).through t ht).size) hj

end Shield
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
