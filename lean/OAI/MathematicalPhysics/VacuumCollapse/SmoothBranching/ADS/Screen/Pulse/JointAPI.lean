module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Force
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Calculus of high pulse packets

For ADS qpre.

We give
* operations on long staves (using `Channel`, in particular getting radial
  primitives on the whole interval),
* operations on short fields (using `Neck` in the center short region),
* clock rules to handle rolling into the lab (with any ties costing nothing),
* through widths and phase order,
* operations on parcels, including the one-legged variant,
* a splitting lemma: on taking a larger short region, one can retrieve
  each piece explicitly, so also with the original prices and symmetries,
* an import from initial pencil pulses.

See `Joint.Core` for the spaces involved. For example, the splitting is
`Parcel.split_long`, `Parcel.split_close` and the two equations for those.
For closure operations shared with one-legged parcels see `Batch` (use
`Parcel.batch`).

Use `[ParcelTheory]` for these lemmas (the smaller classes under `ParcelAPI`
are implementation details). Pass `hs : S.OK`, `ht : T.OK` in that order,
directly after any parcel hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastAdd

section

open ZoomCalc Wave Wave.Lab Echo
open Echo.Rays (Dir)

/-! ## Shapes and operations -/

section
variable [Zoom]

/-- Zero below X, one above twice X. -/
def rise (X s : K) : K := K.smoothTransition (s / X - 1)

/-- Keep a point if it is far from both ends, with a smooth transition. -/
def BandSpec.keep (T : BandSpec) (X x : K) : K :=
  rise X (T.short .center x) * rise X (T.short .wall x)

/-- Short radius converted to angle. -/
def BandSpec.toAngle (T : BandSpec) (d : Dock) (r : K) : K :=
  match d with
  | .center => angle (r / T.N)
  | .wall => wallAngle - r / T.N

namespace Slip
variable {A : Type} [Sub A] [SMul K A] [Prices A]

def dq (f : Slip A) : Slip A :=
  fun q s n => difZ (fun t => f t s n) q 1

def ds (f : Slip A) : Slip A :=
  fun q s n => difZ (fun t => f q t n) s 1

def rot (i : Fin 3) (f : Slip A) : Slip A :=
  fun q s => kRderiv i (f q s)

open Classical in
/-- Divide by s on a wall piece, assuming vanishing at s zero. -/
def peel (f : Slip A) : Slip A :=
  fun q s n => if s = 0 then f.ds q s n else s⁻¹ • f q s n

end Slip

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Slip.pre (f : Slip A) : Slip A :=
  fun q s n => lop (-21) (fun t => f t s n) q

end

variable [Request] [Design] [Block]

/-- A valve opening slightly before `cutValve`. -/
def earlyValve (w : ℝ) (R : K) : K :=
  K.smoothTransition (10 * ((R - 3) / mon w) - 51)

variable [Loom]

section
variable (S : Stage) (T : BandSpec) {A : Type}

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Rail.pre (f : Rail A) : Rail A :=
  fun q θ x n => lop (-21) (fun t => f t θ x n) q

/-- Spatial multiplier on a short field. -/
structure Brush (d : Dock) (g : K → KS2 → A) : Prop where
  lifts_coord (i : Cart.Index A) :
    LiftsOn (fun z => Cart.coord (g z.1 z.2) i) (T.reach S.w d ×ˢ Set.univ)
  bound : ∃ p, ∀ s ∈ T.reach S.w d, Price (-T.β) s → ∀ n, Price p (g s n)
  wall (hd : d = .wall) (s) (hs : s ∈ T.reach S.w d) (hp : Price (-T.β) s) (n) :
    Hol (Function.uncurry g) (kBall 0 s ×ˢ kBall S.P.p n)
  center (hd : d = .center) (s) (hs : s ∈ T.reach S.w d) (hp : Price (-T.β) s) (n) :
    Hol (fun z => g z.1 (yaw S.Q z.2.1 z.2.2)) (shortBall S.w s ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n)
  far (hd : d = .center) (s) (hs : s ∈ T.reach S.w d) (hp : Price (-T.β) s)
      (hy : High 0 (T.shortY s)) (n) :
    Hol (Function.uncurry g) (shortBall S.P.p s ×ˢ kBall S.P.p n)
  both (hd : d = .center) (n) : Neck.Both T.gap (fun X => g (T.b * X) n)

/-- Either a parcel, or a parcel made up of just one long leg.
In the latter case the actual long profile can be recovered at will
by `follow`. -/
def Batch (o : Option Dir) (f : TField A) : Prop :=
  match o with
  | none => Parcel S T f
  | some σ => ∃ u, Long S T σ u ∧ ∀ θ, Set.EqOn (f θ) (lay S T σ u θ) (sea S.w T.r)

/-- The one-legged case. -/
abbrev Loaf (σ : Dir) (f : TField A) : Prop := Batch S T (some σ) f

open Classical in
/-- Canonical extraction of a long leg. -/
def follow (σ : Dir) (f : TField A) : Rail A :=
  fun q θ x n =>
    if Price (-T.β) q ∧ (∀ d, 1 ≤ T.short d x) then
      S.on f θ (S.G.face σ θ x n + q / T.N) x n
    else 0

open Classical in
/-- The two long pieces in the splitting lemma. -/
def splitLong (c : ℝ) (f : TField A) (σ : Dir) : Rail A :=
  fun q θ x n =>
    if Price (-T.β) q then
      T.keep (mon (-c)) x • S.on f θ (S.G.face σ θ x n + q / T.N) x n
    else 0

open Classical in
/-- The two short pieces in the splitting lemma. -/
def splitClose (c : ℝ) (f : TField A) (d : Dock) : Slip A :=
  fun q s n =>
    if Price (-c) q then
      (1 - rise (mon (-c)) s) • S.on f 0 (S.event d n + q / T.N) (T.toAngle d s) n
    else 0

lemma Parcel.batch {S T} {f : TField A} (hf : Parcel S T f) : Batch S T none f := hf

lemma Long.loaf {S T σ} {f : Rail A} (hf : Long S T σ f) : Loaf S T σ (lay S T σ f) :=
  ⟨_, hf, fun _ _ _ => rfl⟩

lemma Parcel.congr {S T} {f g : TField A} (hf : Parcel S T f)
    (e : ∀ θ, Set.EqOn (f θ) (g θ) (sea S.w T.r)) : Parcel S T g :=
  let ⟨_, _, hu, hv, h⟩ := hf
  ⟨_, _, hu, hv, fun θ => (e θ).symm.trans (h θ)⟩

lemma Batch.congr {S T o} {f g : TField A} (hf : Batch S T o f)
    (e : ∀ θ, Set.EqOn (f θ) (g θ) (sea S.w T.r)) : Batch S T o g := by
  cases o with
  | none => exact Parcel.congr hf e
  | some σ =>
    obtain ⟨_, hu, h⟩ := hf
    exact ⟨_, hu, fun θ => (e θ).symm.trans (h θ)⟩

end

/-- Result of importing a cargo. `g` is a radial cutoff times ρ² times
the field on the closed shell; it's through the halos so we can refer
consistently to all its bands. -/
structure Received (S : Stage) (v : ℝ) (f g : LabTen) : Prop where
  eq (θ p) (hp : p ∈ shell (3/2 * massUnit) 1) :
    g θ p = (rhoAt p ^ 2 * earlyValve S.w (rhoAt p / massUnit)) • f θ p
  price (θ p) (hp : p ∈ shell (3/2 * massUnit) 1) : Price v (g θ p)
  uncut (T : BandSpec) : T.OK → T.lower = false → T.h = pitchExp →
    Parcel S T g
  low (T : BandSpec) : T.OK → T.lower = false →
    Parcel S T (passLP S.ν T.h g)
  gap (T : BandSpec) : T.OK →
    Parcel S T (passLP S.ν T.h g - passLP S.ν T.l g)
  high (T : BandSpec) : T.OK → T.h = pitchExp →
    Parcel S T (g - passLP S.ν T.l g)

/-- Scale part of loosening (when the actual band change is performed
by projection). -/
structure BandSpec.Allows (T U : BandSpec) : Prop where
  freq : T.r ≤ U.r
  neck : T.j ≤ U.j
  buffer : T.β - T.r ≤ U.β - U.r

/-! ## Theory -/

namespace ParcelAPI

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

local macro "∀raw " A:ident R:ident ", " e:term : term =>
  `(∀shape $A, ∀ {$R : Type} [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)

/-! ### Geometry of the charts -/

class Charts : Prop where
  gate_sub_sea {w r} : shell (3/2 * massUnit) 1 ⊆ sea w r
  short_reach {S : Stage} {T : BandSpec} :
    S.OK → T.OK → ∀ d, ∀ x ∈ voyage S.w T.r, T.short d x ∈ T.reach S.w d
  toAngle_mem {S : Stage} {T : BandSpec} :
    S.OK → T.OK → ∀ d, ∀ r ∈ T.reach S.w d, Price (- (s 447 : ℝ)) r →
      T.toAngle d r ∈ voyage S.w T.r
  toAngle_short {S : Stage} {T : BandSpec} :
    S.OK → T.OK → ∀ d, ∀ x ∈ voyage S.w T.r, T.toAngle d (T.short d x) = x
  short_toAngle (T : BandSpec) (d r) : T.short d (T.toAngle d r) = r
  voyage_of_short {S : Stage} {T : BandSpec} :
    S.OK → T.OK → ∀ x ∈ track T.r, 1 ≤ T.short .center x → x ∈ voyage S.w T.r
  through_sea {S : Stage} {T : BandSpec} :
    S.OK → T.OK → ∀ {a}, T.r ≤ a →
    ∀ p ∈ sea S.w T.r, Low (a - S.w) (rhoAt p) →
      kBall a p ⊆ sea S.w T.r
  wide_sea {S : Stage} {T : BandSpec} :
    S.OK → T.OK → ∀ p ∈ sea S.w T.r, Low (s 800) (rhoAt p)
  /-- Face-clock comparison; use at a short-to-long join. -/
  face_center {S : Stage} {T : BandSpec} (hs : S.OK) (ht : T.OK)
      (σ θ x) (hx : x ∈ track T.r) (hn : Price (- (s 447 : ℝ)) (T.short .center x)) (n) :
    Price (s 459) (T.N * (S.G.face σ θ x n - S.G.vertex) - σ.val * T.short .center x)
  face_wall {S : Stage} {T : BandSpec} (hs : S.OK) (ht : T.OK)
      (σ θ x) (hx : x ∈ track T.r) (hn : Price (- (s 447 : ℝ)) (T.short .wall x)) (n) :
    Price (s 459) (T.N * (S.G.face σ θ x n - S.G.face σ θ wallAngle n) +
      σ.val * T.short .wall x)

/-! ### Long-leg calculus -/

class Staves : Prop where
  congr : ∀shape A, ∀ {S T σ} {f g : Rail A},
    Stave S T σ f → S.OK → T.OK →
    (∀ q θ, ∀ x ∈ track T.r, ∀ n, f q θ x n = g q θ x n) →
    Stave S T σ g
  zero : ∀shape A, ∀ {S : Stage} {T : BandSpec} {σ},
    S.OK → T.OK → Stave S T σ (0 : Rail A)
  add : ∀shape A, ∀ {S T σ} {f g : Rail A},
    Stave S T σ f → Stave S T σ g → S.OK → T.OK →
    Stave S T σ (fun q θ x n => f q θ x n + g q θ x n)
  linear : ∀shape A, ∀shape B, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → ∀ L : A →ₗ[K] B,
    Stave S T σ (fun q θ x n => L (f q θ x n))
  smul : ∀shape A, ∀ {S T σ} {f : Rail A} {a : Channel.Field K},
    Stave S T σ f → Channel.Cool S.P σ T.r a → S.OK → T.OK →
    Stave S T σ (fun q θ x n => a θ x n • f q θ x n)
  qsmul : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK →
    Stave S T σ (fun q θ x n => q • f q θ x n)
  angular : ∀raw A R, ∀ {S : Stage} {T : BandSpec} {g : K → KS2 → A} {σ v},
    S.OK → T.OK → Lifts (Function.uncurry g) →
    (∀ n, T.string (fun q => g q n)) →
    (∀ q n, Price v (g q n)) → (∀ q n, Hol (g q) (kBall S.P.p n)) →
    Stave S T σ (fun q _ _ => g q)
  hol : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → ∀ q θ, ∀ x ∈ track T.r, ∀ n,
    Hol f.eval (kBall (T.h-T.r) q ×ˢ kBall 0 θ ×ˢ kBall T.r x ×ˢ kBall (2*S.P.p) n)
  hol_depth : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → ∀ q θ, ∀ x ∈ track T.r, ∀ n,
    Hol f.eval (kBall (T.h-T.r) q ×ˢ kBall 0 θ ×ˢ
      Channel.window x (mon (c 190) * (K.sin x * K.cos x)) ×ˢ kBall (2*S.P.p) n)
  depth_stay {T : BandSpec} (ht : T.OK) :
    ∀ x ∈ track T.r, Channel.window x (mon (c 190) * (K.sin x * K.cos x)) ⊆ track T.r
  cool_rise {S : Stage} {T : BandSpec} (hs : S.OK) (ht : T.OK) (σ d) :
    ∀ {X}, 1 ≤ X → Price (- (s 447 : ℝ)) X →
    Channel.Cool S.P σ T.r (fun _ x _ => rise X (T.short d x))
  cool_rho {S : Stage} {T : BandSpec} (hs : S.OK) (ht : T.OK) (σ) :
    Channel.Cool S.P σ T.r (fun _ x _ => rho x)

class StaveCalculus : Prop where
  dq : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → Stave S T σ f.dq
  dx : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → Stave S T σ f.dx
  phase : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → ∀ v, Stave S T σ (f.dθ v)
  rot : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → ∀ i, Stave S T σ (f.rot i)
  pre : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → Stave S T σ f.pre
  prim : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → ∀ d : Dock,
    Stave S T σ (fun q => Channel.prim d.home (f q))
  price_prim : ∀shape A, ∀ {S T σ} {f : Rail A},
    Stave S T σ f → S.OK → T.OK → ∀ {v} (q θ n),
    (∀ x ∈ track T.r, Price v ((K.sin x * K.cos x) • f q θ x n)) →
    ∀ a ∈ track T.r, ∀ x ∈ track T.r, Price v (Channel.prim a (f q) θ x n)

class LongCalculus : Prop where
  dq : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK → Long S T σ f.dq
  dx : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK → Long S T σ f.dx
  phase : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK → ∀ v, Long S T σ (f.dθ v)
  rot : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK → ∀ i, Long S T σ (f.rot i)
  pre : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK → Long S T σ f.pre
  x_inv : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK → Long S T σ (fun q θ x n => x⁻¹ • f q θ x n)
  depth_inv : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK →
    Long S T σ (fun q θ x n => (depth x)⁻¹ • f q θ x n)
  rho_inv : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK → Long S T σ (fun q θ x n => (rho x)⁻¹ • f q θ x n)
  sin_inv : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK →
    Long S T σ (fun q θ x n => (K.sin x)⁻¹ • f q θ x n)
  cos_inv : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK →
    Long S T σ (fun q θ x n => (K.cos x)⁻¹ • f q θ x n)
  loosen : ∀shape A, ∀ {S T σ} {U : BandSpec} {f : Rail A},
    Long S T σ f → S.OK → T.OK → U.OK → T.Loosen U →
    Long S U σ (fun q => f (mon (U.r - T.r) * q))

/-! ### Short-field calculus -/

class ShortFields : Prop where
  congr : ∀shape A, ∀ {S T d} {f g : Slip A},
    Close S T d f → S.OK → T.OK →
    (∀ q, ∀ r ∈ T.reach S.w d, ∀ n, f q r n = g q r n) → Close S T d g
  zero : ∀shape A, ∀ {S : Stage} {T : BandSpec} {d},
    S.OK → T.OK → Close S T d (0 : Slip A)
  add : ∀shape A, ∀ {S T d} {f g : Slip A},
    Close S T d f → Close S T d g → S.OK → T.OK →
    Close S T d (fun q r n => f q r n + g q r n)
  linear : ∀shape A, ∀shape B, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK → ∀ L : A →ₗ[K] B,
    Close S T d (fun q r n => L (f q r n))
  bilinear : ∀shape A, ∀shape B, ∀shape C, ∀ {S T d} {f : Slip A} {g : K → KS2 → B},
    Close S T d f → Brush S T d g → S.OK → T.OK → ∀ L : A →ₗ[K] B →ₗ[K] C,
    Close S T d (fun q r n => L (f q r n) (g r n))
  qsmul : ∀shape A, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK →
    Close S T d (fun q r n => q • f q r n)
  hol_wall : ∀shape A, ∀ {S T} {f : Slip A},
    Close S T .wall f → S.OK → T.OK → ∀ q, ∀ r ∈ T.reach S.w .wall, ∀ n,
    Hol f.eval (kBall (T.h-T.r) q ×ˢ kBall 0 r ×ˢ kBall S.P.p n)
  hol_center : ∀shape A, ∀ {S T} {f : Slip A},
    Close S T .center f → S.OK → T.OK → ∀ q, ∀ r ∈ T.reach S.w .center, ∀ n,
    Hol (fun z => f z.1 z.2.1 (yaw S.Q z.2.2.1 z.2.2.2))
      (kBall (T.h-T.r) q ×ˢ shortBall S.w r ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n)
  hol_far : ∀shape A, ∀ {S T} {f : Slip A},
    Close S T .center f → S.OK → T.OK →
    ∀ q, ∀ r ∈ T.reach S.w .center, High 0 (T.shortY r) → ∀ n,
    Hol f.eval (kBall (T.h-T.r) q ×ˢ shortBall S.P.p r ×ˢ kBall S.P.p n)
  radius {S : Stage} {T : BandSpec} {d} :
    S.OK → T.OK → Brush S T d (fun r _ => r)
  inv_center {S : Stage} {T : BandSpec} :
    S.OK → T.OK → Brush S T .center (fun r _ => r⁻¹)
  angle {S : Stage} {T : BandSpec} {d} :
    S.OK → T.OK → Brush S T d (fun _ n => n.1)
  cut {S : Stage} {T : BandSpec} {d} :
    S.OK → T.OK → ∀ {X}, 1 ≤ X → Brush S T d (fun r _ => rise X r)

class ShortCalculus : Prop where
  dq : ∀shape A, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK → Close S T d f.dq
  ds : ∀shape A, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK → Close S T d f.ds
  rot : ∀shape A, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK → ∀ i, Close S T d (f.rot i)
  pre : ∀shape A, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK → Close S T d f.pre
  peel : ∀shape A, ∀ {S T} {f : Slip A},
    Close S T .wall f → S.OK → T.OK → (∀ q n, f q 0 n = 0) → Close S T .wall f.peel
  loosen : ∀shape A, ∀ {S T d} {U : BandSpec} {f : Slip A},
    Close S T d f → S.OK → T.OK → U.OK → T.Loosen U →
    Close S U d (fun q r => f (mon (U.r - T.r) * q) (mon (U.r - T.r) * r))

/-! ### Clocks -/

class Clocks : Prop where
  clock_spec (t : K) : IntK (clockTurn t) ∧ |t - K.pi * clockTurn t| ≤ K.pi / 2
  clock_lifts {A B V W : Type} [Reps A V] [Reps B W] {X : Set A}
      {t : A → K} {H : A → K → B} {f : A → B} :
    LiftsOn t X →
    LiftsOn (Function.uncurry H)
      {z | z.1 ∈ X ∧ IntK z.2 ∧ |t z.1 - K.pi * z.2| ≤ K.pi / 2} →
    (∀ x ∈ X, ∀ j, IntK j → |t x - K.pi * j| ≤ K.pi / 2 → f x = H x j) →
    LiftsOn f X
  clock_deck {A : Type} {f : TField A} {U} (hp : PerT f U) (hd : DeckT f U)
      (ν θ : Phase) (t x) (hx : ∀ t, ktx t x ∈ U) {j} (hj : IntK j) :
    stamp ν f θ (ktx t x) =
      stamp ν f (θ + j • (K.pi • ν + Phase.deck)) (ktx (t - K.pi*j) x)
  lay_eq : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK →
    ∀ θ t, ∀ x ∈ voyage S.w T.r, |t - σ.val * x| ≤ 3 → ∀ n,
      S.on (lay S T σ f) θ t x n = f (T.N * (t - S.G.face σ θ x n)) θ x n
  pit_eq : ∀shape A, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK →
    ∀ θ t, ∀ x ∈ voyage S.w T.r, |t - d.home| ≤ 3 → ∀ n,
      S.on (pit S T d f) θ t x n = f (T.N * (t - S.event d n)) (T.short d x) n

/-! ### Parcels -/

class Batches : Prop where
  parcel : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → Parcel S T f
  of_close : ∀shape A, ∀ {S T d} {f : Slip A},
    Close S T d f → S.OK → T.OK → Parcel S T (pit S T d f)
  zero : ∀shape A, ∀ {S : Stage} {T : BandSpec} {o},
    S.OK → T.OK → Batch S T o (0 : TField A)
  add : ∀shape A, ∀ {S T o} {f g : TField A},
    Batch S T o f → Batch S T o g → S.OK → T.OK →
    Batch S T o (fun θ p => f θ p + g θ p)
  linear : ∀shape A, ∀shape B, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → ∀ L : A →ₗ[K] B, Batch S T o (fun θ p => L (f θ p))

class Qualities : Prop where
  per : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → PerT f (sea S.w T.r)
  deck : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → DeckT f (sea S.w T.r)
  lifts : ∀raw A R, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → LiftsOn (Function.uncurry f) (Set.univ ×ˢ sea S.w T.r)
  bound : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∃ v, ∀ θ, ∀ p ∈ sea S.w T.r, Price v (f θ p)
  hol : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ θ, ∀ p ∈ sea S.w T.r,
    ∀ {a}, T.r ≤ a → Low (a-S.w) (rhoAt p) → Hol (Function.uncurry f) (kBall a (θ,p))
  hol_stamp : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ θ, ∀ p ∈ sea S.w T.r,
    ∀ {a}, T.r ≤ a → Low (a-S.w) (rhoAt p) →
      Hol (Function.uncurry (stamp S.ν f)) (kBall a (θ,p))
  band : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ θ t x, ktx t x ∈ sea S.w T.r →
    TimeBand T.lower T.l T.h (fun u => stamp S.ν f θ (ktx u x))
  order : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ p ∈ sea S.w T.r, Phase.Order 2 (fun θ => f θ p)
  neutral : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ θ θ', ∀ p ∈ sea S.w T.r,
    T.N * rhoAt p < 1 → f θ p = f θ' p
  near_yaw : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ θ t, ∀ x ∈ voyage S.w T.r,
    T.short .center x < 1 → ∀ n,
    Hol (fun z => S.on f θ t x (yaw S.Q z.1 z.2)) (kBall S.P.p 0 ×ˢ kBall S.w n)
  near_support : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ θ, ∀ p ∈ sea S.w T.r,
    T.N * rhoAt p < 1 → f θ p ≠ 0 →
    ∃ j, IntK j ∧ Price (-T.β) (T.N * (p 0 - S.G.vertex - K.pi*j))
  both : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ θ t n,
    Neck.Both T.gap (fun X => S.on f θ t (T.toAngle .center (T.b * X)) n)

class Operators : Prop where
  D : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → ∀ i, Batch S T o (Lab.D S.ν i f)
  dPhase : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → ∀ v, Batch S T o (Lab.dPhase v f)
  loosen : ∀shape A, ∀ {S T o} {f : TField A} {U : BandSpec},
    Batch S T o f → S.OK → T.OK → U.OK → T.Loosen U → Batch S U o f
  cut : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK →
    ∀ d {X}, 1 ≤ X → Price (-(s 447 : ℝ)) X →
    Batch S T o (fun θ p => rise X (T.short d (angleAt p)) • f θ p)
  mul_rho : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → Batch S T o (fun θ p => rhoAt p • f θ p)
  mul_rho_inv : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → Batch S T o (fun θ p => (rhoAt p)⁻¹ • f θ p)
  mul_sin : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → Batch S T o (fun θ p => K.sin (angleAt p) • f θ p)
  mul_z : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → Batch S T o (fun θ p => kZ p • f θ p)
  z_div : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o f → S.OK → T.OK → (∀ θ, ∀ p ∈ shell 1 1, f θ p = 0) →
    ∃ g, Batch S T o g ∧ ∀ θ, ∀ p ∈ sea S.w T.r, kZ p • g θ p = f θ p
  of_z : ∀shape A, ∀ {S T o} {f : TField A},
    Batch S T o (fun θ p => kZ p • f θ p) → S.OK → T.OK →
    (∀ θ, ∀ p ∈ shell 1 1, HolAt (f θ) p) → Batch S T o f
  z_inv : ∀shape A, ∀ {S T σ} {f : TField A},
    Loaf S T σ f → S.OK → T.OK → Loaf S T σ (fun θ p => (kZ p)⁻¹ • f θ p)

/-- Products with the slow coefficients use `Linseed`, in particular the
stretch along faces. -/
class Multipliers : Prop where
  linseed : ∀shape A, ∀shape B, ∀shape C, ∀ {S T o} {f : TField A} {m : TField B},
    Batch S T o f → Linseed S m → S.OK → T.OK → ∀ L : A →ₗ[K] B →ₗ[K] C,
    Batch S T o (fun θ p => L (f θ p) (m θ p))

class Project : Prop where
  low : ∀shape A, ∀ {S T} {U : BandSpec} {f : TField A},
    Parcel S T f → S.OK → T.OK → U.OK → T.Allows U →
    (U.lower → T.lower ∧ U.l ≤ T.l) →
    Parcel S U (passLP S.ν U.h f)
  gap : ∀shape A, ∀ {S T} {U : BandSpec} {f : TField A},
    Parcel S T f → S.OK → T.OK → U.OK → T.Allows U →
    Parcel S U (passLP S.ν U.h f - passLP S.ν U.l f)
  high : ∀shape A, ∀ {S T} {U : BandSpec} {f : TField A},
    Parcel S T f → S.OK → T.OK → U.OK → T.Allows U → T.h ≤ U.h →
    Parcel S U (f - passLP S.ν U.l f)

/-! ### Splitting -/

class Decode : Prop where
  follow_lay : ∀shape A, ∀ {S T σ} {f : Rail A},
    Long S T σ f → S.OK → T.OK →
    ∀ q θ, ∀ x ∈ track T.r, ∀ n,
      follow S T σ (lay S T σ f) q θ x n = f q θ x n
  long : ∀shape A, ∀ {S T σ} {f : TField A},
    Loaf S T σ f → S.OK → T.OK → Long S T σ (follow S T σ f)
  recover : ∀shape A, ∀ {S T σ} {f : TField A},
    Loaf S T σ f → S.OK → T.OK →
    ∀ θ, Set.EqOn (lay S T σ (follow S T σ f) θ) (f θ) (sea S.w T.r)
  separate : ∀shape A, ∀ {S T σ} {f : TField A},
    Loaf S T σ f → S.OK → T.OK → ∀ τ : Dir, σ ≠ τ →
    ∀ θ t, ∀ x ∈ voyage S.w T.r, (∀ d, ¬ Price (-T.β) (T.short d x)) → ∀ n,
    Price (-T.β) (T.N * (t - S.G.face τ θ x n)) →
      S.on f θ t x n = 0

class Splitting : Prop where
  split_long : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ {c}, T.β < c → c ≤ s 446 →
    ∀ σ, Long S T σ (splitLong S T c f σ)
  split_close : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ {c}, T.β < c → c ≤ s 446 →
    ∀ d, Close S {T with β := c} d (splitClose S T c f d)
  split_long_eq : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ {c}, T.β < c → c ≤ s 446 →
    ∀ θ, ∀ p ∈ sea S.w T.r,
    lay S T .plus (splitLong S T c f .plus) θ p +
      lay S T .minus (splitLong S T c f .minus) θ p =
    T.keep (mon (-c)) (angleAt p) • f θ p
  split_close_eq : ∀shape A, ∀ {S T} {f : TField A},
    Parcel S T f → S.OK → T.OK → ∀ {c}, T.β < c → c ≤ s 446 →
    ∀ d θ, ∀ p ∈ sea S.w T.r,
    pit S T d (splitClose S T c f d) θ p =
      (1 - rise (mon (-c)) (T.short d (angleAt p))) • f θ p

class Receipt : Prop where
  receives {S : Stage} {v} {f : LabTen} {wag} :
    Cargo S.P S.Q S.w v wag → S.OK → Delivers S.ν S.G S.w f wag →
    DeckT f (shell5 S.w) → PerT f (shell5 S.w) →
    ∃ g, Received S v f g

end ParcelAPI

class ParcelTheory : Prop where
  toCharts : ParcelAPI.Charts
  toStaves : ParcelAPI.Staves
  toStaveCalculus : ParcelAPI.StaveCalculus
  toLongCalculus : ParcelAPI.LongCalculus
  toShortFields : ParcelAPI.ShortFields
  toShortCalculus : ParcelAPI.ShortCalculus
  toClocks : ParcelAPI.Clocks
  toBatches : ParcelAPI.Batches
  toQualities : ParcelAPI.Qualities
  toOperators : ParcelAPI.Operators
  toMultipliers : ParcelAPI.Multipliers
  toProject : ParcelAPI.Project
  toDecode : ParcelAPI.Decode
  toSplitting : ParcelAPI.Splitting
  toReceipt : ParcelAPI.Receipt

namespace ParcelTheory
attribute [instance] toCharts toStaves toStaveCalculus toLongCalculus
  toShortFields toShortCalculus toClocks toBatches toQualities toOperators
  toMultipliers toProject toDecode toSplitting toReceipt
end ParcelTheory

/-! ## API -/

export ParcelAPI.Charts (gate_sub_sea short_reach toAngle_mem toAngle_short short_toAngle
  voyage_of_short through_sea wide_sea face_center face_wall)

export ParcelAPI.Staves (depth_stay cool_rise cool_rho)
export ParcelAPI.Clocks (clock_spec clock_lifts clock_deck)

namespace Stave
export ParcelAPI.Staves (congr zero add linear smul qsmul angular hol hol_depth)
export ParcelAPI.StaveCalculus (dq dx phase rot pre prim price_prim)
end Stave

namespace Long
export ParcelAPI.LongCalculus (dq dx phase rot pre x_inv depth_inv rho_inv sin_inv cos_inv loosen)
export ParcelAPI.Clocks (lay_eq)
export ParcelAPI.Decode (follow_lay)
end Long

namespace Close
export ParcelAPI.ShortFields (congr zero add linear bilinear qsmul hol_wall hol_center hol_far)
export ParcelAPI.ShortCalculus (dq ds rot pre peel loosen)
export ParcelAPI.Clocks (pit_eq)
end Close

namespace Brush
export ParcelAPI.ShortFields (radius inv_center angle cut)
end Brush

namespace Parcel
export ParcelAPI.Qualities (per deck lifts bound hol hol_stamp band order
  neutral near_yaw near_support both)
export ParcelAPI.Batches (of_close)
export ParcelAPI.Project (low gap high)
export ParcelAPI.Splitting (split_long split_close split_long_eq split_close_eq)
end Parcel

namespace Batch
export ParcelAPI.Batches (parcel zero add linear)
export ParcelAPI.Operators (D dPhase loosen cut mul_rho mul_rho_inv mul_sin mul_z z_div of_z)
export ParcelAPI.Multipliers (linseed)
export ParcelAPI.Operators (z_inv)
export ParcelAPI.Decode (long recover separate)
end Batch

namespace Loaf
export ParcelAPI.Operators (z_inv)
export ParcelAPI.Decode (long recover separate)
end Loaf

namespace Cargo
export ParcelAPI.Receipt (receives)
end Cargo

/-! ## Linearity -/

variable {S : Stage} {T : BandSpec} {σ : Dir} {d : Dock} {o : Option Dir}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

namespace Long
variable [ParcelAPI.Staves] {f g : Rail A}

lemma congr (hf : Long S T σ f) (hs : S.OK) (ht : T.OK)
    (he : ∀ q θ, ∀ x ∈ track T.r, ∀ n, f q θ x n = g q θ x n) : Long S T σ g where
  toStave := hf.toStave.congr hs ht he
  support q θ x hx n hh := hf.support q θ x hx n (he q θ x hx n ▸ hh)

lemma zero (hs : S.OK) (ht : T.OK) : Long S T σ (0 : Rail A) :=
  ⟨.zero hs ht, fun _ _ _ _ _ hh => (hh rfl).elim⟩

lemma add (hf : Long S T σ f) (hg : Long S T σ g) (hs : S.OK) (ht : T.OK) :
    Long S T σ (fun q θ x n => f q θ x n + g q θ x n) where
  toStave := hf.toStave.add hg.toStave hs ht
  support q θ x hx n hh := by
    by_cases h : f q θ x n = 0
    · apply hg.support q θ x hx n
      simpa only [h, zero_add] using hh
    exact hf.support q θ x hx n h

lemma linear (hf : Long S T σ f) (hs : S.OK) (ht : T.OK) (L : A →ₗ[K] B) :
    Long S T σ (fun q θ x n => L (f q θ x n)) where
  toStave := hf.toStave.linear hs ht L
  support q θ x hx n hh := hf.support q θ x hx n (fun h => hh (h ▸ map_zero L))

lemma smul (hf : Long S T σ f) {a : Channel.Field K} (ha : Channel.Cool S.P σ T.r a)
    (hs : S.OK) (ht : T.OK) : Long S T σ (fun q θ x n => a θ x n • f q θ x n) where
  toStave := hf.toStave.smul ha hs ht
  support q θ x hx n hh := hf.support q θ x hx n (fun h => hh (by rw [h, smul_zero]))

lemma qsmul (hf : Long S T σ f) (hs : S.OK) (ht : T.OK) :
    Long S T σ (fun q θ x n => q • f q θ x n) where
  toStave := hf.toStave.qsmul hs ht
  support q θ x hx n hh := hf.support q θ x hx n (fun h => hh (by rw [h, smul_zero]))

end Long

/- Derive the linear-operation boilerplate in each of our curried arities.
All identifiers local, using the above names for parameters. -/

set_option hygiene false in
local macro "derive_linear " n:ident Ctx:ident P:term:max
    F:ident " (" x:ident* ")" : command =>
  `(namespace $n
    variable [$Ctx] {f g : $F A}

    lemma neg (hf : $P f) (hs : S.OK) (ht : T.OK) : $P (fun $x* => -(f $x*)) :=
      hf.linear hs ht (-LinearMap.id)
    lemma sub (hf : $P f) (hg : $P g) (hs : S.OK) (ht : T.OK) :
        $P (fun $x* => f $x* - g $x*) := by
      simp only [sub_eq_add_neg]
      exact hf.add (hg.neg hs ht) hs ht
    lemma const_smul (hf : $P f) (hs : S.OK) (ht : T.OK) (a : K) :
        $P (fun $x* => a • f $x*) :=
      hf.linear hs ht (LinearMap.lsmul K A a)
    lemma smul_const {f : $F K} (hf : $P f) (hs : S.OK) (ht : T.OK) (a : A) :
        $P (fun $x* => f $x* • a) :=
      hf.linear hs ht (LinearMap.toSpanSingleton K A a)

    lemma coord (hf : $P f) (hs : S.OK) (ht : T.OK) (i) :
        $P (fun $x* => Cart.coord (f $x*) i) :=
      hf.linear hs ht ((LinearMap.proj i).comp Cart.coord.toLinearMap)

    lemma sum {ι : Type} {I : Finset ι} {f : ι → $F A} (hs : S.OK) (ht : T.OK)
        (h : ∀ i ∈ I, $P (f i)) : $P (fun $x* => ∑ i ∈ I, f i $x*) := by
      classical
      induction I using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact zero hs ht
      | @insert i I hi ih =>
        simp only [Finset.sum_insert hi]
        exact (h i (Finset.mem_insert_self ..)).add
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hs ht
    lemma of_coord (hs : S.OK) (ht : T.OK) (h : ∀ i, $P (fun $x* => Cart.coord (f $x*) i)) :
        $P f := by
      let := Fintype.ofFinite (Cart.Index A)
      simpa only [Cart.sum_coord] using
        sum hs ht (I := Finset.univ) (fun i _ => (h i).smul_const hs ht (Cart.unit i))

    lemma pair {g : $F B} (hf : $P f) (hg : $P g) (hs : S.OK) (ht : T.OK) :
        $P (fun $x* => (f $x*, g $x*)) := by
      refine of_coord hs ht ?_
      rintro (i | i)
      · exact hf.coord hs ht i
      · exact hg.coord hs ht i

    variable {ι κ : Type} [Finite ι] [Finite κ]
    variable {D : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    variable [∀ i, Prices (D i)] [∀ i, Arcs (D i)] [∀ i, Cart (D i)]

    lemma pi {g : $F (∀ i, D i)} (hs : S.OK) (ht : T.OK)
        (h : ∀ i, $P (fun $x* => g $x* i)) :
        $P g :=
      of_coord hs ht fun i => (h i.1).coord hs ht i.2
    lemma apply {g : $F (∀ i, D i)} (hg : $P g) (hs : S.OK) (ht : T.OK) (i) :
        $P (fun $x* => g $x* i) :=
      of_coord hs ht fun j => hg.coord hs ht ⟨i,j⟩
    lemma matrix {g : $F (Matrix ι κ A)} (hs : S.OK) (ht : T.OK)
        (h : ∀ i j, $P (fun $x* => g $x* i j)) :
        $P g :=
      of_coord hs ht fun i => (h i.1 i.2.1).coord hs ht i.2.2
    lemma entry {g : $F (Matrix ι κ A)} (hg : $P g) (hs : S.OK) (ht : T.OK) (i j) :
        $P (fun $x* => g $x* i j) :=
      of_coord hs ht fun k => hg.coord hs ht ⟨i,j,k⟩

    end $n)

derive_linear Stave ParcelAPI.Staves (Stave S T σ) Rail (q θ x n)
derive_linear Long ParcelAPI.Staves (Long S T σ) Rail (q θ x n)
derive_linear Close ParcelAPI.ShortFields (Close S T d) Slip (q r n)
derive_linear Batch ParcelAPI.Batches (Batch S T o) TField (θ p)

lemma Stave.bilinear [ParcelAPI.Staves] {f : Rail A} {g : Channel.Field B}
    (hf : Stave S T σ f) (hg : Channel.Cool S.P σ T.r g) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Stave S T σ (fun q θ x n => L (f q θ x n) (g θ x n)) := by
  let := Fintype.ofFinite (Cart.Index B)
  refine (Stave.sum (I := Finset.univ) hs ht fun i _ =>
    (hf.linear hs ht (L.flip (Cart.unit i))).smul (hg.coord i) hs ht).congr hs ht ?_
  intro q θ x _ n
  simpa only [map_sum,map_smul,LinearMap.flip_apply] using
    congrArg (L (f q θ x n)) (Cart.sum_coord (g θ x n))

lemma Long.bilinear [ParcelAPI.Staves] {f : Rail A} {g : Channel.Field B}
    (hf : Long S T σ f) (hg : Channel.Cool S.P σ T.r g) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Long S T σ (fun q θ x n => L (f q θ x n) (g θ x n)) where
  toStave := hf.toStave.bilinear hg hs ht L
  support q θ x hx n hh := hf.support q θ x hx n (fun h => hh (by rw [h,map_zero]; rfl))

lemma Close.smul [ParcelAPI.ShortFields] {f : Slip A} {a : K → KS2 → K}
    (hf : Close S T d f) (ha : Brush S T d a) (hs : S.OK) (ht : T.OK) :
    Close S T d (fun q r n => a r n • f q r n) :=
  hf.bilinear ha hs ht (LinearMap.lsmul K A).flip

lemma Batch.smul [ParcelAPI.Multipliers] {f : TField A} {m : TField K}
    (hf : Batch S T o f) (hm : Linseed S m) (hs : S.OK) (ht : T.OK) :
    Batch S T o (fun θ p => m θ p • f θ p) :=
  hf.linseed hm hs ht (LinearMap.lsmul K A).flip

lemma Long.parcel [ParcelAPI.Batches] {f : Rail A}
    (hf : Long S T σ f) (hs : S.OK) (ht : T.OK) : Parcel S T (lay S T σ f) :=
  hf.loaf.parcel hs ht

lemma Close.parcel [ParcelAPI.Batches] {f : Slip A}
    (hf : Close S T d f) (hs : S.OK) (ht : T.OK) : Parcel S T (pit S T d f) :=
  Parcel.of_close hf hs ht

/-! ## Lifts and primitives -/

omit [Loom] in
lemma BandSpec.OK.pre_lt (ht : T.OK) : -21 < T.l - T.r := by linarith [ht.narrow]

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

namespace Stave
variable {f : Rail A}

lemma lifts (hf : Stave S T σ f) :
    LiftsOn f.eval (Set.univ ×ˢ Channel.belt (track T.r)) :=
  LiftsOn.coord_iff.mpr hf.lifts_coord

lemma lifts_q (hf : Stave S T σ f) (θ x) (hx : x ∈ track T.r) (n) :
    Lifts (fun q => f q θ x n) :=
  hf.lifts.comp (.pair .id (.const (θ,x,n))) fun _ _ => ⟨trivial,hx⟩

include R in
lemma dq_pre [TimeTheory] (hf : Stave S T σ f) (ht : T.OK) (hg : T.lower)
    (q θ x) (hx : x ∈ track T.r) (n) :
    f.pre.dq q θ x n = f q θ x n :=
  (((hf.string θ x hx n).band.gap hg).primitive (hf.lifts_q θ x hx n) ht.pre_lt q).difZ

end Stave

namespace Close
variable {f : Slip A}

lemma lifts (hf : Close S T d f) :
    LiftsOn f.eval (Set.univ ×ˢ T.reach S.w d ×ˢ Set.univ) :=
  LiftsOn.coord_iff.mpr hf.lifts_coord

lemma lifts_q (hf : Close S T d f) (r) (hr : r ∈ T.reach S.w d) (n) :
    Lifts (fun q => f q r n) :=
  hf.lifts.comp (.pair .id (.const (r,n))) fun _ _ => ⟨trivial,hr,trivial⟩

include R in
lemma dq_pre [TimeTheory] (hf : Close S T d f) (ht : T.OK) (hg : T.lower)
    (q r) (hr : r ∈ T.reach S.w d) (n) :
    f.pre.dq q r n = f q r n :=
  (((hf.string r hr n).band.gap hg).primitive (hf.lifts_q r hr n) ht.pre_lt q).difZ

end Close

lemma Brush.lifts {f : K → KS2 → A} (hf : Brush S T d f) :
    LiftsOn (Function.uncurry f) (T.reach S.w d ×ˢ Set.univ) :=
  LiftsOn.coord_iff.mpr hf.lifts_coord

end

end

open scoped KArith
open ZoomCalc Wave Wave.Lab Echo
open Echo.Rays (Dir)

/-! ## Cutoffs -/

section
variable [Zoom] {X r : K}

lemma rise_zero (hX : 0 < X) (h : r ≤ X) : rise X r = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hX).mpr h))

lemma rise_one (hX : 0 < X) (h : 2 * X ≤ r) : rise X r = 1 :=
  K.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr (by
    rw [one_add_one_eq_two]; exact (le_div_iff₀ hX).mpr h))

lemma rise_price (X r : K) : Price 0 (rise X r) :=
  Price.of_le .one (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)

namespace BandSpec

lemma keep_price (T : BandSpec) (X x : K) : Price 0 (T.keep X x) := by
  unfold keep
  simpa only [zero_add] using (rise_price X _).mul (rise_price X _)

lemma keep_ne {T : BandSpec} {x : K} (hX : 0 < X) (h : T.keep X x ≠ 0) (d) :
    X < T.short d x := by
  by_contra! hn
  apply h
  cases d <;> simp only [keep, rise_zero hX hn, mul_zero, zero_mul]

end BandSpec
end

variable [Request] [Design] [Block] [Loom]
variable {S : Stage} {T : BandSpec} {σ : Dir}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma Stave.keep [ParcelAPI.Staves] {f : Rail A} (hf : Stave S T σ f)
    (hs : S.OK) (ht : T.OK) {X} (hX : 1 ≤ X) (hp : Price (-(s 447 : ℝ)) X) :
    Long S T σ (fun q θ x n => T.keep X x • f q θ x n) where
  toStave := by
    simp only [BandSpec.keep, mul_smul]
    exact (hf.smul (cool_rise hs ht σ _ hX hp) hs ht).smul (cool_rise hs ht σ _ hX hp) hs ht
  support q θ x _ n hh d :=
    hX.trans (T.keep_ne (zero_lt_one.trans_le hX) (fun h => hh (by rw [h, zero_smul])) d).le

/-! ## Continuation through the halos -/

omit [Loom] in
lemma BandSpec.OK.radius_le (ht : T.OK) : T.r ≤ s 800 := by
  have hp := ht.top
  unfold pitchExp at hp
  zprice [hp,ht.narrow,ht.span]

namespace Parcel
variable [ParcelAPI.Charts] [ParcelAPI.Qualities] {f : TField A}

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma regular (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) {a : ℝ}
    (ha : S.w + (s 800 : ℝ) ≤ a) :
    RegularZ a (Function.uncurry f) (Set.univ ×ˢ sea S.w T.r) := by
  have i : T.r ≤ a := ht.radius_le.trans ((le_add_of_nonneg_left hs.good.w0).trans ha)
  have j p hp : Low (a-S.w) (rhoAt p) :=
    (wide_sea hs ht p hp).mono (le_sub_iff_add_le'.mpr ha)
  refine ⟨(hf.lifts hs ht).mono ?_, fun z hz => hf.hol hs ht _ _ hz.2 i (j _ hz.2)⟩
  rintro z ⟨y,hy,hz⟩
  exact ⟨trivial, through_sea hs ht i _ hy.2 (j _ hy.2) (mem_kBall_prod.mp hz).2⟩

lemma smooth (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) : SmoothT f (sea S.w T.r) :=
  ⟨hf.per hs ht, _, hf.regular hs ht le_rfl⟩

end

end Parcel

omit [Loom] in
/-- Continuing a price bound across the halos. -/
lemma sea_price [KmanTheory] {f : KV 4 → A} {w r v : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hl : ∀ p, krad (space p) = 3/2 * massUnit → Hol f (kBall (w + s 800) p))
    (hu : ∀ p, krad (space p) = 1 → Hol f (kBall r p))
    (hf : ∀ p ∈ shell (3/2 * massUnit) 1, Price v (f p)) :
    ∀ p ∈ sea w r, Price v (f p) := by
  intro p hp
  let n := dirAt p
  let ray (x : K) := ktx (p 0) ((x/2) • n.val)
  have ray_id : ray (rhoAt p) = p := by
    simpa only [pt, angleAt, rho_angle] using pt_at p
  have radius (x : K) (hx : 0 ≤ x) : krad (space (ray x)) = x/2 := by
    have : space (ray x) = (x/2) • n.val := ksp_ktx _ _
    rw [this, krad_smul, n.krad_val, mul_one, abs_of_nonneg (show 0 ≤ x/2 by karith [hx])]
  have ray_hol {a : ℝ} {y} (h : Hol f (kBall a (ray y))) :
      Hol (f ∘ ray) (kBall a y) := by
    refine h.comp (fun _ hh _ => (Arc.const _).ktx (Arc.smul ?_ (Arc.const _))) ?_
    · simpa only [div_eq_mul_inv] using hh.mul (Arc.const (2:K)⁻¹)
    intro z hz
    change High a (z-y) at hz
    change High a (ktx (p 0) ((z/2) • n.val) - ktx (p 0) ((y/2) • n.val))
    rw [← ktx_sub, sub_self, ← sub_smul, ← sub_div]
    exact High.ktx .zero (by zprice [hz,exactPrice_ksph_val n])
  have apos : 0 ≤ massUnit * 3 := by zprice +sign []
  have borde := ribbon_border (a := massUnit*3) (b := 2) (p := w+s 800) (q := r)
    (by zprice +sign []) (by zprice [hw,hr])
  rw [← ray_id]
  refine borde.price (f := f ∘ ray)
    (ray_hol (hl _ (by rw [radius _ apos]; karith)))
    (ray_hol (hu _ (by rw [radius _ (by karith)]; karith)))
    ?_ (rhoAt p) (mem_sea.mp hp)
  rintro x ⟨hx,hx'⟩
  apply hf
  change krad (space (ray x)) ∈ Set.Icc (3/2 * massUnit) 1
  rw [radius _ (apos.trans hx)]
  exact ⟨by karith [hx],by karith [hx']⟩

namespace Parcel
variable [ParcelAPI.Charts] [ParcelAPI.Qualities] {f : TField A}

omit [ParcelAPI.Charts] in
lemma hol_space (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    (θ p) (hp : p ∈ sea S.w T.r) {a} (ha : T.r ≤ a) (hr : Low (a-S.w) (rhoAt p)) :
    Hol (f θ) (kBall a p) :=
  (hf.hol hs ht θ p hp ha hr).comp ((Hol.const θ).pair Hol.id)
    (fun _ h => mem_kBall_prod.mpr ⟨mem_kBall,h⟩)

lemma price [KmanTheory] (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    (θ) {v : ℝ} (h : ∀ p ∈ shell (3/2 * massUnit) 1, Price v (f θ p)) :
    ∀ p ∈ sea S.w T.r, Price v (f θ p) := by
  have gate_le : 3/2 * massUnit ≤ 1 := by zprice +sign []
  refine sea_price hs.good.w0 (by zprice [ht.high]) ?_ ?_ h
  · intro p hp
    exact hf.hol_space hs ht θ p (gate_sub_sea ⟨hp.ge,hp.trans_le gate_le⟩)
      (by zprice [hs.good.w0,ht.radius_le]) (by rw [rhoAt,hp]; zprice [])
  · intro p hp
    exact hf.hol_space hs ht θ p (gate_sub_sea ⟨gate_le.trans hp.ge,hp.le⟩) le_rfl
      (by rw [rhoAt,hp]; zprice [hs.good.width.2,ht.high])

end Parcel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
