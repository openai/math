module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Fan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFSideband
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Speed

/-!
# Normal coordinates in low sidebands

Shared analysis for both the shift argument (`|k| ≥ 2`) and the
pose argument (`|k| ≤ 1`) in proving stability of the primary
(ADS hstable). This module gives the contracts.

* In each sideband and parity there are two ground columns per
  carrier. For odd latitude parity these are the spin columns.
  We construct them on the *actual* normalized axial profiles,
  holding the profiles fixed (in oscillator coordinates) even as
  frequencies shift.
* After removing these columns and a few more local constraints, one
  has negativity on all Thin tests, with a haze-scale gap (taking into
  account the majority/minority weight).
* We also give spin estimates to higher accuracy for `k = 0, ±1`,
  and detuning formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack WGeo Mem Fan
open scoped ComplexConjugate

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

namespace Pale

/-! ## Ground columns -/

def key (i : Side) (j : Fin 2) : Sideband.Key := ⟨Fan.line i, j⟩

/-- Profile-to-radiation map, normalized. -/
def ray (i : Side) (k : K) (b : Bool) (u : Y → KC) : Rad :=
  plume⁻¹ • wrap i k b ((key i 0).env u (g i k))

/-- Actual ground profile, normalized. -/
def seed (i : Side) : Y → KC :=
  Classical.epsilon fun u =>
    Band 0 u ∧ ray i 0 true u = (knorm2 (X i))⁻¹ • X i

variable [Rotor]

def liftPair (k : K) (b : Bool) (x y : Side → Y → KC) : pins.V :=
  recv k b (fun i => ray i k b (x i)) (fun i => ray i (-k) b (y i))

/-- Radial column. -/
def R (k : K) (b : Bool) (i : Side) : pins.V :=
  let v := Pi.single i ((K.sqrt 2)⁻¹ • seed i)
  liftPair k b v v

/-- Phase column (not divided by a frequency step). -/
def P (k : K) (b : Bool) (i : Side) : pins.V :=
  J (R k b i)

/-! ## Transverse tests -/

def other (i : Side) : Side := (i.1, !i.2)

def mass (i : Side) : K := Prime.pose.energy i

def heat (k : K) (b : Bool) (v : pins.V) : K :=
  ∑ i, mass (other i) * ((knorm2 (emit k b v i))^2 + (knorm2 (echo k b v i))^2)

/-- Orthogonal to the grounds. -/
def Trans (k : K) (b : Bool) (v : pins.V) : Prop :=
  ∀ i : Side, (R k b i).ip v = 0 ∧ (P k b i).ip v = 0

/-- Extra codimension per chamber for the negative slice. -/
def holes (k : K) : ℕ := if k = 0 then 2 else if |k| = 1 then 1 else 0

/-! ## Detuning -/

variable [Through]

/-- A transverse approximation with odd leading profile on both slots
(adapted to vertical motions). -/
def Dipole (k : K) (v : pins.V) : Prop :=
  ∃ x y : Side → Y → KC, v = liftPair k false x y ∧ ∀ i,
    Sideband.Fit (x i) ∧ Sideband.Fit (y i) ∧
    Price 0.9 (x i ∘ yflip + x i) ∧ Price 0.9 (y i ∘ yflip + y i)

/-! ## Spin estimates -/

/-- Odd sector: spin columns decouple to leading order. -/
structure Spin (L k : K) : Prop where
  rr (i j : Side) : Price 0.9 ((R k false i).ip (H L k false (R k false j)))
  pp (i j : Side) : Price (4*(1-a₀)) ((P k false i).ip (H L k false (P k false j)))
  rp : ∃ w : Side → K, (∀ i, w i - drift i / Pose.beta i ≲ₖ[haze] mass (other i)) ∧
    ∀ i j, Price (2*(1-a₀)+0.9) ((R k false i).ip (H L k false (P k false j)) -
      ((if i = j then plank * k * w i else 0 : K) : KC))
  cross (i : Side) (x : pins.V) (hx : Thin x) (tx : Trans k false x) (px : Price 0 x) :
    Price 0.9 ((R k false i).ip (H L k false x)) ∧
    Price (2*(1-a₀)) ((P k false i).ip (H L k false x))
  dipole (i : Side) (x : pins.V) (hx : Dipole k x) :
    Price 0.9 ((R k false i).ip x) ∧ Price 0.9 ((P k false i).ip x) ∧
    Price 0.9 ((R k false i).ip (H L k false x)) ∧
    Price (2*(1-a₀)+0.9) ((P k false i).ip (H L k false x))

/-! ## Horizontal estimates -/

/-- The even sector, first harmonic. Two columns in each carrier, representing
the two circular directions from density/frequency changes. The positive
choice (`s=true`) has velocity content; the other changes frequency only
(no energy density variation to leading order). -/
def aim (i : Side) (s : Bool) : pins.V :=
  (plume / (2 * K.sqrt (Pose.f i))) •
    (shade s • R 1 true i + (2 * g i 0 / plank) • P 1 true i)

/-- Signature on the aiming columns. -/
def icon (i j : Side) (s t : Bool) : K :=
  if i = j ∧ s = t then shade s * Pose.beta i else 0

/-- Hessian entry with the speed and curvature removed. -/
def resid (w κ : Side → K) (i j : Side) (s t : Bool) : KC :=
  plank⁻¹ • (aim i s).ip (H 0 1 true (aim j t)) -
    (icon i j s t * w i + (if i = j then κ i else 0) : K)

structure Bend (w κ : Side → K) : Prop where
  speed (i : Side) : w i - drift i / Pose.beta i ≲ₖ[haze] mass (other i)
  pos (i : Side) : 0 < κ i
  scale (i : Side) : κ i ≐ₖ[haze] mass (other i)
  pair (i j : Side) (s t : Bool) (h : i ≠ other j ∨ s = false ∨ t = false) :
    (resid w κ i j s t).abs ≲ₖ[haze] K.sqrt (mass i * mass j)
  tiny (i j : Side) (s t : Bool) (h : i ≠ other j) (h' : s = false ∨ t = false) :
    Price 0.9 (resid w κ i j s t)

/-- Supported in a single chamber in the first even harmonic. -/
def Here1 (x : pins.V) (i : Chamber) : Prop :=
  ∀ j : Side, j.1 ≠ i → emit 1 true x j = 0 ∧ echo 1 true x j = 0

/-! ## Fixed-packet direct shifts -/

def sampleRay (i : Side) (u : Y → KC) (w : K) : Rad :=
  plume • ray i w true u

def pairError (i j : Side) (u v : Y → KC) (w : K) : KC :=
  kip2 (sampleRay i u w) (afOrder 0 (sampleRay i v w) (X j) (X j)) -
    (mass j * delay i j * (g i w / Pose.beta i)) • kip2 u v

def potError (U : KS2 → K) (i : Side) (u v : Y → KC) (w : K) : KC :=
  kip2 (sampleRay i u w) (mADens (fun n => U n) (sampleRay i v w)) -
    (U (KS2.longitude 0 0) * (g i w / Pose.beta i)) • kip2 u v

structure SmallDiff (F : K → KC) : Prop where
  center : Price 0.9 (F 0)
  first : Price 0.9 (plank⁻¹ • (F 1 - F 0))
  second : Price 0.9 ((plank^2)⁻¹ • ((F 1 - F 0) - (F 0 - F (-1))))

/-! ## Interface -/

class Theory : Prop where
  tame (i : Side) : LowTame (seed i)
  norm_seed (i : Side) : knorm2 (seed i) = 1
  even (i : Side) : Price 0.9 (seed i ∘ yflip - seed i)
  ray_seed (i : Side) : ray i 0 true (seed i) = (knorm2 (X i))⁻¹ • X i
  fit_ray (i : Side) {k : K} (hk : GoodK k) (b : Bool)
      {u : Y → KC} (hu : Band 0 u) :
    Fan.Fit 0 i k b (ray i k b u)
  kip2_ray (i : Side) {k : K} (hk : GoodK k) (b : Bool)
      {u v : Y → KC} (hu : Band 0 u) (hv : Band 0 v) :
    kip2 (ray i k b u) (ray i k b v) = kip2 u v
  rays {k : K} (hk : GoodK k) (b : Bool) (v : pins.V) (hv : Thin v) :
    ∃ x y, (∀ i, Band 0 (x i)) ∧ (∀ i, Band 0 (y i)) ∧ liftPair k b x y = v
  lift_law {k : K} (hk : GoodK k) (b : Bool) {x y : Side → Y → KC}
      (hx : ∀ i, Band 0 (x i)) (hy : ∀ i, Band 0 (y i)) :
    let v := liftPair k b x y
    Thin v ∧ emit k b v = (fun i => ray i k b (x i)) ∧
      echo k b v = (fun i => ray i (-k) b (y i)) ∧
      J v = liftPair k b x (-y) ∧ sharp v = liftPair (-k) b y x ∧
      ∀ x' y', (∀ i, Band 0 (x' i)) → (∀ i, Band 0 (y' i)) →
        v.ip (liftPair k b x' y') =
          ∑ i, (kip2 (x i) (x' i) + kip2 (y' i) (y i))
  thin_R {k : K} (hk : GoodK k) (b : Bool) (i : Side) : Thin (R k b i)
  thin_P {k : K} (hk : GoodK k) (b : Bool) (i : Side) : Thin (P k b i)
  ip_R {k : K} (hk : GoodK k) (b : Bool) (i j : Side) :
    (R k b i).ip (R k b j) = if i = j then 1 else 0
  ip_P {k : K} (hk : GoodK k) (b : Bool) (i j : Side) :
    (P k b i).ip (P k b j) = if i = j then 1 else 0
  ip_R_P {k : K} (hk : GoodK k) (b : Bool) (i j : Side) : (R k b i).ip (P k b j) = 0
  J_P {k : K} (hk : GoodK k) (b : Bool) (i : Side) : J (P k b i) = R k b i
  sharp_R {k : K} (hk : GoodK k) (b : Bool) (i : Side) : sharp (R k b i) = R (-k) b i
  sharp_P {k : K} (hk : GoodK k) (b : Bool) (i : Side) : sharp (P k b i) = -P (-k) b i
  heat_law {k : K} (hk : GoodK k) (b : Bool) (v : pins.V) :
    0 ≤ heat k b v ∧ v.size^2 ≐ₖ[thin] heat k b v
  spin {L k : K} (hL : Price 0 L) (hk : GoodK k) (hs : |k| ≤ 1) :
    Spin L k
  aim_icon (i j : Side) (s t : Bool) :
    (aim i s).ip (J (aim j t)) = icon i j s t
  aim_bend : ∃ w κ : Side → K, Bend w κ
  aim_trans (i : Side) (s : Bool) (x : pins.V) (hx : Thin x) (tx : Trans 1 true x) :
    ((aim i s).ip (H 0 1 true x)).abs ^ 2 ≲ₖ[haze] plank * mass (other i) * heat 1 true x
  aim_price {L : K} (hL : Price 0 L) (i : Side) (s : Bool) :
    (∀ j t, Price 0 (plank⁻¹ • (aim i s).ip (H L 1 true (aim j t)))) ∧
    ∀ x : pins.V, Thin x → Trans 1 true x → Price 0 x →
      Price 0 (plume⁻¹ • (aim i s).ip (H L 1 true x))
  straddle (i j : Side) (h : i.1 ≠ j.1) :
    Price 0.9 (plank⁻¹ • (aim i true).ip (H 0 1 true (aim j true)) -
      (2 * K.sqrt (mass i * mass j)) • Sideband.delay plume 1 (key j 0) (key i 0))
  straddle_trans (i j : Chamber) (h : i ≠ j)
      (x : pins.V) (hx : Thin x) (px : Price 0 x) (ix : Here1 x j) (tx : Trans 1 true x) :
    (∀ l : Side, l.1 = i → ∀ s, Price 0.9 (plume⁻¹ • (aim l s).ip (H 0 1 true x))) ∧
      ∀ y : pins.V, Thin y → Price 0 y → Here1 y i → Price 0.9 (y.ip (H 0 1 true x))
  sample (i : Side) {u v : Y → KC} (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    SmallDiff (potError 1 i u v) ∧ SmallDiff (potError (Fan.pot 0) i u v) ∧
    ∀ j : Side, i.1 ≠ j.1 → SmallDiff (pairError i j u v)
  /-- After a few extra linear constraints the transverse Hessian is negative.
  At `k = 0` we can have the constraints invariant as a family. -/
  confine {k : K} (hk : GoodK k) (b : Bool) :
    ∃ rows : Chamber × Fin (holes k) → pins.V,
      (∀ i, Thin (rows i)) ∧
      (k = 0 → ∀ v : pins.V, (∀ i, (rows i).ip v = 0) → ∀ i, (rows i).ip (sharp v) = 0) ∧
      ∀ (L : K), Price 0 L → ∀ x : pins.V, Thin x → Trans k b x →
        (∀ i, (rows i).ip x = 0) →
        (x.ip (H L k b x)).re ≤ 0 ∧ heat k b x ≲ₖ[haze] (x.ip (H L k b x)).re

end Pale

/-- Stability in the shifted angular bands. -/
class ShiftTheory [Rotor] [Through] : Prop where
  stable {L u k : K}
      (hL : Price 0 L) (hu : u * plank ≲ₖ[haze] 1)
      (hk : GoodK k) (hk' : 1 < |k|) (b : Bool) :
    ∀ r : ℝ, 10^6 * (book.n + 1 : ℝ) ≤ r → (band L u k b).Stable r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
