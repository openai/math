module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# Short radial evolution on an annular level range

An abstract version for several uses; cf. ADS `dann`, in particular
“Short evolution in level coordinates”. As with the more local
`Room.Radial` estimates, we use whole fields in the zoom rather than
termwise estimates. Here the geometry is specialized to the annulus
and its level coordinates. We bracket the range strictly away from
level zero; going to zero is not needed, and this way the prices of
all the levels in the corridor have a uniform upper bound.

* `SmearTheory.smear`: the sweep itself (solve the projected equation).
* `SmearTheory.collect`: after the sweep, recovery of the full equation
  on a depth range and sector.

In particular we don't have to alternate correcting the projected
equation and paying for the flux components of the *actual* equation
as we go. This leaves flexibility:

* Exactly how the divergence identity is obtained for the equation,
  which could even involve inhomogeneous terms, doesn't matter for
  the sweep.
* The recovery can be applied on rather different sectors with
  different target prices, or to different versions of an effective
  equation which are consistent up to some price on an overlap.

The price estimate gains from comparing the thickness of the zone
and the widths for tangential differentiation. An important feature
is allowing variable Y and radial widths, with monotonicity to help
propagate them in inward integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide EE.Spot
open scoped Matrix

section

variable [Zoom]

namespace Smear

/-- A matrix field in Cartesian coordinates with an additional scalar
parameter, called v. -/
abbrev Bed := K → K4 → KMat 4 4

/-- Periodicity and exact axial symmetry. -/
structure Deck (shifts : K → K → Prop) (U : Set K4) (f : Bed) : Prop where
  period : ∀ v x, x ∈ U → ∀ s t, shifts s t →
    f (v + s) (AxK.shiftT t x) = f v x
  axial : ∀ v x, x ∈ U → ∀ z,
    f v (AxK.rot z x) = AxK.rotM z * f v x * (AxK.rotM z)ᵀ

/-- Corridor for a short evolution. The prices are zoom valuations.
`dl` and `du` are the valuations of the endpoints `l` and `u`. -/
structure Window where
  b : Ann K
  l : K
  u : K
  dl : ℝ
  du : ℝ
  /-- A tiny width budget, also comfortable for the background geometry. -/
  fee : ℝ
  /-- Upper bound for widths. -/
  width : ℝ
  /-- Width for v. -/
  mv : ℝ
  /-- Width in the pocket time and axial coordinates, as function of depth valuation. -/
  mt : ℝ → ℝ
  /-- Likewise, width in depth. -/
  mx : ℝ → ℝ
  /-- Likewise, width in Y. -/
  my : ℝ → ℝ

namespace Window

variable (w : Window)

def range : Set ℝ := Set.Icc w.du w.dl

def zone : Set K4 :=
  {x | Fuzzy w.l (w.b.level x)} ∩ {x | Fuzzy (w.b.level x) w.u}

def widths (d : ℝ) : Fin 4 → ℝ :=
  ![w.mt d, w.mt d, w.mx d, w.my d]

structure Good : Prop where
  fee_pos : 0 < w.fee
  regular : w.b.Regular (w.fee / 10000)
  pos : 0 < w.l
  order : w.l ≤ w.u
  price_l : ExactPrice w.dl w.l
  price_u : ExactPrice w.du w.u
  mv : w.mv ≤ w.width
  mono_t : MonotoneOn w.mt w.range
  mono_x : MonotoneOn w.mx w.range
  mono_y : MonotoneOn w.my w.range
  chain (d) : d ∈ w.range →
    10 * w.fee ≤ w.mt d ∧ w.mt d ≤ w.my d ∧ w.my d ≤ d - 1000000 * w.fee ∧
      d ≤ w.mx d ∧ w.mx d ≤ w.width - w.fee

/-- Chamber widths. We use standard-real width functions
and test on the entire zoom-disc. -/
def HasWx (f : Bed) : Prop :=
  ∀ v p, p ∈ w.b.pocketBand → w.b.pocketChart p ∈ w.zone →
    ∀ d, ExactPrice d (p 2) →
      Hol (fun z : K × K4 => f z.1 (w.b.pocketChart z.2))
        (disc w.mv v ×ˢ box (w.widths d) p)

structure Reg (f : Bed) : Prop where
  wx : w.HasWx f
  symm : ∀ v x, x ∈ w.zone → (f v x).IsSymm
  lifts : LiftsOn (Function.uncurry f) (Set.univ ×ˢ w.zone)

structure Sound (g : Bed) : Prop extends w.Reg g where
  close : ∀ v x, x ∈ w.zone → Price (4 * w.width) (g v x - w.b.gCart x)

/-- Radial vector and level conormal. -/
def n (x : K4) : K4 :=
  difZ w.b.pocketChart
    (Classical.epsilon fun p => p ∈ w.b.pocketBand ∧ w.b.pocketChart p = x)
    (Pi.single 2 1)

def conormal (x : K4) : K4 := fun i => difZ w.b.level x (Pi.single i 1)

/-- Projection along the radial direction onto the tangent to level sets. -/
def projMat (x : K4) : KMat 4 4 := 1 - Matrix.vecMulVec (w.n x) (w.conormal x)

def proj (x : K4) (M : KMat 4 4) : KMat 4 4 :=
  w.projMat x * M * (w.projMat x)ᵀ

section

variable (x : K4) (M N : KMat 4 4)

theorem proj_add : w.proj x (M + N) = w.proj x M + w.proj x N := by
  rw [proj, mul_add, add_mul]; rfl

theorem proj_sub : w.proj x (M - N) = w.proj x M - w.proj x N := by
  rw [proj, mul_sub, sub_mul]; rfl

theorem proj_smul (t : K) : w.proj x (t • M) = t • w.proj x M := by
  rw [proj, mul_smul_comm, smul_mul_assoc]; rfl

end

end Window

/-- Sweep parameters: support between `l` and `t'`, the top taper running
between `t` and `t'`. Output equation above `l'`. Price `p` to spend and
target price `q`. -/
structure Sweep (_w : Window) where
  shifts : K → K → Prop
  l' : K
  t : K
  t' : K
  p : ℝ
  q : ℝ

def bare (Λ : K) (g : Bed) : Bed :=
  fun v => density Λ (vol (g v)) (g v)

namespace Sweep

variable {w : Window} (s : Sweep w)

/-- Admissible edit of the metric. -/
structure Fix (h : Bed) : Prop where
  wx : w.HasWx h
  symm : ∀ v x, (h v x).IsSymm
  deck : Deck s.shifts Set.univ h
  width : UniformZ w.width (Function.uncurry h)
  price : ∀ v x, Price s.p (h v x)
  support : ∀ v x, h v x ≠ 0 →
    ¬Fuzzy (w.b.level x) w.l ∧ ¬Fuzzy s.t' (w.b.level x)

/-- Hypotheses for the sweep. The equation `R h` can be the effective
density plus an arbitrary fixed source; the non-Einstein corrections
must satisfy a price estimate for changes. We also impose that the
target is met above any level in the top taper region if the metric
hasn't changed at or above that level. -/
structure Spec (Λ : K) (g : Bed) (R : Bed → Bed) : Prop where
  lam : Price (-w.fee) Λ
  order : ¬Fuzzy s.l' w.l ∧ ¬Fuzzy s.t s.l' ∧ ¬Fuzzy s.t' s.t ∧ ¬Fuzzy w.u s.t'
  room : 4 * w.width ≤ s.p
  sound : w.Sound g
  deck : Deck s.shifts w.zone g
  regular : ∀ h, s.Fix h → w.Reg (R h)
  deck_out : ∀ h, s.Fix h → Deck s.shifts w.zone (R h)
  start : ∀ v x, x ∈ w.zone → Price (s.p + w.fee) (R 0 v x)
  lip : ∀ h h', s.Fix h → s.Fix h' →
    ∀ k, s.p ≤ k → (∀ v x, Price k (h v x - h' v x)) →
      ∀ v x, x ∈ w.zone →
        Price (min s.q k)
          ((R h v x - bare Λ (g + h) v x) - (R h' v x - bare Λ (g + h') v x))
  untouched : ∀ h, s.Fix h →
    ∀ a, ¬Fuzzy a s.t → ¬Fuzzy s.t' a →
      (∀ v x, Fuzzy a (w.b.level x) → h v x = 0) →
        ∀ v x, x ∈ w.zone → ¬Fuzzy (w.b.level x) a → Price s.q (R h v x)

end Sweep

namespace Window

variable (w : Window)

/-- A depth range and angular sector, for use in flux recovery. -/
structure Sector (l u : K) (B : Set K4) : Prop where
  order : w.l ≤ l ∧ l ≤ u ∧ u ≤ w.u
  subset : B ⊆ w.zone
  aperture : ∃ A : Set K,
    (∀ d ∈ w.range, ∀ y ∈ A, disc (w.my d) y ⊆ A) ∧
    ∀ p ∈ w.b.pocketBand,
      (w.b.pocketChart p ∈ B ↔ Fuzzy l (p 2) ∧ Fuzzy (p 2) u ∧ p 3 ∈ A)

end Window

end Smear

end

open Smear

class SmearTheory : Prop where
  /-- Short evolution for a tangentially projected equation. -/
  smear [Zoom] {w : Window} {s : Sweep w} {Λ : K} {g : Bed} {R : Bed → Bed} :
    w.Good → s.Spec Λ g R →
      ∃ h, s.Fix h ∧ ∀ v x, x ∈ w.zone → Fuzzy s.l' (w.b.level x) →
        Price (s.q - w.fee) (w.proj x (R h v x))
  /-- Collect the remaining components by divergence recovery,
  with estimates on a sector. -/
  collect [Zoom] {w : Window} {g F : Bed} {l u : K} {B : Set K4}
      {p q : ℝ} :
    w.Good → w.Sound g → w.Reg F → w.Sector l u B →
    (∀ v x, x ∈ B → Price p (F v x)) →
    (∀ v x, x ∈ B → Price q (w.proj x (F v x))) →
    (∀ v x, x ∈ B → w.b.level x = u → Price q (F v x)) →
    (∀ r ∈ Set.Icc p q, (∀ v x, x ∈ B → Price r (F v x)) →
      ∀ v x, x ∈ B → Price (r - w.fee) (divDen (g v) (F v) x)) →
    ∀ v x, x ∈ B → Price (q - 100000 * w.fee) (F v x)

  wide [Zoom] {w : Window} {x : K4} :
    w.Good → x ∈ w.zone → disc w.width x ⊆ w.zone

  hol [Zoom] {w : Window} {g : Bed} {x : K4} :
    w.Good → w.HasWx g → x ∈ w.zone →
      ∀ v, Hol (Function.uncurry g) (disc w.width (v, x))

  sound_cart [Zoom] {w : Window} :
    w.Good → w.Sound (fun _ => w.b.gCart)

  det [Zoom] {w : Window} {g : Bed} {x : K4} :
    w.Good → w.Sound g → x ∈ w.zone → ∀ v, (g v x).det < 0

  reg_bare [Zoom] {w : Window} {g : Bed} :
    w.Good → w.Sound g → ∀ Λ, w.Reg (bare Λ g)

  deck_bare [Zoom] {w : Window} {g : Bed} {shifts} :
    w.Good → w.Sound g → Deck shifts w.zone g → ∀ Λ, Deck shifts w.zone (bare Λ g)

  lip_bare [Zoom] {w : Window} {g g' : Bed} {Λ v : K} {x : K4} {p : ℝ} :
    w.Good → w.Sound g → w.Sound g' → Price (-w.fee) Λ → x ∈ w.zone →
    (∀ y ∈ disc w.width x, Price p (g v y - g' v y)) →
    Price (p - 10000 * w.width) (bare Λ g v x - bare Λ g' v x) ∧
    Price (p - 10000 * w.width) (christ (g v) x - christ (g' v) x)

  vac_div [Zoom] {w : Window} {g : Bed} {x : K4} :
    w.Good → w.Sound g → x ∈ w.zone →
      ∀ Λ v, divDen (g v) (bare Λ g v) x = 0

  charge [Zoom] {w : Window} {k : ℝ} {x : K4} {M : KMat 4 4} :
    w.Good → x ∈ w.zone → Price k M → Price (k - w.fee) (w.proj x M)

  prices [Zoom] {w : Window} {x : K4} :
    w.Good → x ∈ w.zone → ∃ d ∈ w.range, ExactPrice d (w.b.level x)

  box_inside [Zoom] {w : Window} {p : K4} {d : ℝ} :
    w.Good → p ∈ w.b.pocketBand → w.b.pocketChart p ∈ w.zone →
    ExactPrice d (p 2) →
    ∀ q ∈ box (w.widths d) p, q ∈ w.b.pocketBand ∧ w.b.pocketChart q ∈ w.zone

  /-- Handy for fields supported in the window, to extend checking
  of widths beyond it. -/
  box_outside [Zoom] {w : Window} {p : K4} {r : Fin 4 → ℝ} :
    w.Good → p ∈ w.b.pocketBand → w.b.pocketChart p ∉ w.zone →
    (Low (r 2) (p 2) ∨ w.dl ≤ r 2) →
    ∀ q ∈ box r p, q ∈ w.b.pocketBand → w.b.pocketChart q ∉ w.zone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
