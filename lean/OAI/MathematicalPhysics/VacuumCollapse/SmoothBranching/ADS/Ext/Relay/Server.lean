module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Relay: data for sharp upper sleeves and grazing

Vocabulary of input criteria. See ADS rgeo (bridge) and roptic
(both crossings).

* `Grazing.Fair`: quality of the depth, momentum and offset
  data from which we build a bridge.
* `SharpSun`, `DawnTop`: sharper estimates in the upper
  part of the relay. Such estimates are not needed on all
  nominations. We can use a better-behaved extension (through
  a whole radial band) in considering the upper shoulders on
  their own.
* Also `EtaStop`, for the choice of testing cone (`Hall.aperture`);
  `Head` (for mast data); and `Margin`, for how small a scale
  to use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open AxK ZoomCalc

/-- Auxiliary builder: a spar for the sail, with tile
characters. Used in proofs about wave response and
closure, not in building raw solver data. The Boolean
argument is for requesting a shorter mast.
-/
class Head [Request] [Design] [Forecast] where
  mast [Zoom] : Ultra.Hy Print → Ledger K → Crop → Bool → Year.Cell → Mast

section
/-- A ceiling to accommodate certain directional clearance tests. -/
class EtaStop [Request] [Design] [Forecast] [Block] where
  ceiling : ℝ
  pos : 0 < ceiling

variable [Request] [Design] [Forecast] [Block]

/-- The aperture is within the ceiling. -/
class EtaStop.Ok [EtaStop] [Aperture] : Prop where
  le : Aperture.eta ≤ EtaStop.ceiling

end

/-! ## A compactness threshold

In late steps the original scale can be small but standard.
For the relay we will use estimates uniform once that scale
is small enough. `Margin` is to aggregate the smallness
requirements. -/

section

class Margin [Request] [Design] [Forecast] [Block] where
  ceiling : ℝ
  pos : 0 < ceiling

variable [Request] [Design] [Forecast] [Block]

/-- In preparing many requirements, one can always assume a
smaller threshold. -/
def Prepares (p : Margin → Prop) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ m : Margin, m.ceiling ≤ b → p m

variable {p q : Margin → Prop}

theorem Prepares.mono (h : Prepares p) (f : ∀ m, p m → q m) : Prepares q := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,fun m hm => f m (h m hm)⟩

theorem Prepares.of_forall (h : ∀ m, p m) : Prepares p :=
  ⟨1, one_pos, fun m _ => h m⟩

theorem Prepares.and (h : Prepares p) (k : Prepares q) :
    Prepares (fun m => p m ∧ q m) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨min a b, lt_min ha hb,
    fun m hm => ⟨h m (le_min_iff.mp hm).1, k m (le_min_iff.mp hm).2⟩⟩

theorem Prepares.exists (h : Prepares p) : ∃ m, p m := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨⟨b,hb⟩,h _ le_rfl⟩

end

variable [Request] [Design] [Block] [Zoom]

/-! ## Equatorial data -/

/-- Fee allowing angle motions; also for slow clock and spectators. -/
def feeAngle (dw : ℝ) : ℝ := dw * s 372

/-- Fee for motions in space. -/
def feeSpace (dw : ℝ) : ℝ := dw * (T.sVal + s 272.5)

namespace Grazing

/- Coordinates here only: `v θ φ R` with θ the slow time,
φ longitude, R *scaled* radius. Think of persistent price `dw`
as 1 or 0. -/

def box (dw : ℝ) (p : KV 4) : Set (KV 4) :=
  {p' | High (feeAngle dw) (p' - p) ∧ High (feeSpace dw) (p' 3 - p 3)}

section

variable (μ : K) (g : K → Grazing K)

/-- Depth adjustment. -/
def gap (p : KV 4) : K :=
  (g (p 0)).x (p 1 / μ) (p 3) (p 2) - (24 / 100 - p 3)

/-- Momentum adjustment. -/
def yaw (p : KV 4) : K :=
  (g (p 0)).ζ (p 1 / μ) (p 3) (p 2)

/-- Offset. -/
def bias (p : KV 4) : K :=
  (g (p 0)).a (p 1 / μ) (p 2)

/-- All three. -/
def edits (p : KV 4) : K × K × K := (gap μ g p, yaw μ g p, bias μ g p)

end

/-- Quality of grazing data: some size and low derivative bounds,
and arc requirements with two fees.

Here the argument `μ` will be a nonzero slow frequency.
-/
structure Fair (dw : ℝ) (d m μ : K) (g : K → Grazing K) : Prop where
  lifts : LiftsOn (edits μ g) Set.univ
  hol : ∀ p, Hol (edits μ g) (box dw p)
  turns (p k) : IntK k →
    edits μ g (Function.update p 2 (p 2 + k * (2*K.pi))) = edits μ g p
  outside (p : KV 4) : 0.01 ≤ |p 3 - 0.24| → gap μ g p = 0 ∧ yaw μ g p = 0
  gap_small (p) : |gap μ g p| ≤ d ^ s 288
  gap_slope (p v) : Cart.size v ≤ 1 → |difZ (gap μ g) p v| ≤ d ^ s 257
  gap_angular (p) (v : KV 4) : Cart.size v ≤ 1 → v 3 = 0 → |difZ (gap μ g) p v| ≤ m
  yaw_small (j : ℕ) : j ≤ 3 → ∀ p v, Cart.size v ≤ 1 →
    |iterZ j (yaw μ g) p v| ≤ m * K.sqrt m
  bias_nonneg (p) : 0 ≤ bias μ g p
  bias_small (j : ℕ) : j ≤ 1 → ∀ p v, Cart.size v ≤ 1 →
    |iterZ j (bias μ g) p v| ≤ m
  relative (p p') : p' ∈ box dw p →
    ∃ e : K, High 0 e ∧ bias μ g p' = bias μ g p * (1 + e)

theorem Fair.blank {dw : ℝ} {d m μ : K} (hd : 0 ≤ d) (hm : 0 ≤ m) :
    Fair dw d m μ (fun _ => Grazing.blank) := by
  let g : K → Grazing K := fun _ => .blank
  have hg : gap μ g = fun _ => 0 := by
    funext p
    exact sub_self _
  have he : edits μ g = fun _ => (0, 0, 0) := by
    unfold edits
    rw [hg]
    rfl
  change Fair dw d m μ g
  constructor
  · rw [he]; exact .const _
  · rw [he]; exact fun _ => .const _
  · rw [he]; intros; rfl
  · rw [hg]; intros; exact ⟨rfl, rfl⟩
  · intro
    rw [hg, abs_zero]
    exact pow_nonneg hd _
  · intros
    rw [hg, difZ_const, abs_zero]
    exact pow_nonneg hd _
  · intros
    rw [hg, difZ_const, abs_zero]
    exact hm
  · intros
    rw [show yaw μ g = fun _ => 0 from rfl, iterZ_const_zero, abs_zero]
    exact mul_nonneg hm (K.sqrt_nonneg _)
  · exact fun _ => le_refl 0
  · intros
    rw [show bias μ g = fun _ => 0 from rfl, iterZ_const_zero, abs_zero]
    exact hm
  · intros
    exact ⟨0, High.zero, (zero_mul _).symm⟩

end Grazing

/-! ## Sharp nominations -/

/-- A width on the upper radial band (Cartesian space plus
joint angular and clock motions). -/
def SharpSun (dw : ℝ) (spin μ : K) (n : K → Cloth K) : Prop :=
  ∀ v x, (srad x - 3) / spin ∈ Set.Icc 0.075 1.95 →
    Hol (fun p : KV 4 × (K × K × K) =>
      n p.2.1 (shiftT (p.2.2.1 / μ) (rot p.2.2.2 p.1)))
      (disc (feeSpace dw) x ×ˢ disc (feeAngle dw) (v, 0, 0))

/-- A collar. Here in polar coordinates with *unscaled* radius. -/
def dawnCollar (d spin : K) : Set (KV 4) :=
  {p | |(p 2 - 3) / spin - 0.24| ≤ d ^ s 270.8 ∧ |p 3| ≤ d ^ s 270.8}

/-- For precision grazing. Mixed terms on the equator; high
precision near-symmetry during initialization. -/
structure DawnTop (dw : ℝ) (d m spin : K) (n : K → Cloth K) : Prop where
  equator : ∀ p ∈ dawnCollar d spin, p 3 = 0 →
    ∀ v i, i ≠ 2 → |Harbor.chart polar (n v) p 2 i| ≤ m * K.sqrt m
  variation : dw = 1 → ∀ p ∈ dawnCollar d spin, ∀ v v' t z,
    Price (1.5 * s 800) (n v' (shiftT t (rot z (polar p))) -
      rotM z * n v (polar p) * (rotM z).transpose)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
