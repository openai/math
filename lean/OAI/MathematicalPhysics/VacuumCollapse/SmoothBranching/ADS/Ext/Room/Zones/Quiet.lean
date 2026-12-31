module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow

/-!
# Quiet probes and the marked annulus

These probes (see ADS `rell`, `rattach`) can use **relative**
width even through a very small quiet level instead of the smallest
fixed width. Here we record their conversion to pocket poses. And
we give criteria to carry the probes through ruling moves, for the
weather aperture. There are three cases:

* cheap palettes with broad quiet level at every bright point;
* long moves in pockets;
* short moves in pockets (slope can be small).

The pocket criteria use the integral pings of the annular geometry.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open DSL D.Geo T.Glide

section
variable [Zoom]

namespace Hush

/-- The motion aperture over a pocket chart. `α` pays for losses;
`ξ` is for a collar (including where the quiet-level test changes). -/
structure Plumb (z : Hush) (b : Ann K) (p ξ α : ℝ) : Prop where
  pos : 0 < α
  margin : 1000 * α ≤ p
  edge : ξ ≤ z.edge
  small : 1000 * z.edge ≤ α
  ann : b.Regular ξ
  level : z.level = b.level
  width : 0 < z.width
  price : Price 0 z.width
  stable : ∀ x ∈ z.away, disc (p/2) x ⊆ z.away

theorem Plumb.clear {z b p ξ α} (h : Plumb z b p ξ α) : z.Clear p where
  width := h.width
  edge := h.ann.width.trans h.edge
  room := h.small.trans (le_trans (le_mul_of_one_le_left h.pos.le (by norm_num)) h.margin)
  ann := ⟨_, h.ann.mono h.edge, h.level⟩
  stable := h.stable

/-- A stool priced relative to the floored absolute depth. -/
def stool (u : K4) (α d : ℝ) : Echo.Stool :=
  ⟨u 2, u 3, 0, 10*α+d, 10*α⟩

structure Basis (z : Hush) (b : Ann K) (ξ α : ℝ)
    (u : K4) (d : ℝ) : Prop where
  band : u ∈ b.pocketBand
  away : b.pocketChart u ∈ z.away
  depth : High ξ (u 2)
  price : ExactPrice d (z.width + |u 2|)
  nonneg : 0 ≤ d
  low {w} : Low w z.width → d ≤ w
  rows : (stool u α d).rows ⊆ b.pocketBand
  taper {w c ζ} : ExactPrice w z.width → c ≤ w + α → ζ ≤ α →
    c + ζ ≤ (stool u α d).r ∨ Low ((stool u α d).r - ζ) (u 2)

/-- Pose readout (center at a specified parameter). -/
structure Pose (z : Hush) (b : Ann K) (p ξ α : ℝ)
    (a : K → Pin) (t : K) (u : K → K4) (d : ℝ) : Prop where
  arc : Arc u
  chart : ∀ v ∈ delta, (a v).2 = b.pocketChart (u v)
  depth : ∀ v ∈ delta, z.level (a v).2 = u v 2
  band : Set.MapsTo u delta b.pocketBand
  high : ∀ v ∈ delta, High (p/2) (u v - u 0)
  relative : ∀ v ∈ delta,
    High (p/2) ((u v 2 - u 0 2) / (z.width + |u 0 2|))
  relative_max : ∀ v ∈ delta,
    High (p/2) ((u v 2 - u 0 2) / max (|u 0 2|) z.width)
  angle : ∀ v ∈ delta,
    High (p/2) (u v 1 * b.pocketUnit / 3 - u 0 1 * b.pocketUnit / 3)
  basis : z.Basis b ξ α (u t) d
  rows : Set.MapsTo u delta (stool (u t) α d).rows

/-- Possible nonzero contribution. -/
def warm (r : K → Ruling) (H : ℝ) (v : K) (x : K4) : Prop :=
  ∃ m : Move, m.Legal H ∧ ∃ f, Lifts f ∧ m.op (r v) f x ≠ 0

theorem warm.bright {r H v x} (h : warm r H v x) : bright ((r v).chart.pad x) := by
  obtain ⟨m, -, f, -, h⟩ := h
  exact ⟨_, left_ne_zero_of_mul h⟩

def localized (z : Hush) (r : K → Ruling) (H ξ : ℝ) : Prop :=
  ∀ v, ∀ x ∈ z.away, warm r H v x → High ξ (z.level x)

/-- Long move criteria. -/
def long (z : Hush) (b : Ann K) (ξ α H : ℝ) (r : K → Ruling) : Prop :=
  ∀ u d, z.Basis b ξ α u d → (∃ v, warm r H v (b.pocketChart u)) →
    ∀ m : Move, m.Legal H →
      ∃ ζ G leg check, Echo.Long b.pocketChart (stool u α d) ζ G leg check
          (fun v => m.op (r v)) ∧
        ζ ≤ α ∧ ∀ x ∈ (stool u α d).rows, b.pocketChart x ∈ z.away →
          ∀ y, leg x y → b.pocketChart y ∈ z.away

/-- Short move criteria (`q` is the extra angular price). -/
def short (z : Hush) (b : Ann K) (ξ α H q : ℝ) (r : K → Ruling) : Prop :=
  ∀ u d, z.Basis b ξ α u d → (∃ v, warm r H v (b.pocketChart u)) →
    ∀ m : Move, m.Legal H →
      ∃ ζ G ℓ D leg check,
        Echo.Short b.pocketChart (stool u α d) ζ G ℓ D leg check (fun v => m.op (r v)) ∧
        0 ≤ ζ ∧ ζ < ℓ ∧ ℓ ≤ q ∧ 0 < D ∧ ExactPrice (2*ℓ) D ∧
        (G < q → ∀ x ∈ (stool u α d).rows, ∀ y, leg x y → 0 ≤ x 2) ∧
        ∀ x ∈ (stool u α d).rows, b.pocketChart x ∈ z.away →
          ∀ y, leg x y → High ξ (y 2) ∧ b.pocketChart y ∈ z.away

/-- Cheap resolution at all bright points. -/
def coarse (z : Hush) (α : ℝ) (r : K → Ruling) : Prop :=
  ∀ v x, bright ((r v).chart.pad x) →
    x ∈ z.away ∧ (z.near x → Low α (z.width + |z.level x|))

end Hush

end

class QuietTheory : Prop where
  pose : ∀ [Zoom] {z : Hush} {b p ξ α}, z.Plumb b p ξ α →
    ∀ a ∈ z.quiet p, ∀ t ∈ delta, High ξ (z.level (a t).2) →
      ∃ u d, z.Pose b p ξ α a t u d
  boostLong : ∀ [Zoom] {z : Hush} {b p ξ α step H r}, z.Plumb b p ξ α →
    1000 * α ≤ step → z.localized r H ξ → z.long b ξ α H r → Boost (z.series p step) H r
  boostShort : ∀ [Zoom] {z : Hush} {b p ξ α step H q r}, z.Plumb b p ξ α →
    1000 * α ≤ step → 0 ≤ q → q ≤ α → z.localized r H ξ → z.short b ξ α H q r →
    Boost (z.series p step) H r
  boostCheap : ∀ [Zoom] {z : Hush} {b p ξ α step H w η fee} {k : (Unit → K) → Ruling},
    z.Plumb b p ξ α → 1000 * α ≤ step →
    0 ≤ H → H ≤ α → 0 ≤ w → w ≤ α → 0 ≤ η → η ≤ α → 0 ≤ fee →
    Chart.Quality w η (fun v => (k v).chart) →
    Warp.Quality w fee (fun v => (k v).chart) (fun v => (k v).warp) →
    z.coarse α (fun v => k (fun _ => v)) →
    Boost (z.series p step) H (fun v => k (fun _ => v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
