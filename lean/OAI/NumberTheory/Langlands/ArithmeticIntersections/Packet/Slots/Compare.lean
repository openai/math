module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Lace
import OAI.NumberTheory.Langlands.MPMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.MPZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeAligned

/-!
# Seam comparison set-up

In comparing slots on charts P and Q by zoom z, we borrow an
auxiliary passive shrinking chart on the opposite side. Here we
set up the knee cuts from a single auxiliary profile U.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space}

namespace Slots

open Langlands

structure Compare (A : Slots G ι S) (P Q : Chart G ι)
    {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
    (b : Band l z f m) (p : Prop) extends A.Pair P Q where
  width : P.width = scale z * Q.width
  posP : 0 < P.width
  jordP : p → P.base.Jordan
  jordQ : p → Q.base.Jordan
  D : α → Cut S
  supports (a) : Supports {P.wire, Q.wire} (D a)
  lace : A.Lace P.pack.chart Q.pack.chart b D p
  U : MP G ι
  jordan : U.Jordan
  mass : U.mass = P.width

namespace Compare

variable {A : Slots G ι S} {P Q : Chart G ι}
    {p : Prop} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
    {b : Band l z f m} (c : Compare A P Q b p)

def V : MP G ι := c.U.zoom z

include c

theorem posQ : 0 < Q.width :=
  pos_of_mul_pos_right (c.width ▸ c.posP) (scale_pos z).le

theorem jordan_V : c.V.Jordan := c.jordan.zoom _

theorem mass_V : c.V.mass = Q.width := by
  rw [V, MP.mass_zoom, c.mass, c.width, mul_div_cancel_left₀ _ (scale_pos z).ne']

theorem mass_lt_iff {X : MP G ι} :
    (X.zoom z).mass < Q.width ↔ X.mass < P.width := by
  rw [MP.mass_zoom, div_lt_iff₀ (scale_pos z), mul_comm, c.width]

/-- Fraction of the auxiliary cut to take on both sides, tending to 1. -/
def rate (_c : Compare A P Q b p) (a : α) : ℝ≥0 := (1 - m a / Q.width).toNNReal

theorem tendsto_rate : Tendsto c.rate l (𝓝 1) := by
  have : Tendsto (fun a => 1 - m a / Q.width) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := 1)).sub (b.tendsto.div_const Q.width)
  simpa using! tendsto_real_toNNReal this

theorem ev_rate : ∀ᶠ a in l, (c.rate a : ℝ) * Q.width = Q.width - m a := by
  filter_upwards [b.tendsto.eventually_le_const c.posQ] with a ha
  rw [rate, Real.coe_toNNReal _ (sub_nonneg.mpr ((div_le_one c.posQ).mpr ha)),
    sub_mul, one_mul, div_mul_cancel₀ _ c.posQ.ne']

def u (a) := c.rate a • c.U
def v (a) := c.rate a • c.V

theorem ev_v : ∀ᶠ a in l, Q.width - (c.v a).mass = m a :=
  c.ev_rate.mono fun a ha => by rw [v, MP.mass_smul, c.mass_V, ha]; ring

theorem ev_u : ∀ᶠ a in l, P.width - (c.u a).mass = scale z * m a :=
  c.ev_rate.mono fun a ha => by
    rw [u, MP.mass_smul, c.mass, c.width, mul_left_comm (c.rate a : ℝ), ha]; ring

variable {X Y : MP G ι}

private theorem bend_add {x y : α → MP G ι}
    (k : Seam.Bend p l z m P.width Q.width x y X Y) :
    Seam.Bend p l z m (Chart.width (G := G) (ι := ι) P.pack.chart)
      (Chart.width (G := G) (ι := ι) Q.pack.chart)
      (fun a => P.base + x a) (fun a => Q.base + y a) (P.base + X) (Q.base + Y) := by
  apply Seam.Bend.add_left _ c.jordP c.jordQ
  rw [← Chart.width_cut, ← Chart.width_cut, P.chart_cut, Q.chart_cut]
  exact k

theorem bendL (j : p → X.Jordan) (hx : X.mass < P.width) :
    Seam.Bend p l z m (Chart.width (G := G) (ι := ι) P.pack.chart)
      (Chart.width (G := G) (ι := ι) Q.pack.chart)
      (fun _ => P.base + X) (fun a => Q.base + c.v a) (P.base + X) (Q.base + c.V) := by
  refine c.bend_add (x := fun _ => X)
    ⟨⟨tendsto_const_nhds, ?_, ?_, c.ev_v.mono fun _ => Eq.ge⟩, fun h => .const (j h), fun _ => ?_⟩
  · simpa using! c.tendsto_rate.smul_const c.V
  · exact b.scale_mul.eventually_le_const (sub_pos.mpr hx)
  · simpa using! Seam.Aligned.vary (l := l) c.tendsto_rate c.jordan_V

theorem bendR (j : p → Y.Jordan) (hy : Y.mass < Q.width) :
    Seam.Bend p l z m (Chart.width (G := G) (ι := ι) P.pack.chart)
      (Chart.width (G := G) (ι := ι) Q.pack.chart)
      (fun a => P.base + c.u a) (fun _ => Q.base + Y) (P.base + c.U) (Q.base + Y) := by
  refine c.bend_add (y := fun _ => Y)
    ⟨⟨?_, tendsto_const_nhds, c.ev_u.mono fun _ => Eq.ge, ?_⟩, fun _ => ?_, fun h => .const (j h)⟩
  · simpa using! c.tendsto_rate.smul_const c.U
  · exact b.tendsto.eventually_le_const (sub_pos.mpr hy)
  · simpa using! Seam.Aligned.vary (l := l) c.tendsto_rate c.jordan

theorem together (X) :
    Seam.combine z (P.base + X) (Q.base + c.V) =
      Seam.combine z (P.base + c.U) (Q.base + X.zoom z) := by
  simp only [Seam.combine, V, MP.zoom_add, MP.zoom_zoom, inv_mul_cancel, MP.zoom_one]
  ac_rfl

def L (a) := Q.cut (c.v a)
def R (a) := P.cut (c.u a)

@[simp] theorem wire_L (a) : (c.L a).wire = Q.wire := rfl
@[simp] theorem wire_R (a) : (c.R a).wire = P.wire := rfl

theorem widthL : ∀ᶠ a in l, (c.L a).width = m a := by
  simpa [L, Chart.width_cut] using c.ev_v

theorem widthR : ∀ᶠ a in l, (c.R a).width = scale z * m a := by
  simpa [R, Chart.width_cut] using c.ev_u

end Compare
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
