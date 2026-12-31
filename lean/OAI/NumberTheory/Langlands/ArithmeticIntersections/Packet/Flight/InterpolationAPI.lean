module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams

/-!
# Flight: varying-width full seams (statements)

Paper 1, `stabilization:full-seams`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}
variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
variable {A : Slots G ι S}

/-- Moving-band situation; both charts varying freely (wires apart).
Positive limiting widths. -/
structure Flight (A : Slots G ι S)
    (l : Filter α) (z : TimeGroup G) (f : α → Profile G) (m : α → ℝ) where
  seams : A.Seams
  band : Band l z f m
  P : α → Chart G ι
  Q : α → Chart G ι
  apart : ∀ᶠ a in l, (P a).wire ≠ (Q a).wire
  d : ℝ
  e : ℝ
  left : Tendsto (fun a => (P a).width) l (𝓝 d)
  right : Tendsto (fun a => (Q a).width) l (𝓝 e)
  pos_d : 0 < d
  pos_e : 0 < e

namespace Flight

open Langlands

variable (F : Flight A l z f m)

/-- Ambient two-factor object. -/
def box (a : α) : Ivl S :=
  A.box (F.P a) (F.Q a)

/-- The full triangle. -/
def seam (a : α) : Cut S :=
  A.tri (F.P a) (F.Q a) (f a)

/-- Gauge cuts having limits; leaving nonnegative width in the limit. -/
structure Leg where
  X : α → MP G ι
  Y : α → MP G ι
  x : MP G ι
  y : MP G ι
  left : Tendsto X l (𝓝 x)
  right : Tendsto Y l (𝓝 y)
  fits_x : x.mass ≤ F.d
  fits_y : y.mass ≤ F.e

/-- Lower bound `t*m-o(m)`; written on dividing through by `m`. -/
def Clears (l : Filter α) (m d : α → ℝ) (t : ℝ) : Prop :=
  Tendsto (fun a => min (d a / m a) t) l (𝓝 t)

namespace Leg

variable {F} (p : F.Leg)

def sum : MP G ι :=
  p.x + p.y.zoom z⁻¹

/-- Residual widths clear the knees. -/
structure Reaches : Prop where
  left : Clears l m (fun a => (F.P a).width - (p.X a).mass) (scale z)
  right : Clears l m (fun a => (F.Q a).width - (p.Y a).mass) 1

def ker (a : α) : Cut S :=
  A.kernel (F.P a) (F.Q a) (f a) (p.X a) (p.Y a)

end Leg

structure Conclusions : Prop where
  total : Tendsto (fun a => (F.box a).size (F.seam a) / m a) l (𝓝 (F.d + scale z * F.e))
  /-- Case symmetric up to a small age adjustment at identity:
  difference between seam and switched-space negligible. -/
  swap (hz : z = 1) (common : Band l z (fun a => f a ⊓ (f a).dual) m) :
    Tendsto (fun a => dist (F.seam a) (A.tri (F.Q a) (F.P a) (f a)) / m a) l (𝓝 0)
  /-- The single-kernel size if residual widths clear. -/
  single {p : F.Leg} (h : p.Reaches) :
    Tendsto (fun a => (F.box a).size (p.ker a) / m a) l (𝓝 p.sum.mass)
  /-- Any common subprofile gives a common part of the kernels,
  *without* any clearing hypothesis. -/
  joint {ι' : Type} [Finite ι'] [Nonempty ι'] (p : ι' → F.Leg) {H : MP G ι}
      (match_ : ∀ i, H ≤ (p i).sum) :
    ∃ t : α → Cut S, Tendsto (fun a => (F.box a).size (t a) / m a) l (𝓝 H.mass) ∧
      ∀ᶠ a in l, (F.box a).Has (t a) ∧ ∀ i, t a ≤ (p i).ker a

/-- A useful intermediate fact: changing both charts, each to
the same width, preserves *gap* between any two projection kernels. -/
def GapInvariant (A : Slots G ι S) : Prop :=
  ∀ ⦃P Q P' Q' : Chart G ι⦄, P.wire ≠ Q.wire → P'.wire ≠ Q'.wire →
    P.width = P'.width → Q.width = Q'.width → ∀ g x y u v,
    (A.kernel P Q g x y).gap (A.kernel P Q g u v) =
      (A.kernel P' Q' g x y).gap (A.kernel P' Q' g u v)

end Flight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
