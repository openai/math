module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.IsScale.Asym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Kernel estimates as a law on knees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {α ι : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

theorem Band.isScale (b : Band l z f m) : IsScale l m := b.pos

namespace Seam

open Langlands

/-- Lower bound from elementary rectangles. -/
def baseBound (f : Profile G) (d e : ℝ) : ℝ :=
  max d 0 * max e 0 - max (d - f.moment) 0 * max (e - f.mass) 0

/-- Cuts that asymptotically contain slight age reductions of a Jordan limit. -/
structure Aligned (l : Filter α) (X : α → MP G ι) (X₀ : MP G ι) : Prop where
  jordan : X₀.Jordan
  le : ∀ c : ℝ≥0, c < 1 → ∀ᶠ a in l, c • X₀ ≤ X a

/-- If `p`, take only aligned knees. -/
structure Bend (p : Prop) (l : Filter α) (z : TimeGroup G) (m : α → ℝ)
    (d e : ℝ) (X Y : α → MP G ι) (X₀ Y₀ : MP G ι) : Prop
    extends Knee l z m d e X Y X₀ Y₀ where
  ax : p → Aligned l X X₀
  ay : p → Aligned l Y Y₀

/-- Combined cut profile. -/
def combine (z : TimeGroup G) (X Y : MP G ι) : MP G ι := X + Y.zoom z⁻¹

/-- Target normalized rank after projection. -/
def target (z : TimeGroup G) (d e : ℝ) (X Y : MP G ι) : ℝ :=
  (d - X.mass) + scale z * (e - Y.mass)

variable {S : RankPP Mat} (b : Band l z f m) (d e : ℝ)
  (D : α → Cut S) (K : α → MP G ι → MP G ι → Cut S)

/-- Law of kernel sizes and gaps. `K a X Y` is thought of as a kernel
inside `D a`, the part killed by passage to widths after cuts X,Y. -/
structure Law (p : Prop) : Prop where
  loss {X Y X₀ Y₀} (k : Bend p l z m d e X Y X₀ Y₀) :
    b.isScale.Match
      (fun a => (D a).gap (K a (X a) (Y a)))
      (fun a => target z d e X₀ Y₀ * m a)
  gap {X Y X₀ Y₀} (k : Bend p l z m d e X Y X₀ Y₀)
      {X' Y' X₁ Y₁} (k' : Bend p l z m d e X' Y' X₁ Y₁) :
    b.isScale.Le
      (fun a => (K a (X a) (Y a)).gap (K a (X' a) (Y' a)))
      (fun a => (combine z X₀ Y₀ - combine z X₁ Y₁).mass * m a)

/-- Preliminary estimates to bootstrap seam laws. -/
structure Seed : Prop where
  pos_left : 0 < d
  pos_right : 0 < e
  inside (a X Y) : K a X Y ≤ D a
  mono (a) {X Y X' Y'} (hx : X ≤ X') (hy : Y ≤ Y') :
    K a X Y ≤ K a X' Y'
  lower {X Y X₀ Y₀} (k : Knee l z m d e X Y X₀ Y₀) :
    b.isScale.Le (fun a => target z d e X₀ Y₀ * m a)
      (fun a => (D a).gap (K a (X a) (Y a)))
  upper {X Y X' Y' : MP G ι}
      (xj : X.Jordan) (yj : Y.Jordan) (xd : X.mass < d) (ye : Y.mass < e)
      (xj' : X'.Jordan) (yj' : Y'.Jordan) (xd' : X'.mass < d) (ye' : Y'.mass < e) :
    b.isScale.Le (fun a => (D a).gap (K a X Y ⊓ K a X' Y'))
      (fun a => (d + scale z * e - (combine z X Y ⊓ combine z X' Y').mass) * m a)

/-- After comparison, diagonal loss depends only on masses. -/
def Uniform : Prop :=
  ∀ (a) {X Y X' Y' : MP G ι}, X.mass = X'.mass → Y.mass = Y'.mass →
    (D a).gap (K a X Y) = (D a).gap (K a X' Y')

end Seam

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
