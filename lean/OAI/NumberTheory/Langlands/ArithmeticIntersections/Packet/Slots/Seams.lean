module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Band
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market

/-!
# Full seam laws

These laws are about the slot geometry only, not heights, so that we can
transfer them, e.g. to fresh subspaces or subsystems of epochs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type}

namespace Slots

open Langlands

variable {S : Space} (A : Slots G ι S)

/-- Generated triangle geometry: the slots have interpolation and
wire symmetry; triangles can be generated from any infinite epoch set.
Use on infinite epoch sets. -/
structure Generated : Prop where
  mds : A.MDS
  mobile : A.Mobile
  generate {P Q : Chart G ι} (h : P.wire ≠ Q.wire) (f : Profile G)
      {E : Set ι} (hE : E.Infinite) :
    A.triOn P Q f E = A.tri P Q f

/-- Triangle geometry with market laws and seam laws. Use on infinite
epoch sets. -/
structure Seams : Prop extends A.Generated where
  market : Market A.number
  size {P Q : Chart G ι} (h : P.wire ≠ Q.wire) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f) = A.number f P.width Q.width
  band_size {α : Type} {l : Filter α} {z f m} (b : Band l z f m)
      {P Q : Chart G ι} (h : P.wire ≠ Q.wire) (hp : 0 < P.width) (hq : 0 < Q.width) :
    Tendsto (fun a => (A.box P Q).size (A.tri P Q (f a)) / m a) l
      (𝓝 (P.width + scale z * Q.width))
  kernel_size {α : Type} {l : Filter α} {z f m} (b : Band l z f m)
      {P Q : Chart G ι} (h : P.wire ≠ Q.wire) (hp : 0 < P.width) (hq : 0 < Q.width)
      {X Y X₀ Y₀} (k : Knee l z m P.width Q.width X Y X₀ Y₀) :
    Tendsto (fun a => (A.box P Q).size (A.kernel P Q (f a) (X a) (Y a)) / m a) l
      (𝓝 (X₀.mass + scale z * Y₀.mass))
  kernel_gap {α : Type} {l : Filter α} {z f m} (b : Band l z f m)
      {P Q : Chart G ι} (h : P.wire ≠ Q.wire) (hp : 0 < P.width) (hq : 0 < Q.width)
      {X Y X₀ Y₀} (k : Knee l z m P.width Q.width X Y X₀ Y₀)
      {X' Y' X₁ Y₁} (k' : Knee l z m P.width Q.width X' Y' X₁ Y₁)
      (hXY : (X₀ + Y₀.zoom z⁻¹ - (X₁ + Y₁.zoom z⁻¹)).mass = 0) :
    Tendsto (fun a => (A.kernel P Q (f a) (X a) (Y a)).gap
      (A.kernel P Q (f a) (X' a) (Y' a)) / m a) l (𝓝 0)

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
