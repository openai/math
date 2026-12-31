module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Grove

/-!
# Comparison compatibility

For `Readable`, the compatibility criterion for the extra unary
generators, think of using the ball strips as in the manuscript,
tested along any implementation of the order of limits (or even
a single ultrafilter suffices). One may use fresh gauge cuts.

We state compatibility in a minimal, one-sided form. Let `Δ` be the
triangle on the pair of twins, `LX` the specified predicate on the
left packet tensored with the right gauge quotient (represented by
a subobject upstairs, i.e. containing the kernel of this quotient);
similarly let `RX` use the twin predicate.

Then the image of `LX` by the comparison relation given by the two
projections of `Δ` is represented by `Δ ⊓ LX` plus the right-target
quotient kernel. Thus for this image to be contained in `RX` in
normalized rank, the exact test is:

`[Δ ⊓ LX : RX]` divided by the strip mass tends to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Langlands

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι α : Type} {A : Slots G ι S}

/-- Defect (before normalizing). -/
def discrepancy (A : Slots G ι S) (P Q : Chart G ι) (b : Strip G)
    (W : MP G ι) (x y : Cut S) : ℝ :=
  let LX := (A.obj P).cyl (A.obj (Q.cut W)) x
  let RX := (A.obj Q).cyl (A.obj (P.cut W)) y
  (A.tri P Q b.profile ⊓ LX).gap RX

/-- Gauge cuts with limit of mass equal to packet width d,
cutting at each scale to residual width equal to strip mass.
For positive d and strips tending to thin at 1. -/
structure Gauge (l : Filter α) (b : α → Strip G) (d : ℝ)
    (W : α → MP G ι) (U : MP G ι) : Prop where
  total : U.mass = d
  tendsto : Tendsto W l (𝓝 U)
  residual : ∀ᶠ t in l, d - (W t).mass = (b t).mass


/-- Compatibility for a leaf. Each extra predicate passes the
comparison test for one choice of thin strips, gauge and twin
(then it will pass for any such choices). See file doc. -/
def Readable (p : Leaf A) : Prop :=
  ∀ x, p.extra x →
    ∃ (α : Type) (l : Filter α) (b : α → Strip G) (g : Sym) (W : α → MP G ι) (U : MP G ι),
      l.NeBot ∧ Tendsto b l (thin 1) ∧ p.P.wire ≠ (g • p.P).wire ∧
      Gauge l b p.P.width W U ∧
      Tendsto (fun t =>
        discrepancy A p.P (g • p.P) (b t) (W t) x (g • x) / (b t).mass)
        l (𝓝 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
