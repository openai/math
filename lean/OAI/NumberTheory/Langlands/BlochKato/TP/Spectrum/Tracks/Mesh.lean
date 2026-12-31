module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Tree.Gather
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Size
public import Mathlib.Topology.UniformSpace.Real

/-!
# Mesh approximation interface

For a packet subgroup X and samples Y(J) on small bands J, we
want Y(J) to approximate X "in aggregate": along the filter of
fine partitions, the sum of the Y(J) converges to X in the
entropy-distance on subobjects.

Then we can transfer from samples to X:
* lattice inclusions
* length bounds.

The basic application is to compare homogeneous (ray) levels to
samples on simpler ribbons, e.g. those with constant widths along
chosen active axes. This will be used in transferring the seam
and wall laws to rays and thence to pulses.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

variable {R : Type} [CommRing R]

structure Tracks (A : Spectrum R) (E : Point) [Module E.R R]
    (I : Band) (X : AddSubgroup R) (Y : Band → AddSubgroup R) : Prop where
  tidy : E.Tidy X
  sample (J) : J ≤ I → E.Tidy (Y J)
  part (J) : J ≤ I → Y J ≤ A.part J
  lower : Tendsto (fun t : I.Tree => E.loss X (t.gather Y)) I.fine (𝓝 0)
  upper : Tendsto (fun t : I.Tree => E.loss (t.gather Y) X) I.fine (𝓝 0)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum
