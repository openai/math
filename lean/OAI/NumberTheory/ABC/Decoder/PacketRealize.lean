module

public import OAI.NumberTheory.ABC.Decoder.PacketFrame
import OAI.NumberTheory.ABC.Decoder.Count
import OAI.NumberTheory.ABC.Decoder.PacketLine

/-!
# Packet realization and interpolation from orbit data

This supplies exactly the interface used from Sections 6.2 and 7.2 of the
manuscript.

* `Frame`: desired projection-section identities and the lifting property
  used for robust decoding.
* `Construct`: constructs these by unitriangularity.
* `Line`: interpolation along elementary moves, lowering degree using
  `Cartier`.
* Here: realize the dimension and interpolation requirements `Packet.Strong`
  from `Count` and `Line`.

We work solely with masks in the integral unitriangular group, mapped to
the Witt group for the underlying orbit proofs. We only use normal-form
increments in defining packets. We do not state general coset invariance or
left equivariance of the packets: for the line argument the orbit interface
already compares a path anchored at the chosen integer to expansions at
every integer parameter (by changes of increment); in the transport argument
one can build uniformity under left translation into the path estimates.
-/

namespace OAI.NumberTheory.ABC.Decoder

public theorem frame_realize : FrameStatement := by
  intro p s _ _ o q a _ hq ha ha'
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨d⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨d, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    line := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (d.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g d b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g i t b
    exact o.packetSpan_interpolate q a σ g i t _ (o.frame_col_mem q a _ d b)

end OAI.NumberTheory.ABC.Decoder
