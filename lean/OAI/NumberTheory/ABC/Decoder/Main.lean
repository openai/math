module

public import OAI.NumberTheory.ABC.Decoder.Spec
import OAI.NumberTheory.ABC.Decoder.OrbitProof
import OAI.NumberTheory.ABC.Decoder.PacketRealize
import OAI.NumberTheory.ABC.Decoder.Robust

/-!
# Decoder theorem

Here we combine orbit construction, packet/interpolation, and robust decoding
to obtain the specification used in Assembly.
-/

namespace OAI.NumberTheory.ABC.Decoder

/-- Strong packet systems with robust decoding exist for all sufficiently large `q`. -/
public theorem decoder : Spec :=
  spec_of_orbit_frame orbitStatement frame_realize

end OAI.NumberTheory.ABC.Decoder
