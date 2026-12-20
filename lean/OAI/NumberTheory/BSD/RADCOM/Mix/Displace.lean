module
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Defs

/-!
# Mixed packet comparison on displacement

Widths Q, R agreeing on marker block. Packet families correspond
via a generic iso specializing as an iso (not degree-preserving).
E.g. one width centered and one literal plus aux.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- A comparison on packets. -/
structure PacketTransport [W.Here] (b : Frame a) (Q R : HMat ℕ) (f : W.G.Arr) : Prop
    extends W.SpecIso W.place (M.obj b Q) (M.obj b R) f where
  packet {v} : b.Row v → ∀ P r, f.map (M.packet b Q v P r) = M.packet b R v P r
  dualPacket {v} : b.Row v → ∀ P r,
    f.back.map (M.dualPacket b R v P r) = M.dualPacket b Q v P r

class DisplaceAPI : Prop where
  displace {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
      [T.Laws] [W.Zonal] [M.Laws] [M.Action] [M.Energy] [M.Transfer] :
    W.IsoSat W.place →
    ∀ {b Q R}, Frame.OK b Q → b.OK R → b.mark.Nonempty →
      Q.onSet b.mark = R.onSet b.mark →
      ∃ f, M.PacketTransport b Q R f

export DisplaceAPI (displace)

end OAI.NumberTheory.BSD.RADCOM.Mix
