module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Displace
public import OAI.NumberTheory.BSD.RADCOM.Mix.Match
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic

/-! Matching transports all packets along mixed displacements. -/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet C13

public theorem displaceAPI [Match.Service] [PacketAPI] [BackAPI] : DisplaceAPI where
  displace {T W a} M _ _ _ _ _ _ sat {b Q R} hq hr hn he := by
    let pack (s : HMat ℕ × QRow ℕ × T.E.dyadic × ℝ) :=
      M.packet b s.1 s.2.1 s.2.2.1 s.2.2.2
    obtain ⟨f,hf⟩ := M.matchesExists sat hq hr he (fun k => (hn.ne_empty k).elim)
      { gc := Set.range pack }
    have iso := hf.specIso () (hq.mem M)
    rw [add_sub_cancel] at iso
    have eqn {v} (hv : b.Row v) (P r) :
        (f () Q).map (M.packet b Q v P r) = M.packet b R v P r := by
      have incl : mixedDom b.mark b.aux 0 ⊆ (M.pen b).dom := (M.dom hq.valid).ge
      have h := hf.map () hq.dom incl ((M.packets.packet_lexCut hq.valid hv).over incl)
        ⟨(Q,v,P,r),rfl⟩ ⟨(_,v,P,r),rfl⟩
      simpa using h
    refine ⟨_, iso, eqn, fun hv P r => ?_⟩
    rw [dualPacket, dualPacket, ← iso.on.perp_comap, ← eqn hv P r,
      iso.iso.mono.comap_map (iso.on.src ▸ M.packet_le ..)]

end OAI.NumberTheory.BSD.RADCOM.Mix
