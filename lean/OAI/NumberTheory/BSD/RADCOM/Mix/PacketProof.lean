module
public import OAI.NumberTheory.BSD.RADCOM.Mix.RatPacket
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketTensor
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketLex
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketRegular

/-! Packet toolkit. -/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

public theorem packetAPI [Arithmetic] [BackAPI] : PacketAPI where
  packets M := {
    packet_eq := M.packet_rat _
    dualPacket_eq := M.dualPacket_rat _
    reg_packet := M.reg_packet _
    regular_dualPacket := M.regular_dualPacket _
    len_packet := M.len_packet _
    len_dualPacket := M.len_dualPacket _
    dualPacket_zero := fun hq hv => M.dualPacket_nonpos _ hv hq le_rfl
    packet_lexCut := M.packet_lexCut _
    packet_add_left := fun hd hq hr hv => M.packet_tensor_left _ hd hq hr hv _
    packet_add_right := fun hd hq hr hv => M.packet_tensor_right _ hd hq hr hv _
    dualPacket_add_left := fun hd hq hr hv => M.dualPacket_tensor_left _ hd hq hr hv _
    dualPacket_add_right := fun hd hq hr hv => M.dualPacket_tensor_right _ hd hq hr hv _
    rank_post := M.rank_post
    len_bpacket := M.len_bpacket _
    bpacket_full := M.bpacket_full _
  }

end OAI.NumberTheory.BSD.RADCOM.Mix
