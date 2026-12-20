module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.AxisTransport
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.MapPrice
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RightTransport
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.IsoTransport
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PlusTransport

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

public theorem transport [JetLaw] : Transport where
  basic_iso := basic_iso
  price_iso h _ i := price_iso h i
  mark_iso h gc _ u := mark_iso h gc u
  basic_plus := basic_plus
  price_plus := price_plus
  mark_plus i i' gc h h' := mark_plus i i' gc h.toCore h'.toCore
  basic_right h Y := basic_right Y h
  price_right h Y := price_right Y h
  mark_right := mark_right
  iso_right i t t' Y := iso_right Y i t t'
  basic_preRen := basic_preRen
  full_preRen := full_preRen
  basic_pad := basic_pad
  full_pad := full_pad
  marked_pad := marked_pad
  basic_map_iff F := basic_map_iff F
  price_map F := price_map F
  mark_map_iff F := mark_map_iff F
  iso_map_iff F := iso_map_iff F

end OAI.NumberTheory.BSD.RADCOM.PacketRF
