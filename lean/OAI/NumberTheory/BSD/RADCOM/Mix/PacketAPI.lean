module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.Mix.Action
public import OAI.NumberTheory.BSD.RADCOM.Mix.Width
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs

/-!
# Mixed packet API

Assume `PacketAPI` and (on a given system)
`[T.Laws] [W.Zonal] [M.Laws] [M.Action] [M.Energy] [M.Transfer]`.
Use `M.packets`, e.g., `M.packets.packet_eq`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet OAI.NumberTheory.HeckeWeil.AR LitMult

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

abbrev wallShort (b : Frame a) (Q : HMat ℕ) (v : QRow ℕ) (P : T.E.dyadic) (r : ℚ) :=
  M.short b Q (r • v.sq) (wall T.E .E v P.val r)

namespace Frame
variable {b c : Frame a} {v : QRow ℕ}

lemma Row.mono (h : b.Row v) (k : b.mark ⊆ c.mark) : c.Row v :=
  ⟨h.integral, h.cols.mono k, h.ne⟩

lemma Valid.row_unitRow (hb : b.Valid) {i} (hi : i ∈ b.mark) :
    b.Row (QMat.unitRow i) where
  integral := hb.color_mark i hi ▸ QMat.Graded.unitRow _
  cols := QMat.cols_unitRow hi
  ne := by
    intro h
    have := congrArg (fun v : QRow ℕ => v () i) h
    simp [QMat.unitRow_apply] at this

end Frame

lemma Post.row (p : Post a) : p.fr.Row (QMat.unitRow p.z) :=
  p.valid.row_unitRow (by simp)


variable [W.Zonal]

structure PacketLaws : Prop where
  packet_eq {b Q v P} {r : ℚ} :
    Frame.Row b v → 0 ≤ r → b.Fits Q (r • v.sq) →
    M.packet b Q v P r = (M.wallMult b Q v P r).im
  dualPacket_eq {b Q v P} {r : ℚ} :
    Frame.Row b v → 0 ≤ r → b.Fits Q (r • v.sq) →
    M.dualPacket b Q v P r = (M.wallShort b Q v P r).ker
  reg_packet {b Q v P r} :
    Frame.OK b Q → b.Row v → W.Reg (M.obj b Q) (M.packet b Q v P r)
  regular_dualPacket {b Q v P r} :
    Frame.OK b Q → b.Row v → W.Regular (M.obj b Q) (M.dualPacket b Q v P r)
  len_packet {b Q v P r} :
    Frame.OK b Q → b.Row v → 0 ≤ r →
    len (M.packet b Q v P r) = ((Q - r • v.sq).restr b.mark).detP
  len_dualPacket {b Q v P r} :
    Frame.OK b Q → b.Row v → 0 ≤ r →
    len (M.dualPacket b Q v P r) =
      (Q.restr b.mark).det - ((Q - r • v.sq).restr b.mark).detP
  dualPacket_zero {b Q v P} :
    Frame.OK b Q → b.Row v → M.dualPacket b Q v P 0 = ⊥
  packet_lexCut {b v P r} :
    Frame.Valid b → b.Row v → (M.pen b).gen.LexCut (fun Q => M.packet b Q v P r)


  packet_add_left {b c Q R v P r} :
    Frame.Apart b c → b.OK Q → c.OK R → b.Row v →
    M.packet (b⊔c) (Q+R) v P r = M.packet b Q v P r * (W.η.ob (M.obj c R)).full
  packet_add_right {b c Q R v P r} :
    Frame.Apart b c → b.OK Q → c.OK R → c.Row v →
    M.packet (b⊔c) (Q+R) v P r = (W.η.ob (M.obj b Q)).full * M.packet c R v P r
  dualPacket_add_left {b c Q R v P r} :
    Frame.Apart b c → b.OK Q → c.OK R → b.Row v →
    M.dualPacket (b⊔c) (Q+R) v P r = M.dualPacket b Q v P r * (M.H c R).full
  dualPacket_add_right {b c Q R v P r} :
    Frame.Apart b c → b.OK Q → c.OK R → c.Row v →
    M.dualPacket (b⊔c) (Q+R) v P r = (M.H b Q).full * M.dualPacket c R v P r
  rank_post {p : Post a} {Q w} :
    p.OK Q w → W.r (M.obj p.fr Q) = w
  len_bpacket {p : Post a} {Q w P r} :
    p.OK Q w → 0 ≤ r → r ≤ (w : ℝ) → len (M.bpacket p.fr Q p.z P r) = r
  bpacket_full {p : Post a} {Q w P r} :
    p.OK Q w → (w : ℝ) ≤ r → M.bpacket p.fr Q p.z P r = (M.H p.fr Q).full

class PacketAPI : Prop where
  packets {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
    [T.Laws] [W.Zonal] [M.Laws] [M.Action] [M.Energy] [M.Transfer] :
    M.PacketLaws

export PacketAPI (packets)

end OAI.NumberTheory.BSD.RADCOM.Mix
