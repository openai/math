module

public import OAI.NumberTheory.BSD.C07.Horiz.Action
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.HorizLink
public import OAI.NumberTheory.BSD.C07.Payload.Kit
public import OAI.NumberTheory.BSD.C07.Payload.BoardMask
public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Map
public import OAI.NumberTheory.BSD.C07.Profile.TransferDefs
public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C08.Persist.Ext
import OAI.NumberTheory.BSD.C07.Profile.Transfer
import OAI.NumberTheory.BSD.C07.Persistence.PlusEMap
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.C14.Dual.LinkMore

/-!
# Kit and board linkage

Given weak packet links with optional spectator, the generic board data
match, over mixed pairings (slot link ⊗ horizontal link). Here we deal
with the basic rectangles and diagonal needed for calibration.
The link is independent of the markers.

Next `Kit.Link` also relates markers and masks.
`Kit.persist` is the canonical transport.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj C07 Horiz RankCircuits.EC

variable {S T : ArithSys} {E : Geo}

namespace ArithSys.Ext

variable [UnaryAPI] [OKAPI] (e : S.Ext T) {z : Axis}

theorem rel_Zop (hz : z.div = true) {a b : ℚ} {s}
    (hs : s ∈ marks E ((b - a) • z.sq)) :
    (e.coord (unarySpace a)).fiber.relHom (e.coord (unarySpace b)).fiber
      (Zop S.coord E z a b s).fiber (Zop T.coord E z a b s).fiber := by
  rw [Zop_fiber _ hz hs, Zop_fiber _ hz hs, Zmul_def, Zmul_def]
  exact e.rel_map ⟨rfl, 0, Zmat_cost hz ((valid_sq hz _).ok_pluck hs)⟩

theorem rel_horizOp_unit (hz : z.div = true) (c d : Unit → ℚ) {s}
    (hs : s ∈ marks E ((d () - c ()) • z.sq)) :
    (e.horizLink c).fiber.relHom (e.horizLink d).fiber
      (horizOp S.coord E z () c d s).fiber (horizOp T.coord E z () c d s).fiber := by
  rw [horizOp_def, horizOp_def]
  exact AddFun.Link.relHom.tensor (fun _ => e.rel_Zop hz hs)

end ArithSys.Ext

namespace PlaceEnv.Map.PLink

variable [RFClosed] {f : S.Plus T}
variable {κ η : Type} [Finite κ] [Finite η]
variable {X : PacketSys S E κ} {Y : PacketSys T E κ}
variable (l : (f.map E).PLink X Y)
variable (B : Box) (w : ℝ) (A : Herm κ ℚ) (c : η → ℚ)

/-- Canonical link on generic boards; uses the underlying extension
(no spectator) on horizontal factors. -/
abbrev board :
    f.F.G.Link (X.board B w A c).obj.fiber (Y.board B w A c).obj.fiber :=
  f.pairing.link ((l.r A).slot B w).fiber (f.base.horizLink c).fiber

/-- Relate vertical steps on boards. -/
theorem board_vertical (A' : Herm κ ℚ) {g h}
    (hgh : ((l.r A).slot B w).fiber.relHom ((l.r A').slot B w).fiber g h) :
    (l.board B w A c).relHom (l.board B w A' c) (g ⊗ₕ Obj.id _) (h ⊗ₕ Obj.id _) :=
  f.pairing.relHom hgh (f.base.horizLink c).fiber.rel_id

/-- Relate unit-horizontal steps on boards. -/
theorem rel_horiz [UnaryAPI] [OKAPI] {z : Axis} (hz : z.div = true)
    (a b : Unit → ℚ) {s} (hs : s ∈ marks E ((b () - a ()) • z.sq)) :
    (l.board B w A a).relHom (l.board B w A b)
      (Obj.id _ ⊗ₕ (horizOp S.coord E z () a b s).fiber)
      (Obj.id _ ⊗ₕ (horizOp T.coord E z () a b s).fiber) :=
  f.pairing.relHom ((l.r A).slot B w).fiber.rel_id (f.base.rel_horizOp_unit hz a b hs)

theorem rel_slot (b) :
    (l.board B w A c).relDCut ((X.board B w A c).slot b) ((Y.board B w A c).slot b) :=
  f.pairing.rel_dtens ((l.r A).rel_dslotCut B w b) (f.base.horizLink c).fiber.rel_dtop

theorem rel_v (u g d) :
    (l.board B w A c).relDCut ((X.board B w A c).v u g d) ((Y.board B w A c).v u g d) :=
  f.pairing.rel_dtens (l.dpkt ..) (f.base.horizLink c).fiber.rel_dtop

variable [PktAPI]

theorem rel_h (i : η) (hi : 0 < c i) (g k) :
    (l.board B w A c).relDCut ((X.board B w A c).h i g k) ((Y.board B w A c).h i g k) :=
  f.pairing.rel_dtens ((l.r A).slot B w).fiber.rel_dtop
    (f.base.rel_horizPkt i hi (Dyad.horiz_algebraic E g) k)

theorem rel_rect (u) (i : η) (hi : 0 < c i) (τ g d k) :
    (l.board B w A c).relDCut
      ((X.board B w A c).rect u i τ g d k) ((Y.board B w A c).rect u i τ g d k) :=
  (l.rel_v B w A c u g d).inf (l.rel_h B w A c i hi (g + τ) k)

/-- Generic single diagonal. No cap condition needed. -/
theorem rel_diag (u) (i : η) (hi : 0 < c i) (τ t r) :
    (l.board B w A c).relDCut
      ((X.board B w A c).diag u i τ t r) ((Y.board B w A c).diag u i τ t r) := by
  rw [Board.diag_def, Board.diag_def]
  refine .iSup_of_scales f.scales (fun g => .iSup_of_scales f.scales fun j => ?_)
  exact (l.rel_slot B w A c j.b).inf (l.rel_rect B w A c u i hi τ g j.d j.k)

end PlaceEnv.Map.PLink
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C07.Kit

open ShaFiniteness Stage Obj RankCircuits.EC

variable [RFClosed] {κ : Type} [Finite κ]
variable {S T : ArithSys} {E : Geo} {G : PhaseGroup}
section
variable (f : S.Plus T) (D : Kit S E G κ) (D' : Kit T E G κ)

/-- A weak kit link: identification on slots, via packet linkage.
Suffices for calibration transfer. -/
structure Link where
  pkt : (f.map E).PLink D.pkt D'.pkt
  act (i) : pkt.Mark (D.act i) (D'.act i)
  mask (A) : (D.mask A).transfer (pkt.r A) = D'.mask A

variable {f D D'} {K : ℝ}

namespace Link

variable (l : Link f D D')

include l in
theorem law : D.law = D'.law :=
  congrArg Masks.law (l.mask 1)

theorem rel_proj (A B w s) :
    ((l.pkt.r A).slot B w).fiber.relHom ((l.pkt.r A).slot B w).fiber
      (((D.mask A).label B w).proj s) (((D'.mask A).label B w).proj s) := by
  have : (f.map E).F.G.Scaling := f.scaling
  rw [← l.mask]
  exact (AddFun.Link.relLabel.of_push ((D.mask A).transfer_label (l.pkt.r A) B w)).proj s

abbrev board {η : Type} [Finite η] (B w A) (c : η → ℚ) := l.pkt.board B w A c

theorem rel_mask {η : Type} [Finite η] (B w A) (c : η → ℚ) (s) :
    (l.board B w A c).relHom (l.board B w A c)
      ((D.pkt.board B w A c).maskProj (D.mask A) s)
      ((D'.pkt.board B w A c).maskProj (D'.mask A) s) :=
  l.pkt.board_vertical B w A c A (l.rel_proj A B w s)

end Link

theorem Valid.transfer [Horiz.PktAPI] (h : D.Valid K) (l : Link f D D')
    (h' : D'.pkt.Valid .axial 1 K) : D'.Valid K :=
  have : (f.map E).F.G.Scaling := f.scaling
  { pkt := h'
    act := {
      commuting := fun i j a b =>
        ((l.act i).test.op a).commute ((l.act j).test.op b) (h.act.commuting i j a b)
      mark i := l.pkt.markValid (f.packetCompat E) (l.act i) (h.act.mark i)
    }
    mask A := by
      rw [← l.mask]
      exact (h.mask A).transfer (l.pkt.r A) (D'.pkt.pre _)
    mask_pkt A B w v g d := by
      rw [← l.mask]
      exact (AddFun.Link.relLabel.of_push
        ((D.mask A).transfer_label (l.pkt.r A) B w)).preserves
        (l.pkt.pkt ..) (h.mask_pkt A B w v g d)
    mask_wall p A C := by
      rw [← l.mask, ← l.mask]
      exact (h.mask_wall p A C).transfer (l.pkt.wall p A C)
    mask_act i a A C := by
      rw [← l.mask, ← l.mask]
      exact (h.mask_act i a A C).transfer (l.act i a A C) }

end

variable {K : ℝ} [SlotAPI]

/-- Push the actual kit along a strong extension with optional spectator. -/
@[implicit_reducible] def persist (D : Kit S E G κ) (f : S.Plus T) : Kit T E G κ where
  pkt := D.pkt.map f
  act := ⟨fun i => D.pkt.mapMark f (D.act i)⟩
  mask A := (D.mask A).transfer ((D.pkt.mapLink f).r A)

@[implicit_reducible] def link (D : Kit S E G κ) (f : S.Plus T) :
    Link f D (D.persist f) where
  pkt := D.pkt.mapLink f
  act i := D.pkt.mapLink_mark f (D.act i)
  mask _ := rfl

theorem Valid.persist [Horiz.PktAPI] {D : Kit S E G κ}
    (h : D.Valid K) (f : S.Plus T) (hf : f.factor = 1) : (D.persist f).Valid K :=
  h.transfer (D.link f) (by simpa only [hf, one_mul] using! h.pkt.map f)

variable {H : PhaseGroup}
variable (D : Kit S E G κ) (f : S.Plus T)

theorem gain_any (A) (M : Masks (D.pkt.R A) H) :
    M.Gain ((D.link f).pkt.r A) f.factor :=
  M.gain_of_link _ f.degree ((D.pkt.mapDLink f).d A).slot (fun _ _ => rfl)

theorem gain (A) : (D.mask A).Gain ((D.link f).pkt.r A) f.factor :=
  D.gain_any f A (D.mask A)

variable [Masks.GenericAPI] [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]

theorem persist_candidate (A) {r} (h : (D.mask A).Candidate r) :
    ((D.persist f).mask A).Candidate (r.map (f.base.eMap _)) :=
  h.transfer _ ((D.persist f).pkt.pre A) f.scales (f.compat_eMap _) (D.gain f A)

theorem persist_good (A) {r} (h : (D.mask A).Good r) :
    ((D.persist f).mask A).Good (r.map (f.base.eMap _)) :=
  h.transfer _ ((D.persist f).pkt.pre A) f.scales (f.compat_eMap _) (D.gain f A)

theorem persist_candidate_map (A) (g : G → H) (mg : Measurable g)
    {r} (h : ((D.mask A).map g mg).Candidate r) :
    (((D.persist f).mask A).map g mg).Candidate (r.map (f.base.eMap _)) := by
  have : (f.map E).F.G.Scaling := f.scaling
  rw [← (D.link f).mask, ← Masks.transfer_map]
  exact h.transfer _ ((D.persist f).pkt.pre A) f.scales (f.compat_eMap _) (D.gain_any f A _)

end OAI.NumberTheory.BSD.C07.Kit
