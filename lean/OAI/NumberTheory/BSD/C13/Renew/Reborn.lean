module

public import OAI.NumberTheory.BSD.C07.Payload.Kit
public import OAI.NumberTheory.BSD.C08.Replace.Renewal
public import OAI.NumberTheory.BSD.C07.Persistence.Packet.Transfer
import OAI.NumberTheory.BSD.C13.Renew.Gain

@[expose] public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C07.Kit

variable [RFClosed]
    {S T : ArithSys} {E : Geo} {G : PhaseGroup} {κ : Type} [Finite κ]
    {R : Rot (S.goodEnv E) G} {R' : Rot (T.goodEnv E) G}
    {M : (S.goodEnv E).Map (T.goodEnv E)}
    (D : Kit S E G κ) {K : ℝ}

structure Good (K : ℝ) (R : Rot (S.goodEnv E) G) : Prop extends D.Valid K where
  good (A) : (D.mask A).Good R

variable (h : D.Good K R) (r : Renewal R R' M)

@[implicit_reducible]
def obj (A : Herm κ ℚ) : MObj R where
  x := D.pkt.R A
  masks := D.mask A
  good := h.good A
  full := (D.pkt.W A).rfFull

namespace Reborn

@[implicit_reducible]
def obj (A : Herm κ ℚ) : (T.R E).Obj :=
  (r.obj (D.obj h A)).x.rfObj (r.obj (D.obj h A)).full

@[implicit_reducible]
def link (A) : M.RLink (D.pkt.R A) (obj D h r A).rf :=
  r.link (D.obj h A)

variable {A C : Herm κ ℚ}

@[implicit_reducible]
def map (f : D.pkt.W A ⟶ₒ D.pkt.W C)
    (hf : (D.mask A).Respects (D.mask C) f.rf) :
    obj D h r A ⟶ₒ obj D h r C :=
  ofRFHom _ _ (r.map (x := D.obj h A) (y := D.obj h C) f.rf hf)

theorem rel (f : D.pkt.W A ⟶ₒ D.pkt.W C)
    (hf : (D.mask A).Respects (D.mask C) f.rf) :
    (link D h r A).Rel (link D h r C) f.rf (map D h r f hf).rf := by
  rw [map, rf_ofRFHom]
  exact r.map_link (x := D.obj h A) (y := D.obj h C) (f := f.rf) hf

theorem rel_grade (f : D.pkt.W A ⟶ₒ D.pkt.W C)
    (hf : (D.mask A).Respects (D.mask C) f.rf) :
    (M.gradeLink D.pkt.W (obj D h r) (link D h r)).Rel f (map D h r f hf) :=
  M.rel_grade _ _ _ (rel D h r f hf)

@[implicit_reducible]
def pkt : PacketSys T E κ where
  W := obj D h r
  D := GradeLink.walls _ D.pkt.D _
    (fun p A C => rel_grade D h r _ (h.mask_wall p A C))
  Y A B w v g d :=
    ((link D h r A).slot B w).fiber.dcut (D.pkt.Y A B w v g d)

@[implicit_reducible]
def act : Marks (pkt D h r) E .E where
  axes i := GradeLink.marks _ (D.act i) _
    (fun b A C => rel_grade D h r _ (h.mask_act i b A C))

end Reborn

/-- Apply renewal to a kit. -/
@[implicit_reducible]
def reborn : Kit T E G κ where
  pkt := Reborn.pkt D h r
  act := Reborn.act D h r
  mask A := (r.obj (D.obj h A)).masks

theorem reborn_wall (p A C) :
    (((D.reborn h r).pkt.D p).run A C).rf =
    r.map (x := D.obj h A) (y := D.obj h C) ((D.pkt.D p).run A C).rf (h.mask_wall p A C) :=
  rf_ofRFHom (Reborn.obj D h r A) (Reborn.obj D h r C) _

theorem reborn_act (i b A C) :
    (((D.reborn h r).act i b).run A C).rf =
    r.map (x := D.obj h A) (y := D.obj h C) ((D.act i b).run A C).rf (h.mask_act i b A C) :=
  rf_ofRFHom (Reborn.obj D h r A) (Reborn.obj D h r C) _

@[implicit_reducible]
def rebornLink : M.PLink D.pkt (D.reborn h r).pkt where
  r := Reborn.link D h r
  wall p A C := Reborn.rel D h r _ (h.mask_wall p A C)
  pkt _ _ _ _ _ _ := rfl

theorem rebornMark (i) :
    (D.rebornLink h r).Mark (D.act i) ((D.reborn h r).act i) :=
  fun b A C => Reborn.rel D h r _ (h.mask_act i b A C)

theorem rebornMask (A) :
    (D.mask A).transfer ((D.rebornLink h r).r A) = (D.reborn h r).mask A :=
  r.transfer (D.obj h A)

theorem rebornRho (A) :
    ((D.reborn h r).pkt.R A).rho = (D.pkt.R A).rho :=
  r.rho (D.obj h A)

/-! ### Packet validity -/

theorem rebornGain : (D.rebornLink h r).Gain 1 .axial :=
  (D.rebornLink h r).gain_of_stable h.pkt.toBase D.mask h.mask_pkt
    (fun A => r.gain (D.obj h A))

theorem reborn_pkt (hc : M.PacketCompat 1) :
    (D.reborn h r).pkt.Valid .axial 1 K :=
  one_mul (1:ℝ) ▸ (D.rebornLink h r).valid hc h.pkt (D.rebornGain h r)

end OAI.NumberTheory.BSD.C07.Kit
