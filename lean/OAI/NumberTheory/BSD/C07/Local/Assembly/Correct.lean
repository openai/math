module

public import OAI.NumberTheory.BSD.C07.Local.RotationAPI
public import OAI.NumberTheory.BSD.C07.Payload.Form
public import OAI.NumberTheory.BSD.C07.Payload.Local
public import OAI.NumberTheory.BSD.C12.Test.Point
public import OAI.NumberTheory.BSD.C12.Test.Subst
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
public import OAI.NumberTheory.BSD.C07.Local.Frob.API

import OAI.NumberTheory.BSD.C07.Local.Assembly.PackRay
import OAI.NumberTheory.BSD.C07.Local.Assembly.MeterRay

/-!
# Closing the cube
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open Sheet
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

namespace Beacon

variable [RFClosed] [SlotAPI] [FormAPI]
variable [Probes.PointAPI] [AG.stage.GradeAPI] [AG.EncodeAPI]
    [LexRedAPI] [ChorusAPI] [MarkAPI]
    [Probes.API] [Probes.ShortAPI] [Probes.SubstAPI]
variable [BoardAPI] [AmbientAPI] [CoupledActAPI] [CoupledCutsAPI]
    [MosaicAPI] [LocalMosaicAPI]

variable (b : Beacon S E p ω)
variable {P : Probes E S.A.N} (hp : P.Good S.k.N)
variable {κ : Type} [Finite κ] {D : Kit S E ⊤ κ} {K : ℝ}

theorem crate (h : Ready D K P)
    (v : Veil κ) {q : ℚ} {r : Ray}
    (fit : r.Fits v.B q q) (fit' : (b.skew r).Fits (v.shift p).B q q) :
    Crate ay ax az (v.lower b D) (v.upper b D) b.roof (b.gauge hp)
      (cube E q) (b.moat D v r) := by
  have w := cubeWarm (E := E) fit.pos.1
  refine ⟨⟨cube_lo _ _,?_⟩,⟨cube_hi _ _,?_⟩⟩
  · intro t sl e
    have wt := w.sub sl.toSub
    have bill := b.tariff hp h (deck_lo p e) v
      (fit.mono (sl.base.le ay)
        ((sl.base.le ax).trans ((wt.hot t.live_o).loftL p)))
    exact Tariff.panel ((bill.copies (Pitch p)).iso
      (b.attachL D v wt e)
      (fun ha => b.linkL_moat D v (wt.hot ha) r)
      (fun {_} ha {_} _ => b.lampL D v (wt.hot ha) _))
  · intro t sl e
    have wt := w.sub sl.toSub
    have bill := b.tariff hp h (deck_hi p e) (v.shift p)
      (fit'.mono (sl.base.le ay)
        ((sl.base.le az).trans ((wt.hot t.live_o).loftR p)))
    exact Tariff.panel (bill.iso
      (b.attachR D v wt e)
      (fun ha => b.linkR_moat D v h.toValid (wt.hot ha) r)
      (fun {_} ha {_} _ => b.lampR D v (wt.hot ha) _))

variable [EP.EulerAPI] [Horiz.PktPanelAPI] [PacketSys.Shortening]

include hp

theorem correct : b.Correct P := by
  constructor
  intro κ _ _ D K h
  apply Veil.sufficient
  intro v m
  obtain ⟨q,hq,hm,n,hn,count,r,inj,ok⟩ := b.pack_rays v.B m
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨q,hq,hm,b.matches_of_crates hp v h hq (fun i => b.moat D v (r i))
    (fun i => b.crate hp h v (ok i).2.1 (ok i).2.2) ?_⟩
  intro a ha e
  exact b.detect D v h.toValid (fun i => (ok i).1) inj ((cubeWarm hq).hot ha)
    (by rwa [e, Fintype.card_fin])

end Beacon
end OAI.NumberTheory.BSD.C07.Local

namespace OAI.NumberTheory.BSD.C07.Local

public theorem rotationAPI
    [RFClosed] [SlotAPI] [FormAPI]
    [Probes.PointAPI] [AG.stage.GradeAPI] [AG.EncodeAPI]
    [LexRedAPI] [ChorusAPI] [MarkAPI]
    [Probes.API] [Probes.ShortAPI] [Probes.SubstAPI]
    [BoardAPI] [AmbientAPI] [CoupledActAPI] [CoupledCutsAPI]
    [MosaicAPI] [LocalMosaicAPI]
    [EP.EulerAPI] [Horiz.PktPanelAPI] [PacketSys.Shortening]
    [AC.BarePlace.EvalGap] [AC.Place.ResidueGap] [Frob.TwinAPI] :
    RotationAPI where
  exists_forced hp := Beacon.force hp (fun b => b.correct hp)

end OAI.NumberTheory.BSD.C07.Local
