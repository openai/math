module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Align
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.InterpolationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Height

/-! # Assembling a Mega on a hub bundle -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

variable {R S : Arith} {I : Type}

structure Flight (U : UFrame I) (W : Wires R) (m : Arith.Map R S) where
  hub : S.Bundle
  L : Arith.Bundle.ArrayUL (frame U) (obj W) hub
  land {X : Word} : X.Placement → BPort (m.bundle (W.obj X)) hub

variable {U : UFrame I} [U.CI] {W : Wires R} {m : Arith.Map R S}
  (F : Flight U W m) (O : Outcome W) {T : Space} (Q : Space.UL U (fun _ => O.space) T)
  (hw : ∀ t, (W.bundle t).rank = 1)

def Flight.mega : Mega W where
  space := T
  put e := Q.diag.comp (O.put e)
  S := S
  m := m
  hub := F.hub
  land := F.land
  rep := rep O Q hw F.L

theorem Flight.realizes (h : Arith.Bundle.Relaxes F.L) :
    (F.mega O Q hw).Realizes (Q.gauge (fun _ => O.gauge)) where
  rep p := height_rep Q hw F.L h p
  put e _ p := by
    change Q.gauge _ (Q.diag (O.put e p)) = _
    rw [Q.gauge_diag, O.gauge_put, W.rank_obj hw, ENNReal.ofReal_one, div_one]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
