module

public import OAI.NumberTheory.BSD.C07.Advance
public import OAI.NumberTheory.BSD.C06.Acquire
public import OAI.NumberTheory.BSD.C07.Fridge.Chill
public import OAI.NumberTheory.BSD.C07.Cool
public import OAI.NumberTheory.BSD.C07.Payload.Finish
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
import OAI.NumberTheory.BSD.C07.Melt.Rank.Refuel

public section

namespace OAI.NumberTheory.BSD.C07

open Trial

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C06.Acquire]
  [_root_.OAI.NumberTheory.BSD.C07.Chill] [_root_.OAI.NumberTheory.BSD.C07.Cool]
  [_root_.OAI.NumberTheory.BSD.C07.Finish] [_root_.OAI.NumberTheory.BSD.Probes.API]
  [_root_.OAI.NumberTheory.BSD.AC.TestsWith.Transfer]

theorem advance : Advance where
  step X analytic prior := by
    obtain ⟨S, ds, ts, hs, marks, P, hp⟩ := C06.Acquire.acquire X prior
    -- Freeze every possible trial in advance by ultralimit.
    have recipe (i : Index) := Cool.good_fuel hp i
    obtain ⟨T, e, K, dt, tt, hk, chilled⟩ :=
      Chill.build marks (fuel S X.E P)
        (fun i => (recipe i).1)
        (fun i => (recipe i).2)
    let Q := P.push e.F.N
    have hq : Q.Good T.k.N := hp.api.good_push e.linear.N e.F.N.vol_obj
    have fridges := chilled (fuel T X.E Q) (fuelLink e (P.pushLink e.F.N))
    -- Thaw and read out phases, building calibration and transport.
    obtain ⟨raw⟩ := Cool.build hq (fun n _ => fridges (Fin n))
    -- Orient, identify the Haar background and change markers.
    obtain ⟨U, G, du, tu, ⟨f⟩, final⟩ := Finish.finish analytic raw
    exact ⟨U, G, du, tu, (hs.map e).map f, final⟩

end OAI.NumberTheory.BSD.C07
