module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Pairing
public import Mathlib.Algebra.Homology.QuasiIso

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.PairHomotopy


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Relay.Packet
open P3.Paired

variable {C : Type*} [Category* C] [Abelian C] [cell.HasCochain C]

theorem pairProj_quasiIso (R : Packet C) (s : Scale) (h : R.FitsRange s)
    (d : R.Driver) (S : Sums R.lane) (full : R.Full) :
    QuasiIso (R.pairProj s h d S) := by
  exact (R.homotopyEquivFull s h d S full).quasiIso_hom

theorem pairProj_clip_quasiIso (R : Packet C) (s : Scale) (w : R.Window s.lo s.hi)
    (d : R.Driver) (S : Sums R.lane) (full : R.Full) (complete : R.SpanComplete s.horizon) :
    QuasiIso ((R.clip s w).pairProj s (R.clip_fits s w) (d.clip s w) S) := by
  exact (R.homotopyEquivClip s d S w full complete).quasiIso_hom

end BSD.P4.Relay.Packet

end OAI.NumberTheory.BirchSwinnertonDyer
