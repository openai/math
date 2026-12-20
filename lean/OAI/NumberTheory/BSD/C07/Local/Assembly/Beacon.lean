module

public import OAI.NumberTheory.BSD.C07.Local.Frob.API
public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Canonical
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
import OAI.NumberTheory.BSD.C07.Local.Residue.API
import OAI.NumberTheory.BSD.C07.Local.Frob.Support

/-!
# Common choices for all cube tests over an evaluation
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open RankCircuits EC

abbrev ay := vAxis .E
abbrev ax := hAxis .E
def az : Axis := ⟨.E,true,2⟩

theorem y_ne_x : ay ≠ ax := vAxis_ne_hAxis
theorem y_ne_z : ay ≠ az := by simp [ay,vAxis,az]
theorem x_ne_z : ax ≠ az := by simp [ax,hAxis,az]

structure Beacon (S : ArithSys) (E : Geo) (p : goodPrimes E)
    (ω : ((S.goodEnv E).place p).Eval) where
  r : ((S.goodEnv E).place p).Residue ω
  e : ShaFiniteness.Pad p.val
  support : Frob.Supported S r.P e
  twin : Frob.Twin S E r.P e ax az

namespace Beacon

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

abbrev pt (b : Beacon S E p ω) := b.r.P

theorem good (b : Beacon S E p ω) : b.pt.Good (S.goodEnv E).place :=
  b.r.good ⟨p,rfl⟩

variable [AC.Place.ResidueGap] [AC.BarePlace.EvalGap] [Frob.TwinAPI]

theorem nonempty : Nonempty (Beacon S E p ω) := by
  obtain ⟨r⟩ := ((S.goodEnv E).place p).exists_residue ω
  have good := r.good (vs := (S.goodEnv E).place) ⟨p,rfl⟩
  obtain ⟨e,h⟩ := S.exists_worldOver p ω
  have hs := AC.Place.Residue.supported r h
  obtain ⟨t⟩ := Frob.twin_exists (E := E) S r.P good p.2 hs
    (x := ax) (y := az) rfl rfl rfl rfl x_ne_z
  exact ⟨⟨r,e,hs,t⟩⟩

end Beacon
end OAI.NumberTheory.BSD.C07.Local
