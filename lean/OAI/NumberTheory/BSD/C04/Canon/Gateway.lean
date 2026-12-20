module
public import OAI.NumberTheory.BSD.C02.Boreal.GaussianLift
public import OAI.NumberTheory.BSD.C04.Canon.Pair
public import OAI.NumberTheory.BSD.C04.Canon.Stage
public import OAI.NumberTheory.HeckeWeil.EN.SystemAPI

public section
namespace OAI.NumberTheory.BSD.C04

open BSD.C02 ShaFiniteness HeckeWeil AR G Ent

class CanonGateway : Prop where
  paired [SysAPI] {K : NF} {s : Ent.Scale} {M : Sys s K.wt} {S : Stage K.wt}
    (L : GaussianLift M S) (A : Reg s) (hr : A.rate = 1)
    {J : Type 1} [RankLat J] (e : RIso J (M.arith A).L) :
    Nonempty (Pair ((M.arith A).canon e) (S.ca (L.r A)))

end OAI.NumberTheory.BSD.C04
