module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Gateway
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Seated
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ExtLaw
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RigGuard
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs

/-! Seated slots supply a gateway for the world guard. -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag
open scoped Quaternion

public class GatewayService : Prop where
  gateway [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    [W.Linear KB] [V.Linear KB] [D.Linear KB]
    {F : W.Strong V} [F.toMap.Here] [F.toMap.Linear KB]
    {L : Joint U V D} [Shifted L] [L.Linear KB]
    {G : QGroup} (hG : G.Full)
    {ρ : CoreAction W G} [ρ.Optimal] {M : Rig F L ρ}
    {N : Sheet} [N.Ab] [N.Tensor] [N.Rectangle] [N.Biexact] [N.Length] [N.Complete]
    [N.ProductLength] [N.Linear KB] [N.Compatible KB]
    {Φ : N.Map D.G} [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving] [Φ.Linear KB]
    {ext : Φ.Link → Pack F L} {S : Slots Φ} {r : Realize G F L ℍ}
    (β : Beta) :
    ExtLaw ext → S.Law → S.Seated ext r → r.Ready M →
      S.Gateway β (M.worldGuard β)

end OAI.NumberTheory.BSD.RADCOM.C10
