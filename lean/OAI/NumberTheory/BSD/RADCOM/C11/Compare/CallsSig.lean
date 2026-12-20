module

public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.CallsDef
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles

/-!
# From comparison to calls
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
universe u

class CompareCalls : Prop where
  callsAgree
    {L : Type u} [RankLat L] {d h : Deg L ℝ} {vis : Set L} {β c : ℝ}
    (q : d.Compare h vis β c)
    (hb : 0 < β)
    (hd : d.EFin) (hh : h.EBase)
    (hu : UpperSemicontinuousOn d.deg {x | d.Reg x})
    (hv : IsSublattice vis)
    (hle : ∀ x, d.Reg x → x ∈ vis ∧ h.Reg x ∧ d.deg x ≤ h.deg x)
    (ht : d.deg ⊤ = h.deg ⊤) :
      d.CallsAgree h vis

end OAI.NumberTheory.BSD.RADCOM.Deg
