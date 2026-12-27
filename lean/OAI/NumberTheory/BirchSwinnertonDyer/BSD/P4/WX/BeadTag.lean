module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable (W : WX C) (l : W.b.Light) (x : W.I) (s : Bead.Spec) (n : ℕ)
open LegTwist

lemma beadCut_bandCut : W.beadCut l x s n = n • W.bandCut l x s.lt.le := by
  apply Subtype.ext
  change oneLeg x (ClosedLeg.const l (n • s.leg)) = n • oneLeg x (ClosedLeg.const l s.leg)
  rw [map_nsmul,map_nsmul]

lemma bead_tagged : W.Tagged [W.beadCut l x s n] x s.hi :=
  ⟨l,W.beadCut_forest ..,_,s.lt.le,n,_,List.mem_singleton_self _,(W.beadCut_bandCut ..).le⟩

lemma beadWard (h : W.b.Bounded) : W.Ward [W.beadCut h.light x s n] x s.hi :=
  (W.bead_tagged h.light x s n).ward h

lemma beadChamber (h : W.b.Bounded) :
    W.Chamber [W.beadCut h.light x s n] x s.lo s.hi n := by
  refine ⟨(W.beadWard x s n h).toHolster,s.lt.le,?_⟩
  rw [← beadCut_bandCut]
  exact W.station.restr (fun _ => id)

lemma beadCut_one_bandCut : W.beadCut l x s = W.bandCut l x s.lt.le := by
  rw [beadCut_bandCut,one_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
