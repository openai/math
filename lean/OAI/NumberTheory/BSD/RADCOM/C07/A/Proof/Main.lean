module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
import OAI.NumberTheory.BSD.RADCOM.C07.A.PairedPull
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Events
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Subdivision
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Replacement
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Window

/-!
# The paired theorem

Transport to a whole rank lattice and apply the results there.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Cones
open OAI.NumberTheory.HeckeWeil.AR

theorem whole {Λ L : Type*} [Infinite Λ] [RankLat L] (S : Stage Λ L) :
    S.n.Paired S.B S.sh len S.m S.p where
  event_rank _ he := by
    rw [← S.wt_eq]
    exact (S.events (by rfl)).wt_event he
  mask _ hs _ he _ hw _ _ hm := by
    rw [← S.wt_eq]
    exact (S.events hs).mask he hw hm
  generation _ hs _ he _ hu := (S.events hs).gen he hu
  subdivision _ ht _ _ hb := S.subdivision ht hb
  replacement _ ht sm _ hv hy _ _ pos lt bound := S.replacement ht sm hv hy pos lt bound

public theorem pairedThm : PairedThm := by
  constructor
  intro Λ L _ _ _ _ _ n B sh rank m p h
  let M := RankWindow h.isRank
  let f := h.isRank.clip
  let n' : Net Λ M :=
    { lo := ⊥
      hi := ⊤
      box := fun b => f (n.box b)
      y := fun i g d => f (n.y i g d)
      z := fun i g d => f (n.z i g d) }
  have hf : ScaleOn n.lo n.hi rank n'.lo n'.hi len f 1 := h.isRank.scale_clip
  have c : n.Carries n' B sh f :=
    ⟨⟨hf.lo,hf.hi,fun _ _ => rfl⟩,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  have hr : IsRankOn n'.lo n'.hi len := .whole M
  let S : Stage Λ M := ⟨n',B,sh,_,p,rfl,rfl,h.map c hf hr⟩
  exact h.pull c hf hr one_pos (whole S)

end OAI.NumberTheory.BSD.RADCOM.Cones
