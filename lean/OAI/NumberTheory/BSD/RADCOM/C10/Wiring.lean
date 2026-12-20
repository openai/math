module
public import OAI.NumberTheory.BSD.RADCOM.C10.Spine
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Image
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Rich
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Room
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
import OAI.NumberTheory.BSD.RADCOM.C11.Assembly.Catalyst

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag Filter C11

private theorem record [StageA.GoodStep]
    (C N : Sheet)
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
    [C.ProductLength] [C.Linear KB] [C.Compatible KB]
    [N.Ab] [N.Tensor] [N.Rectangle] [N.Biexact] [N.Length] [N.Complete]
    [N.ProductLength] [N.Linear KB] [N.Compatible KB]
    [C.Catalytic] (hp : HasPerm N) (hg : GridRich N)
    (β : Beta) (G : Guard C) (h : ∀ ε > 0, StageA.Request C N β ε G) :
    ∃ A : ℕ → StageA C, StageA.ValidSeq β atTop A ∧ ∀ n, G.Holds (A n).raw := by
  obtain ⟨K,γ,hK,hγ,hget⟩ := StageA.GoodStep.exists_stage C N hp hg
  obtain ⟨ε,_,hε,hsmall⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose A grow val gd using fun n => hget (hε n) (h _ (hε n)) n
  exact ⟨A, ⟨tendsto_atTop_mono grow tendsto_id, K,γ,ε,hK,hγ,hsmall,fun n => ⟨(hε n).le,val n⟩⟩, gd⟩

public theorem spine
    [UPTheory] [QueryService]
    [FirstVarService] [ReturnService] [WingLiftService] [RecoveryService]
    [EndpointService] [VarService] [SitesService]
    [SlotTheory] [GatewayService] [Assembly]
    [StageA.GoodStep] [HasPerm.MapService] [GridRich.Service.{0}] :
    Spine := by
  constructor
  intro W V _ _ _ _ _ hp Uj _ J _ δ _ _ G hG a r _ _

  have := QueryService.law hG r
  have := r.limit.fullScale
  have := FirstVarService.out r.limit
  have := ReturnService.wing r.limit
  have := WingLiftService.out r.limit
  have := RecoveryService.out r.limit
  have := EndpointService.out r.limit
  have := VarService.out r.limit
  have sites := SitesService.sites r.limit

  obtain ⟨ι, U, _, D, _, _, L, _, _, M, Φ, _, _, _, _, _, ext, hext, hall⟩ :=
    SlotTheory.provides δ hG r
  let gd := M.worldGuard r.limit.beta

  have hreq : ∀ ε > 0, StageA.Request D.G r.limit.N r.limit.beta ε gd := by
    intro ε hε
    refine Assembly.request _ sites Φ gd (fun g => ?_) hε
    obtain ⟨S, E, _, law, nat, run, seat, ready⟩ := hall g
    exact ⟨S, E, law, nat, run, GatewayService.gateway hG _ hext law seat ready⟩

  have := L.catalytic δ.toMap
  have hp' : HasPerm r.limit.N :=
    HasPerm.MapService.transfer (UP.diag NW.ul W.N) hp
  have hg : GridRich r.limit.N := GridRich.Service.rich NW.ul W.N (by
    obtain ⟨X,h⟩ := W.N.exists_rk_eq (r := 1/2) (by norm_num)
    exact ⟨X, by rw [h]; norm_num⟩)
  obtain ⟨A, valid, grd⟩ := record _ _ hp' hg _ _ hreq

  exact ⟨ι, U, inferInstance, D, inferInstance, inferInstance, L,
    inferInstance, inferInstance, M, r.limit.beta, A, rfl, valid, grd⟩

end OAI.NumberTheory.BSD.RADCOM.C10
