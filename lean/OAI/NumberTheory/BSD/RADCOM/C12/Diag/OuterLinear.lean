module

public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map

/-! Linearity of the outer bridge. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here]
  {F : W.Strong V} {L : Joint U V D}

instance (o : OuterData F L) (K : Type*) [Field K]
    [W.Linear K] [V.Linear K] [D.Linear K] [F.Linear K] [L.Linear K] :
    o.g.Linear K where
  sca X d a := by
    obtain ⟨Y,hy,hY⟩ := UP.ob_lift X
    obtain ⟨P,hl,-,hn,hp⟩ := o.surj (o.g.link X) hy (by rwₒ [Map.src_link, hY])
    have h := o.arr_link P P (f := fun i => (Y i).sca a)
      (EventuallyEq.of_eq hn) (EventuallyEq.of_eq hn) (.of_forall fun _ => by wt)
    rwₒ [hl, UP.arr_sca hy, hY, Map.link_arr] at h
    have h' := h.congr (show _ =ᶠ[U] (fun i => (P.g.src i).sca a) from by
      filter_upwards [P.b.eta_src] with i hi
      unfold Pack.src at hp
      rwₒ [Map.arr_sca, Map.arr_sca, ← hi, hp, F.eta_ob, W.νη_ob])
    have eq : P.g.tgt = o.g.ob X := by
      refine P.b.eta_tgt.symm.trans ((o.tgt_link P).symm.trans ?_)
      rwₒ [hl, Map.tgt_link]
    rw [← h'.eq, ← eq]
    change P.g.toLink.arr P.g.toLink (UP.arr U _) = _
    rw [UP.arr_sca P.g.fits]
    exact P.g.toLink.arr_sca a

end OAI.NumberTheory.BSD.RADCOM.Diag
