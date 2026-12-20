module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StabCost
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.FreezeCone
import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Basic

/-!
# WallFreezeTheory service
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob WallRep WallRep.Stab

private theorem exists_freeze [WallRayTheory] {J : Type} {C : Sheet} {W : WallRep C J}
    {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
    [Nontrivial J] [C.Coker] {p : Wall J}
    (g : W.Grows D ℓ p.v)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (hp : D.Step p) :
    ∃ V f, W.Freeze D p V f ∧ V.Laws D := by
  have clean {q : Wall J} (hq : D.Step q) (alt : p.Alt q) {A : HMat ℕ} (hA : D.Valid A) :
      (W.d q A).comap (W.im p (A+q.wt)) = W.im p A := by
    have b := dc.back hA hp
    have pb := cv.pullback dc loc l (.inl (g b)) b hp hq alt
    rw [sub_add_cancel, sub_add_eq_add_sub] at pb
    exact pb.comap_im
  obtain ⟨r,hr,ha,e⟩ := hp.exists_alt dc.one zero_le_one
  have h : Cost W D ℓ (W.im p) r p.t := by
    refine ⟨dc, loc, l, cv, l.im_subsys dc hp, hr, by rw [e]; simp,
      fun a => clean hr ha a, ?_⟩
    intro A hA
    obtain ⟨a,c,-,pr⟩ := (g hA).profile
    rw [← ha.1]
    refine ⟨_,_,pr, fun t ht => ?_⟩
    have b := dc.step' hA hp.ray ht
    have m : (W.into p _).Mono := g.mono dc loc l cv (dc.back b hp) hp
    have u := ℓ.arr_of_mono m
      (by rw [(l.into dc b hp).1]; exact loc (dc.back b hp))
    rw [(l.into dc b hp).1] at u
    exact u.trans (((pr.add dc ht).sub dc hp.scalar).len dc)
  obtain ⟨V,x,sv⟩ := h.exists_stable
  exact ⟨V, unit W _ x, {
    toHom := h.hom sv
    kills := {
      zero := fun a => h.zero sv hp (fun _ _ => le_rfl) a
      alt := fun hq alt =>
        h.inverts sv hq (alt.1.symm.trans ha.1) (fun _ a => clean hq alt a)
    }
    ker := fun a => h.ker sv a
    epi := fun a => by simpa [Wall.wt, e, ha.1] using h.epi sv a
  }, h.lv sv⟩

public theorem wall_freeze_theory [WallRayTheory] : WallFreezeTheory where
  toWallRayTheory := inferInstance
  lift fz dc hp l lv :=
    let ⟨_,h⟩ := with_freeze fz dc hp l lv; h.lift
  uniq fz dc hp l lv :=
    let ⟨_,h⟩ := with_freeze fz dc hp l lv; h.uniq
  freeze_cover fz dc hp l lv :=
    let ⟨_,h⟩ := with_freeze fz dc hp l lv; h.resolution.cover
  keeps fz dc hp l lv :=
    let ⟨_,h⟩ := with_freeze fz dc hp l lv; h.keeps
  mark fz dc hp l lv :=
    let ⟨_,h⟩ := with_freeze fz dc hp l lv; h.mark
  exists_freeze := exists_freeze

end OAI.NumberTheory.BSD.RADCOM
