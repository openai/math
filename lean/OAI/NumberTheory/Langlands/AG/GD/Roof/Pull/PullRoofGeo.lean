module

public import OAI.NumberTheory.Langlands.AG.GD.PullRoof
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.SpaceZariski
import OAI.NumberTheory.Langlands.AG.StageTower
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Geometry of roof base change
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Roof.Pull

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [Field k]
  {Y Z B : Space k} {H : GD Y} {I : GD Z}
  {r : Roof (discrete B) I} {g : Y ⟶ Z} {a : Map H I g}
  (u : r.Pull a)

private lemma shrink {U : Space k} (j : U ⟶ r.U) :
    ∃ i, IsPullback i (pb.snd u.p (j ≫ r.src)) u.q j ∧ i ≫ u.s.src = pb.fst _ _ := by
  let i := u.low.flip.lift (pb.fst u.p (j ≫ r.src)) (pb.snd _ _ ≫ j)
    (by rw [Category.assoc, pb.condition])
  have e : i ≫ u.s.src = _ := u.low.flip.lift_fst ..
  exact ⟨i,.of_right (by rw [e]; exact pb.isPullback ..)
    (u.low.flip.lift_snd ..) u.low.flip,e⟩

lemma uc (hr : ZarSurj r.src) (h : UniversallyClosed g) : UniversallyClosed u.p := by
  apply TargetLocal.of_surj UniversallyClosed u.rel hr
  obtain ⟨i,sq,-⟩ := u.shrink (𝟙 _)
  exact (h.base u.high).base sq

variable [AmpleAPI]

lemma relAmple [IsScheme B] (hr : ZarSurj r.src) {L : QC.Line u.C}
    (h : RelAmple u.q (L.pull u.s.src)) : RelAmple u.p L := by
  apply RelAmple.of_local u.rel
  intro x
  obtain ⟨_,j,o,m⟩ := hr.open_section x
  obtain ⟨_,sq,e⟩ := u.shrink j
  exact ⟨_,_,o,m,by rw [← e]; exact h.base sq⟩

lemma perfectQP [ChartedAPI k] [ChartedExtra k]
    (hr : ZarSurj r.src) (hb : PerfectQP B)
    (hy : Charted Y) (hz : Charted Z) {L : QC.Line u.C} (ha : Ample L) :
    PerfectQP u.C := by
  have := hb.qcSepScheme
  have := ha.isScheme
  obtain ⟨p,hp,hp',hp'',-⟩ := show PerfectQP B from hb
  refine Charted.perfectQP ?_ ha
  refine Charted.of_charts p inferInstance ha.separated.diagonal.immersion ha.compact ?_
  intro x
  obtain ⟨V,j,o,y,m⟩ := hr.open_section (ptMap u.p x)
  obtain ⟨i,sq,-⟩ := u.shrink j
  obtain ⟨_,f,hf,surj⟩ := (hy.pullback (hb.openImm o).charted hz (sq.paste_horiz u.high)).atlas
  obtain ⟨z,e,-⟩ := (pb.isPullback ..).exists_pt x y m.symm
  obtain ⟨w,rfl⟩ := surj z
  exact ⟨_, f ≫ pb.fst _ _, ⟨hf.domain,hf.etale.comp (o.base (pb.isPullback ..).flip).etale⟩,
    w, by rw [ptMap_comp]; exact e⟩

end OAI.NumberTheory.Langlands.AG.GD.Roof.Pull
