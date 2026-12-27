module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Wings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ExposureBounds

/-!
# Exactness at wide stars
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

namespace Valid

open Truss
open scoped QuickProLimit

attribute [local instance_reducible] IP.const PIP.const

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X)

variable (s : Scene)

lemma bG_rich : Rich (x.bG s) :=
  (x.g_tests.post Pro.const).rich_test s

lemma bL_rich : Rich (x.bL s) :=
  (x.l_tests.post Pro.const).rich_test s

lemma bK_rich : Rich (x.bK s) :=
  x.k_tests_impl.rich_test s

lemma bC_rich (a) : Rich (x.bC s a) :=
  ((x.restricted_tests _ a).post Pro.const).rich

lemma bE_rich (a) : Rich (x.bE s a) :=
  ((x.e_stripe_tests _ a).post Pro.const).rich

lemma bStep_rich (I) : Rich (x.bStep s I) :=
  ((x.slice_tests _ I).post PIP.const).rich

lemma hat_stripe_rich (a) : Rich (x.hatMove.stripe (p.crew s) a) :=
  (x.hat_stripe_tests _ a).rich

lemma wGE_ses (a) :
    IsSES (x.wCG s a) (x.wGE s a) :=
  (x.bC_rich s a).ses (x.bG_rich s) (x.bE_rich s a) _ _
    (fun j => (x.ge_ses (p.hand j) a).map Pro.const)

lemma wGS_ses (I : Slab) (h : I.lo ≤ I.hi) :
    IsSES (x.wRaise s h) (x.wCG s I.hi ≫ x.wGS s I) := by
  have eq : limMap (x.bCG s I.hi ≫ x.bGS s I) = x.wCG s I.hi ≫ x.wGS s I :=
    lim.map_comp _ _
  rw [← eq]
  refine (x.bC_rich s I.lo).ses (x.bC_rich s I.hi) (x.bStep_rich s I) _ _ (fun j => ?_)
  change IsSES _ (Pro.const.map (x.gcIn (p.hand j) I.hi) ≫
    Pro.const.map (x.gSee (p.hand j) I))
  rw [← Pro.const.map_comp, x.gcIn_see]
  exact (x.gcSee_ses (p.hand j) h).map Pro.const

lemma wCtrim_epi {s t : Scene} (k : Trim s t) (a) : Epi (x.wCtrim k a) :=
  (x.bC_rich s a).trim_epi k

lemma wG_ip : Pro.const.essImage (x.wG s) :=
  ess _ (x.bG_rich s).toSubdivision (fun _ => Pro.const.obj_mem_essImage _)

lemma wE_ip (a) : Pro.const.essImage (x.wE s a) :=
  ess _ (x.bE_rich s a).toSubdivision (fun _ => Pro.const.obj_mem_essImage _)

lemma wL_ip : Pro.const.essImage (x.wL s) :=
  ess _ (x.bL_rich s).toSubdivision (fun _ => Pro.const.obj_mem_essImage _)

lemma wStep_const (I) : PIP.const.essImage (x.wStep s I) :=
  ess _ (x.bStep_rich s I).toSubdivision (fun _ => PIP.const.obj_mem_essImage _)

/-- Wide-star cokernel already in the inner pro. -/
lemma w_fixed_laurent (a) :
    PIP.ofPro.essImage (cokernel (x.wCG s a ≫ x.wGL s)) := by
  have eq : limMap (x.bCG s a ≫ x.bGL s) = x.wCG s a ≫ x.wGL s :=
    lim.map_comp _ _
  rw [← eq]
  have short (j : p.Crew s) : (x.bCG s a ≫ x.bGL s).app j =
      Pro.const.map (x.gcIn (p.hand j) a ≫ x.gl.app (p.hand j)) :=
    (Pro.const.map_comp _ _).symm
  refine cok_ess _ (x.bC_rich s a) (x.bL_rich s) _ (fun j => ?_) (fun j => ?_)
  · rw [short]
    exact Pro.const.map_mono (x.gcIn (p.hand j) a ≫ x.gl.app (p.hand j))
  · rw [short]
    obtain ⟨T,⟨i⟩⟩ := x.fixed_laurent (p.hand j) a
    exact ⟨T, ⟨Pro.const.mapIso i ≪≫ PreservesCokernel.iso Pro.const _⟩⟩

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
