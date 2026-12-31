module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Section
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Point
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QDuality

import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts

/-!
# Detecting operators in low degree
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)]
local notation "p" => ringChar k

private def check (α : A X) (d : ℤ) :=
  d < 0 ∨ (d = 0 ∧ IsAlgClosed k ∧ ∀ x : pt k ⟶ X, A.pull x α = 0)

private lemma up {d}
    (h : ∀ (T : Space k) [QP T] (α : A T), α.HasDegree d → check α d → α = 0)
    {α : A X} (ha : α.HasDegree d) (hh : check α d) : α = 0 := by
  refine Op.ext_perf p ?_
  intro T U _ u v g sq z
  have he := (PerfectEquiv.proj («p» := p) T).homotopy_rep (BMLaws.rep_good _)
  let m := perfection.proj p T
  obtain ⟨β,e⟩ := (he.bhomotopy.bijective (.iso _) (.id_vert m)).surjective (A.pull u α)
  have db := he.bhomotopy.degree (.iso _) (.id_vert m) (α := β) (e.symm ▸ ha.pull u)
  change A.pull m β = A.pull u α at e
  have : IsPerfect p (pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(),rfl⟩⟩⟩
  have hb : check β d := by
    rcases hh with h|⟨h,ac,k⟩
    · exact .inl h
    refine .inr ⟨h,ac,fun x => ?_⟩
    rw [← perfection.homLift_proj p x, A.pull_comp, e, ← A.pull_comp, k]
  have eq : α.base (.id_vert u) = (0 : A X).base (.id_vert u) := by
    change A.pull u α = A.pull u 0
    rw [← e,h _ _ db hb,map_zero,map_zero]
  obtain ⟨_,a,b⟩ := sq.exists_lift u (𝟙 _) (by simp)
  rw [α.act_transport (.id_vert u) sq a b,(0 : A X).act_transport (.id_vert u) sq a b]
  rw [← Op.base_eval, ← Op.base_eval (0 : A X), eq]

variable [GLengthAPI k] [QDuality k]

lemma detect_zero_smooth [IsAlgClosed k] [QP X] {n} (h : Whole X n)
    (hs : Smooth (toPt X)) {α : A X} (ha : α.HasDegree 0)
    (hh : ∀ x : pt k ⟶ X, A.pull x α = 0) : α = 0 := by
  obtain ⟨n,rfl,hn⟩ := h.pure
  obtain ⟨r,e⟩ := h.span (z := α.eval (topClass X n))
    (by simpa using! ha (.id_horiz _) (top_grade X n))
  have w : α = r • (1 : A X) := (QDuality.top hn hs).ext (by
    rw [e,A.one_def,Op.eval,Op.smul_act,LinearMap.smul_apply, Op.unit_act])
  have ⟨t,_⟩ := h.generic
  obtain ⟨y,-⟩ := (FTSep.finiteType X).locallyFiniteType.exists_ratPt
    isOpen_univ.isLocallyClosed ⟨t,trivial⟩
  specialize hh ((ptIso k).hom ≫ ofPoint y)
  rw [w,map_smul,map_one,A.one_def] at hh
  have v := congrArg (fun a => Op.eval a (ptClass k)) hh
  rw [Op.eval,Op.smul_act,LinearMap.smul_apply, Op.unit_act, Op.eval, Op.zero_act,
    LinearMap.zero_apply] at v
  rw [w,(smul_eq_zero.mp v).resolve_right ptClass_ne_zero,zero_smul]

variable [Refinement k] [RedAPI k] [GPushAPI k] [GBasic k] [QOps k] [SoberAPI k] [WindowAPI k]

private lemma detect {α : A X} {d} (ha : α.HasDegree d) (hh : check α d) : α = 0 := by
  refine up ?_ ha hh
  intro Y _ β hb g
  rcases g with hd|⟨rfl,_,h⟩
  · refine whole_id_ext ?_
    intro T _ u n ht
    have hx := hb (.id_vert u) (top_grade T n)
    rw [ch_grade_span] at hx
    rw [Op.zero_act,LinearMap.zero_apply]
    exact show _ ∈ (⊥ : Submodule ℚ (CH T)) from Submodule.span_le.mpr (by
      rintro _ ⟨x,e,rfl⟩
      have := ht.bound x
      change iDim x = n - d at e
      omega) hx
  · refine whole_id_ext_local hb (by intro; intros; simp) ?_
    intro T _ u n ht
    obtain ⟨U,_,j,hj,hd,w,s⟩ := WindowAPI.shrink ht
    refine ⟨_,inferInstance,j,hj,hd,w,?_⟩
    rw [← Op.base_eval, ← Op.base_eval]
    congr 2
    change A.pull _ _ = A.pull _ 0
    rw [map_zero]
    exact detect_zero_smooth w s (hb.pull _) (fun _ => (A.pull_comp ..).symm.trans (h _))

theorem detectAPI : OpDetectAPI k :=
  ⟨fun h g => detect h (.inl g), fun h g => detect h (.inr ⟨rfl,inferInstance,g⟩)⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
