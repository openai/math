module

public import OAI.NumberTheory.Langlands.AG.Approximation
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
import OAI.NumberTheory.Langlands.AG.ChowSquare
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Working in top degree

`Thrust.ext`: detection of operations by Zariski covers, in top degree relative to
  a Strong base. Used to detect the specialization correspondence in raw frames
  (Paper 4). One must not try to detect lower-degree classes this way.
-/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space TopologicalSpace

variable {k : Type} [Field k]
  (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace Thrust

open Langlands

private lemma gen [ChowBM k] [Biv (Space k)] [CycleAPI k] :
    TopGenerates (DimLE (k:=k)) := by
  intro X _ s h w
  refine ch_induction w s.zero_mem (fun _ _ => s.add_mem) (fun _ _ => s.smul_mem _) ?_
  intro x
  let f := locus.incl (closure {x})
  have hf : BProper f := locus.proper isClosed_closure
  refine h _ f hf _ ?_ _ (CycleAPI.germ_grade x)
  rw [DimLE,iDim,dimBound_natCast,dim_le_nat (CycleAPI.dim_finite _)]
  rintro y -
  change iDim y ≤ iDim x
  rw [← hf.iDim]
  exact dimLE_closurePt (CycleAPI.dim_finite X) x (locus.mem y)

variable {X Y : Space k} {f : Y ⟶ X} {d : ℤ}

private lemma local_lift {M B : Space k} [IsScheme M] (v : M ⟶ Y)
    {b : B ⟶ Y} (hb : ZarSurj b) (t : M.Pt) :
    ∃ (A : Space k) (j : A ⟶ M) (a : A ⟶ B), OpenImm j ∧
      t ∈ Set.range (ptMap j) ∧ a ≫ b = j ≫ v := by
  obtain ⟨A,x,hx,q,rfl⟩ := IsScheme.exists_chart t
  obtain ⟨s,hs,y,e⟩ := (hb (v.app x) q).exists_away
  obtain ⟨r,hr⟩ := exists_primeMap_toAway hs
  refine ⟨_,_,ofPoint y,hx.away s, ?_, ?_⟩
  · rw [range_ptMap_ofPoint]
    exact ⟨r, by rw [point_map, hr]⟩
  · rw [ofPoint_comp, ofPoint_comp, v.naturality, e]

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k]
variable {Z B : Space k}

private lemma ch_local [Good Y] (hd : DimLE Y d) {x y : CH Y}
    (hx : x ∈ grade Y d) (hy : y ∈ grade Y d)
    (h : ∀ t : Y.Pt, ∃ (M : Space k) (j : M ⟶ Y), OpenImm j ∧
      t ∈ Set.range (ptMap j) ∧ (flatOp j).eval x = (flatOp j).eval y) :
    x = y := by
  have ht : Set.univ ⊆ dimLE Y d := by
    rcases d with d|d
    · exact (dim_le_nat (CycleAPI.dim_finite _) d).mp hd
    · intro y _
      exact (WithBot.coe_ne_bot ((dim_le_iff.mp hd y).antisymm bot_le)).elim
  apply sub_eq_zero.mp
  obtain ⟨z,hz,e⟩ := Cy.classMap_surj ((grade Y d).sub_mem hx hy)
  rw [← e]
  suffices z = 0 by rw [this, map_zero]
  ext t
  obtain ⟨M,j,hj,⟨t,rfl⟩,e'⟩ := h t
  have f := hj.bsmooth.flat
  have := f.rep.source
  have tl : Set.univ ⊆ dimLE M d := by simpa using f.dimLE_pre ht
  have v : Cy.pull j z = 0 :=
    Cy.classMap_inj tl (by simpa using Cy.pull_graded f hz) (Submodule.zero_mem _)
      (by rw [Cy.classMap_pull, e, map_sub, e', sub_self, map_zero])
  have tdim : iDim t = iDim (ptMap j t) + ↑(0:ℕ) := by
    refine le_antisymm (f.dim_le t) ?_
    simpa using CycleAPI.ptMap_le j t
  change z _ = 0
  by_contra h
  have := (Cy.mem_support_pull f z t).mpr ⟨Finsupp.mem_support_iff.mpr h, tdim⟩
  simp [v] at this

variable {g : Z ⟶ Y} {α β : Op g} {Z' : Space k}
    {b : B ⟶ Y} {g' : Z' ⟶ B} {w : Z' ⟶ Z}

private lemma eval_local {T U : Space k} [Good T] [IsScheme T] [Good U]
    {v : T ⟶ Y} {u : U ⟶ Z} {q : U ⟶ T} (sq : IsPullback u q g v)
    (ha : α.HasDegree 0) (hb : β.HasDegree 0) (bd : DimLE U d)
    (cover : ZarSurj b) (s : IsPullback w g' g b)
    (h : α.base s = β.base s) (x : CH T) (hx : x ∈ grade T d) :
    α.act sq x = β.act sq x := by
  refine ch_local bd (by simpa using ha sq hx) (by simpa using hb sq hx) ?_
  intro t
  obtain ⟨A,j,a,hj,ht,e⟩ := local_lift v cover (ptMap q t)
  let sb := pb.isPullback q j
  refine ⟨_,_, hj.base sb.flip, by rw [sb.range_ptMap]; exact ht, ?_⟩
  obtain ⟨r,sr,er⟩ := map_pb (sb.paste_horiz sq) s e
  have he : (α.base sq).base sb = (β.base sq).base sb := by
    rw [Op.base_base, Op.base_base]
    have t := congrArg (·.base sr) h
    simpa only [Op.base_base, er, e] using t
  have := hj.bsmooth.rep.source
  rw [← flatOp_base hj.bsmooth.flat sb.flip, Op.base_eval,
    ← Op.base_eval α, ← Op.base_eval β, ← (α.base sq).exchange _ sb,
    ← (β.base sq).exchange _ sb, ← Op.base_eval (α.base sq),
    ← Op.base_eval (β.base sq), he]

include p in
private lemma eval_model [ChowModelAPI k] {T U : Space k} [Good T]
    {v : T ⟶ Y} {u : U ⟶ Z} {q : U ⟶ T} (sq : IsPullback u q g v) (hg : BRep g)
    (ha : α.HasDegree 0) (hb : β.HasDegree 0) (bd : DimLE U d)
    (cover : ZarSurj b) (s : IsPullback w g' g b)
    (h : α.base s = β.base s) (x : CH T) (hx : x ∈ grade T d) :
    α.act sq x = β.act sq x := by
  obtain ⟨A,_,m,hm⟩ := good_model p T
  have em := bequiv_of_model hm
  let t := pb.isPullback q m
  have hd : DimLE (pb q m) d := by
    rwa [DimLE, dim_of_homeo (hm.base t.flip).isHomeomorph.homeomorph]
  have := hg (t.paste_horiz sq)
  rw [← em.push_op (.id_horiz m) x,
    α.natural (t.paste_horiz sq) sq em.proper rfl rfl t.w,
    β.natural (t.paste_horiz sq) sq em.proper rfl rfl t.w,
    eval_local (t.paste_horiz sq) ha hb hd cover s h _
      (by simpa using em.op_degree (.id_horiz m) hx)]

include p in
lemma ext [ChowModelAPI k]
    (ha : α.HasDegree 0) (hb : β.HasDegree 0)
    {θ : Op f} (hy : θ.Strong (-d)) (hg : BRep g)
    (bd : RelBound DimLE (g ≫ f) d)
    (cover : ZarSurj b) (s : IsPullback w g' g b)
    (h : α.base s = β.base s) :
    α = β := by
  apply hy.cancel hg rfl
  refine Op.ext_of_top gen ?_
  intro T U _ u v q t r hr x hx
  have d := bd t r hr
  obtain ⟨M,_,_,s₁⟩ := obtain_pb f u
  obtain ⟨_,s₂,e⟩ := split_pb t s₁
  have := hy.rep s₁
  have := hg s₂
  rw [Op.thenAs_act θ α hy.rep hg s₁ s₂ e, Op.thenAs_act θ β hy.rep hg s₁ s₂ e]
  exact eval_model p s₂ hg ha hb d cover s h _ (by simpa using hy.degree s₁ hx)

end Thrust

end OAI.NumberTheory.Langlands.AG
