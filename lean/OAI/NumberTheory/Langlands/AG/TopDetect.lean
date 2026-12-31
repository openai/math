module

public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.ChowModel

import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Local detection in top degree -/

public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space Cy

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k]
  {X Y : Space k} {f : Y ⟶ X} {d : ℕ}

lemma Op.eval_zero_at_top [Good X] [Good Y] (hf : BFlat f d)
    {α : Op f} (ha : α.HasDegree (-d))
    (h : ∀ y, iDim y = iDim (ptMap f y) + d →
      ∃ (Z : Space k) (j : Z ⟶ Y), OpenImm j ∧ y ∈ Set.range (ptMap j) ∧
        α.thenOp (flatOp j) = 0) :
    α.eval = 0 := by
  ext x
  obtain ⟨z,rfl⟩ := classMap_surjective _ x
  rw [← classMap_cut, LinearMap.zero_apply]
  suffices cut α z = 0 by rw [this, map_zero]
  induction z using Cy.inductionOn with
  | gen x =>
    ext y
    by_contra hy
    replace hy := Finsupp.mem_support_iff.mpr hy
    have h₁ := Cy.mem_graded.mp (cut_graded ha (gen_mem_graded.mpr rfl)) y hy
    have h₂ := carrier_cut α (gen x) (supported_carrier _ hy)
    rw [carrier_gen] at h₂
    have h₃ : iDim (ptMap f y) ≤ iDim x := dimLE_closurePt (CycleAPI.dim_finite X) x h₂
    obtain ⟨Z,j,hj,⟨z,rfl⟩,e⟩ := h y (by have := hf.dim_le y; omega)
    have hj' := hj.bsmooth.flat
    have := hj'.rep.source
    obtain ⟨w,_,ew,dw⟩ := FlatCyclesAPI.exists_pt hj' (y := z) le_rfl
    have hw := (mem_support_pull hj' (cut α (gen x)) w).mpr ⟨ew.symm ▸ hy,ew.symm ▸ dw⟩
    unfold thenOp at e
    rw [pull, cut_cut rfl ha hj'.degree (gen_mem_graded.mpr rfl), e, cut_zero] at hw
    · simp at hw
    rw [carrier_gen]
    simpa using (hj'.comp hf).dimLE_pre (dimLE_closurePt (CycleAPI.dim_finite X) x)
  | _ => simp [*]

lemma A.eval_zero_local [Good X] {α : A X} (ha : α.HasDegree 0)
    (h : ∀ x : X.Pt, ∃ (Z : Space k) (j : Z ⟶ X), OpenImm j ∧
        x ∈ Set.range (ptMap j) ∧ A.pull j α = 0) :
    α.eval = 0 := by
  refine Op.eval_zero_at_top (BSmooth.iso (𝟙 X)).flat (by simpa using ha) ?_
  intro x _
  obtain ⟨Z,j,hj,hx,e⟩ := h x
  refine ⟨Z,j,hj,hx,?_⟩
  unfold Op.thenOp
  rw [← Op.base_id (flatOp j),
    ← Op.interchange α (flatOp j) (.id _) hj.bsmooth.rep (.id_vert j)]
  unfold A.pull at e
  change α.base (.id_vert j) = 0 at e
  rw [e]
  rw [← Op.thenAsₗ_apply, map_zero]
  simp

lemma A.zero_local (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [ChowModelAPI k] {α : A X} (ha : α.HasDegree 0)
    (h : ∀ (T : Space k) [IsScheme T] (u : T ⟶ X) (t : T.Pt),
      ∃ (Z : Space k) (j : Z ⟶ T), OpenImm j ∧
        t ∈ Set.range (ptMap j) ∧ A.pull (j ≫ u) α = 0) :
    α = 0 := by
  apply A.ext
  intro T _ u x
  obtain ⟨V,_,m,hm⟩ := good_model p T
  have e := bequiv_of_model hm
  obtain ⟨x,rfl⟩ := (e.bijective (.id_horiz m)).2 x
  have hw := A.eval_zero_local (ha.pull (m ≫ u)) (by
    intro t
    simpa only [A.pull_comp] using h _ (m ≫ u) t)
  rw [cap_push e.proper, cap_apply, ← Op.base_eval, ← A.pull_apply, hw, map_zero]
  simp

@[expose] def FiberWide (f : Y ⟶ X) (s : Set Y.Pt) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (u : Spec (CommAlgCat.of k K) ⟶ X),
    ∃ (Z : Space k) (a : Z ⟶ Y) (b : Z ⟶ Spec (CommAlgCat.of k K)),
      IsPullback a b f u ∧ ∀ z : Z.Pt, ∃ z' ≤ z, ptMap a z' ∈ s

variable {s : Set Y.Pt} {T U V : Space k} {u : T ⟶ X} {v : U ⟶ Y} {g : U ⟶ T}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatCyclesAPI k] in
lemma FiberWide.base (h : FiberWide f s) (q : IsPullback v g f u) :
    FiberWide g (ptMap v ⁻¹' s) := by
  intro K _ _ w
  obtain ⟨Z,a,b,p,hw⟩ := h K (w ≫ u)
  obtain ⟨c,hc,hc'⟩ := q.exists_lift a (b ≫ w) (by rw [p.w,Category.assoc])
  refine ⟨Z,c,b,.of_right (by rwa [hc]) hc' q,fun z => ?_⟩
  obtain ⟨z',h',hz⟩ := hw z
  exact ⟨z',h',by rwa [Set.mem_preimage, ← ptMap_comp, hc]⟩

lemma FiberWide.top [Good X] [Good Y] (hf : BFlat f d) (h : FiberWide f s)
    (y : Y.Pt) (hy : iDim y = iDim (ptMap f y) + d) : y ∈ s := by
  generalize hx : ptMap f y = x
  induction x using Pt.inductionField with
  | point K x =>
    obtain ⟨Z,a,b,q,t⟩ := h K (ofPoint x)
    have : y ∈ Set.range (ptMap a) := by
      rw [q.range_ptMap, range_ptMap_ofPoint, Set.mem_preimage, hx]
      exact Set.mem_range_self _
    obtain ⟨z,rfl⟩ := this
    obtain ⟨z',hl,hz⟩ := t z
    have hdim := hf.dim_le (ptMap a z')
    rw [q.pt_comm, show ptMap b z' = ptMap b z from (ptSpec _).injective (Subsingleton.elim ..),
      ← q.pt_comm, ←hy] at hdim
    have := CycleAPI.t0 Y
    have le : ptMap a z' ≤ ptMap a z := Specializes.map hl (continuous_ptMap _)
    rcases le.eq_or_lt with e|e
    · rwa [←e]
    · exact False.elim ((iDim_lt (CycleAPI.dim_finite _) e).not_ge hdim)

lemma Op.zero_of_wide (hf : BFlat f d) {j : V ⟶ Y} (hj : OpenImm j)
    (hw : FiberWide f (Set.range (ptMap j)))
    {α : Op f} (ha : α.HasDegree (-d)) (h : α.thenOp (flatOp j) = 0) : α = 0 := by
  refine Op.ext ?_
  intro T U _ u v g q x
  have hg := hf.base q
  have := hg.rep.source
  rw [← Op.base_eval, Op.eval_zero_at_top hg (ha.base q), Op.zero_act]
  intro y hy
  obtain ⟨Z,w,l,t⟩ := obtain_pb j v
  refine ⟨Z,l,hj.base t,?_,?_⟩
  · rw [t.flip.range_ptMap]
    exact (hw.base q).top hg y hy
  rw [← flatOp_base hj.bsmooth.flat t]
  have e := Op.thenAs_base (e:=rfl) α (flatOp j) hf.rep hj.bsmooth.rep q t rfl (t.paste_vert q)
  unfold thenOp at h
  rw [h] at e
  unfold thenOp
  rw [← e]
  apply Op.ext
  intros
  rw [Op.base_act, Op.zero_act, Op.zero_act]

/-- Flat orientation agrees with push from a proper modification that is
an isomorphism over an open meeting each fiber in all generic points. -/
lemma post_flat_birational {f' : U ⟶ X} {t : U ⟶ Y} {j : V ⟶ Y}
    {a : V ⟶ U} (e : t ≫ f = f') (hf : BFlat f d) (hf' : BFlat f' d) (ht : BProper t)
    (hj : OpenImm j) (hw : FiberWide f (Set.range (ptMap j)))
    (q : IsPullback (𝟙 V) a j t) :
    (flatOp f').post t e = flatOp f := by
  apply sub_eq_zero.mp
  refine Op.zero_of_wide hf hj hw (Op.mem_graded.mp (Submodule.sub_mem _
    (Op.mem_graded.mpr (hf'.degree.post e)) (Op.mem_graded.mpr hf.degree))) ?_
  have ea : a ≫ f' = j ≫ f := by rw [← e, ← Category.assoc, ← q.w, Category.id_comp]
  have h := hj.bsmooth.flat
  rw [Op.thenOp, ← Op.thenAsₗ_apply, map_sub, LinearMap.sub_apply,
    Op.thenAsₗ_apply, Op.thenAsₗ_apply, Op.post_thenAs _ _ ht hf.rep h.rep q e rfl ea
      (Category.id_comp _), flatOp_base h q,
    flatOp_thenAs hf' (h.base q) ea, flatOp_thenAs hf h,
    Op.post_id _ (h.comp hf).rep, sub_self]

end OAI.NumberTheory.Langlands.AG
