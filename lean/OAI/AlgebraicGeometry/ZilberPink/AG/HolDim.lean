module

public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
import OAI.AlgebraicGeometry.ZilberPink.AG.Generic
import OAI.AlgebraicGeometry.ZilberPink.AG.MoreImm
import OAI.NumberTheory.Transcendence.Shared.AnalyticSard

/-!
# Dimension via holomorphic parametrization with countable fibers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

variable {X : Type} [Var X] {s : Set X}

lemma Comp.exists_open_zlc {t : Set X} (h : Comp s t) (hs : ZK s) :
    ∃ u, ZO u ∧ (t ∩ u).Nonempty ∧ s ∩ u = AG.zcl t ∩ u := by
  obtain ⟨u,hu,nu,ku⟩ := h.exists_open
  obtain ⟨v,hv,nv,kv⟩ := h.zi.exists_open (h.zk hs)
  refine ⟨_,hu.inter hv, h.zi.2 u v hu hv nu nv, ?_⟩
  exact Subset.antisymm
    (fun _ ⟨hy,hyu,hyv⟩ => ⟨subset_zcl (ku ⟨hy,hyu⟩),hyu,hyv⟩)
    (fun _ ⟨hy,hyu,hyv⟩ => ⟨h.subset (kv ⟨hy,hyv⟩),hyu,hyv⟩)

lemma ZK.exists_hasDim_patch (hs : ZK s) (hne : s.Nonempty) :
    ∃ u, ZO u ∧ ∃ x : ↥(s ∩ u), HasDim x (dimZ s) := by
  obtain ⟨t,h,d⟩ := exists_comp_dimZ hne
  obtain ⟨u,hu,nu,e⟩ := h.exists_open_zlc hs
  refine ⟨u,hu,?_⟩
  rw [e, ← d]
  have : Fact (ZLC (zcl t ∩ u)) := ⟨zc_zcl.zlc.inter hu.zlc⟩
  have n : (zcl t ∩ u).Nonempty := nu.mono (inter_subset_inter_left _ subset_zcl)
  have := n.to_subtype
  obtain ⟨x,hx⟩ := (dense_smoothPt (X := ↥(zcl t ∩ u))).nonempty

  have k := SmoothPt.hasDim hx (zi_univ_subtype.mpr (h.zi.zcl.inter hu n))
  rw [dimZ_subtype, h.zi.zcl.dimZ_inter hu n, dimZ_zcl] at k
  exact ⟨x,k⟩

open Module

private lemma uncountable_nhds {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {s : Set F} {x : F} (hx : s ∈ 𝓝 x) (hc : s.Countable) :
    finrank ℂ F = 0 := by
  rcases subsingleton_or_nontrivial F with h | h
  · exact finrank_zero_of_subsingleton
  have := Module.punctured_nhds_neBot ℂ F
  have := hc.to_subtype
  have := FiniteDimensional.complete ℂ F
  have hd : Dense (⋂ y : s, ({y.val} : Set F)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton) (fun _ => dense_compl_singleton _)
  obtain ⟨y,hy,hy'⟩ := hd.inter_nhds_nonempty hx
  exact (mem_iInter.mp hy ⟨y,hy'⟩ rfl).elim

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private lemma submersion_dim {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {g : E → F} {x : E} (hg : AnalyticAt ℂ g x)
    (hd : Function.Surjective (fderiv ℂ g x)) {u : Set E} (hu : u ∈ 𝓝 x)
    (hc : {w ∈ u | g w = g x}.Countable) :
    finrank ℂ F = finrank ℂ E := by
  let L := (fderiv ℂ g x).toLinearMap
  have d := L.finrank_range_add_finrank_ker.symm
  rw [LinearMap.range_eq_top.mpr hd, finrank_top] at d
  obtain ⟨e,xe,ee,_,ei⟩ := AnalyticSard.chart _ hg hd d
  rw [d, uncountable_nhds (x := (e x).2) _ (hc.image (fun w => (e w).2)), add_zero]
  have t : Tendsto (Prod.mk (e x).1) (𝓝 (e x).2) (𝓝 (e x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hu' : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ u :=
    ei.continuousAt (by rwa [e.left_inv xe])
  filter_upwards [t.eventually hu', t.eventually (e.open_target.mem_nhds (e.map_source xe))]
    with y hy hy'
  exact ⟨_,⟨hy,by rw [← ee, ← ee, e.right_inv hy']⟩, congrArg Prod.snd (e.right_inv hy')⟩

/-- Dimension via countable parametrizations with countable fibers. -/
lemma dimZ_hol_cover (hs : ZK s) (hne : s.Nonempty)
    [NormedSpace ℝ E] [Plots E] [IsHolModel E]
    {ι : Type*} [Countable ι] (u : ι → Set E) (f : ι → E → X)
    (hu : ∀ i, IsOpen (u i)) (hf : ∀ i, ∀ y ∈ u i, HolAt (f i) y)
    (hc : ∀ i x, {y ∈ u i | f i y = x}.Countable)
    (he : s = ⋃ i, f i '' u i) :
    dimZ s = finrank ℂ E := by
  classical
  obtain ⟨p,hp,a,e,ha⟩ := hs.exists_hasDim_patch hne
  let g (i) (y) := if h : f i y ∈ s ∩ p then (⟨f i y,h⟩ : ↥(s ∩ p)) else a
  let v (i) := {y ∈ u i | f i y ∈ s ∩ p ∧ g i y ∈ e.source}
  let t (i) := e ∘ g i
  have hv (i y) (hy : y ∈ v i) : v i ∈ 𝓝 y ∧ AnalyticAt ℂ (t i) y := by
    have hsp : ∀ᶠ z in 𝓝 y, f i z ∈ s ∩ p := by
      filter_upwards [(hu i).mem_nhds hy.1,
        (hf i y hy.1).continuousAt (hp.isOpen.mem_nhds hy.2.1.2)] with z hz hz'
      exact ⟨he.symm.subset (mem_iUnion.mpr ⟨i,z,hz,rfl⟩), hz'⟩
    have hg : HolAt (g i) y := regAt_subtype.mpr ((hf i y hy.1).congr
      (hsp.mono (fun z hz => by simp only [g, dite_eq_left hz])))
    refine ⟨?_, holAt_iff.mp ((e.regAt hy.2.2).comp hg)⟩
    exact ((hu i).eventually_mem hy.1).and (hsp.and
      (hg.continuousAt.eventually (e.open_source.eventually_mem hy.2.2)))
  by_contra h
  have hbad := isMeagre_iUnion (fun i => AnalyticSard.meagre (𝕜 := ℂ) (t i))
  apply not_isMeagre_of_isOpen e.open_target ⟨_, e.map_source ha⟩
  refine hbad.mono (fun b hb => ?_)
  obtain ⟨i,y,hy,hyb⟩ := mem_iUnion.mp (he.subset (e.symm b).prop.1)
  have hy' : f i y ∈ s ∩ p := hyb.symm ▸ (e.symm b).prop
  have gy : g i y = e.symm b := Subtype.ext (by simpa only [g, dite_eq_left hy'] using hyb)
  have yv : y ∈ v i := ⟨hy,hy',gy.symm ▸ e.map_target hb⟩
  obtain ⟨vy,ht⟩ := hv i y yv
  refine mem_iUnion.mpr ⟨i,y,⟨ht,?_⟩,by simp [t, gy, e.right_inv hb]⟩
  intro hd
  apply h
  simpa using submersion_dim ht hd vy ((hc i (f i y)).mono (by
    rintro z ⟨hz,hzy⟩
    have gz : g i z = g i y := e.injOn hz.2.2 yv.2.2 hzy
    exact ⟨hz.1, by simpa only [g, dite_eq_left hz.2.1, dite_eq_left hy'] using congrArg Subtype.val gz⟩))

end OAI.AlgebraicGeometry.ZilberPink.AG
