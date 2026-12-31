module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Crown
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Transport of crowns and finite interpolation -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Crown

open CategoryTheory Function NumberTheory.Langlands.AG Space

variable {S : Site} [S.Spatial] {X Y : Spc} {C : Set X.Pt} (c : S.Crown C)

include c

public lemma iso (i : Y ≅ X) : S.Crown (ptMap i.hom ⁻¹' C) where
  compact := (ptHomeo i).isCompact_preimage.mpr c.compact
  detect U ho sub y := by
    have h := c.detect _ (ho.preimage (ptHomeo i).symm.continuous) (fun x hx =>
      sub (by
        change (ptHomeo i) ((ptHomeo i).symm x) ∈ C
        rwa [Homeomorph.apply_symm_apply])) ((ptHomeo i) y)
    simpa only [Set.mem_preimage, Homeomorph.symm_apply_apply] using h
  sep hx hy ne := by
    obtain ⟨U,o,m,n⟩ := c.sep hx hy (fun e => ne ((ptHomeo i).injective e))
    exact ⟨_,o.preimage (ptHomeo i).continuous,m,n⟩
  refine {U u} hu p hp := by
    obtain ⟨V,o,g,⟨a,t⟩,hg,rfl⟩ := c.refine (S.comp hu
      (Spatial.chart (OpenImm.of_isIso i.hom))) p (by
        change ((p.map u).map i.hom).loc ∈ C; rwa [Pt.loc_map])
    let W := ptMap i.hom ⁻¹' V
    have o' : IsClopen W := o.preimage (continuous_ptMap _)
    let v := (X.onSet V).ι
    let w := (Y.onSet W).ι
    obtain ⟨f,hf⟩ := (openImm_onSet o.2).exists_lift (w ≫ i.hom) (by
      rw [range_ptMap_onSet]; rintro _ ⟨z,rfl⟩
      rw [ptMap_comp]
      exact (Set.ext_iff.mp (range_ptMap_onSet W) _).mp ⟨z,rfl⟩)
    obtain ⟨s,hs⟩ := (openImm_onSet o'.2).exists_lift (t ≫ g ≫ u) (by
      rw [range_ptMap_onSet]; rintro _ ⟨z,rfl⟩
      change ptMap i.hom _ ∈ V
      rw [← ptMap_comp, Category.assoc, Category.assoc,hg,ptMap_comp]
      exact (Set.ext_iff.mp (range_ptMap_onSet V) _).mp ⟨_,rfl⟩)
    have := (openImm_onSet o.2).mono
    have e : s ≫ f = t := by
      rw [← cancel_mono v, Category.assoc, hf, ← Category.assoc, hs,
        Category.assoc, Category.assoc, hg]
    refine ⟨W,o',f ≫ g,⟨a,s⟩,?_, ?_⟩
    · rw [← cancel_mono i.hom, Category.assoc, Category.assoc,hg]
      exact hf
    · exact congrArg (Pt.mk a) (congrArg (· ≫ g) e)

public lemma interpolate (F : Sh S X) {ι : Type*} [Finite ι]
    (p : ι → S.Pt X) (hp : ∀ i, (p i).loc ∈ C)
    (inj : Injective (fun i => (p i).loc)) (x : ∀ i, F.pt (p i)) :
    ∃ s : F.gammaObj, ∀ i, s.val (p i) = x i := by
  let P (U : Set X.Pt) := ∃ s : F.gammaObj, ∀ i, (p i).loc ∈ U → s.val (p i) = x i
  have local' (z) (hz : z ∈ C) : ∃ U, IsClopen U ∧ z ∈ U ∧ P U := by
    choose V ho m n using fun i : {i // z ≠ (p i).loc} => c.sep hz (hp _) i.2
    refine ⟨⋂ i, V i, isClopen_iInter_of_finite ho, Set.mem_iInter.mpr m, ?_⟩
    have eq i (h : (p i).loc ∈ ⋂ i, V i) : z = (p i).loc := by
      by_contra e
      exact n ⟨i,e⟩ (Set.mem_iInter.mp h ⟨i,e⟩)
    by_cases h : ∃ i, z = (p i).loc
    · obtain ⟨i,e⟩ := h
      obtain ⟨s,hs⟩ := c.onto F (p i) (hp _) (x i)
      exact ⟨s,fun j hj => by obtain rfl := inj (e.symm.trans (eq j hj)); exact hs⟩
    · exact ⟨0, fun i hi => (h ⟨i,eq i hi⟩).elim⟩
  obtain ⟨I,V,-,o,uniq,h⟩ := c.partition
    (by rintro _ _ ⟨s,h⟩ _ sub; exact ⟨s,fun i hi => h i (sub hi)⟩) local'
  choose s hs using h
  obtain ⟨t,ht⟩ := (F.partition_Γ (partition_onSet V (fun i => (o i).2) uniq)).2
    (fun i => F.gammaPull _ (s i))
  refine ⟨t,fun i => ?_⟩
  obtain ⟨j,hj,-⟩ := uniq (p i).loc
  obtain ⟨q,hq⟩ := S.map_lift (Spatial.chart (openImm_onSet (o j).2)) (p i)
    (by rwa [range_ptMap_onSet])
  rw [← hs j i hj, ← hq]
  exact congrArg (fun s => s.val q) (congrFun ht j)

omit c in
public lemma detect_all (F : Sh S X) (s t : F.gammaObj)
    (h : ∀ x : X.Pt, ∃ p, p.loc = x ∧ s.val p = t.val p) : s = t := by
  apply Subtype.ext
  funext p
  obtain ⟨q,e,eq⟩ := h p.loc
  obtain ⟨U,u,hu,he,q,rfl⟩ := F.eq_local s.prop t.prop q eq
  obtain ⟨r,rfl⟩ := S.map_lift hu p ⟨_,(q.loc_map u).symm.trans e⟩
  exact he r

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Crown
