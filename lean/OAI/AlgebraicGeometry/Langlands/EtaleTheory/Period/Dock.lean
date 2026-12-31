module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Anchor
public import OAI.NumberTheory.Langlands.AG.ChowLemma
import OAI.NumberTheory.Langlands.AG.DenseImage
import OAI.NumberTheory.Langlands.AG.IntegralChart

/-! Refining proper neighborhoods to integral models. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory NumberTheory.Langlands.AG Space

variable [ChowLemma] {X K T Y M : Spc}

private lemma cubic (hk : IsAffine K) {u : X ⟶ K} (hu : Proper u)
    {F : Type} [Field F] (x : spec F ⟶ X) :
    ∃ (Y : Spc) (a : Y ⟶ X) (y : spec F ⟶ Y),
      Reduced Y ∧ Proper a ∧ y ≫ a = x ∧ Cubical (a ≫ u) := by
  obtain ⟨W,r,y,hr,h,e⟩ := ChowLemma.through hk hu (Field.toIsField F) (x.app (𝟙 _))
  have := hk.scheme
  have := h.proper.finiteType.locallyFiniteType.representable.scheme
  obtain ⟨Y,j,i,e',_,red,hi⟩ := exists_dense_image (reduced_spec _) (ofPoint y)
  refine ⟨Y,i ≫ r,j,red,hi.finiteMap.proper.comp hr.proper, ?_, ?_⟩
  · rw [← Category.assoc,e',ofPoint_comp,e,ofPoint_app_id]
  · obtain ⟨n,v,hv,ev⟩ := h
    exact ⟨n,i ≫ v,hi.comp hv, by rw [Category.assoc,ev,Category.assoc]⟩

variable [IsScheme T] {g : K ⟶ T}

private lemma extend (hg : OpenImm g)
    {v : Y ⟶ K} (h : Cubical v) (red : Reduced Y)
    {m : M ⟶ T} (hm : Proper m) (f : Y ⟶ M) (e : f ≫ m = v ≫ g) :
    ∃ (L : Spc) (a : L ⟶ M) (j : Y ⟶ L),
      Proper a ∧ j ≫ a = f ∧ IsPullback j v (a ≫ m) g := by
  have hv := h.proper
  obtain ⟨n,i,hi,ei⟩ := h
  let b := i ≫ Cube.map n g
  have hb : Immersion b :=
    hi.immersion.comp (hg.base (Cube.pullback n g).flip).immersion
  let π := Cube.π n T
  have w : f ≫ m = b ≫ π := by
    unfold b π
    rw [e,Category.assoc,Cube.map_π, ← Category.assoc,ei]
  have hf := (ChowLemma.properCube n T).pb_fst m
  have := (hf.comp hm).finiteType.locallyFiniteType.representable.scheme
  obtain ⟨L,j,u,ej,d,r,c⟩ := exists_dense_image red (pb.lift f b w)
  let a := u ≫ pb.fst m π
  have ha : Proper a := c.finiteMap.proper.comp hf
  have ea : j ≫ a = f := by rw [← Category.assoc,ej]; rfl
  refine ⟨L,a,j,ha,ea,?_⟩
  have hj : Immersion j := by
    refine .of_comp ?_ (c.finiteMap.proper.comp (hm.pb_snd π)).separated
    rw [← Category.assoc,ej]
    exact hb
  refine hj.isPullback_dense d r (ha.comp hm).separated hg hv ?_
  rw [← Category.assoc,ea,e]

lemma dock [Concrete] (hg : OpenImm g) (hk : IsAffine K)
    {u : X ⟶ K} (hu : Proper u) (q : properSite.Pt X) :
    Anchor properSite (u ≫ g) q.x
      (fun y z f _ => Proper y ∧ IsPullback f (z ≫ u) y g) := by
  intro M N f w e
  have hm := Concrete.proper M.chart
  have hn := Concrete.proper N.chart
  obtain ⟨Y,b,t,r,hb,eb,h⟩ := cubic hk (hn.comp hu) N.t
  obtain ⟨L,a,j,ha,ej,sq⟩ := extend hg h r hm (b ≫ f) (by
    rw [Category.assoc,w]; rfl)
  have e' : (t ≫ j) ≫ a = M.t := by
    rw [Category.assoc,ej, ← Category.assoc t b f,eb,e]
  exact ⟨⟨L,a ≫ M.u,properChart (ha.comp hm),t ≫ j,
        by rw [← Category.assoc,e',M.w]⟩,
    ⟨Y,b ≫ N.u,properChart (hb.comp hn),t,by rw [← Category.assoc,eb,N.w]⟩,
    ⟨a,rfl,e'⟩,⟨b,rfl,eb⟩,j,sq.w,rfl,ej,ha.comp hm,sq⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
