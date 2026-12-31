module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Generic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.NoetherianConnected

/-!
# Spatial sites

For the concrete sites, probe topology is just ordinary point topology pulled back.
In particular a connected locally Noetherian scheme is a path base.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Filter Topology NumberTheory.Langlands.AG Space

namespace Site

open NumberTheory.Langlands

variable {S : Site} [S.Spatial] {X : Spc}

variable (S X)

instance [Nonempty X.Pt] : Nonempty (S.Pt X) := by
  obtain ⟨p,_⟩ := S.loc_surjective X (Classical.ofNonempty)
  exact ⟨p⟩

instance [PreconnectedSpace X.Pt] : PreconnectedSpace (S.Pt X) where
  isPreconnected_univ := (S.loc_isInducing X).isPreconnected_image.mp (by
    rw [Set.image_univ, Set.range_eq_univ.mpr (S.loc_surjective X)]
    exact isPreconnected_univ)

instance [ConnectedSpace X.Pt] : ConnectedSpace (S.Pt X) where
  toNonempty := inferInstance

variable {S X}

lemma Pt.affine_near [IsScheme X] (p : S.Pt X) {P : S.Pt X → Prop}
    (h : ∀ᶠ q in 𝓝 p, P q) :
    ∃ c : AG.Chart X, p.loc ∈ c.range ∧ ∀ q, P (Pt.map q c.ι) := by
  obtain ⟨u,hu,hP⟩ := (p.near_iff_loc _).mp (Pt.eventually_iff.mp h)
  obtain ⟨v,sub,ov,hp⟩ := mem_nhds_iff.mp hu
  obtain ⟨A,x,hx,hp',r⟩ := IsScheme.exists_chart_subset ov hp
  let c : AG.Chart X := ⟨A,x,hx⟩
  refine ⟨c,hp',fun q => hP (sub (r ?_))⟩
  change (q.map c.ι).loc ∈ c.range
  rw [Pt.loc_map, ← c.range_ptMap]
  exact Set.mem_range_self _

instance : S.Generic where
  point _ _ _ := inferInstance
  shrink {A} _ _ {p} _ h := by
    obtain ⟨c,hp,k⟩ := p.affine_near h
    exact ⟨_, c.isDomain_of_irreducible (reduced_spec A) ⟨_,hp⟩,
      c.isChart.isNoetherianRing,c.ι,c.openImm,k⟩

variable (S X)

lemma refinable [LocNoetherianScheme X] : S.Refinable X := by
  intro Y u hu p
  have := (Spatial.et hu).smooth.locallyFinitePresentation.locallyFiniteType.locNoetherian
  let V := (Y.onSet (connectedComponent p.loc)).space
  let i : V ⟶ Y := (Y.onSet _).ι
  have hi : OpenImm i := openImm_onSet isOpen_connectedComponent
  have hc : S.Chart i := Spatial.chart hi
  obtain ⟨q,e⟩ := S.map_lift hc p (by
    rw [range_ptMap_onSet]
    exact mem_connectedComponent)
  have : ConnectedSpace V.Pt :=
    { toNonempty := ⟨q.loc⟩
      isPreconnected_univ := hi.pt.isInducing.isPreconnected_image.mp (by
        rw [Set.image_univ,range_ptMap_onSet]
        exact isPreconnected_connectedComponent) }
  exact ⟨_,i,hc,inferInstance,q,e⟩

lemma pathBase [LocNoetherianScheme X] [ConnectedSpace X.Pt] : S.PathBase X :=
  ⟨inferInstance,S.refinable X⟩

lemma pathBase_spec (K : Type) [Field K] : S.PathBase (spec K) :=
  S.pathBase _

end Site

variable {X : Spc} {P : PullPredicate X} {S : Site}

lemma Stratified.field (h : Stratified P) {K : Type} [Field K] (u : spec K ⟶ X) : P u := by
  obtain ⟨B,_,_,v,hv,k⟩ := h u
  have : Subsingleton (spec K).Pt := (ptSpec _).injective.subsingleton
  obtain ⟨t,e⟩ := hv.exists_lift (𝟙 _) (fun _ _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩)
  specialize k t
  rwa [← Category.assoc, e, Category.id_comp] at k

lemma Stratified.probe [S.Geo] (h : Stratified P) (p : S.Pt X) : P p.x := by
  obtain ⟨p,u⟩ := p
  change P u
  obtain ⟨K,e⟩ := Site.Geo.field p
  revert u
  rw [e]
  exact h.field

lemma Sh.Constructible.finite [S.Geo] {F : Sh S X}
    (h : F.Constructible) (p : S.Pt X) : Finite (F.pt p) :=
  (h.stratified.probe p).finite ⟨p.probe,𝟙 _⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
