module

public import OAI.NumberTheory.Langlands.AG.Parameter.ZarNear.Portico
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Finite comparison charts

To any `ZarNear` comparison domain and quasi-compact scheme testing
the source, we can subordinate a finite affine open cover. Thus
starting on any PQP chart, we may really make finitely many choices
near the special fiber.
-/

namespace OAI.NumberTheory.Langlands.AG.Parameter.ZarNear

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X U Y : Space k} {G : GD X}
  {t : Parameter G} {src : U ⟶ X}

private lemma split [IsScheme Y] (h : t.ZarNear src) (f : Y ⟶ X) (p : Y.Pt) :
    ∃ (A : _) (g : Spec A ⟶ Y), OpenImm g ∧ p ∈ Set.range (ptMap g) ∧
      ((∃ u, u ≫ src = g ≫ f) ∨
        ∀ {B} (y : Spec A B), IsUnit (t.val ((g ≫ f).app y))) := by
  obtain ⟨A,y,c,r,rfl⟩ := IsScheme.exists_chart p
  let x := f.app y
  have cover {s} (hs : s ∉ r.asIdeal) :
      point y r ∈ Set.range (ptMap (ofPoint (Y.map (toAway s) y))) := by
    obtain ⟨r',e⟩ := exists_primeMap_toAway hs
    rw [range_ptMap_ofPoint]
    exact ⟨r',by rw [point_map,e]⟩
  by_cases v : t.val x ∈ r.asIdeal
  · obtain ⟨s,hs,a,ha⟩ := (h x r v).exists_away
    exact ⟨_,_,c.away s,cover hs,.inl ⟨ofPoint a,by rw [ofPoint_comp,ofPoint_comp,ha,f.naturality]⟩⟩
  refine ⟨_,_,c.away _,cover v,.inr ?_⟩
  intro B b
  change AwayAlg _ ⟶ B at b
  change IsUnit (t.val (f.app (Y.map b (Y.map _ y))))
  rw [f.naturality,f.naturality,← t.map,← t.map]
  exact (isUnit_toAway _).map b.hom

public lemma canopy [IsScheme Y] [CompactSpace Y.Pt]
    (h : t.ZarNear src) (f : Y ⟶ X) :
    ∃ (n : ℕ) (A : Fin n → _) (g : ∀ i, Spec (A i) ⟶ Y),
      (∀ i, OpenImm (g i)) ∧
      (∀ p : Y.Pt, ∃ i, p ∈ Set.range (ptMap (g i))) ∧
      ∀ i, (∃ u, u ≫ src = g i ≫ f) ∨
        ∀ {B} (y : Spec (A i) B), IsUnit (t.val ((g i ≫ f).app y)) := by
  choose A g hg hc hv using split h f
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun i => (hg i).pt.isOpen_range) (fun p _ => Set.mem_iUnion.mpr ⟨p,hc p⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => A (e i),fun i => g (e i),fun _ => hg _,?_,fun _ => hv _⟩
  intro p
  obtain ⟨q,hq,hp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
  exact ⟨e.symm ⟨q,hq⟩,by dsimp only; rw [e.apply_symm_apply]; exact hp⟩

end OAI.NumberTheory.Langlands.AG.Parameter.ZarNear
