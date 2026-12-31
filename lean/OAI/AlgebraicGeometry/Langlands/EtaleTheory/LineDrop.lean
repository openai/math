module

public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata

/-!
# Dimension jump across a projective-line projection
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc}

lemma dimCl_le_closedMap (f : X ⟶ Y) (h : IsClosedMap (ptMap f)) (x : X.Pt) :
    dimCl (ptMap f x) ≤ dimCl x := by
  -- As in Mathlib Order.coheight_eq_of_strictMono, lifting chains.
  apply Order.coheight_le_iff'.mpr
  intro p e
  induction p using RelSeries.inductionOn generalizing x with
  | singleton => simp
  | cons p y lt ih =>
    obtain rfl : y = ptMap f x := e
    obtain ⟨t,a,b⟩ := Specializes.mem_closed lt.le (h _ isClosed_closure)
      ⟨x, subset_closure (Set.mem_singleton x), rfl⟩
    have xt : x < t :=
      lt_of_le_not_ge (specializes_iff_mem_closure.mpr a) fun k =>
        lt.not_ge (b ▸ ptMap_mono f k)
    rw [RelSeries.cons_length, Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left (ih t b.symm) _).trans (dimCl_add_one_le xt)

variable [LynFacts] {A : CommAlgCat.{0} ℤ} [IsDomain A] [IsNoetherianRing A]

lemma Stratified.line {P : PullPredicate (Lyn (Spec A))} (h : Stratified P) :
    ∃ (B : CommAlgCat.{0} ℤ) (_ : IsDomain B) (_ : IsNoetherianRing B)
      (j : Spec B ⟶ Lyn (Spec A)), OpenImm j ∧ P j ∧
      ∀ x, ptMap j x ∉ Set.range (ptMap (Lyn.top (Spec A))) := by
  obtain ⟨_,i,n,t,ht,e⟩ := h (Bar.ofSpec A ≫ Lyn.chart _ 0)
  refine ⟨_,i,n,_,ht.comp ((OpenImm.of_isIso _).comp ((Lyn.facts _).chart_open 0)),
    e (𝟙 _),fun x => ?_⟩
  change _ ∈ (Set.range _)ᶜ
  rw [← (Lyn.facts _).chart_range,ptMap_comp,ptMap_comp]
  exact Set.mem_range_self _

namespace Sh

open NumberTheory.Langlands

/-- Twice dimension of a point supporting an image, plus the cohomological degree,
is bounded by twice dimension at a support point upstairs. -/
def Rises (F : Sh etale X) (f : X ⟶ Y) : Prop :=
  ∀ i q, Nontrivial ((F.image f i).pt q) →
    ∃ p, Nontrivial (F.pt p) ∧ 2 * dimCl q.loc + i ≤ 2 * dimCl p.loc

lemma rises_line [Concrete]
    (boundary : ∀ (K : GeoFld) (F : Sh etale (Lyn (spec K))) {U : Spc}
      (u : U ⟶ Lyn (spec K)), OpenImm u → Nonempty U.Pt → (F.pull u).Blank →
        ∀ i : ℕ, 0 < i → Subsingleton (F.H i))
    {F : Sh etale (Lyn Y)} (hc : F.Constructible)
    (bc : F.BC (Lyn.π Y))
    (bound : F.Beam (Lyn.π Y) 2) : F.Rises (Lyn.π Y) := by
  intro i q nt
  have hi : i ≤ 2 := not_lt.mp fun e =>
    not_subsingleton _ ((bound i).vanish e q)
  let K : GeoFld := q.probe
  let u : spec K ⟶ Y := q.x
  let G := F.pull (Lyn.map u)
  have nz : ¬ Subsingleton (G.H i) := fun _ =>
    not_subsingleton _ (bc.to q _ _ (Lyn.pullback u) i).1.subsingleton
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · have : ¬ ∀ p, Subsingleton (G.pt p) := fun h => nz (Blank.H h 0)
    obtain ⟨p,hp⟩ := not_forall.mp this
    let r := p.map (Lyn.map u)
    have e : q.loc = ptMap (Lyn.π Y) r.loc :=
      (q.loc_eq (ptMap _ p.loc)).trans (by
        dsimp [r]
        rw [Site.Pt.loc_map]
        exact ((Lyn.pullback u).pt_comm _).symm)
    refine ⟨r, not_subsingleton_iff_nontrivial.mp hp, ?_⟩
    rw [e, Nat.cast_zero, add_zero]
    exact mul_le_mul' le_rfl (dimCl_le_closedMap _
      (Lyn.facts Y).proper.universallyClosed.isClosedMap _)
  obtain ⟨B,_,_,j,hj,l,k⟩ := (hc.pull (Lyn.map u)).stratified.line
  obtain ⟨b,hb⟩ := etale.loc_surjective _ (origin B)
  let r := (b.map j).map (Lyn.map u)
  refine ⟨r, not_subsingleton_iff_nontrivial.mp (fun h => nz
      (boundary K G j hj inferInstance ?_ i pos)), ?_⟩
  · intro c
    have : Subsingleton (((F.pull (Lyn.map u)).pull j).pt b) := h
    exact ((etale.pathBase (Spec B)).route c b).map l |>.injective.subsingleton
  have := (Lyn.facts (spec K)).irreducible inferInstance inferInstance
  have gen : IsGenericPoint (ptMap j (origin B)) Set.univ := by
    have := (origin_generic B).image (continuous_ptMap j)
    rwa [Set.image_univ,(hj.isOpen.dense (Set.range_nonempty _)).closure_eq] at this
  have lt : r.loc < ptMap (Lyn.top Y) q.loc := by
    simp only [r,Site.Pt.loc_map,hb]
    apply lt_of_le_not_ge
    · rw [q.loc_eq (origin (CommAlgCat.of ℤ K))]
      change _ ≤ ptMap (Lyn.top Y) (ptMap u _)
      rw [(Lyn.top_square u).pt_comm]
      apply ptMap_mono
      exact gen.specializes (Set.mem_univ _)
    · intro le
      apply k (origin B)
      rw [(Lyn.top_square u).flip.range_ptMap,Set.mem_preimage]
      exact Specializes.mem_closed le (Lyn.facts Y).top_closed.pt.isClosed_range
        (Set.mem_range_self _)
  have d := dimCl_add_one_le lt
  rw [dimCl_of_closedEmbedding (Lyn.facts Y).top_closed.pt] at d
  calc
    _ ≤ 2 * dimCl q.loc + 2 := by gcongr; exact_mod_cast hi
    _ ≤ 2 * dimCl r.loc := by simpa [mul_add] using mul_le_mul' (le_refl 2) d

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
