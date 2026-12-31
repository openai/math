module

public import OAI.NumberTheory.Langlands.AG.GrassProperties
public import OAI.NumberTheory.Langlands.AG.DimensionExtension
public import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.AG.FiniteType

/-! # Grassmannian dimension -/

public section

namespace OAI.NumberTheory.Langlands.AG.Grass.Build
open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {X : Space k} {M : QC X} {n : ℕ}

lemma pure_free (X : Space k) (n r : ℕ) :
    FibersPureDim (π (free X (Fin n)) r) (r * (n-r)) := by
  apply FibersPureDim.of_etale_cover
    (smooth_free ..).locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
  intro t
  obtain ⟨e,he⟩ := Chart.cover X t
  refine ⟨_,_,(Chart.openImm X e).etale, ?_, he⟩
  classical
  have c : Fintype.card {j // j ∈ Set.range e} = Fintype.card (Fin r) :=
    Fintype.card_congr (Equiv.ofInjective e e.injective).symm
  rw [Chart.map_π, show r * (n-r) = Nat.card (Chart.indices e) by
    rw [Chart.indices, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_subtype_compl, c, Fintype.card_fin, Fintype.card_fin, mul_comm]]
  exact AffSpace.fibersPureDim_π ..

lemma trivial (h : M.HasRank n) {K : CommAlgCat.{0} k} [IsLocalRing K] (t : Spec K ⟶ X) :
    Nonempty ((QC.pull t).obj M ≅ free (Spec K) (Fin n)) := by
  rw [← ofPoint_app_id t]
  apply free_of_basis
  exact Classical.choice (HasRank.local_basis (by simpa using h (t.app (𝟙 K))))


lemma pure_dim (h : M.HasRank n) (r : ℕ) : FibersPureDim (π M r) (r * (n-r)) := by
  intro K hk T u p t sq
  let := hk.toField
  obtain ⟨e⟩ := trivial h t
  have d := (pure_free (Spec K) n r).etale
    (smooth_free ..).locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
    (OpenImm.of_isIso (Grass.congr r e).hom).etale
  change FibersPureDim (π ((QC.pull t).obj M) r) _ at d
  rw [← Category.id_comp t] at sq
  exact d hk (sq.of_right' (isPullback t M r))

lemma surjective (h : M.HasRank n) {r : ℕ} (hr : r ≤ n) :
    Function.Surjective (ptMap (π M r)) := by
  intro t
  induction t using Pt.inductionField with
  | point K x =>
    obtain ⟨e⟩ := trivial h (ofPoint x)
    let A := CommAlgCat.of k K
    let z := (Chart.map (Spec A) (Fin.castLEEmb hr)).app (𝟙 A, 0)
    let y := (pullback (ofPoint x) M r).app ((Grass.congr r e).inv.app z)
    refine ⟨point y ⊥, ?_⟩
    exact congrArg (point · ⊥) (X.map_id x)

end OAI.NumberTheory.Langlands.AG.Grass.Build
