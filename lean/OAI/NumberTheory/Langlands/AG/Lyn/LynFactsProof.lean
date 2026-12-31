module

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.NumberTheory.Langlands.AG.Preirreducible
import OAI.NumberTheory.Langlands.AG.CurveTopology
import OAI.NumberTheory.Langlands.AG.Lyn.Graph
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.IntegralChart

import OAI.NumberTheory.Langlands.AG.Spectral

/-! # The geometry of the line from Grassmannian results -/

namespace OAI.NumberTheory.Langlands.AG.Lyn

open _root_.CategoryTheory Space
variable {k : Type} [CommRing k] (X : Space k)

lemma co (i : Fin 2) : OpenImm (chart X i) := by
  rw [chart_eq]
  exact (OpenImm.of_isIso _).comp (ProjSpace.openImm_chart X i)

lemma range_chart (i : Fin 2) :
    Set.range (ptMap (chart X i)) = Set.range (ptMap (ProjSpace.chart X i)) := by
  rw [chart_eq, ptMap_comp', Set.range_comp,
    (show Function.Surjective (ptMap (toChart X i)) from (ptHomeo (asIso (toChart X i))).surjective).range_eq,
    Set.image_univ]

lemma cr : Set.range (ptMap (chart X 0)) = (Set.range (ptMap (top X)))ᶜ := by
  rw [range_chart, ProjSpace.range_ptMap_chart, ← pole_one,
      (imIdeal.defines (pole_closed ..)).pt_range, pole_ideal]
  exact (QIdeal.Stamp.good_ofSec _ _).symm


public lemma factsAt (hp : Proper (π X)) (hs : Smooth (π X)) : FactsAt X where
  proper := hp
  smooth := hs
  chart_open := co X
  cover x := by simp_rw [range_chart]; exact ProjSpace.cover_chart X x
  chart_range := cr X
  top_closed := by rw [← pole_one]; exact pole_closed ..
  affine := AffSpace.affine_π ..
  smoothBar := AffSpace.smooth_π ..
  irreducible _ _ := ProjSpace.irreducible _ _

public lemma finite_curve {K : CommAlgCat.{0} k} (h : IsField K)
    (hp : Proper (π (Spec K))) (d : FibersPureDim (π (Spec K)) 1)
    {S : Set (Lyn (Spec K)).Pt} (hS : IsClosed S) (hn : S ≠ Set.univ) :
    S.Finite := by
  let : Field K := h.toField
  have := hp.finiteType.noetherian
  have : IrreducibleSpace (Lyn (Spec K)).Pt := ProjSpace.irreducible _ _
  have := pt_quasiSober (Lyn (Spec K))
  apply finite_of_curve _ hS hn
  have sq : IsPullback (𝟙 _) (π (Spec K)) (π (Spec K)) (𝟙 _) := .of_horiz_isIso ⟨rfl⟩
  simpa only [Nat.cast_one] using (d h sq).dim_le

end OAI.NumberTheory.Langlands.AG.Lyn
