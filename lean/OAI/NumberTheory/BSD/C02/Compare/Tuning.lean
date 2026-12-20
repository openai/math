module

public import OAI.NumberTheory.BSD.C02.Compare.Basecoat
public import OAI.NumberTheory.BSD.C02.LA.Conversion
public import OAI.NumberTheory.BSD.C02.Rot.Prices
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import OAI.NumberTheory.HeckeWeil.T.Score.Map

/-!
# Plane and wide rational cold prices
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rehearsal

open RankCircuits Transcendence.Tensor Filter Topology

private def path3 (z : HeckeWeil.T.Site) : FloorSpace Site.Strip :=
  Scene.xy (z.snd 0) (Scene.xy (-z.fst) (EuclideanSpace.single 0 (z.snd 1)))

private theorem path3_dist (z w : HeckeWeil.T.Site) : dist (path3 z) (path3 w) = dist z w := by
  simp [Site.dist_prod₂, path3, Scene.xy]
  rw [Site.dist_pi₂ z.snd]
  simp [Fin.sum_univ_two]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_left_comm]

private theorem path3_lift (z : Arena2) : path3 (liftWide z) = Site.carpet z := by
  simp [Site.carpet, Site.lift_apply, path3, liftWide]
  rw [Site.vertical_apply]; congr 1; ext; simp

private def toSite (z : HeckeWeil.T.Site) : Site :=
  (default : Site.Chart).apt.site (path3 z)

private theorem toSite_dist (z w : HeckeWeil.T.Site) : rho (toSite z) (toSite w) = dist z w := by
  rw [toSite, toSite, rho_apt, path3_dist]

private theorem toSite_comp : toSite ∘ liftWide = loc := by
  funext z; rw [Function.comp_apply, toSite, path3_lift, Site.Chart.site_carpet]

open HeckeWeil.T in
-- As in Price.sc_pull, allowing a change of site type.
private theorem scores_eq (p : Price Arena2 (.cold ℚ)) (q : Price HeckeWeil.T.Site (.cold ℚ))
    (h : ∀ {X : Type} [Finite X] (L : Layout Arena2 X) (T : X → ℚ),
      p.val L T = q.val (L.map liftWide) T)
    (G : Format Arena2) (T : G → ℚ) :
    p.score G.view G.score T = q.score (G.view.map liftWide) G.score T := by
  have e (n) (m : Marginal G.view n) : p.lot T G.score id m = q.lot T G.score liftWide m := by
    rw [Price.lot, ExtendedRiemannHypothesis.View.map_id, Price.lot, q.rules.vval_map]
    exact congrArg (· + _) (h _ _)
  trans p.score (G.view.map id) G.score T
  · rw [ExtendedRiemannHypothesis.View.map_id]
  apply le_antisymm
  · exact p.le_of_lot G.valid fun n hn m => (e n m).trans_le (q.lot_le hn G.valid ..)
  · exact q.le_of_lot G.valid fun n hn m => (e n m).symm.trans_le (p.lot_le hn G.valid ..)

variable {K : Type} [Field K] [CharZero K] (H : Rot.Cold K)

private theorem restricted [Convert]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → Site) (hf : ∀ x y, rho (f x) (f y) = dist x y) :
    ∃ p : HeckeWeil.T.Price E (.cold ℚ),
      ∀ {X : Type} [Finite X] (L : Layout E X) (T : X → ℚ),
        H.price.val (L.map f) (Rat.castHom K ∘ T) = p.val L T := by
  let P : ExtendedRiemannHypothesis.Price H.W (ExtendedRiemannHypothesis.trivAV ℚ) :=
    H.price.restrict (Rat.castHom K) (by intro x; by_cases hx : x = 0 <;> simp [ExtendedRiemannHypothesis.trivAV, hx])
  obtain ⟨p, hp⟩ := Convert.exists_conversion P (.cold ℚ) id one_pos f
    (by intro x; simp [HeckeWeil.T.Tariff.cold, HeckeWeil.T.Tariff.scalar, HeckeWeil.T.Tariff.charge, ExtendedRiemannHypothesis.scaleBot_one])
    (by intro x y; rw [one_mul, ExtendedRiemannHypothesis.Price.d]; convert (H.pair _ _).trans (hf x y) using 2; ext; simp)
  refine ⟨p, fun L T => (hp.val L T).trans (ExtendedRiemannHypothesis.scaleBot_one _)⟩

public theorem coat [Convert] :
    ∃ P : Basecoat, ∀ {X : Type} [Finite X] (L : Layout Arena2 X) (T : X → ℚ),
      H.price.val (L.map loc) (Rat.castHom K ∘ T) = P.base.val L T := by
  obtain ⟨p,hp⟩ := restricted H loc rho_loc
  obtain ⟨q,hq⟩ := restricted H toSite toSite_dist
  refine ⟨⟨p, q, scores_eq p q ?_⟩, hp⟩
  intro X _ L T
  rw [← hp, ← hq, ← Layout.map_comp, toSite_comp]

end OAI.NumberTheory.BSD.C02.Rehearsal
