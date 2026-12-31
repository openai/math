module

import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.GoodBounds
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ConstructibleAPI
public import OAI.NumberTheory.Langlands.AG.DimensionScene
import OAI.NumberTheory.Langlands.AG.Studio
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! # The rational fiber bound -/

noncomputable section
open CategoryTheory Topology TopologicalSpace
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

lemma bound_add (a b : ℤ) : dimBound a + dimBound b ≤ dimBound (a + b) := by
  cases a <;> cases b <;> simp [dimBound]
  rw [← Nat.cast_add, ← Nat.cast_add]

variable {k : Type} [Field k] [FiberDimAPI] [SceneAPI k]
  {X Y : Space k}

lemma bound_model [Scene X] [Scene Y] (f : Y ⟶ X) {d n : ℤ} (hd : DimLE X d)
    (fib : ∀ x : X.BasePts, ∀ y : Y.Pt, ptMap f y = ratPt x →
      (dimCl y : WithBot ℕ∞) ≤ dimBound n) : DimLE Y (d+n) := by
  rw [DimLE, ← dimSet_univ]
  refine ((FiberDimAPI.law Scene.expansion Scene.expansion f .univ).upper (dimBound n) ?_).trans
    ((add_le_add_left (dimSet_le_dim.trans hd) _).trans (bound_add d n))
  intro x _ hx
  obtain ⟨x,rfl⟩ := SceneAPI.enough (Scene.of_closed hx) (Set.singleton_nonempty _)
  exact dimSet_le_iff.mpr fun y hy => fib x y hy.2


variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [ChowModelAPI k]
include p

lemma bound_good [Good X] [Good Y] (f : Y ⟶ X) {d n : ℤ} (hd : DimLE X d)
    (fib : ∀ x : X.BasePts, ∀ y : Y.Pt, ptMap f y = ratPt x →
      (dimCl y : WithBot ℕ∞) ≤ dimBound n) : DimLE Y (d+n) := by
  obtain ⟨X',_,a,ha⟩ := good_model p X
  obtain ⟨Y',_,b,hb⟩ := good_model p Y
  have sx := (((Studio.point k).finiteType (QP.finiteType X')).perfection p).scene
  have sy := (((Studio.point k).finiteType (QP.finiteType Y')).perfection p).scene
  have := ChowModelAPI.zariski X
  obtain ⟨g,hg⟩ := (ha.hom (Y'.perfection p)).surjective (b ≫ f)
  change g ≫ a = b ≫ f at hg
  rw [DimLE, ← dim_of_homeo ha.isHomeomorph.homeomorph] at hd
  rw [DimLE, ← dim_of_homeo hb.isHomeomorph.homeomorph]
  refine bound_model g hd (fun x y e => ?_)
  rw [← dimCl_of_homeo hb.isHomeomorph.homeomorph]
  exact fib (a.app x) (ptMap b y) (by rw [← ptMap_comp,← hg,ptMap_comp,e,ptMap_ratPt])


variable [Biv (Space k)] [CycleAPI k] [Good (pt k)]

public lemma ratBoundAPI : RatBoundAPI k where
  bound {X Y f} hf {d} fib := by
    intro T U _ u _ q s n hd
    have := hf s
    refine bound_good p q hd (fun x y e => ?_)
    let t : pt k ⟶ T := (ptIso k).hom ≫ ofPoint x
    let z : (pt k).BasePts := (ptIso k).inv.app (𝟙 _)
    have eqn : t.app z = x := by
      change T.map ((ptIso k).hom.app z) x = _
      have : ((ptIso k).hom.app z : baseAlg k ⟶ baseAlg k) = 𝟙 _ := by
        rw [show (ptIso k).hom.app z = ((ptIso k).inv ≫ (ptIso k).hom).app (𝟙 _) from rfl,
          Iso.inv_hom_id]; rfl
      rw [this]
      exact T.map_id x
    obtain ⟨Z,a,b,r⟩ := obtain_pb q t
    have := hf (r.paste_horiz s)
    have hz := fib _ _ _ (r.paste_horiz s)
    obtain ⟨w,rfl,-⟩ := r.exists_pt y (ratPt z) (by rw [e,ptMap_ratPt,eqn])
    refine le_trans ?_ ((dimCl_le_dim w).trans hz)
    rw [← dimBound_i, ← dimBound_i]
    exact dimBound_mono (CycleAPI.ptMap_le a w)

end OAI.NumberTheory.Langlands.AG
