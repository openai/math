module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Geo
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Copy
import OAI.NumberTheory.Langlands.Tensor.Move
public import Mathlib.Analysis.Convex.Hull

/-! # A convex pool of bounded width -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]
    {a : S} {g : Price S F}
open scoped RealInnerProductSpace

variable {τ : Tariff F} (law : g.MetricLaw τ) (side : τ.side = 0)
include law side


omit [InnerProductSpace ℝ S] in
private lemma line {x y z : S} (hd : dist x z + dist z y = dist x y)
    (s : Finset S) (hx : x ∈ s) (hy : y ∈ s) :
    g.width τ (insert z s) ≤ g.width τ s := by
  have h₁ : g.width τ {y,x,z} ≤ dist x y := by
    have h := law.width_insert_le {x,z} z y
    rw [Finset.insert_eq_of_mem (by simp : z ∈ ({x,z}:Finset S)),
      ← Price.gap_def, law.gap_eq,law.gap_eq,hd] at h
    exact h
  have h₂ : dist x y ≤ g.width τ ({y,x,z} ∩ s) := by
    rw [← law.gap_eq x y,Price.gap_def]
    exact law.width_mono side (by simp [Finset.insert_subset_iff,hx,hy])
  have h := law.width_submodular side {y,x,z} s ⟨x,by simp [hx]⟩
  refine (law.width_mono side (t := {y,x,z} ∪ s) (Finset.insert_subset_iff.mpr
    ⟨by simp,Finset.subset_union_right⟩)).trans ?_
  linarith

private lemma eventual_free {I : Type} (v : I → S) {z : S}
    (hz : z ∈ convexHull ℝ (Set.range v)) :
    ∀ᶠ s : Finset I in atTop, ∀ t : Finset S, s.image v ⊆ t →
      g.width τ (insert z t) ≤ g.width τ t := by
  refine convexHull_min (t := {z | ∀ᶠ s : Finset I in atTop,
    ∀ t : Finset S, s.image v ⊆ t → g.width τ (insert z t) ≤ g.width τ t}) ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    filter_upwards [eventually_ge_atTop ({i}:Finset I)] with s hs t ht
    rw [Finset.insert_eq_of_mem (ht (Finset.mem_image_of_mem _ (hs (by simp))))]

  · intro x hx y hy r u hr hu e
    simp only [Set.mem_ofPred_eq] at *
    let w := r • x + u • y
    have hd : dist x w + dist w y = dist x y := by
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,
        show x - w = u • (x-y) from by unfold w; rw [show r = 1-u by linarith]; module,
        show w - y = r • (x-y) from by unfold w; rw [show u = 1-r by linarith]; module,
        norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hr,add_comm,
        ← add_mul,e,one_mul]
    filter_upwards [hx,hy] with s h₁ h₂ t ht
    calc
      _ ≤ g.width τ (insert w (insert y (insert x t))) :=
        law.width_mono side (Finset.insert_subset_insert _
          ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
      _ ≤ _ := (line law side hd _ (by simp) (by simp)).trans
        ((h₂ _ (ht.trans (Finset.subset_insert _ _))).trans (h₁ t ht))


private lemma eventual_union {I : Type} (v : I → S) (t : Finset S)
    (ht : ↑t ⊆ convexHull ℝ (Set.range v)) :
    ∀ᶠ s : Finset I in atTop,
      g.width τ (t ∪ insert 0 (s.image v)) ≤ g.width τ (insert 0 (s.image v)) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih =>
    rw [Finset.coe_insert,Set.insert_subset_iff] at ht
    filter_upwards [ih ht.2,eventual_free law side v ht.1] with s h e
    rw [Finset.insert_union]
    exact (e _ ((Finset.subset_insert _ _).trans Finset.subset_union_right)).trans h

omit [InnerProductSpace ℝ S] side in
private lemma vertices {I : Type} (v : I → S) (s : Finset I) :
    g.width τ (insert 0 (s.image v)) ≤ ∑ i ∈ s, ‖v i‖ := by
  induction s using Finset.induction_on with
  | empty => simp [law.width_singleton]
  | @insert i s hi ih =>
    rw [Finset.image_insert,Finset.insert_comm,Finset.sum_insert hi]
    refine (law.width_insert_le _ 0 _).trans ?_
    rw [Finset.insert_idem,law.gap_eq,dist_zero_left,add_comm]
    exact add_le_add_right ih _

omit law side in
lemma hull_cover {I : Type} (v : I → S) (hv : Summable (fun i ↦ ‖v i‖)) (a : S) :
    ∃ k, (runway a).Cover (convexHull ℝ (Set.range v)) k := by
  refine ⟨∑' i, ‖v i‖,tsum_nonneg (fun _ ↦ norm_nonneg _),?_⟩
  intro F _ g τ law side t ht

  obtain ⟨s,h⟩ := (eventual_union law side v t ht).exists
  rw [center]
  exact (law.width_mono side (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),Finset.subset_union_left⟩)).trans
    (h.trans ((vertices law v s).trans (hv.sum_le_tsum s (fun _ _ ↦ norm_nonneg _))))

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
