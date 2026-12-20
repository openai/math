module
public import OAI.NumberTheory.EllipticRank.Particle.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

theorem thin {I K : Type} [Fintype K] (P : FProb I) (tests : K → I → ℝ) :
    ∃ Q : FProb I, Q.supp ⊆ P.supp ∧ Q.supp.card ≤ Fintype.card K + 1 ∧
      ∀ k, Q.eval (tests k) = P.eval (tests k) := by
  let x (i : I) (k : K) := tests k i
  have hx : (∑ i ∈ P.supp, P.weight i • x i) ∈ convexHull ℝ (x '' ↑P.supp) := by
    refine (convex_convexHull ..).sum_mem (fun _ _ => P.weight_nonneg _) ?_
      (fun _ h => subset_convexHull ℝ _ ⟨_,h,rfl⟩)
    simpa using (P.eval_eq (fun _ => 1)).symm
  obtain ⟨J,_,z,w,hz,hind,hpos,hone,e⟩ := eq_pos_convex_span_of_mem_convexHull hx
  choose i hi he using fun j => hz (Set.mem_range_self j)
  let μ := (FMeasure.count univ).density w (fun j _ => (hpos j).le)
  let Q : FProb I := ⟨μ.map i, by simpa [μ]⟩
  have hs : ∀ n ∈ Q.supp, n ∈ univ.image i :=
    on_supp _ fun _ h =>
      (μ.congr fun _ _ => h _ (mem_image_of_mem _ (mem_univ _))).trans μ.eval_zero

  refine ⟨Q,?_,?_,?_⟩
  · intro n hn
    obtain ⟨_,_,rfl⟩ := mem_image.mp (hs n hn)
    exact hi _
  · refine (card_le_card fun n => hs n).trans (card_image_le.trans ?_)
    simpa using hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  · intro k
    rw [P.eval_eq]
    rw [← funext he] at e
    simpa [Q,μ,x, sum_apply] using congrFun e k
