module
public import OAI.NumberTheory.EllipticRank.Particle.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

open Function
variable {I C : Type} [Nonempty C]

theorem partial_joint (s : Finset I) :
    ∃ p : (I → FProb C) → FProb (I → C),
    (∀ x y, (∀ i ∈ s, x i = y i) → p x = p y) ∧
    ∀ i ∈ s, ∀ x y, (∀ j, j ≠ i → x j = y j) → ∀ f,
      (p x).eval f = (x i).eval (fun c => (p y).eval (fun a => f (update a i c))) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => .dirac (Classical.ofNonempty),fun _ _ _ => rfl,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨p,ep,hp⟩ := ih
    refine ⟨fun x => (x k).bind (fun c => (p x).map (fun a => update a k c)), ?_, ?_⟩
    · intro x y h
      dsimp only
      rw [ep x y (fun i hi => h i (mem_insert_of_mem hi)),h k (mem_insert_self ..)]
    intro i hi x y h f
    change (x k).eval (fun c => (p x).eval (fun a => f (update a k c))) =
      (x i).eval (fun c => (y k).eval (fun d =>
        (p y).eval (fun a => f (update (update a k d) i c))))
    obtain rfl|hi := mem_insert.mp hi
    · rw [ep x y (fun j hj => h j (by rintro rfl; contradiction))]
      simp
    have hne : k ≠ i := by rintro rfl; contradiction
    rw [h k hne]
    rw [(x i).eval_comm]

    refine (y k).congr fun d _ => ?_
    rw [hp i hi x y h]
    simp only [update_comm hne]

variable [Fintype I]

def joint : (I → FProb C) → FProb (I → C) := (partial_joint univ).choose

theorem resample (x y : I → FProb C) (i) (h : ∀ j, j ≠ i → x j = y j) (f) :
    (joint x).eval f = (x i).eval (fun c => (joint y).eval (fun a => f (update a i c))) :=
  (partial_joint univ).choose_spec.2 _ (mem_univ _) _ _ h _

theorem supported (x : I → FProb C) (i) : ∀ a ∈ (joint x).supp, a i ∈ (x i).supp := by
  refine on_supp _ fun f h => ?_
  rw [resample x x i (fun _ _ => rfl), ← (x i).eval_zero]
  refine (x i).congr fun c hc => ?_
  rw [← (joint x).eval_zero]
  exact (joint x).congr fun _ _ => h _ (by simpa)
