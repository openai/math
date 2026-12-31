module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
## Totalization and composition of local return maps

We use permutations to store a map and its inverse together. Away from the tested
patches we do **not** require them to be regular or represent physical passages.
One can always totalize an injective map between bounded patches.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Set Metric Bornology

section Extend
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem equiv_compl [Nontrivial E] {s : Set E} (hs : IsBounded s) :
    Nonempty (E ≃ {x // x ∉ s}) := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  obtain ⟨c, hc⟩ := NormedSpace.exists_lt_norm ℝ E (r+1)
  let f : E ≃ₜ ball (0 : E) 1 := Homeomorph.unitBall
  have h (x : E) : c + f x ∉ s := by
    intro hx
    exact not_le.mpr hc <| calc
      ‖c‖ ≤ ‖c + f x‖ + ‖(f x : E)‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (c + f x) (f x)
      _ ≤ r + 1 :=
        add_le_add (mem_closedBall_zero_iff.mp (hr hx)) (mem_ball_zero_iff.mp (f x).2).le
  refine Function.Embedding.antisymm ⟨fun x => ⟨_, h x⟩, ?_⟩ (Function.Embedding.subtype _)
  intro x y hxy
  exact f.injective (Subtype.ext (add_left_cancel (congrArg Subtype.val hxy)))

/-- Arbitrary global extension as a permutation. -/
theorem exists_equiv_eqOn {s : Set E} {f : E → E} (hs : IsBounded s)
    (hi : InjOn f s) (ht : IsBounded (f '' s)) : ∃ e : E ≃ E, EqOn e f s := by
  classical
  cases subsingleton_or_nontrivial E
  · exact ⟨.refl _, fun _ _ => Subsingleton.elim ..⟩
  obtain ⟨a⟩ := equiv_compl hs
  obtain ⟨b⟩ := equiv_compl ht
  refine ⟨Equiv.subtypeCongr (p := fun x => x ∈ s) (q := fun x => x ∈ f '' s)
    (hi.bijOn_image.equiv f) (a.symm.trans b), ?_⟩
  intro x hx
  rw [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
  rfl

end Extend

variable {E F I J : Type*}

/-- Compose a list of permutations, first element acting first. -/
def run (f : I → E ≃ E) : List I → E ≃ E
  | [] => .refl _
  | x :: xs => (f x).trans (run f xs)

@[simp]
theorem run_nil (f : I → E ≃ E) : run f [] = .refl _ := rfl

@[simp]
theorem run_cons (f : I → E ≃ E) (i : I) (l : List I) :
    run f (i :: l) = (f i).trans (run f l) := rfl

theorem run_append (f : I → E ≃ E) (l m : List I) :
    run f (l ++ m) = (run f l).trans (run f m) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, run_cons, ih, run_cons, Equiv.trans_assoc]

theorem run_congr {f g : I → E ≃ E} {l : List I} (h : ∀ i ∈ l, f i = g i) :
    run f l = run g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [run_cons, run_cons, h i (.head _), ih fun j hj => h j (.tail _ hj)]

theorem run_map (f : I → E ≃ E) (g : J → I) (l : List J) :
    run f (l.map g) = run (fun j => f (g j)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.map_cons, run_cons, run_cons, ih]

theorem run_flatMap (f : I → E ≃ E) (g : J → List I) (l : List J) :
    run f (l.flatMap g) = run (fun j => run f (g j)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, run_append, ih, run_cons]

theorem run_reverse (f : I → E ≃ E) (l : List I) :
    run f l.reverse = (run (fun i => (f i).symm) l).symm := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, run_append, ih, run_cons]
    rfl

theorem symm_run (f : I → E ≃ E) (l : List I) :
    (run f l).symm = run (fun i => (f i).symm) l.reverse :=
  (run_reverse (fun i => (f i).symm) l).symm

theorem conj_run (e : F ≃ E) (f : I → E ≃ E) (l : List I) :
    (e.trans (run f l)).trans e.symm = run (fun i => (e.trans (f i)).trans e.symm) l := by
  induction l with
  | nil => exact Equiv.self_trans_symm e
  | cons i l ih =>
    rw [run_cons, run_cons, ← ih]
    ext x
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
