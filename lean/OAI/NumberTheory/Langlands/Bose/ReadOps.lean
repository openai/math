module

public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.TestOps
import Mathlib.Data.Fintype.Order

/-! # Derived rules for reads -/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A]
  {p : Price Space K} {τ b} {s : Back Space K A}
  {x : Sheet Space A} {y y' : A} {g f : Space → ℝ}

theorem Reads.of_mem {x : ι → Sheet Space A} {t : Finset ι} {i} (hi : i ∈ t)
    (h : Reads p b s (x i) y g) : Reads p b s (∏ j ∈ t, x j) y g := by
  classical
  rw [← Finset.mul_prod_erase t x hi]
  exact h.right _

theorem Free.of_reads {z : Sheet Space A} (h : Free p s x z)
    (r : Reads p b s z y g) (hz : Under p s 1 z) : Reads p b s x y g :=
  h.reads (r.left _) hz

namespace ReadLaw

variable (H : ReadLaw p τ b s)

include H

theorem sub (h : Reads p b s x y g) (k : Reads p b s x y' f) :
    Reads p b s x (y-y') (fun z => min (g z) (f z)) := by
  rw [sub_eq_add_neg]
  exact H.add h (H.neg k)

theorem add' (h : Reads p b s x y g) (k : Reads p b s x y' g) :
    Reads p b s x (y+y') g := by
  simpa only [min_self] using H.add h k

theorem sum {t : Finset ι} {y : ι → A} (hg : IsPL g)
    (h : ∀ i ∈ t, Reads p b s x (y i) g) : Reads p b s x (∑ i ∈ t, y i) g :=
  Finset.sum_induction y (fun z => Reads p b s x z g) (fun _ _ => H.add') (H.zero x hg) h

theorem sup' {t : Finset ι} (ht : t.Nonempty) {g : ι → Space → ℝ}
    (h : ∀ i ∈ t, Reads p b s x y (g i)) :
    Reads p b s x y (fun z => t.sup' ht (fun i => g i z)) := by
  have e : (fun z => t.sup' ht (fun i => g i z)) = t.sup' ht g :=
    funext fun _ => (Finset.sup'_apply _ _ _).symm
  rw [e]
  exact Finset.sup'_induction (p := Reads p b s x y) ht g (fun _ h₁ _ h₂ => H.max h₁ h₂) h

theorem mul (h : Reads p b s x y f) (k : Reads p b s x y' g)
    {u} (hu : IsPL u) (hub : ∀ v w, u (v+w) ≤ f v + g w) :
    Reads p b s x (y*y') u := by
  let a : Bool → A := fun i => if i then y else y'
  let c : Bool → Space → ℝ := fun i => if i then f else g
  have hc (i) : Reads p b s x (a i) (c i) := by cases i; exact k; exact h
  have e : y*y' = ∏ i, a i := by rw [Fintype.prod_bool]; rfl
  rw [e]
  apply H.prod hc hu
  intro v
  rw [Fintype.sum_bool, Fintype.sum_bool]
  exact hub _ _

end ReadLaw
end OAI.NumberTheory.Langlands.Bose
