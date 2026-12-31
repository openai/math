module

public import OAI.NumberTheory.Langlands.Bose.TestOps

/-!
# Interchangeability

Two sheets of vectors that are the same in this sense can be used
interchangeably in any (multi)linear context.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

variable {E K : Type} [Field K]

def Same {A : Type} [AddCommMonoid A] [Module K A]
    (p : Price E K) (x y : Sheet E A) : Prop :=
  ∀ s : Sheet E (A →ₗ[K] K),
    p.cost (s.zipWith x (fun f a => f a)) = p.cost (s.zipWith y (fun f a => f a))

variable {A B C : Type} {p : Price E K}

namespace Same

section Module

variable [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
  {x y z : Sheet E A}

@[refl] theorem refl (x : Sheet E A) : Same p x x := fun _ => rfl

@[symm] theorem symm (h : Same p x y) : Same p y x :=
  fun _ => (h _).symm

theorem trans (h : Same p x y) (g : Same p y z) : Same p x z :=
  fun _ => (h _).trans (g _)

theorem trace (h : Same p x y) (f : A →ₗ[K] K) :
    p.cost (x.map f) = p.cost (y.map f) := by
  simpa only [Sheet.singleton_zipWith] using h (.singleton f)

theorem cost {x y : Sheet E K} (h : Same p x y) : p.cost x = p.cost y := by
  simpa only [LinearMap.id_coe, Sheet.map_id] using h.trace LinearMap.id

theorem map (h : Same p x y) (f : A →ₗ[K] B) :
    Same p (x.map f) (y.map f) := by
  intro s
  rw [Sheet.zipWith_map_right, Sheet.zipWith_map_right]
  simpa only [Sheet.zipWith_map_left, LinearMap.comp_apply] using h (s.map (·.comp f))

theorem zipWith_left (h : Same p x y) (w : Sheet E C) (f : C → A →ₗ[K] B) :
    Same p (w.zipWith x (fun c a => f c a)) (w.zipWith y (fun c a => f c a)) := by
  intro s
  let b := s.zipWith w (fun g c => g.comp (f c))
  have eqn (x : Sheet E A) :
      b.zipWith x (fun f a => f a) = s.zipWith (w.zipWith x (fun c a => f c a)) (fun g u => g u) :=
    Sheet.zipWith_assoc_of s w x (fun _ _ _ => rfl)
  rw [← eqn, ← eqn]
  exact h b

theorem zipWith_right (h : Same p x y) (w : Sheet E C) (f : C → A →ₗ[K] B) :
    Same p (x.zipWith w (fun a c => f c a)) (y.zipWith w (fun a c => f c a)) := by
  rw [Sheet.zipWith_comm x, Sheet.zipWith_comm y]
  exact h.zipWith_left w f

end Module

variable [CommRing A] [Algebra K A] {x y z : Sheet E A}

theorem bill (h : Same p x y) (s : Back E K A) : bill p s x = bill p s y :=
  h s

theorem under (h : Same p x y) (s : Back E K A) : Under p s x y := by
  intro z
  rw [mul_comm x, mul_comm y, ← bill_adjoin, ← bill_adjoin]
  exact (h.bill _).le


theorem of_under (h : ∀ s, Under p s x y ∧ Under p s y x) : Same p x y :=
  fun s => le_antisymm (h s).1.le (h s).2.le

theorem of_free (h : ∀ s, Free p s x y ∧ Free p s y x ∧ Under p s 1 x ∧ Under p s 1 y) :
    Same p x y :=
  of_under fun s => ⟨(h s).2.1.under (h s).2.2.2, (h s).1.under (h s).2.2.1⟩

theorem mul (h : Same p x y) {z w : Sheet E A} (g : Same p z w) :
    Same p (x*z) (y*w) :=
  of_under fun s => ⟨(h.under s).mul (g.under s), (h.symm.under s).mul (g.symm.under s)⟩

theorem mul_right (h : Same p x y) (z : Sheet E A) : Same p (x*z) (y*z) :=
  h.mul (.refl _)
theorem mul_left (h : Same p x y) (z : Sheet E A) : Same p (z*x) (z*y) :=
  (refl _).mul h

theorem finset_prod {ι : Type} {s : Finset ι} {x y : ι → Sheet E A}
    (h : ∀ i ∈ s, Same p (x i) (y i)) :
    Same p (∏ i ∈ s, x i) (∏ i ∈ s, y i) :=
  of_under fun _ => ⟨Under.finset_prod fun _ hi => (h _ hi).under _,
    Under.finset_prod fun _ hi => (h _ hi).symm.under _⟩

end Same
end OAI.NumberTheory.Langlands.Bose
