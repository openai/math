module

public import OAI.NumberTheory.Langlands.DG.Vec.Action

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Sample

open CategoryTheory Vec

variable {T : Type*}


/-- Small subcomplex of a possibly enormous product. -/
structure Patch (A : T → vec.Obj) where
  X : vec.Obj
  p : ∀ t, Chain X (A t)
  ext {x y : X} : (∀ t, p t x = p t y) → x = y
  deg {n} {x : X} : (∀ t, Deg n (p t x)) → Deg n x

/-- Represents a linear map on compatible families. -/
theorem represent {X Y : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y]
    {A : T → vec.Obj} (p : ∀ t, Y →ₗ[ℚ] A t)
    (ext : ∀ {x y}, (∀ t, p t x = p t y) → x = y)
    (f : ∀ t, X →ₗ[ℚ] A t)
    (h : ∀ x, ∃ y, ∀ t, p t y = f t x) :
    ∃ g : X →ₗ[ℚ] Y, ∀ t x, p t (g x) = f t x := by
  choose g e using h
  refine ⟨⟨⟨g,fun _ _ => ext (fun t => by simp [e])⟩,?_⟩, fun t x => e x t⟩
  intro r x
  change g (r • x) = r • g x
  exact ext (fun t => by simp [e])

variable {A B : T → vec.Obj}

namespace Patch

def Has (P : Patch A) (x : ∀ t, A t) : Prop :=
  ∃ a, ∀ t, P.p t a = x t

theorem has_zero (P : Patch A) : P.Has (fun _ => 0) :=
  ⟨0,fun _ => map_zero _⟩

theorem Has.add {P : Patch A} {x y} (hx : P.Has x) (hy : P.Has y) :
    P.Has (fun t => x t + y t) := by
  obtain ⟨a,e⟩ := hx; obtain ⟨b,f⟩ := hy
  exact ⟨a+b,by intro t; rw [map_add,e,f]⟩

theorem Has.smul {P : Patch A} {x} (hx : P.Has x) (q : ℚ) :
    P.Has (fun t => q • x t) := by
  obtain ⟨a,e⟩ := hx
  exact ⟨q • a,by intro t; rw [map_smul,e]⟩

structure Spans (P : Patch A) {S : Type} (b : S → ∀ t, A t) : Prop where
  has s : P.Has (b s)
  ind (R : (∀ t, A t) → Prop) (zero : R 0) (add : ∀ x y, R x → R y → R (x+y))
    (smul : ∀ (q : ℚ) x, R x → R (q • x)) (base : ∀ s, R (b s)) (a : P.X) :
    R (fun t => P.p t a)

theorem source (P : Patch A) {X : vec.Obj} (f : ∀ t, Chain X (A t))
    (h : ∀ n (x : X), Deg n x → P.Has (fun t => f t x)) :
    ∃ g : Chain X P.X, ∀ t x, P.p t (g x) = f t x := by
  have s (x) : P.Has (fun t => f t x) := by
    induction x using Gr.induction with
    | pure => exact h _ _ ‹_›
    | add _ _ p q => simp only [map_add]; exact p.add q
  obtain ⟨g,e⟩ := represent (fun t => (P.p t).val) P.ext (fun t => (f t).val) s
  exact ⟨⟨g,fun d => P.deg (fun t => by rw [e]; exact (f t).deg d),fun x =>
    P.ext (fun t => by rw [← (P.p t).d,e,e,(f t).d])⟩,e⟩

end Patch

end Sample
end OAI.NumberTheory.Langlands.DG
