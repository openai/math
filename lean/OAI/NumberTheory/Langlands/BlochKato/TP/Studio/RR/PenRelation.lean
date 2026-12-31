module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Draws

/-!
# Gluing along a single-valued relation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {R : Type*} [Ring R] {A B : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {ι : Type*}

structure PenRelation (U : ι → Submodule R A) (V : ι → Submodule R B)
    (H : A → B → Prop) : Prop where
  add {x y a b} : H x a → H y b → H (x+y) (a+b)
  smul (r : R) {x a} : H x a → H (r • x) (r • a)
  total {i x} : x ∈ U i → ∃ a ∈ V i, H x a
  unique {i j a b x} : a ∈ V i → b ∈ V j → H x a → H x b → a = b

theorem PenRelation.glue {U : ι → Submodule R A} {V : ι → Submodule R B}
    {H} (p : PenRelation U V H) :
    ∃ f, Draws U V f ∧ ∀ i, ∀ x ∈ U i, H x (f x) := by
  have avail x : ∃ a, ∀ i, x ∈ U i → a ∈ V i ∧ H x a := by
    by_cases m : ∃ i, x ∈ U i
    · obtain ⟨i,m⟩ := m
      obtain ⟨a,t,h⟩ := p.total m
      refine ⟨a, fun j n => ⟨?_,h⟩⟩
      obtain ⟨b,s,g⟩ := p.total n
      exact (p.unique s t g h) ▸ s
    exact ⟨0,fun i n => (m ⟨i,n⟩).elim⟩
  choose f hf using avail
  refine ⟨f, fun i => ⟨fun x m => (hf x i m).1, ?_, ?_⟩, fun i x m => (hf x i m).2⟩
  · intro x m y n
    obtain ⟨mx,hx⟩ := hf x i m
    obtain ⟨my,hy⟩ := hf y i n
    obtain ⟨mz,hz⟩ := hf _ i (add_mem m n)
    exact p.unique mz (add_mem mx my) hz (p.add hx hy)
  · intro r x m
    obtain ⟨mx,hx⟩ := hf x i m
    obtain ⟨mz,hz⟩ := hf _ i ((U i).smul_mem r m)
    exact p.unique mz ((V i).smul_mem r mx) hz (p.smul r hx)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
