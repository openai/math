module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Puncture

/-!
# Vector families in function spaces
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED

variable {X Y : Type}
variable {A B C : Type*}
variable [AddCommGroup A] [Module K0 A] [AddCommGroup B] [Module K0 B]
variable [AddCommGroup C] [Module K0 C]

def blade (f : X → K0) (a : A) : X → A := fun x => f x • a

theorem blade_def (f : X → K0) (a : A) : blade f a = fun x => f x • a := rfl

/-- Finite sums of vectors times scalar functions from V. -/
inductive Based (V : Submodule K0 (X → K0)) : (X → A) → Prop where
  | leaf {f} (h : f ∈ V) (a : A) : Based V (blade f a)
  | add {p q} : Based V p → Based V q → Based V (p + q)

namespace Based

variable {U V W : Submodule K0 (X → K0)} {p : X → A}

theorem zero : Based V (0 : X → A) := by
  simpa [blade_def, Pi.zero_def] using leaf V.zero_mem (0 : A)

theorem scalar {f} (h : f ∈ V) : Based V f := by
  simpa [blade_def] using leaf h (1 : K0)

theorem sum {I : Type*} {s : Finset I} {p : I → X → A} (h : ∀ i ∈ s, Based V (p i)) :
    Based V (∑ i ∈ s, p i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem map (h : Based V p) (L : A →ₗ[K0] B) : Based V (fun x => L (p x)) := by
  induction h with
  | leaf hf a => simpa only [blade_def, map_smul] using leaf hf (L a)
  | add _ _ i j => simpa only [Pi.add_def, map_add] using i.add j
theorem prod (mul : ∀ f ∈ U, ∀ g ∈ V, f * g ∈ W)
    (L : A →ₗ[K0] B →ₗ[K0] C) {q : X → B} (hp : Based U p) (hq : Based V q) :
    Based W (fun x => L (p x) (q x)) := by
  induction hp with
  | leaf hf a =>
    induction hq with
    | leaf hg b =>
      simpa only [blade_def, map_smul, LinearMap.smul_apply, Pi.mul_apply, ← mul_smul, mul_comm]
        using leaf (mul _ hf _ hg) (L a b)
    | add _ _ i j => simpa only [Pi.add_def, map_add] using i.add j
  | add _ _ i j =>
    simpa only [Pi.add_def, map_add, LinearMap.add_apply] using i.add j

theorem mono (h : Based V p) (hvw : V ≤ W) : Based W p := by
  induction h with
  | leaf hf a => exact leaf (hvw hf) a
  | add _ _ i j => exact i.add j

theorem expand (h : Based V p) :
    ∃ (I : Type) (_ : Fintype I) (f : I → X → K0) (a : I → A),
      (∀ i, f i ∈ V) ∧ p = ∑ i, blade (f i) (a i) := by
  induction h with
  | @leaf f hf a =>
    exact ⟨Unit, inferInstance, fun _ => f, fun _ => a, fun _ => hf, by simp⟩
  | add _ _ i j =>
    obtain ⟨I,_,f,a,hf,rfl⟩ := i
    obtain ⟨J,_,g,b,hg,rfl⟩ := j
    exact ⟨I ⊕ J, inferInstance, Sum.elim f g, Sum.elim a b,
      fun i => by cases i; exact hf _; exact hg _,
      by rw [Fintype.sum_sum_type]; rfl⟩

theorem interpolate (h : Based V p) (P : Puncture V) (x : X) :
    ∑ i, (P.L i).val x • p i.val = p x := by
  induction h with
  | leaf hf a => rw [blade_def]; simp only [← mul_smul, ← Finset.sum_smul, P.interpolate hf]
  | add _ _ i j => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, i, j]

theorem puncture (h : Based V p) (P : Puncture V) :
    ∑ i, blade (P.L i).val (p i.val) = p := by
  funext x
  rw [Finset.sum_apply]
  exact h.interpolate P x

theorem small (h : Based V p) :
    ∃ W ≤ V, Module.Finite K0 W ∧ Based W p := by
  obtain ⟨I,_,f,a,hf,rfl⟩ := h.expand
  refine ⟨Submodule.span K0 (Set.range f), Submodule.span_le.mpr ?_,
    Module.Finite.span_of_finite K0 (Set.finite_range _), ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hf i
  · exact sum fun i _ => leaf (Submodule.subset_span (Set.mem_range_self i)) _

end Based

end OAI.ArithmeticGeometry.Langlands.Script.Generic
