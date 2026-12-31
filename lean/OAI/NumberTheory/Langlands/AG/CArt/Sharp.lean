module

public import OAI.NumberTheory.Langlands.AG.CArt.Resolve
public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Rules for sharpness
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

open TensorProduct

abbrev line (s : EStamp G) := s.L.sheaf.md
abbrev one (G : GD X) := (ELine.one G).sheaf.md
abbrev inc (s : EStamp G) : line s ⟶ one G := s.e.md
abbrev mark (s : EStamp G) (x : X A) : (line s).obj x →ₗ[A] A := (inc s).app x

lemma mark_mul (s t : EStamp G) (v : (line s).obj x) (w : (line t).obj x) :
    mark (s.mul t) x (v ⊗ₜ[A] w) = mark s x v * mark t x w :=
  s.stamp.app_tmul t.stamp _ _

lemma sharp_flat (h : s.SharpAt x) (l : (ring φ).Flat) : s.SharpAt (X.map φ x) :=
  IsBC.injective_of_flat (s.L.bun.cart (G.step rfl)) ((ELine.one G).bun.cart (G.step rfl))
    (fun _ => ((inc s).nat (G.step rfl) _)) l h

private lemma detect {R M N L : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup L] [Module R M] [Module R N] [Module R L]
    (f : (L ⊗[R] N) →ₗ[R] R) (sur : Surjective f)
    (x : M) (h : ∀ y : N, y ⊗ₜ[R] x = 0) : x = 0 := by
  obtain ⟨z, e⟩ := sur 1
  have v (w : L ⊗[R] N) : w ⊗ₜ[R] x = 0 := by
    induction w with
    | add => simp [add_tmul, *]
    | tmul =>
      apply (TensorProduct.assoc R L N M).injective
      simp [h]
  have := congrArg (fun m => TensorProduct.lid R M (f.rTensor M m)) (v z)
  simpa [e] using this

lemma detect_line {M : ModuleCat.{0} A} (s : EStamp G) (v : M)
    (h : ∀ w : (line s).obj x, w ⊗ₜ[A] v = 0) : v = 0 :=
  detect (L := s.stamp.L.dual.sheaf.obj x)
    (s.stamp.L.eval.appL x) (s.stamp.L.eval.app_bijective x).surjective v h

lemma sharp_mul : (s.mul t).SharpAt x ↔ s.SharpAt x ∧ t.SharpAt x := by
  let M := (line s).obj x
  let N := (line t).obj x
  let f := show M →ₗ[A] A from mark s x
  let g := show N →ₗ[A] A from mark t x
  let j := show (M ⊗[A] N) →ₗ[A] A from mark (s.mul t) x
  have e (v : M) (w : N) : j (v ⊗ₜ[A] w) = f v * g w := mark_mul ..
  change Injective j ↔ Injective f ∧ Injective g
  constructor
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (injective_iff_map_eq_zero _).mpr ?_⟩
    · intro v hv
      refine detect_line (M := M) (x := x) t v fun w => ?_
      apply (TensorProduct.comm A N M).injective
      rw [map_zero, TensorProduct.comm_tmul]
      exact h (by rw [map_zero, e, hv, zero_mul])
    · intro w hw
      exact detect_line (M := N) (x := x) s w fun v => h (by rw [map_zero, e, hw, mul_zero])
  · rintro ⟨a, b⟩
    let : Module.Projective A N := (t.L.bun.fp x).projective
    have c : ⇑j = g ∘ (TensorProduct.lid A N) ∘ f.rTensor N := by
      ext z
      simp only [Function.comp_apply]
      induction z with
      | add => simp [*]
      | tmul => simp [e]
    rw [c]
    exact b.comp ((TensorProduct.lid A N).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap f a))

lemma sharp_iff : (s.mul t).Sharp ↔ s.Sharp ∧ t.Sharp := by
  simp only [EStamp.Sharp, sharp_mul, forall_and]

end CArt
end OAI.NumberTheory.Langlands.AG
