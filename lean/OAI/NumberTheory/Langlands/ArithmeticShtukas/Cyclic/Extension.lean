module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Rational
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Generation
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rational spanning and extension of action
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix ComplexConjugate

variable {n : ℕ} {E : Type} [NeZero n]
variable {A B C D' : Word n E}

private def generated : Family n E :=
  fun _ _ => Submodule.span ℂ ((qmap ℂ) '' {g | Built g})

private lemma seed {f : Mat A B ℚ} (hf : Built f) :
    qmap ℂ f ∈ generated A B :=
  Submodule.subset_span ⟨f, hf, rfl⟩

private lemma extend₁ (P : Mat A B ℂ → Prop)
    (add : ∀ {f g}, P f → P g → P (f + g))
    (smul : ∀ (c : ℂ) {f}, P f → P (c • f))
    (rat : ∀ {f}, Built f → P (qmap ℂ f)) :
    ∀ {f}, f ∈ generated A B → P f := by
  intro f hf
  exact Submodule.span_induction (p := fun g _ => P g)
    (by rintro _ ⟨_, h, rfl⟩; exact rat h)
    (by rw [← map_zero (qmap ℂ)]; exact rat .zero)
    (fun _ _ _ _ => add)
    (fun c _ _ => smul c) hf

private lemma extend₂ (P : Mat A B ℂ → Mat C D' ℂ → Prop)
    (add : ∀ {f f' g}, P f g → P f' g → P (f + f') g)
    (smul : ∀ (c : ℂ) {f g}, P f g → P (c • f) g)
    (add' : ∀ {f g g'}, P f g → P f g' → P f (g + g'))
    (smul' : ∀ (c : ℂ) {f g}, P f g → P f (c • g))
    (rat : ∀ {f g}, Built f → Built g → P (qmap ℂ f) (qmap ℂ g)) :
    ∀ {f g}, f ∈ generated A B → g ∈ generated C D' → P f g := by
  intro f g hf hg
  refine extend₁ (fun f => P f g) add (fun c => smul c) ?_ hf
  intro a ha
  exact extend₁ (P _) add' (fun c => smul' c) (rat ha) hg

private lemma gen_mul {f : Mat B C ℂ} {g : Mat A B ℂ}
    (hf : f ∈ generated B C) (hg : g ∈ generated A B) :
    f * g ∈ generated A C := by
  refine extend₂ (fun f g => f * g ∈ generated A C) ?_ ?_ ?_ ?_ ?_ hf hg
  · intros; rw [Matrix.add_mul]; exact Submodule.add_mem _ ‹_› ‹_›
  · intros; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ‹_›
  · intros; rw [Matrix.mul_add]; exact Submodule.add_mem _ ‹_› ‹_›
  · intros; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ‹_›
  · intro _ _ hi hj
    rw [← qmap_mul]
    exact seed (hi.mul hj)

private lemma genKit : TensorKit (generated : Family n E) where
  one {_} := by rw [← qmap_one]; exact seed .one
  mul := gen_mul
  tensor {A A' B B' _ _} hf hg := by
    refine extend₂ (fun f g => tensor f g ∈ generated _ _) ?_ ?_ ?_ ?_ ?_ hf hg
    · intros; rw [add_tensor]; exact Submodule.add_mem _ ‹_› ‹_›
    · intros; rw [smul_tensor]; exact Submodule.smul_mem _ _ ‹_›
    · intros; rw [tensor_add]; exact Submodule.add_mem _ ‹_› ‹_›
    · intros; rw [tensor_smul]; exact Submodule.smul_mem _ _ ‹_›
    · intro _ _ hi hj; rw [← qmap_tensor]; exact seed (hi.tensor hj)
  transpose := by
    refine extend₁ (fun f => fᵀ ∈ generated _ _) ?_ ?_ ?_
    · exact fun hi hj => Submodule.add_mem _ hi hj
    · intro c _ hi; rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ c hi
    · intro _ hi; rw [← qmap_transpose]; exact seed hi.transpose
  conjugate := by
    refine extend₁ (fun f => f.map conj ∈ generated _ _) ?_ ?_ ?_
    · intro f g hi hj
      rw [show (f + g).map conj = _ from Matrix.map_add (hf := map_add _) ..]
      exact Submodule.add_mem _ hi hj
    · intro c f hi
      rw [show (c • f).map conj = conj c • f.map conj by ext; simp]
      exact Submodule.smul_mem _ _ hi
    · intro f hi
      convert seed hi using 1
      ext; simp [qmap_apply]
  swap _ _ _ _ := by rw [← qmap_swap]; exact seed (.swap ..)
  cup _ := by rw [← qmap_cup]; exact seed (.cup ..)
  refineStep _ := by rw [← qmap_refineStep]; exact seed (.refineStep ..)

private lemma in_gen [Finite E] {f : Mat A B ℂ} (hf : Intertwines f) :
    f ∈ generated A B :=
  generation n E generated genKit A B hf

private lemma descend {f : Mat A B ℂ} (hf : f ∈ generated A B) :
    ∀ l : ℂ →ₗ[ℚ] ℚ, Built (f.map l) := by
  refine extend₁ (fun f => ∀ l : ℂ →ₗ[ℚ] ℚ, Built (f.map l)) ?_ ?_ ?_ hf
  · intro g h hi hj l
    rw [show (g + h).map l = _ from Matrix.map_add (hf := map_add _) ..]
    exact (hi l).add (hj l)
  · intro c g hi l
    exact hi (l.comp (LinearMap.mulLeft ℚ c))
  · intro g hg l
    rw [show (qmap ℂ g).map l = (l 1) • g from ?_]
    · exact hg.smul _
    ext i j
    rw [Matrix.map_apply, qmap_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

public theorem generationQ : GenerationQ := by
  intro n _ E _ A B
  refine ⟨fun f hf => ?_, fun _ => in_gen⟩
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have h := descend (in_gen hf) l
  convert h using 1
  ext i j
  exact (LinearMap.congr_fun hl (f i j)).symm

/-! Extension of action -/

universe u

omit [NeZero n] in
private lemma extendQ {M : Type u} [AddCommGroup M] [Module ℂ M]
    (φ : Mat A B ℚ →+ M) :
    ∃ ψ : Mat A B ℂ →ₗ[ℂ] M, ∀ f, ψ (qmap ℂ f) = φ f := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ ℂ)
  let ψ : Mat A B ℂ →ₗ[ℂ] M := {
    toFun f := ∑ i, ∑ j, f i j • φ (Matrix.single i j 1)
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul]
  }
  refine ⟨ψ, fun f => ?_⟩
  change ∑ i, ∑ j, (f i j : ℚ) • φ (Matrix.single i j 1) = φ f
  simp_rw [← map_rat_smul, ← map_sum]
  congr 1
  ext i j
  simp [Matrix.sum_apply, Matrix.single, ite_and]

variable {θ : Equiv.Perm E} {S : Rotating.{u} n E θ} [Finite E]
  (r : RationalOps S)
  (op : ∀ {X Y}, Mat X Y ℂ →ₗ[ℂ] S.space X →ₗ[ℂ] S.space Y)
  (hr : ∀ {X Y} (f : Mat X Y ℚ), op (qmap ℂ f) = r.op f)

include r hr

private lemma c_mul {f : Mat B C ℂ} {g : Mat A B ℂ}
    (hf : Intertwines f) (hg : Intertwines g) :
    op (f * g) = (op f).comp (op g) := by
  refine extend₂ (fun f g => op (f * g) = (op f).comp (op g)) ?_ ?_ ?_ ?_ ?_
    (in_gen hf) (in_gen hg)
  · intro _ _ _ hi hj; rw [Matrix.add_mul, map_add, hi, hj, map_add, LinearMap.add_comp]
  · intro _ _ _ hi; rw [Matrix.smul_mul, map_smul, hi, map_smul, LinearMap.smul_comp]
  · intro _ _ _ hi hj; rw [Matrix.mul_add, map_add, hi, hj, map_add, LinearMap.comp_add]
  · intro _ _ _ hi; rw [Matrix.mul_smul, map_smul, hi, map_smul, LinearMap.comp_smul]
  · intro _ _ hi hj
    rw [← qmap_mul, hr, hr, hr]
    exact r.mul (hi.intertwines _) (hj.intertwines _)

private lemma c_rot {f : Mat A C ℂ} {g : Mat B D' ℂ}
    (hf : Intertwines f) (hg : Intertwines g) (x) :
    S.rotate C D' (op (tensor f g) x) =
      op (tensor (rename θ g) f) (S.rotate A B x) := by
  refine extend₂ (fun f g => S.rotate C D' (op (tensor f g) x) =
    op (tensor (rename θ g) f) (S.rotate A B x)) ?_ ?_ ?_ ?_ ?_ (in_gen hf) (in_gen hg)
  · intro _ _ _ hi hj; simp [add_tensor, tensor_add, hi, hj]
  · intro _ _ _ hi; simp [smul_tensor, tensor_smul, hi]
  · intro _ g h hi hj
    rw [show rename θ (g + h) = rename θ g + rename θ h from rfl]
    simp [tensor_add, add_tensor, hi, hj]
  · intro c _ g hi
    rw [show rename θ (c • g) = c • rename θ g from rfl]
    simp [tensor_smul, smul_tensor, hi]
  · intro _ _ hi hj
    rw [← qmap_tensor, ← qmap_rename, ← qmap_tensor, hr, hr]
    exact r.rotate (hi.intertwines _) (hj.intertwines _) x

omit r hr

public theorem actionExtension : ActionExtension := by
  intro n _ E _ θ S law r
  choose op hr using fun X Y => extendQ (r.op (A := X) (B := Y))
  refine ⟨⟨law, fun {_ _} => op _ _, ?_,
    c_mul r (op _ _) (hr _ _), c_rot r (op _ _) (hr _ _)⟩, hr⟩
  intro A
  rw [← qmap_one, hr]
  exact r.one _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
