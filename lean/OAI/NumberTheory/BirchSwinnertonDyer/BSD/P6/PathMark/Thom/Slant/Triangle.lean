module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Beat
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Triangular reading
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Function
open scoped Classical

variable {m : ℤ} (b : Beat m)
variable {A : Type*} [AddCommGroup A] [Module ℚ A]
variable {B : b.X → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℚ (B x)]

/-- Weight-triangular evaluation is a coordinate system up to higher weight. -/
lemma triangular (v : b.X → A) (p : ∀ x, A →ₗ[ℚ] B x) (u : ∀ x, B x)
    (det : ∀ z, (∀ x, p x z = 0) → z = 0) (ne : ∀ x, u x ≠ 0)
    (span : ∀ x z, ∃ t : ℚ, p x z = t • u x)
    (test : ∀ x y, b.wt x ≤ b.wt y →
      p x (v y) = if x = y then u x else 0) :
    ∃ c : b.X → A →ₗ[ℚ] ℚ, (∀ z, z = ∑ x, c x z • v x) ∧
      (∀ x y, c x (v y) = if x = y then 1 else 0) ∧
      ∀ z x, (∀ y, b.wt y < b.wt x → p y z = 0) → p x z = c x z • u x := by
  let f : (b.X → ℚ) →ₗ[ℚ] A :=
    { toFun := fun l => ∑ x, l x • v x
      map_add' := by simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum,mul_smul] }
  have calc_p (l) (x) (h : ∀ y, b.wt y < b.wt x → p y (f l) = 0) :
      p x (f l) = l x • u x := by
    induction e : (b.wt x).toNat using Nat.strong_induction_on generalizing x with
    | h n ih =>
      change p x (∑ x, l x • v x) = _
      rw [map_sum,Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
        map_smul, test _ _ le_rfl, _root_.ite_eq_left rfl]
      intro y _ hy; rw [map_smul]
      rcases lt_or_ge (b.wt y) (b.wt x) with lt | ge
      · have a := ih (b.wt y).toNat (by have := b.pos y; omega)
          y (fun z m => h z (m.trans lt)) rfl
        rw [h y lt, eq_comm,smul_eq_zero, or_iff_left (ne y)] at a
        rw [a,zero_smul]
      · rw [test _ _ ge, _root_.ite_eq_right (Ne.symm hy), smul_zero]
  have fi : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro l e; funext x
    have a := calc_p l x (by simp [e])
    rwa [e,map_zero,eq_comm,smul_eq_zero,or_iff_left (ne x)] at a
  choose r hr using fun x =>
    LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton ℚ _ (u x))
      (LinearMap.ker_eq_bot.mpr (smul_left_injective _ (ne x)))
  let g := LinearMap.pi (fun x => r x ∘ₗ p x)
  have gi : Injective g := by
    rw [injective_iff_map_eq_zero]
    intro z e; apply det z; intro x
    obtain ⟨t,ht⟩ := span x z
    have w : t = 0 := calc
      _ = r x (t • u x) := (DFunLike.congr_fun (hr x) t).symm
      _ = _ := by rw [← ht]; exact congrFun e x
    rw [ht,w,zero_smul]
  have fs : Surjective f := by
    intro z
    obtain ⟨l,e⟩ := LinearMap.surjective_of_injective (f := g ∘ₗ f) (gi.comp fi) (g z)
    exact ⟨_,gi e⟩
  let e := LinearEquiv.ofBijective f ⟨fi,fs⟩
  refine ⟨(fun x => (LinearMap.proj x : (b.X → ℚ) →ₗ[ℚ] ℚ) ∘ₗ e.symm.toLinearMap),
    (fun z => (e.apply_symm_apply z).symm),?_,?_⟩
  · intro x y
    change e.symm (v y) x = _
    have t : v y = e (fun x => if x = y then 1 else 0) := by
      change _ = ∑ x, (if x = y then (1:ℚ) else 0) • v x
      simp
    rw [t,e.symm_apply_apply]
  · rintro z x h
    obtain ⟨l,rfl⟩ := e.surjective z
    change _ = e.symm (e l) x • _
    rw [e.symm_apply_apply]
    exact calc_p l x h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
