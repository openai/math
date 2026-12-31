module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder.Intertwine
public import Mathlib.Algebra.Polynomial.Roots

/-!
# A highest vector by interpolation
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

open Polynomial
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set H} {c : H → H}

namespace Ladder

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {L : Ladder s c (∀ n, V n)} {M : ∀ n, Ladder s c (V n)}
  {v : ∀ n, V n} {x m : H} {f : ℕ → ℝ}
variable (r : ∀ n, L.Respects (M n) (LinearMap.proj n))
  (hi : ∀ n, (M n).High (f n • m) (v n))

private def vanishing (f : ℕ → ℝ) (v : ∀ n, V n) : Set (∀ n, V n) :=
  {w | ∃ p : ℂ[X], p.eval 1 = 0 ∧ ∀ n, w n = (p.eval (f n : ℂ)) • v n}

include r hi

private theorem stable : L.Stable (L.down (vanishing f v)) := by
  apply L.stable_down
  · rintro y w ⟨p,hp,eq⟩
    apply L.mem_down
    refine ⟨p * X * C (⟪m,y⟫ : ℂ),by simp [hp],fun n => ?_⟩
    rw [show (L.ht y w) n = (M n).ht y (w n) from (r n).ht y w,
      eq,map_smul,(hi n).wt,real_inner_smul_left]
    simp only [eval_mul,eval_C,eval_X,smul_smul,Complex.ofReal_mul,mul_assoc]
  · rintro a w ⟨p,_,eq⟩
    have : L.up a w = 0 := by
      funext n
      rw [show (L.up a w) n = (M n).up a (w n) from (r n).up a w,
        eq,map_smul,(hi n).up]
      simp
    rw [this]
    exact zero_mem _

private theorem top_coeff (hx : Strict s x) (w : ∀ n, V n)
    (hw : w ∈ L.down (vanishing f v)) :
    ∃ p : ℂ[X], p.eval 1 = 0 ∧ ∀ n,
      w n - (p.eval (f n : ℂ)) • v n ∈ (M n).below x ⟪f n • m,x⟫ := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,z,⟨p,hp,eq⟩,rfl⟩ := hu
    by_cases e : l = []
    · subst l
      exact ⟨p,hp,fun n => by simp [eq]⟩
    refine ⟨0,by simp,fun n => ?_⟩
    rw [show (L.word l z) n = (M n).word l (z n) from (r n).word l z,eq,map_smul]
    simp only [eval_zero,zero_smul,sub_zero]
    exact Submodule.smul_mem _ _ ((hi n).wt.word_below hx l le_rfl fun h => (e h).elim)
  | zero => exact ⟨0,by simp,by simp⟩
  | add u w _ _ iu iw =>
    obtain ⟨p,hp,hu⟩ := iu
    obtain ⟨q,hq,hw⟩ := iw
    refine ⟨p+q,by simp [hp,hq],fun n => ?_⟩
    rw [Pi.add_apply,eval_add,add_smul,add_sub_add_comm]
    exact add_mem (hu n) (hw n)
  | smul a w _ iw =>
    obtain ⟨p,hp,hw⟩ := iw
    refine ⟨C a * p,by simp [hp],fun n => ?_⟩
    rw [Pi.smul_apply,eval_mul,eval_C,mul_smul,←smul_sub]
    exact Submodule.smul_mem _ _ (hw n)

/-- By polynomial specialization at 1, the product has an essential quotient
in which the chosen vector is highest of the desired weight. -/
theorem interpolate (hx : Strict s x) (nz : ∀ n, v n ≠ 0) (inj : Injective f) :
    ∃ D, L.Bare v D ∧ (∀ y, L.ht y v - (⟪m,y⟫ : ℂ) • v ∈ D) ∧ ∀ a, L.up a v = 0 := by
  have free : v ∉ L.down (vanishing f v) := by
    intro h
    obtain ⟨p,hp,res⟩ := top_coeff r hi hx v h
    have : 1 = p := by
      apply eq_of_infinite_eval_eq
      refine (Set.infinite_range_of_injective (Complex.ofReal_injective.comp inj)).mono ?_
      rintro _ ⟨n,rfl⟩
      simp only [Set.mem_ofPred_eq, Function.comp_apply, eval_one]
      by_contra ne
      have h := res n
      rw [← one_smul ℂ (v n), smul_smul,mul_one,←sub_smul] at h
      exact nz n ((hi n).wt.zero le_rfl
        ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr ne)).mp h))
    rw [← this,eval_one] at hp
    exact one_ne_zero hp
  obtain ⟨D,le,bare⟩ := find_bare (stable r hi) free
  refine ⟨D,bare,fun y => le (L.mem_down ?_),?_⟩
  · refine ⟨(X-1)*C (⟪m,y⟫ : ℂ),by simp, fun n => ?_⟩
    rw [Pi.sub_apply,show (L.ht y v) n = (M n).ht y (v n) from (r n).ht y v,
      (hi n).wt,real_inner_smul_left]
    simp only [Pi.smul_apply,Complex.ofReal_mul,eval_mul,eval_C,eval_sub,eval_X,
      sub_mul,sub_smul,one_mul]
  intro a
  funext n
  exact ((r n).up a v).trans ((hi n).up a)

end Ladder
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
