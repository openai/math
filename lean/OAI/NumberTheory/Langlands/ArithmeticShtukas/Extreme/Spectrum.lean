module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Joint

/-!
# Determinant orbit spectrum

Support step of Paper 5 Lemma detec:alternation, via all-power trace
identity of determinant orbits. No semisimplicity.
-/

public section

open Finset

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

open Polynomial in
private lemma perm_of_sum_pow {I : Type*} [Fintype I] {x y : I → ℂ}
    (h : ∀ n : ℕ, ∑ i, x i ^ n = ∑ i, y i ^ n) :
    ∃ σ : Equiv.Perm I, ∀ i, x i = y (σ i) := by
  have poly (p : ℂ[X]) : ∑ i, p.eval (x i) = ∑ i, p.eval (y i) := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh => simp [sum_add_distrib, ih, jh]
    | monomial n a => simp [eval_monomial, ← mul_sum, h]
  have cnt (z) : Fintype.card {i // x i = z} = Fintype.card {i // y i = z} := by
    let s := univ.image x ∪ univ.image y
    let p : ℂ[X] := ∏ a ∈ s.erase z, (X - C a)
    have hz : p.eval z ≠ 0 := by
      unfold p
      rw [eval_prod]
      exact prod_ne_zero_iff.mpr fun a ha => by simpa [sub_eq_zero] using
        (mem_erase.mp ha).1.symm
    have val (w : I → ℂ) (hw : ∀ i, w i ∈ s) :
        ∑ i, p.eval (w i) = Fintype.card {i // w i = z} * p.eval z := by
      rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const, sum_filter]
      apply sum_congr rfl
      intro i _
      split
      · rename_i h; rw [h]
      · rename_i h
        unfold p
        rw [eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨h, hw i⟩) (by simp)
    have := poly p
    rw [val x (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      val y (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))] at this
    exact_mod_cast mul_right_cancel₀ hz this
  let e z := Fintype.equivOfCardEq (cnt z)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map ..).symm⟩

private lemma eq_char {I : Type*} [Fintype I] (e : (I → ℤ) → ℂ) (h0 : e 0 = 1)
    (h : ∀ k l, e (k + l) = e k * e l) :
    ∃ a : I → ℂˣ, e = char a := by
  classical
  have ne (k) : e k ≠ 0 := left_ne_zero_of_mul (by rw [← h k (-k)]; simp [h0])
  let a : I → ℂˣ := fun i => Units.mk0 (e (Pi.single i 1)) (ne _)
  have s1 (i) : e (Pi.single i 1) = char a (Pi.single i 1) := by simp [char_single, a]
  have sa (i) (n : ℤ) : e (Pi.single i n) = char a (Pi.single i n) := by
    induction n using Int.induction_on with
    | zero => simp [h0, char_zero]
    | succ n ih => rw [Pi.single_add, h, char_add, s1, ih]
    | pred n ih =>
      apply mul_right_cancel₀ (ne (Pi.single i 1))
      rw [← h, s1, ← char_add, ← Pi.single_add, sub_add_cancel, ih]
  use a; funext k
  rw [← univ_sum_single k]
  exact sum_induction _ (fun l => e l = char a l)
    (fun x y hx hy => by rw [h, hx, hy, char_add])
    (by rw [h0, char_zero]) (fun i _ => sa _ _)

open Module Module.End

variable {n : ℕ} {Emb : Type} {d : Lists n Emb} {rt : Emb → Fin n → ℂˣ}
    (o : DetOrbit d rt)

lemma move_commute (k l : d.High → ℤ) : Commute (o.move k) (o.move l) := by
  show o.move k * _ = _
  rw [← o.move_add, ← o.move_add, add_comm]

/-- Only assignments occur in the simultaneous generalized eigenspectrum. -/
lemma spectrum {e} (he : joint o.move e ≠ ⊥) :
    ∃ a ∈ pool d rt, e = char a := by
  obtain ⟨v, hv, hv'⟩ := exists_eigen_of_joint (move_commute o) he
  have e0 : e 0 = 1 := by
    apply smul_left_injective ℂ hv
    simp [← hv', o.move_zero]
  have ea (k l) : e (k + l) = e k * e l := by
    apply smul_left_injective ℂ hv
    change e (k + l) • v = (e k * e l) • v
    rw [← hv', o.move_add, mul_apply, hv', map_smul, hv', mul_comm, mul_smul]
  obtain ⟨a, rfl⟩ := eq_char e e0 ea
  -- Compare all power sums, block by block.
  have perms (b : d.Block) : ∃ σ : Equiv.Perm (Fin n),
      ∀ i, (a (d.pos (b, i)) : ℂ) = (d.root rt b (σ i) : ℂ) := by
    apply perm_of_sum_pow (y := fun i => d.root rt b i)
    intro m
    apply smul_left_injective ℂ hv
    simpa [LinearMap.sum_apply, hv', char_single, ← sum_smul] using
      DFunLike.congr_fun (o.trace b (m : ℤ)) v
  choose σ hσ using perms
  refine ⟨a, (mem_pool ..).mpr ⟨σ, ?_⟩, rfl⟩
  funext i
  simpa [Lists.assignment] using Units.ext (hσ (d.pos.symm i).1 (d.pos.symm i).2).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
