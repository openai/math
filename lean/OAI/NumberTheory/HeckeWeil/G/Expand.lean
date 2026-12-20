module
public import OAI.NumberTheory.HeckeWeil.G.Stack
public import OAI.NumberTheory.HeckeWeil.G.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Finset
open scoped BigOperators

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W]
variable {A B : F} (I J : Slots)

lemma packet_stack (x : I → W A) (y : I → W B)
    (h : ∀ i, packet (x i) = packet (y i)) :
    packet (stack I x) = packet (stack I y) := by
  choose g hg using fun i => packet_eq.mp (h i)
  exact packet_eq.mpr ⟨F.ctrl I g, by simp [Blocks.ctrl_stack, hg]⟩

lemma packet_stack_ten (x : I → W A) (y : W B) :
    packet (stack I (fun i => x i ⊗ᵍ y)) = packet (stack I x) + packet y := by
  rw [← Blocks.stack_ten, packet_act, packet_ten]

lemma packet_cross (x : I → W A) (y : J → W B) :
    packet (stack (I.prod J) (fun ij => x ij.1 ⊗ᵍ y ij.2)) =
      packet (stack I x) + packet (stack J y) := by
  rw [← Blocks.fuse_stack I J (fun i j => x i ⊗ᵍ y j), packet_act, ← packet_stack_ten]
  refine packet_stack I _ _ fun i => ?_
  rw [packet_ten, add_comm, ← packet_stack_ten]
  exact packet_stack _ _ _ (by simp [add_comm])

lemma packet_shift_stack (x : I → W A) {p : Packet W}
    (hp : ∀ i, packet (x i) = p) (f : I → ℝ) :
    packet (stack I (fun i => shift (x i) (f i))) =
      packet (stack I (fun i => (anchor (f i) : W F.unit))) + p := by
  cases p with
  | packet B y =>
    rw [← packet_stack_ten]
    refine packet_stack I _ _ fun i => ?_
    rw [packet_ten, ← hp i, add_comm, ← packet_ten]
    apply Eq.symm
    exact packet_eq.mpr ⟨F.unitor A, by rw [anchor, ten_shift, Lat.act_shift, Web.act_unitor]⟩

lemma expect_abs_le_sqrt {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {b : ℝ}
    (h : 𝔼 i, (f i) ^ 2 ≤ b) : 𝔼 i, |f i| ≤ √b := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ h
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun i => |f i|) (fun _ => 1)

private lemma jump [DecidableEq I] (i : I) (N k : ℕ) :
    𝔼 j, (((k + if j = i then 1 else 0 : ℕ) : ℝ) -
      ((N + 1 : ℕ) : ℝ) / Fintype.card I) ^ 2 ≤
      ((k : ℝ) - N / Fintype.card I) ^ 2 + 1 := by
  let p := (Fintype.card I : ℝ)⁻¹
  let z := (k : ℝ) - N * p
  have key (j : I) :
      (((k + if j = i then 1 else 0 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) / Fintype.card I) ^ 2 =
        (z - p) ^ 2 + if j = i then (2 * (z - p) + 1) else 0 := by
    unfold z p
    split <;> push_cast <;> ring
  simp_rw [key, expect_add_distrib, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  change _ + _ * p ≤ z ^ 2 + 1
  linarith [sq_nonneg (p - 1 / 2)]

/-- Expand `N` independent copies of a stack, keeping one extra
zero pad to allow also `N = 0`. -/
lemma expand_packet (x : I → W A) (N : ℕ) :
    ∃ (J : Slots) (B C : F) (y : J → W B) (k : J → I → ℕ),
      packet (stack J y) = N • packet (stack I x) + packet (W.o C) ∧
      (∀ j, packet (y j) = ∑ i, k j i • packet (x i)) ∧
      (∀ j, ∑ i, k j i = N) ∧
      (∀ i, 𝔼 j, ((k j i : ℝ) - N / Fintype.card I) ^ 2 ≤ N) := by
  classical
  induction N with
  | zero =>
    exact ⟨I, F.unit, F.copy I ▣ F.unit, fun _ => 0, fun _ _ => 0, by simp,
      by simp [packet_zero], by simp, by simp⟩
  | succ N ih =>
    obtain ⟨J, B, C, y, k, e, hy, sum, var⟩ := ih
    refine ⟨J.prod I, B ▣ A, C, fun ji => y ji.1 ⊗ᵍ x ji.2,
      fun ji i => k ji.1 i + if ji.2 = i then 1 else 0, ?_, ?_, ?_, ?_⟩
    · rw [packet_cross, e, succ_nsmul, add_right_comm]
    · simp [packet_ten, hy, add_smul, sum_add_distrib, ite_smul]
    · simp [sum_add_distrib, sum]
    · intro i
      rw [← univ_product_univ, expect_product]
      refine (expect_le_expect (fun j _ => jump I i N (k j i))).trans ?_
      rw [expect_add_distrib, Fintype.expect_const, Nat.cast_succ]
      exact add_le_add (var i) le_rfl

end OAI.NumberTheory.HeckeWeil.G
