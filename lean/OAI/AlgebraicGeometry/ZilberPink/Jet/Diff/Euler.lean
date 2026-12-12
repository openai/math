module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Diff.Order

/-!
# Euler identity detects order via commutators
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.Op
open Module

namespace OperatorSystem

variable {F R : Type*} [Field F] [CharZero F] [Ring R]
    [Module F R] [IsScalarTower F R R] (p : OperatorSystem F R)
    {n : ℕ} {T : R}

lemma cutout {A ι : Type*} [CompleteLattice A] [WellFoundedLT A] (f : ι → A) :
    ∃ s : Finset ι, (⨅ i ∈ s, f i) ≤ ⨅ i, f i := by
  have H : ∀ k : Aᵒᵈ, IsCompactElement k :=
    ((wellFoundedGT_characterisations (α := Aᵒᵈ)).out 1 4).mp
      (inferInstance : WellFoundedGT Aᵒᵈ)
  exact IsCompactElement.exists_finset_of_le_iSup (H _) f le_rfl

private lemma coordinates (F : Type*) [Field F] [CharZero F] [FiniteDimensional F (Dir F)] :
    ∃ (s : Finset F) (d : s → Dir F), ∀ D, ∑ i, D i.val • d i = (D : Dir F) := by
  classical
  let v (b : F) : Dir F →ₗ[F] F := ⟨⟨fun D => D b, by intros; rfl⟩, by intros; rfl⟩
  obtain ⟨s,hs⟩ := cutout (fun b => (v b).ker)
  let f := LinearMap.pi (fun i : s => v i)
  have hf : f.ker = ⊥ := by
    refine eq_bot_iff.mpr fun D h => ?_
    have hD : D ∈ ⨅ b ∈ s, (v b).ker := (Submodule.mem_iInf _).mpr fun b =>
      (Submodule.mem_iInf _).mpr fun hb => congrFun (LinearMap.mem_ker.mp h) (⟨b,hb⟩ : s)
    show D = 0
    ext b
    exact (Submodule.mem_iInf _).mp (hs hD) b
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨s,fun i => g (Pi.single i 1),fun D => ?_⟩
  simp only [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← map_sum]
  change g (∑ i, Pi.single i (f D i)) = D
  rw [Finset.univ_sum_single]
  exact LinearMap.congr_fun hg D

section

variable {s : Finset F} (d : s → Dir F)
    (hd : ∀ D, ∑ i, D i.val • d i = (D : Dir F))

private def turn (T : R) : R :=
  ∑ i, cut i.val T * p.X (d i)

include hd in
private lemma turn_right (S : R) (D) :
    turn p d (S * p.X D) =
      turn p d S * p.X D + ∑ i, cut i.val S * p.X ⁅D, d i⁆ + S * p.X D := by
  have h : ∑ i, D i.val • p.X (d i) = p.X D := by
    simp_rw [← map_smul]
    rw [← map_sum, hd]
  unfold turn
  simp_rw [cut_mul, p.scalar, add_mul, mul_assoc, smul_mul_assoc, one_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← p.flat, mul_sub]
  abel

private lemma turn_mem (h : T ∈ p.orderSpan n) : turn p d T ∈ p.orderSpan n := by
  apply Submodule.sum_mem
  intro i _
  cases n with
  | zero => rw [p.cut_zero h, zero_mul]; exact zero_mem _
  | succ n => exact p.right (p.cut_mem h _) _

include hd in
private lemma euler (h : T ∈ p.orderSpan (n+1)) :
    turn p d T - (n.succ : F) • T ∈ p.orderSpan n := by
  induction n using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    apply p.orderSpan_cases h
    · exact fun _ ht => sub_mem (turn_mem p d ht) (Submodule.smul_mem _ _ ht)
    · intro S hs D
      rw [turn_right p d hd, Nat.cast_succ, add_smul, one_smul, add_sub_add_right_eq_sub,
        add_sub_right_comm, ← smul_mul_assoc, ← sub_mul]
      apply add_mem
      · cases n with
        | zero =>
          simp only [turn, p.cut_zero hs, zero_mul, Finset.sum_const_zero,
            Nat.cast_zero, zero_smul, sub_self]
          exact zero_mem _
        | succ n => exact p.right (ih n (Nat.lt_succ_self n) hs) D
      · refine Submodule.sum_mem _ fun i _ => ?_
        cases n with
        | zero => rw [p.cut_zero hs, zero_mul]; exact zero_mem _
        | succ n => exact p.right (p.cut_mem hs _) _
    · intro S V hs hv
      simp only [turn, map_add, add_mul, Finset.sum_add_distrib,
        smul_add, add_sub_add_comm]
      exact add_mem hs hv

end

/-- Filtered first-order criterion. -/
theorem first [FiniteDimensional F (Dir F)] (h : T ∈ p.orderSpan n)
    (hc : ∀ b : F, cut b T ∈ p.orderSpan 0) :
    ∃ D, T - p.X D ∈ p.orderSpan 0 := by
  obtain ⟨s,d,hd⟩ := coordinates F
  choose c eq using fun b => p.mem_zero.mp (hc b)
  let D := ∑ i, c i.val • d i
  have tau : turn p d T = p.X D := by
    simp only [turn, D, ← eq, smul_mul_assoc, one_mul, map_sum, map_smul]
  have h1 : T ∈ p.orderSpan 1 := by
    induction n with
    | zero => exact p.orderSpan_le h
    | succ n ih =>
      rcases n with _|n
      · exact h
      refine ih ?_
      have e := euler p d hd h
      rw [tau] at e
      have m := sub_mem (p.orderSpan_mono (Nat.succ_pos n) (p.entryMatrix D)) e
      rw [sub_sub_cancel] at m
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).mp m
  have e := euler p d hd h1
  rw [tau, Nat.cast_one, one_smul] at e
  exact ⟨D, by simpa only [neg_sub] using neg_mem e⟩

end OperatorSystem
end OAI.AlgebraicGeometry.ZilberPink.Jet.Op
