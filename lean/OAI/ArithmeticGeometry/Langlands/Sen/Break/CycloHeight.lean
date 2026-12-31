module

public import OAI.ArithmeticGeometry.Langlands.Sen.Break.CycloContact
public import OAI.NumberTheory.Langlands.Ram.Herbrand
import OAI.NumberTheory.Langlands.Ram.Relative

/-!
# Cyclotomic upper numbering via contact intervals

On each interval p^(j−1)−1 to p^j−1, the same contacts
(those fixing level j) account for all the change.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Break

open Analysis.Langlands NumberTheory.Langlands

open IntermediateField Ram

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

lemma ram : ramIndex ℚ_[p] (E p n) = size p n := by
  classical
  rw [← card_pair_pos (K := ℚ_[p]) (L := E p n) (M := QpBar p) (E p n).val]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hit_pos), Nat.card_eq_fintype_card,
    AlgHom.card, rank]

lemma guards {L M : IntermediateField ℚ_[p] (QpBar p)}
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] M] (h : L ≤ M)
    (P : (M →ₐ[ℚ_[p]] QpBar p) → Prop) (hP : ∀ g, P g ↔ g.comp (inclusion h) = L.val) :
    Module.finrank ℚ_[p] L * Nat.card {g // P g} = Module.finrank ℚ_[p] M := by
  let := normedAlgebraOfIsometry (inclusion h).toRingHom (fun _ _ => rfl)
  have : IsScalarTower ℚ_[p] L M := .of_algebraMap_eq fun _ => rfl
  let e : {g // P g} ≃ Fiber L M L.val := Equiv.subtypeEquivRight hP
  rw [Nat.card_congr e, fiber_card, Module.finrank_mul_finrank]

lemma guarded {j : ℕ} (hj : j ≤ n) :
    size p j * Nat.card {g : Emb p n // Takes g (j+1)} = size p n := by
  rw [← rank, ← rank]
  have h : E p j ≤ E p n := level_mono p (Nat.succ_le_succ hj)
  refine guards p h _ fun g => ?_
  have iz : z p n ^ (p ^ (n+1-(j+1))) = inclusion h (z p j) :=
    Subtype.ext (z_small p (Nat.succ_le_succ hj))
  rw [Takes, ratio_pow, iz, eq_comm]
  exact ⟨fun a => ext_z _ a, fun a => DFunLike.congr_fun a (z p j)⟩

lemma slope (j : ℕ) :
    phi ℚ_[p] (E p n) ((p : ℝ)^j - 1) + 1 = ∑ g : Emb p n, clip (cut p n j) (hit g) := by
  have h : -1 ≤ (p : ℝ)^j - 1 := by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) j]
  rw [phi_relative, relative_sum (K := ℚ_[p]) (L := E p n) (M := QpBar p) (E p n).val h,
    ram, sub_add_cancel]
  rfl

lemma step {j : ℕ} (hj : j ≤ n) :
    phi ℚ_[p] (E p n) ((p : ℝ)^(j+1) - 1) - phi ℚ_[p] (E p n) ((p : ℝ)^j - 1) = 1 := by
  classical
  rw [← add_sub_add_right_eq_sub _ _ 1, slope, slope, ← Finset.sum_sub_distrib]
  let P (g : Emb p n) := Takes g (j+1)
  let w (g : Emb p n) := clip (cut p n (j+1)) (hit g) - clip (cut p n j) (hit g)
  have h := WithTop.coe_le_coe.mpr (mono p n (Nat.lt_succ_self j)).le
  have yes (g) (t : P g) : w g = (size p j : ℝ) / size p n := by
    have c (i) (e : (cut p n i : WithTop ℝ) ≤ hit g) :
        clip (cut p n i) (hit g) = cut p n i := by
      rw [← WithTop.coe_eq_coe, coe_clip, min_eq_left e]
    unfold w
    rw [c _ (pass g t), c _ (h.trans (pass g t)), cut, cut, ← sub_div]
    have : (size p j : ℝ) = p ^ (j+1) - (p : ℝ)^j := by
      rw [size, Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one, Nat.cast_pow, pow_succ]
      ring
    rw [this]
  have no (g) (t : ¬ P g) : w g = 0 := by
    unfold w
    rw [sub_eq_zero, ← WithTop.coe_eq_coe, coe_clip, coe_clip,
      min_eq_right (fail g t), min_eq_right ((fail g t).trans h)]
  change ∑ g, w g = _
  rw [← Fintype.sum_subtype_add_sum_subtype P,
    Finset.sum_eq_zero (f := fun g : {g // ¬ P g} => w g) (fun g _ => no g g.prop), add_zero,
    Finset.sum_congr rfl (fun (g : {g // P g}) _ => yes g g.prop),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, ← mul_div_assoc, mul_comm, ← Nat.cast_mul]
  unfold P
  rw [guarded p n hj, div_self (size_pos ..).ne']

public lemma height_eq {j : ℕ} (hj : j ≤ n+1) :
    height ℚ_[p] (E p n) (j+1) = cut p n j := by
  have e : phi ℚ_[p] (E p n) ((p : ℝ)^j - 1) = j := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Nat.cast_succ, ← ih (by omega)]
        linarith [step p n (Nat.le_of_succ_le_succ hj)]
  rw [height, add_sub_cancel_right, ← e, psi_phi, sub_add_cancel, ram, cut]

end OAI.ArithmeticGeometry.Langlands.Sen.Break
