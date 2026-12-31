module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichKoszul
public import OAI.NumberTheory.Langlands.AbelBipro
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Monomial row

At spacing s, k = n+1 columns present line d = k*s with kernel
n neutral copies via adjacent relations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

private theorem copies_cost (c : R.C → ℝ)
    (iso : ∀ {X Y}, IsoA X Y → c X = c Y) (z : c 0 = 0)
    (add : ∀ X Y, c (bip X Y) = c X + c Y)
    (X : R.C) (n : ℕ) : c (bipro fun _ : Fin n => X) = n * c X := by
  induction n with
  | zero =>
    simpa using ((iso (BiproData.empty (fun _ : Fin 0 => X)).iso).symm.trans z)
  | succ n ih =>
    let e : Option (Fin n) ≃ Fin (n+1) := (finSuccEquiv n).symm
    let p := BiproData.option (fun _ : Option (Fin n) => X) (biproData _)
    refine ((iso <| p.iso.trans (bipro.reindex (fun _ => X) e)).symm.trans (add ..)).trans ?_
    change c X + c (bipro fun _ : Fin n => X) = _
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]

namespace Radix

variable (r : R.Radix)

def digits (s : ℝ) (n : ℕ) (d : ℝ) : Mor (bipro fun _ : Fin (n+1) => r.l s) (r.l d) :=
  bipro.desc fun i => r.digit s d (i.val * s)

def adj (s : ℝ) (n : ℕ) :
    Mor (bipro fun _ : Fin n => tUnit R.C) (bipro fun _ : Fin (n+1) => r.l s) :=
  bipro.desc fun i =>
    r.b s ≫ₐ bipro.incl (fun _ => r.l s) i.castSucc -
      r.a s ≫ₐ bipro.incl (fun _ => r.l s) i.succ

set_option backward.isDefEq.respectTransparency.types false in
private theorem adj_monic {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : (r.adj s n).Monic := by
  let f := r.adj s n
  let g := f.ker.incl
  let X : Fin n → R.C := fun _ => tUnit _
  apply f.exact_ker.monic_iff.mpr
  apply bipro.ext_in
  intro i
  rw [Mor.zero_seq]
  change g ≫ₐ bipro.proj X i = 0
  induction i using WellFounded.induction (measure (fun i : Fin n => n-i.val)).wf with
  | h i ih =>
    let p := bipro.proj (fun _ => r.l s) i.succ
    have h : g ≫ₐ (aid _ ≫ₐ f ≫ₐ p) = 0 := by
      rw [Mor.aid_seq, ← Mor.seq_assoc, f.ker_incl_seq, Mor.zero_seq]
    rw [← bipro.total X, Mor.sum_seq, Mor.seq_sum, Finset.sum_eq_single i] at h
    · have hm : (r.a s).Monic :=
        r.v.lineUnit.inv_monic.seq (r.v.step_monic hs)
      apply hm.cancel.mp
      rw [Mor.zero_seq]
      have d : i.castSucc ≠ i.succ := fun l =>
        (Nat.lt_succ_self _).ne (congrArg Fin.val l)
      simp [f, adj, p, X, Mor.sub_seq, bipro.incl_proj_ne _ d] at h
      rw [Mor.seq_assoc]
      exact neg_eq_zero.mp h
    · intro j _ e
      by_cases k : j.castSucc = i.succ
      · rw [Mor.seq_assoc, ← Mor.seq_assoc, ih, Mor.zero_seq]
        change n-j.val < n-i.val
        have : j.val = i.val + 1 := congrArg Fin.val k
        omega
      · simp [f, adj, p, X, Mor.sub_seq, bipro.incl_proj_ne _ k,
          bipro.incl_proj_ne _ (show j.succ ≠ i.succ from fun l =>
            e (Fin.ext (Nat.succ.inj (congrArg Fin.val l))))]
        rfl
    · simp

private theorem digits_epic {s d : ℝ} (hs : 0 ≤ s) (n : ℕ) (hd : ((n:ℝ)+1) * s = d) :
    (r.digits s n d).Epic := by
  have sl : s ≤ d := by
    rw [← hd, add_mul, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hs)
  apply Mor.Epic.of_seq (f := bip.desc (bipro.incl _ 0) (bipro.incl _ (Fin.last n)))
  refine Eq.mpr (congrArg Mor.Epic (bip.ext_out ?_ ?_)) (r.epic_step sl)
  · simp [digits, r.digit_base sl]
  · simp [digits, show (n:ℝ)*s = d-s by linarith, r.digit_top sl]

theorem short_digits {s d : ℝ} (hs : 0 ≤ s) (n : ℕ) (hd : ((n:ℝ)+1) * s = d) :
    ShortExactA (r.adj s n) (r.digits s n d) := by
  refine short_rows (r.adj_monic hs n) (r.digits_epic hs n hd) ?_ ?_ ?_
  · apply bipro.ext_out
    intro i
    simp only [adj, digits, Mor.seq_zero, bipro.incl_desc_seq, Mor.sub_seq,
      Mor.seq_assoc, bipro.incl_desc, sub_eq_zero]
    have nz (j : Fin (n+1)) := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hs
    have hi (j : Fin (n+1)) : s + j.val * s ≤ d := by
      rw [← hd, add_mul, one_mul, add_comm]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) hs) _
    apply R.unit.map_injective (r.v.lineBundle d)
    rw [Bundle.map_seq _ (r.v.lineBundle s), Bundle.map_seq _ (r.v.lineBundle s),
      r.map_a hs, r.map_b hs, r.map_digit (nz _) (hi _), r.map_digit (nz _) (hi _),
      Mor.aid_seq, ← r.add]
    congr 1
    change _ = (↑(i.val + 1):ℝ) * s
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    rfl
  · simp [copies_cost _ R.rk_iso (IsTorsion.rk_eq _) R.rk_bip, l]
  · simp [copies_cost _ R.deg_iso R.deg_zero R.deg_bip, l, hd]

end Radix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
