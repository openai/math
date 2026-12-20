module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Book
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {S T : Scheme.{0}} {d e : ℕ} {L M : S.Line}
  {P Q R : Polynomial S.Raw}

namespace Book

open Polynomial

theorem natDegree (h : Book d L P) [Nontrivial S.Raw] : P.natDegree = d :=
  h.deg.antisymm (le_natDegree_of_ne_zero (h.lead.trans_ne one_ne_zero))

theorem monic (h : Book d L P) : P.Monic := by
  nontriviality S.Raw
  rw [Monic, leadingCoeff, h.natDegree]
  exact h.lead

theorem coeff_eq_zero (h : Book d L P) {i : ℕ} (hi : d < i) : P.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hi)

theorem pull (h : Book d L P) (p : T ⟶ S) : Book d (p.lineMap L) (P.map p.rawMap) where
  deg := natDegree_map_le.trans h.deg
  lead := by rw [coeff_map, h.lead, map_one]
  reg i := by rw [coeff_map, ← map_pow]; exact (h.reg i).pull p

theorem reg_eval (h : Book d L P) {s} (hs : L.Reg s) :
    (L^d).Reg (P.eval s) := by
  rw [eval_eq_sum]
  refine LineBundle.reg_sum (fun i hi => ?_)
  have hi := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans h.deg
  simpa only [← pow_add, Nat.sub_add_cancel hi] using (h.reg i).mul (hs.pow i)

theorem reg_eval₂ (h : Book d L P) {p : T ⟶ S} {s} (hs : (p.lineMap L).Reg s) :
    (p.lineMap L ^ d).Reg (P.eval₂ p.rawMap s) := by
  rw [← eval_map]
  exact (h.pull p).reg_eval hs

theorem add_sub (hp : Book d L P) (hq : Book d L Q) (hr : Book d L R) :
    Book d L (P + (Q - R)) where
  deg := (natDegree_add_le ..).trans (max_le hp.deg
    (natDegree_sub_le .. |>.trans (max_le hq.deg hr.deg)))
  lead := by simp [hp.lead, hq.lead, hr.lead]
  reg i := by rw [coeff_add, coeff_sub]; exact (hp.reg i).add ((hq.reg i).sub (hr.reg i))

theorem coeff_scale (h : Book d L P) (s i) :
    (P.scaleRoots s).coeff i = P.coeff i * s^(d-i) := by
  nontriviality S.Raw
  rw [coeff_scaleRoots, h.natDegree]

theorem scale (h : Book d L P) {s} (hs : M.Reg s) :
    Book d (L*M) (P.scaleRoots s) where
  deg := (natDegree_scaleRoots ..).trans_le h.deg
  lead := by rw [h.coeff_scale, h.lead, Nat.sub_self, pow_zero, one_mul]
  reg i := by rw [h.coeff_scale, mul_pow]; exact (h.reg i).mul (hs.pow _)

theorem pull_scale (h : Book d L P) (s) (p : T ⟶ S) :
    (P.scaleRoots s).map p.rawMap = (P.map p.rawMap).scaleRoots (p.rawMap s) := by
  ext i
  rw [coeff_map, h.coeff_scale, map_mul, map_pow, (h.pull p).coeff_scale, coeff_map]

theorem scale_zero (h : Book d L P) : P.scaleRoots 0 = X^d := by
  nontriviality S.Raw
  rw [scaleRoots_zero, h.monic.leadingCoeff, one_smul, h.natDegree]

theorem mul (hp : Book d L P) (hq : Book e L Q) : Book (d+e) L (P*Q) where
  deg := natDegree_mul_le.trans (Nat.add_le_add hp.deg hq.deg)
  lead := by
    rw [coeff_mul_add_eq_of_natDegree_le hp.deg hq.deg, hp.lead, hq.lead, one_mul]
  reg i := by
    rw [coeff_mul]
    apply LineBundle.reg_sum
    rintro ⟨j,k⟩ he
    have := Finset.mem_antidiagonal.mp he
    change j + k = i at this
    dsimp only
    rcases lt_or_ge d j with hj|hj
    · rw [hp.coeff_eq_zero hj, zero_mul]; exact LineBundle.reg_zero _
    rcases lt_or_ge e k with hk|hk
    · rw [hq.coeff_eq_zero hk, mul_zero]; exact LineBundle.reg_zero _
    rw [show d + e - i = (d-j)+(e-k) by omega, pow_add]
    exact (hp.reg _).mul (hq.reg _)

theorem X_pow (L : S.Line) (d) : Book d L (X^d) where
  deg := natDegree_X_pow_le _
  lead := by simp
  reg i := by
    rw [coeff_X_pow]
    split
    · subst i
      rw [Nat.sub_self, pow_zero]
      exact LineBundle.reg_one _
    · exact LineBundle.reg_zero _

theorem add_C (h : Book d L P) (hd : d ≠ 0) {s : S.Raw} (hs : (L^d).Reg s) :
    Book d L (P + C s) where
  deg := (natDegree_add_le ..).trans (max_le h.deg (by simp))
  lead := by simp [coeff_C, h.lead, hd]
  reg i := by
    rw [coeff_add, coeff_C]
    refine (h.reg i).add ?_
    split
    · subst i; exact hs
    · exact LineBundle.reg_zero _

theorem X_sub_C {s} (hs : L.Reg s) : Book 1 L (X - C s) := by
  simpa only [sub_eq_add_neg, pow_one, map_neg] using
    (X_pow L 1).add_C one_ne_zero (show (L^1).Reg (-s) by rw [pow_one]; exact hs.neg)

theorem prod_X_sub_C {s : Fin d → S.Raw} (hs : ∀ i, L.Reg (s i)) :
    Book d L (∏ i, (X - C (s i))) := by
  induction d with
  | zero => simpa using X_pow L 0
  | succ d ih =>
    rw [Fin.prod_univ_castSucc]
    exact (ih (fun _ => hs _)).mul (X_sub_C (hs _))

end Book
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
