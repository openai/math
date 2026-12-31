module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Unary
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing

/-!
# Schedule of wing tables

One sequence tab(n) with a different truncation in each frequency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF

variable (p : ℕ) {u v : ℤ}

def tempo (u : ℤ) : ℕ := p ^ (u-1).toNat
abbrev cut (u : ℤ) (n : ℕ) := tempo p u * n

variable [Fact p.Prime]

lemma cut_ge (u : ℤ) (n : ℕ) : n ≤ cut p u n :=
  Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _)

lemma tempo_z (hu : 0 < u) :
    z p ^ tempo p u = phi p (u-1) (z p) := by
  rw [tempo,← phi_nat_z,Int.toNat_of_nonneg (by omega)]

lemma phi_cut {d : ℤ} (hu : 0 < u) (hv : 0 < u+d) (n : ℕ) :
    phi p d (z p ^ cut p u n) = z p ^ cut p (u+d) n := by
  rw [cut,cut,pow_mul,pow_mul,map_pow,tempo_z p hu,tempo_z p hv,
      ← phi_add,show d+(u-1) = u+d-1 by omega]

lemma cut_cost (hu : 2 ≤ u) (n : ℕ) : cut p u n / (p^u.toNat - 1) ≤ 3*n/4 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have a : 2 ≤ tempo p u := by
    refine hp.trans ?_
    simpa only [tempo,pow_one] using Nat.pow_le_pow_right (show 0 < p by omega)
      (show 1 ≤ (u-1).toNat by omega)
  have b : tempo p u * 2 ≤ p^u.toNat := calc
    _ ≤ tempo p u * p := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [tempo,← pow_succ,show (u-1).toNat+1 = u.toNat by omega]
  let d := p^u.toNat - 1
  have c : tempo p u * 4 ≤ 3*d := by omega
  change cut p u n / d ≤ _
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show d > 0 by omega)
  calc
    _ = cut p u n / d * d * 4 := by ring
    _ ≤ cut p u n * 4 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = tempo p u * 4 * n := by unfold cut; ring
    _ ≤ 3*d*n := Nat.mul_le_mul_right _ c
    _ = _ := by ring

variable {p} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι} (W : K.Wing)

/-- Truncated period table. -/
abbrev tab (u : ℤ) (n : ℕ) := W.table u (cut p u n)

variable {W}

lemma tab_read (h : W.Formal) {l : ℤ} (hl : 0 ≤ l) (lu : l ≤ u) (n : ℕ) :
    CongMat (Jq p l u ^ W.over.w) (Dq W.over l u * tab W u n) W.mark := by
  apply CongMat.of_entry
  intro k j
  apply ((shards p lu).pow _).test
  intro i hi S _ f e
  rw [← Matrix.sub_apply]
  apply test_entry
  rw [Matrix.map_mul,Dq_spec W.over hi f e,← Matrix.map_mul]
  exact (h.read _ (hl.trans (Finset.mem_Ico.mp hi).1) (Finset.mem_Ico.mp hi).2).spec f e

lemma tab_growth (h : W.Formal) (hu : 2 ≤ u) :
    ∃ C, ∀ n e : ℕ, C + 3*n/4 ≤ e → ∀ i j, ∃ x,
      incQ p x = (p : AQ p) ^ e * tab W u n i j := by
  obtain ⟨C,g⟩ := h.growth (show 0 < u by omega)
  refine ⟨C,fun n e he i j => ?_⟩
  let d := C + cut p u n / (p^u.toNat-1)
  have de : d ≤ e := le_trans (Nat.add_le_add_left (cut_cost p hu n) C) he
  obtain ⟨F,r⟩ := g (cut p u n)
  have v : incQ p (F i j) = (p : AQ p) ^ d * tab W u n i j :=
    Matrix.ext_iff.mpr r.symm i j
  exact ⟨p ^ (e-d) * F i j, by rw [map_mul,map_pow,map_natCast,v,← mul_assoc,← pow_add,
    Nat.sub_add_cancel de]⟩

lemma tab_thick (h : W.Formal) (hu : 0 < u) {m n : ℕ} (le : m ≤ n) :
    CongMat ((Zq p ^ tempo p u)^m) (tab W u n) (tab W u m) := by
  rw [← pow_mul]
  exact h.thick hu (Nat.mul_le_mul_left _ le)

lemma tab_frob (h : W.Formal) {d : ℤ} (hu : 0 < u) (hv : 0 < u+d) (n : ℕ) :
    CongMat (Zq p ^ cut p (u+d) n)
      ((tab W u n).map (phiQ p d)) (tab W (u+d) n) :=
  h.frob _ _ hu hv (dvd_of_eq (phi_cut p hu hv n).symm)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
