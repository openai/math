module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin.Shuttle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsAvail

/-! # The satin coating operations (Tate pairs) at leg fee -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
variable {I : Type}


open P3 Disk
open scoped Classical
variable {p : Nat.Primes}

section
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def Taut (A : MIso m m (Mer p)) (r : (Mer p)ˣ) : Prop :=
  (r.val • A.val).Descends (Mer.of p) ∧
  ((r⁻¹).val • A.inv).Descends (Mer.of p)

private lemma taut_one : Taut (1 : MIso m m (Mer p)) 1 := by
  rw [Taut, MIso.val_one, MIso.inv_one, inv_one, Units.val_one, one_smul]
  exact ⟨.one _, .one _⟩

private lemma taut_tensor {A : MIso m m (Mer p)} {B : MIso n n (Mer p)} {r s}
    (h : Taut A r) (k : Taut B s) : Taut (A.tensor B) (r*s) := by
  rw [Taut, mul_inv, MIso.val_tensor, MIso.inv_tensor]
  simp only [Units.val_mul, ← smul_smul]
  constructor
  · rw [← Matrix.kronecker_smul, ← Matrix.smul_kronecker]
    exact h.1.tensor k.1
  · rw [← Matrix.kronecker_smul, ← Matrix.smul_kronecker]
    exact h.2.tensor k.2

private lemma taut_letter (a : Letter) (q : Phase p) (c : ℝ) (j : ℤ)
    (h : a.coeff.DRWeights j j) :
    Taut (a.atlas q c) (Mer.dUnit p (freq p c q) ^ j) := by
  rw [Taut, ← zpow_neg]
  exact ⟨a.atlas_upper q c h, a.atlas_lower q c h⟩

end

private lemma taut_maple (s : Satin I) (q : Phase p) (i : I) :
    Taut (s.word.maple q i) (xiAt (s.legs i) q) := by
  induction s with
  | one => rw [word_one, WW.maple_one, legs_one, Pi.zero_apply, xiAt_zero]; exact taut_one
  | pair j a b =>
    rw [word_pair, legs_pair]
    by_cases hi : i = j
    · subst j
      rw [Pi.single_eq_same, xiAt_band, tpair, WW.maple_mul, WW.maple_ins, WW.maple_ins,
        div_eq_inv_mul]
      simpa only [zpow_neg, zpow_one] using taut_tensor
        (taut_letter (.minus .tate) q a (-1) Coeff.DRWeights.tate.dual)
        (taut_letter (.plus .tate) q b 1 .tate)
    · have : i ∉ (tpair j a b).axes := by simp [tpair,hi]
      rw [Pi.single_eq_of_ne hi, xiAt_zero, WW.maple_of_not_mem _ _ _ this]
      exact taut_one
  | mul s t h k =>
    rw [word_mul, WW.maple_mul, legs_mul, Pi.add_apply, xiAt_add]
    exact taut_tensor h k

private lemma keeps_pair (p : Nat.Primes) (s : Satin I) :
    Keeps p s.word (.base s.word.ι) 1 s.legs ∧
    Keeps p (.base s.word.ι) s.word 1 (-s.legs) := by
  constructor
  · intro i q
    rw [Matrix.castInt_one, Matrix.mul_one, WW.maple_base, MIso.inv_one, Matrix.one_mul]
    exact (taut_maple s q i).1
  · intro i q
    rw [Matrix.castInt_one, Matrix.mul_one, WW.maple_base, MIso.val_one, Matrix.mul_one,
      Pi.neg_apply, xiAt_neg]
    exact (taut_maple s q i).2

lemma keeps_perm_strip (p : Nat.Primes) (s : Satin I) (w : Wrd I) :
    Keeps p (s.layer w) w (perm ℤ (s.strip w)) s.legs ∧
    Keeps p w (s.layer w) (perm ℤ (s.strip w).symm) (-s.legs) := by
  let v : Wrd I := .base s.word.ι
  let e₀ : s.word.ι ≃ Unit := Equiv.ofUnique _ _
  let l : WW.Weave (w*v) w :=
    ((WW.Weave.refl w).prod (.scalar rfl rfl e₀)).trans (.rUnit w)
  have e : l.e = s.strip w := Equiv.ext fun _ => rfl
  constructor
  · have h := (Keeps.uniform p l.uniform).mul ((keeps_pair p s).1.left w)
    rw [Matrix.one_kronecker_one, Matrix.mul_one, add_zero] at h
    rw [← e]
    exact h
  · have h := ((keeps_pair p s).2.left w).mul (Keeps.uniform p l.symm.uniform)
    rw [Matrix.one_kronecker_one, Matrix.one_mul, zero_add] at h
    rw [← e]
    exact h

lemma uncoat_impl (s : Satin I) (w : Wrd I) : (uncoat w s).op.Avail := by
  intro p
  refine WAtom.availAt_keeps (by simp) rfl (perm ℤ (s.strip w)) ?_ ?_
  · rw [uncoat_mat, cast_perm]
  · rw [cost_uncoat]
    exact (keeps_perm_strip p s w).1

lemma encoat_impl (s : Satin I) (w : Wrd I) : (encoat w s).op.Avail := by
  intro p
  refine WAtom.availAt_keeps (by simp) rfl (perm ℤ (s.strip w).symm) ?_ ?_
  · rw [encoat_mat, cast_perm]
  · rw [cost_encoat]
    exact (keeps_perm_strip p s w).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Satin
