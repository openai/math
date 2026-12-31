module

public import OAI.AlgebraicGeometry.Langlands.Betti.Coords
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
Slot words give a homogeneous basis of the exterior algebra.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade

open Complex (I)

set_option backward.isDefEq.respectTransparency.types false in
inductive Letter
| e | z | b | v
deriving DecidableEq, Fintype

def Letter.p : Letter → ℕ
| .z | .v => 1
| _ => 0

def Letter.q : Letter → ℕ
| .b | .v => 1
| _ => 0

abbrev Word (n : ℕ) := Fin n → Letter

variable {n : ℕ}

def Word.p (w : Word n) := ∑ i, (w i).p
def Word.q (w : Word n) := ∑ i, (w i).q

def cons (l : Letter) (w : Word n) : Word (n+1) := Fin.cons l w

set_option backward.isDefEq.respectTransparency.types false in
lemma p_cons (l : Letter) (w : Word n) : (cons l w).p = l.p + w.p := by
  simp [Word.p, Fin.sum_univ_succ, cons]

set_option backward.isDefEq.respectTransparency.types false in
lemma q_cons (l : Letter) (w : Word n) : (cons l w).q = l.q + w.q := by
  simp [Word.q, Fin.sum_univ_succ, cons]

lemma cons_exists (w : Word (n+1)) : ∃ l u, w = cons l u :=
  ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩

/-- Kähler form in slot i. -/
def vol (i : Fin n) := I • (dz i * db i)

def slot (i : Fin n) : Letter → Blade n
| .e => 1
| .z => dz i
| .b => db i
| .v => vol i

lemma dz_sq (i : Fin n) : dz i * dz i = 0 := cov_sq _
lemma db_sq (i : Fin n) : db i * db i = 0 := cov_sq _

lemma dz_db (i : Fin n) : dz i * db i = (-I) • vol i := by
  simp [vol, smul_smul]

lemma db_dz (i : Fin n) : db i * dz i = I • vol i := by
  rw [db_mul, flip_dz, neg_mul, dz_db, neg_smul, neg_neg]

lemma flip_vol (i : Fin n) : flip (vol i) = vol i := by simp [vol, flip_dz, flip_db]

lemma vol_mul (i : Fin n) (a) : vol i * a = a * vol i := by
  unfold vol
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, db_mul, ← mul_assoc, dz_mul, flip_flip, mul_assoc]

lemma dz_vol (i : Fin n) : dz i * vol i = 0 := by
  rw [vol, mul_smul_comm, ← mul_assoc, dz_sq, zero_mul, smul_zero]

lemma db_vol (i : Fin n) : db i * vol i = 0 := by
  rw [← vol_mul, vol, smul_mul_assoc, mul_assoc, db_sq, mul_zero, smul_zero]

lemma flip_slot (i : Fin n) (l : Letter) :
    flip (slot i l) = (-1 : ℂ) ^ (l.p + l.q) • slot i l := by
  cases l <;> simp [slot, flip_vol, flip_dz, flip_db, Letter.p, Letter.q]

/-- Insert empty slot at front. -/
def shift : Blade n →ₐ[ℂ] Blade (n+1) :=
  pull (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ)

lemma shift_dz (i : Fin n) : shift (dz i) = dz i.succ := pull_cov _ _
lemma shift_db (i : Fin n) : shift (db i) = db i.succ := pull_cov _ _

def word : {n : ℕ} → Word n → Blade n
| 0, _ => 1
| _+1, w => slot 0 (w 0) * shift (word (Fin.tail w))

lemma word_cons (l : Letter) (w : Word n) :
    word (cons l w) = slot 0 l * shift (word w) := by simp [word, cons]

lemma word_e : word (fun _ : Fin n => .e) = 1 := by
  induction n with
  | zero => rw [word]
  | succ n ih =>
    rw [word]
    change 1 * shift (word (fun _ => .e)) = _
    rw [ih, map_one, mul_one]

/-- Creation in one slot gives a word up to scalar (or zero). -/
lemma dz_word (i : Fin n) (w : Word n) :
    dz i * word w = 0 ∨ ∃ r : ℂ, ∃ u : Word n, u.p = w.p+1 ∧ u.q = w.q ∧
      dz i * word w = r • word u := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨l, w, rfl⟩ := cons_exists w
    rw [word_cons, p_cons, q_cons, ← mul_assoc]
    cases i using Fin.cases with
    | zero =>
      cases l with
      | e =>
        refine .inr ⟨1, cons .z w, ?_⟩
        simp [p_cons, q_cons, word_cons, Letter.p, Letter.q, slot, Nat.add_comm]
      | z => exact .inl (by simp [slot, dz_sq])
      | b =>
        refine .inr ⟨-I, cons .v w, ?_⟩
        simp [p_cons, q_cons, word_cons, Letter.p, Letter.q, slot,
          Nat.add_comm, dz_db]
      | v => exact .inl (by simp [slot, dz_vol])
    | succ i =>
      rw [dz_mul, flip_slot, mul_assoc, ← shift_dz, ← map_mul]
      rcases ih i w with h|⟨r, u, hp, hq, h⟩
      · exact .inl (by rw [h, map_zero, mul_zero])
      refine .inr ⟨(-1) ^ (l.p + l.q) * r, cons l u, by rw [p_cons, hp, Nat.add_assoc],
        by rw [q_cons, hq], ?_⟩
      rw [word_cons, h, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma cc_vol (i : Fin n) : cc (vol i) = vol i := by
  rw [vol, cc_smul, map_mul, cc_dz, cc_db, db_dz, smul_smul]
  simp [vol]

def Letter.cc : Letter → Letter
| .z => .b
| .b => .z
| .e => .e
| .v => .v

lemma cc_slot (i : Fin n) (l : Letter) :
    cc (slot i l) = slot i l.cc := by
  cases l <;> simp [slot, cc_dz, cc_db, cc_vol, Letter.cc]

def Word.cc (w : Word n) : Word n := fun i => (w i).cc

lemma Word.p_cc (w : Word n) : w.cc.p = w.q :=
  Finset.sum_congr rfl fun i _ => show (w i).cc.p = _ by cases w i <;> rfl

lemma Word.q_cc (w : Word n) : w.cc.q = w.p :=
  Finset.sum_congr rfl fun i _ => show (w i).cc.q = _ by cases w i <;> rfl

lemma shift_cc (a : Blade n) : shift (cc a) = cc (shift a) := pull_cc ..

lemma cc_word (w : Word n) : cc (word w) = word w.cc := by
  induction n with
  | zero => rw [word, map_one, word]
  | succ n ih =>
    rw [word, map_mul, cc_slot, ← shift_cc, ih]
    conv_rhs => rw [word]
    rfl

lemma db_word (i : Fin n) (w : Word n) :
    db i * word w = 0 ∨ ∃ r : ℂ, ∃ u : Word n, u.p = w.p ∧ u.q = w.q+1 ∧
      db i * word w = r • word u := by
  have h : db i * word w = cc (dz i * word w.cc) := by
    rw [map_mul, cc_dz, ← cc_word, cc_cc]
  rw [h]
  rcases dz_word i w.cc with h|⟨r, u, hp, hq, h⟩
  · exact .inl (by rw [h, map_zero])
  rw [h, cc_smul, cc_word]
  exact .inr ⟨_, u.cc, by rw [Word.p_cc, hq, Word.q_cc],
    by rw [Word.q_cc, hp, Word.p_cc], rfl⟩

lemma span_word :
    ⊤ ≤ Submodule.span ℂ (Set.range (word (n := n))) := by
  let S := Submodule.span ℂ (Set.range (word (n := n)))
  have hw (u : Word n) : word u ∈ S := Submodule.subset_span ⟨u, rfl⟩
  have step (x : Blade n) (h : ∀ u, x * word u ∈ S) (a : Blade n)
      (ha : a ∈ S) : x * a ∈ S := by
    let f := LinearMap.mulLeft ℂ x
    have sub : S ≤ S.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact h u
    exact sub ha
  intro a ha
  clear ha
  change a ∈ S
  induction a using induction_z with
  | one => rw [← word_e]; exact hw _
  | add _ _ h g => exact S.add_mem h g
  | smul _ _ h => exact S.smul_mem _ h
  | dz i _ ha =>
    refine step _ (fun w => ?_) _ ha
    rcases dz_word i w with h|⟨r,u,-,-,h⟩
    · rw [h]; exact S.zero_mem
    · rw [h]; exact S.smul_mem _ (hw _)
  | db i _ ha =>
    refine step _ (fun w => ?_) _ ha
    rcases db_word i w with h|⟨r,u,-,-,h⟩
    · rw [h]; exact S.zero_mem
    · rw [h]; exact S.smul_mem _ (hw _)

open Module

lemma finrank_eq (n : ℕ) : finrank ℂ (Blade n) = Fintype.card (Word n) := by
  let : Module.Finite ℂ (Cot n) := Module.Finite.equiv Cot.iso
  have hc : finrank ℂ (Cot n) = 2*n := by
    rw [← Cot.iso.finrank_eq, Module.finrank_prod, two_mul]
    simp [V]
  let basis0 : Basis _ ℂ (Blade n) := (Module.finBasis ℂ (Cot n)).ExteriorAlgebra
  rw [Module.finrank_eq_card_basis basis0]
  simp [Fintype.card_finset, hc, pow_mul, Word, show Fintype.card Letter = 4 from by decide]

lemma word_independent : LinearIndependent ℂ (word (n := n)) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank span_word (finrank_eq n).symm

/-- Slot-word basis. -/
def basis (n : ℕ) : Basis (Word n) ℂ (Blade n) :=
  Basis.mk word_independent span_word

lemma basis_apply (w : Word n) : basis n w = word w :=
  Basis.mk_apply ..

instance : Module.Finite ℂ (Blade n) := Module.Finite.of_basis (basis n)

def coeff (w : Word n) : Blade n →ₗ[ℂ] ℂ :=
  (basis n).coord w

lemma coeff_word (u w : Word n) :
    coeff u (word w) = if u = w then 1 else 0 := by
  classical
  rw [← basis_apply]
  simp [coeff, Finsupp.single_apply, eq_comm]

lemma sum_word (a : Blade n) :
    ∑ w, coeff w a • word w = a := by
  simp only [← basis_apply]
  exact (basis n).sum_repr a

lemma ext {a b : Blade n} (h : ∀ w, coeff w a = coeff w b) : a = b := by
  rw [← sum_word a, ← sum_word b]
  simp only [h]

@[elab_as_elim]
lemma induction_word {P : Blade n → Prop} (word : ∀ w, P (word w))
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : ℂ) a, P a → P (r • a)) (a : Blade n) : P a := by
  have z : P 0 := by simpa using smul 0 _ (word (fun _ => .e))
  rw [← sum_word a]
  exact Finset.sum_induction _ _ add z (fun _ _ => smul _ _ (word _))

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
