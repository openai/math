module

public import OAI.NumberTheory.Beal.Jets.Algebra

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg

theorem JExact.self : JExact (p : PadicAlgCl p) 1 (1-1) := by
  rw [sub_self]
  exact (JBound.natCast p).exact VExact.self

theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValNat p n) (padicValNat p n - 1 : ℝ) := by
  refine ⟨VExact.natCast hn, ?_⟩
  generalize hm : padicValNat p n = m
  obtain ⟨k,hk⟩ : p^m ∣ n := hm ▸ pow_padicValNat_dvd
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have h := (self (p:=p)).pow_loss m
  have h' := h.bound.mul_loss ((JBound.natCast k).mono le_rfl (by norm_num))
  rw [mul_one, add_zero] at h'
  exact h'.der

theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValInt p n) (padicValInt p n - 1 : ℝ) := by
  cases n with
  | ofNat n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n) (by simpa using hn))
  | negSucc n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n+1) (by omega)).neg

theorem JExact.ratCast {n : ℚ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValRat p n) (padicValRat p n - 1 : ℝ) := by
  rw [Rat.cast_def, padicValRat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact (intCast (by simpa using hn)).div_loss (natCast n.den_ne_zero)

end OAI.NumberTheory.Beal
