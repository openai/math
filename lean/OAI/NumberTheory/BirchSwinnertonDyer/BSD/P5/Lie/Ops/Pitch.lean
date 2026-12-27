module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Show


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open Filter
open scoped ENNReal

variable {p : Nat.Primes} {O : Ops p}
variable {a b t : Type}

section

variable {j k : ℕ} {X Y : Matrix a b O.F}

theorem FSmall.zero : O.FSmall k (0 : Matrix a b O.F) := by
  rw [FSmall, smul_zero]
  exact Entries.zero

theorem FSmall.sub (hx : O.FSmall k X) (hy : O.FSmall k Y) :
    O.FSmall k (X-Y) := by
  rw [FSmall, smul_sub]
  exact Entries.sub hx hy

theorem FSmall.weaken (h : O.FSmall k X) (le : j ≤ k) :
    O.FSmall j X := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have g := Entries.nsmul h (p.val ^ i)
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, ← mul_smul, pow_add,
    mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul] at g
  exact g

end

variable [O.Laws] in
theorem Cong.eventually_fSmall {X : ℕ → Matrix a b O.F}
    (h : O.Cong id X) : ∀ᶠ n in atTop, O.FSmall n (X n) := by
  obtain ⟨k,hk⟩ := PClear.power (Cong.iff.mp h)
  filter_upwards [eventually_ge_atTop (k+2)] with n hn
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show n + k ≤ n^2 by nlinarith)
  have hpos : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have he : ((p.val : ℚ)^l * ((p.val : ℚ)^k * (mord p n : ℚ)⁻¹)) =
      ((p.val : ℚ)^n)⁻¹ := by
    rw [mord, Nat.cast_pow, hl, pow_add, pow_add]
    field_simp
  have hy := (hk n).nsmul (p.val ^ l)
  rw [FSmall, ← he, mul_smul, mul_smul, ← Nat.cast_pow, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact hy

/-- Two-scale coarse error. -/
def Pitch (O : Ops p) (X : ℕ → ℕ → Matrix a b O.F) : Prop :=
  ∃ c : ℕ, ∀ j k : ℕ, j + c ≤ k → ∀ᶠ n in atTop, O.FSmall j (X k n)

namespace Pitch

variable {X Y : ℕ → ℕ → Matrix a b O.F}

theorem eventually (h : O.Pitch X) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, O.FSmall j (X k n) := by
  obtain ⟨c,g⟩ := h
  exact eventually_atTop.mpr ⟨j+c,g j⟩

theorem zero : O.Pitch (fun _ _ => (0 : Matrix a b O.F)) :=
  ⟨0, fun _ _ _ => Eventually.of_forall fun _ => FSmall.zero⟩

theorem of_cong [O.Laws] (h : ∀ k, O.Cong id (X k)) : O.Pitch X := by
  refine ⟨0, fun j k _ => ?_⟩
  filter_upwards [(h k).eventually_fSmall, eventually_ge_atTop j] with _ g le
  exact g.weaken le

theorem sub (hx : O.Pitch X) (hy : O.Pitch Y) :
    O.Pitch (fun k n => X k n - Y k n) := by
  obtain ⟨c,hx⟩ := hx
  obtain ⟨d,hy⟩ := hy
  refine ⟨max c d, fun j k h => ?_⟩
  filter_upwards [hx j k (by omega), hy j k (by omega)] with _ g g'
  exact g.sub g'

theorem columns [Finite b]
    (h : ∀ j, O.Pitch (fun k n => (X k n).submatrix id (fun _ : Unit => j))) :
    O.Pitch X := by
  choose c hc using h
  obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
  refine ⟨d, fun j k hk => ?_⟩
  have ht i : j + c i ≤ k := (Nat.add_le_add_left (hd (Set.mem_range_self i)) j).trans hk
  filter_upwards [eventually_all.mpr (fun i => hc i j k (ht i))] with _ g
  intro i l; exact g l i ()

theorem subcolumns (h : O.Pitch X) (f : t → b) :
    O.Pitch (fun k n => (X k n).submatrix id f) := by
  obtain ⟨c,g⟩ := h
  exact ⟨c, fun j k le => (g j k le).mono fun _ h i l => h i (f l)⟩

theorem transpose (h : O.Pitch X) : O.Pitch (fun k n => (X k n).transpose) := by
  obtain ⟨c,g⟩ := h
  exact ⟨c, fun j k le => (g j k le).mono fun _ h i l => h l i⟩

private lemma balance (p : Nat.Primes) (j d : ℕ) :
    ((p.val : ℚ) ^ j)⁻¹ = (p.val ^ d : ℕ) * ((p.val : ℚ) ^ (j+d))⁻¹ := by
  have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [Nat.cast_pow, pow_add, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul]

variable [O.Background] [Finite t]

theorem left [Fintype a] (h : O.Pitch X) (T : Matrix t a O.F) :
    O.Pitch (fun k n => T * X k n) := by
  obtain ⟨d,hd⟩ := PClear.power (PClear.const (I := Unit) T)
  obtain ⟨c,g⟩ := h
  refine ⟨d+c, fun j k hk => ?_⟩
  filter_upwards [g (j+d) k (by omega)] with n hn
  rw [FSmall, balance p j d, mul_smul, Nat.cast_smul_eq_nsmul,
    ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact Entries.mul (hd ()) hn

theorem right [Fintype b] (h : O.Pitch X) (T : Matrix b t O.F) :
    O.Pitch (fun k n => X k n * T) := by
  obtain ⟨d,hd⟩ := PClear.power (PClear.const (I := Unit) T)
  obtain ⟨c,g⟩ := h
  refine ⟨d+c, fun j k hk => ?_⟩
  filter_upwards [g (j+d) k (by omega)] with n hn
  rw [FSmall, balance p j d, mul_smul, Nat.cast_smul_eq_nsmul,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact Entries.mul hn (hd ())

end Pitch

/-- Supported correction. -/
lemma Stable.near_one {u : Subalgebra ℚ O.F} (h : O.Stable u)
    [Fintype a] [DecidableEq a] {M : Matrix a a O.F}
    (m : Entries u M) (small : O.FSmall 1 (M-1)) :
    ∃ Z, O.FI Z ∧ Entries u Z ∧ Z*M = 1 ∧ M*Z = 1 := by
  rw [FSmall,pow_one] at small
  have g := h _ small ((m.sub .one).smul _)
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast p.prop.ne_zero),
    add_sub_cancel] at g
  exact g

/-- Scale multipliers against a positive clearing, ending at a p-power. -/
lemma scale_tower [O.Background] [Finite a] [Finite b]
    {u : Subalgebra ℚ O.F} {M : Matrix a b O.F}
    (m : Entries u M) {s : ℕ} (hs : 0 < s) :
    ∃ k : ℕ, ∃ Z, O.FI Z ∧ Entries u Z ∧ s • Z = (p.val ^ k : ℕ) • M := by
  obtain ⟨k,hk⟩ := PClear.power (PClear.const (I := Unit) ((s : ℚ)⁻¹ • M))
  refine ⟨k,_,hk (),(m.smul _).nsmul _,?_⟩
  rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℚ s, smul_inv_smul₀ (by positivity)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
