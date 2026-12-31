module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.DuoLight
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Alphabet
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Codes

/-!
# Relative Frobenius lag
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open DuoLight

variable {p : ℕ} [Fact p.Prime]

/-- Alignment on constants through degree f, in some representation. -/
def Locked {D : Type*} [Ring D] (ρ : DuoLight p →+* D)
    (m : DuoLight p) (g : Gp p) (i : ℤ) (f : ℕ) : Prop :=
  ∀ c : TiltO p, c ^ p^f = c → ρ (diff g i c * m) = 0

lemma fixed_extend {c : TiltO p} {a b : ℕ} (hc : c ^ p^a = c) (h : a ∣ b) :
    c ^ p^b = c := by
  obtain ⟨b,rfl⟩ := h
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]

lemma Locked.map {D : Type*} [Ring D] {m : DuoLight p} {g : Gp p} {i : ℤ} {f : ℕ}
    (h : Locked (.id _) m g i f) (ρ : DuoLight p →+* D) : Locked ρ m g i f := by
  intro c hc
  have : diff g i c * m = 0 := h c hc
  rw [this, map_zero]

variable {f : ℕ}

/-- Center a nonnegative lag k modulo f in [−f/2,f/2]. -/
private lemma center {m : DuoLight p}
    {g : Gp p} {k : ℕ} (hk : k < f)
    (h : ∀ c : TiltO p, c ^ p^f = c → X (castBy g c) * m = Y c ^ p^k * m) :
    ∃ i : ℤ, i.natAbs ≤ f / 2 ∧ Locked (.id _) m g i f := by
  by_cases hsmall : k ≤ f / 2
  · refine ⟨k, by omega, fun c hc => ?_⟩
    rw [diff, RingHom.id_apply, ex, ey, Int.toNat_of_nonpos (by omega : -(k:ℤ) ≤ 0),
      show (k:ℤ).toNat = k by omega, pow_zero, pow_one, sub_mul, h c hc, sub_self]
  refine ⟨k-(f:ℤ), by omega, fun c hc => ?_⟩
  have eq (j : ℕ) : X (castBy g c) ^ j * m = (Y c ^ p^k) ^ j * m := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc, h c hc, mul_left_comm, ih, ← mul_assoc, pow_succ']
  rw [diff, RingHom.id_apply, sub_mul, eq, ex, ey,
    Int.toNat_of_nonpos (by omega : (k:ℤ)-f ≤ 0),
    show (-((k:ℤ)-f)).toNat = f-k by omega, pow_zero, pow_one, ← pow_mul,
    ← pow_add, Nat.add_sub_of_le hk.le, ← map_pow, hc, sub_self]

/-- To kill the action of z on mask m it suffices to do so on every
sub-mask with a fixed lag through f. Such lag-locking of the sub-mask
can be imposed *formally*, prior to evaluation. -/
lemma lag_split {D : Type*} [Ring D] (ρ : DuoLight p →+* D)
    (hq : 4 ≤ p^f) (g : Gp p) (z : DuoLight p) {m : DuoLight p} (hm : m*m = m)
    (kill : ∀ n, n*n = n → m*n = n →
      ∀ i : ℤ, i.natAbs ≤ f / 2 → Locked (.id _) n g i f → ρ (z*n) = 0) :
    ρ (z*m) = 0 := by
  classical
  obtain ⟨L⟩ := Alphabet.exists_alphabet hq
  let x := X.comp ((castBy g).comp L.emb)
  let y := Y.comp L.emb
  have sum := sum_rel x y L.card L.four
  rw [← one_mul m, ← sum, Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have kf := Finset.mem_range.mp hk
  have kq := exponent_lt L.card L.four kf
  have pk : p^k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let n := rel x y (p^k) * m
  have hn : n * n = n := by
    unfold n
    rw [mul_mul_mul_comm, hm, rel_mul_rel x y kq kq pk, ite_eq_left rfl, one_mul]
  have mn : m * n = n := (mul_left_comm ..).trans (by rw [hm])
  have lock (c : TiltO p) (hc : c ^ p^f = c) :
      X (castBy g c) * n = Y c ^ p^k * n := by
    obtain ⟨a,rfl⟩ := L.covers c hc
    change x a * (_ * m) = y a ^ p^k * (_ * m)
    rw [← mul_assoc, mul_rel x y pk, mul_assoc]
  obtain ⟨i, hi, hl⟩ := center kf lock
  exact kill n hn mn i hi hl

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
