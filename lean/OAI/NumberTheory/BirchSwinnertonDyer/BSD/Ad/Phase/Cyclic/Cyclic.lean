module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.MatrixBit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase.Barrier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Cyclic test calculation, as in Ad F.5 and F.8.
We separate the finite and potential-theoretic inputs to the activation bound.

For a query a digit / (2^d N), a bounded test controls pulses e^{v j}
(with a sign added) up to maximum frequency |v| ≤ k/(2^d N).
We amplify even out to unrestricted imaginary frequencies for
integer-profile frequency lists, by the periodic barrier.
Breaking up the list of all characters into D lower-width
lists makes the amplification cheaper.

This file abstracts out the cost profile to state these bounds.
It also proves that at precisely the full-list frequency, the
signed pulse is conjugate to translation of the ghost.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase.Cyclic

open RS Real

variable {N : ℕ} [NeZero N]

/-- Cycle angle (imaginary). -/
@[expose] def τ : ℂ := (2*π)*Complex.I

/-- All character frequencies. -/
@[expose] def goal (g : ZMod N) : ℂ := τ*g.val/N

/-- A bit-signed pulse on the cycle. -/
@[expose] def gate (j : ZMod N) (v : ZMod N → ℂ) : MatU (ZMod N × Fin 2) :=
  MatU.diag fun (g,t) => expU (v g * j.val * MatU.sign t)

theorem gate_add (j : ZMod N) (v w : ZMod N → ℂ) :
    gate j (v+w) = gate j v * gate j w := by
  simp [gate, add_mul, expU_add, ←MatU.diag_mul]


@[simp] theorem gate_zero (j : ZMod N) : gate j 0 = 1 := by simp [gate]

theorem gate_period (j : ZMod N) (w : ZMod N → ℕ)
    {z u : ℂ} (h : Complex.exp z = Complex.exp u) :
    gate j (fun g => w g * z) = gate j (fun g => w g * u) := by
  have he : expU z = expU u := Units.ext h
  unfold gate
  refine congrArg _ (funext ?_)
  rintro ⟨g,t⟩
  change expU (_ * _) = expU (_ * _)
  generalize j.val = n
  conv => lhs; arg 1; lhs; rw [mul_comm]
  conv => rhs; arg 1; lhs; rw [mul_comm]
  fin_cases t <;> simp [expU_nat_mul, expU_neg, he]

theorem gate_bound (j : ZMod N) {w : ZMod N → ℕ} {B : ℕ} (hw : ∀ g, w g ≤ B)
    (z : ℂ) :
    (gate j (fun g => w g * z)).Bound ((N*B) * |z.re|) := by
  apply MatU.Bound.diag
  rintro ⟨g,t⟩
  rw [log_norm_expU]
  have h : (w g:ℝ) * |z.re| * j.val ≤ (N*B)*|z.re| := by
    rw [mul_right_comm (w g:ℝ), mul_comm (w g:ℝ)]
    gcongr
    · exact j.val_lt.le
    · apply hw
  generalize j.val = n at *
  fin_cases t <;> simpa [abs_mul] using h


private def s (t : Fin 2) (g : ZMod N) : ZMod N := if t = 0 then g else -g

private def c (n : ℕ) : ℂ := (Real.sqrt n : ℝ)⁻¹

private def F : Matrix (ZMod N × Fin 2) (ZMod N × Fin 2) ℂ :=
  .of fun (g,t) (h,u) => if t = u then c N * ZMod.stdAddChar (s t g * h) else 0

open scoped _root_.Matrix ComplexConjugate

private theorem F_iso : (F (N:=N))ᴴ * F = 1 := by
  ext ⟨h,u⟩ ⟨k,v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, F, Matrix.of_apply,
    show (star : ℂ → ℂ) = (starRingEnd ℂ) from rfl,
    apply_ite (starRingEnd ℂ),
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hu : u = v
  swap
  · simp [hu]
  subst v
  have m (x : ZMod N) : conj (c N * ZMod.stdAddChar (s u x * h)) *
      (c N * ZMod.stdAddChar (s u x * k)) =
      (N:ℂ)⁻¹ * ZMod.stdAddChar (x * s u (k-h)) := by
    rw [map_mul, mul_mul_mul_comm, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    · rw [show conj (c N) = c N by simp [c]]
      unfold c
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
    · congr 1
      unfold s
      split <;> ring
  simp only [↓reduceIte, m]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  simp only [show s u (k-h) = 0 ↔ h = k by unfold s; split <;> simp [sub_eq_zero, eq_comm]]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [Matrix.one_apply, ZMod.card, hn]


private theorem goal_char (j g : ZMod N) (t) :
    Complex.exp (goal g * j.val * MatU.sign t) = ZMod.stdAddChar (s t g * j) := by
  let a : ℤ := if t = 0 then 1 else -1
  have ha : MatU.sign t = a := by simp [MatU.sign, a]
  have h : s t g * j = ((g.val * j.val * a : ℤ) : ZMod N) := by
    unfold s a
    split <;> simp
  rw [ha, h, ZMod.stdAddChar_coe, goal, τ]
  congr 1
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  ring

/-- Full character phase becomes translation in a fixed (independent of j)
unitary basis. -/
theorem exists_conj :
    ∃ U : MatU (ZMod N × Fin 2), U.Unitary ∧
      ∀ j : ZMod N, U⁻¹ * gate j goal * U =
        (MatU.perm (Equiv.addLeft j)).kron 1 := by
  let U := MatU.ofIso (F (N:=N)) F_iso
  refine ⟨U, MatU.Unitary.ofIso _ _, fun j => ?_⟩
  rw [← MatU.perm_refl, MatU.perm_kron_perm, mul_assoc, inv_mul_eq_iff_eq_mul]
  ext ⟨g,t⟩ ⟨h,u⟩
  rw [MatU.mul_perm_apply, gate, MatU.diag_mul_apply]
  simp only [val_expU, goal_char]
  simp [U,F,mul_add,AddChar.map_add_eq_mul]
  split <;> ring


private theorem radix {B : ℕ} (hB : 0 < B) {D : ℕ} (hN : N ≤ B^D) :
    ∃ w : Fin D → ZMod N → ℕ,
      (∀ i g, w i g < B) ∧ ∀ g, ∑ i, w i g * B^(i : ℕ) = g.val := by
  suffices ∀ d y, y < B^d → ∃ v : Fin d → ℕ, (∀ i, v i < B) ∧
      ∑ i, v i * B^(i:ℕ) = y by
    choose v h hw using fun g : ZMod N => this D g.val (g.val_lt.trans_le hN)
    exact ⟨fun i g => v g i, fun i g => h g i, hw⟩
  intro d
  induction d with
  | zero =>
    intro y hy
    rw [pow_zero] at hy
    exact ⟨0, nofun, by simp; omega⟩
  | succ d ih =>
    intro y hy
    rw [pow_succ] at hy
    obtain ⟨v,hv,h⟩ := ih (y/B) ((Nat.div_lt_iff_lt_mul hB).mpr hy)
    refine ⟨Fin.cons (y%B) v, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using Nat.mod_lt y hB
      · simpa using hv i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ,
        Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul, h]
      exact Nat.mod_add_div' y B


theorem cost_amp {D d B : ℕ} {k : ℝ} (hk : 0 < k) (hB : 0 < B) (hN : N ≤ B^D)
    (hd : N * (B:ℝ) * (d+1) ≤ k)
    (P : (ZMod N → ℂ) → ℝ)
    (zero : P 0 ≤ 0)
    (add : ∀ u v, P (u+v) ≤ P u + P v)
    (congr : ∀ u v, (∀ j, gate j u = gate j v) → P u = P v)
    (growth : ∃ C, ∀ v R, (∀ j, (gate j v).Bound R) →
      P v ≤ C + (√2 / k) * R)
    (sub : ∀ w : ZMod N → ℕ, ∀ z,
      SubAt (fun z : ℂ => P (fun g => w g * z)) z)
    {T : ℝ}
    (start : ∀ v, (∀ g, N * (2:ℝ)^d * ‖v g‖ ≤ k) → P v ≤ T) :
    P goal ≤ D * (T + 24) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨w,hw,h⟩ := radix hB hN
  let z (i : Fin D) : ℂ := τ * B^(i:ℕ) / N
  let v (i : Fin D) (g : ZMod N) := w i g * z i
  have hg : ∑ i, v i = goal := by
    funext g
    rw [Finset.sum_apply, goal, ← h]
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold v z
    push_cast
    ring

  suffices ∀ s : Finset (Fin D), P (∑ i ∈ s, v i) ≤ s.card * (T+24) by
    simpa [hg] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add_one]
    suffices P (v i) ≤ T+24 by linarith [add (v i) (∑ j ∈ s, v j)]
    let A := √2 / k * (N*B)
    have hA : 0 < A := by unfold A; positivity
    obtain ⟨C,hC⟩ := growth
    refine (amplify_periodic (sub (w i)) ?_ hA (Nat.cast_nonneg d)
      (C:=C) (B:=T) ?_ ?_ (z i) ?_).trans ?_
    · exact fun _ _ h => congr _ _ (fun _ => gate_period _ _ h)
    · intro x
      unfold A
      rw [mul_assoc (√2/k)]
      exact hC _ _ (fun j => gate_bound j (fun g => (hw i g).le) x)
    · intro x hx
      refine start _ (fun g => ?_)
      have hpow : (2:ℝ)^d ≤ exp d := by
        simpa [← exp_nat_mul, one_add_one_eq_two] using pow_le_pow_left₀ (by norm_num) (add_one_le_exp 1) d
      have hm : (w i g:ℝ) ≤ B := by exact_mod_cast (hw i g).le
      rw [norm_mul, Complex.norm_natCast]
      calc
        _ ≤ N * exp d * (B * exp (-d)) := by gcongr
        _ = N * B * 1 := by rw [exp_neg]; field_simp
        _ ≤ _ := le_trans (by gcongr; simp) hd
    · simp [z,τ, ← Nat.cast_pow]
    · have ha : A * (d+1) ≤ 2 := by
        unfold A
        rw [mul_assoc]
        calc
          _ ≤ √2/k * k := by gcongr
          _ ≤ _ := by rw [div_mul_cancel₀ _ hk.ne']; exact (Real.sqrt_le_iff.mpr (by norm_num))
      nlinarith [mul_nonneg hA.le (Nat.cast_nonneg d)]


theorem cost_basic
    (P : (ZMod N → ℂ) → ℝ)
    (add : ∀ u v, P (u+v) ≤ P u + P v)
    {T : ℝ}
    (start : ∀ v, (∀ g, ‖v g‖ ≤ 1) → P v ≤ T) :
    P goal ≤ 8*T := by
  have h (v) : P (fun g => v g * 2) ≤ 2 * P v := by
    rw [show (fun g => v g * 2) = v+v by funext; simp [mul_two]]
    linarith [add v v]
  let v (g : ZMod N) := goal g / 8
  have hu (g : ZMod N) : ‖v g‖ ≤ 1 := by
    simp only [v, goal, τ, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_I]
    have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    have hg : (g.val:ℝ) ≤ N := by exact_mod_cast g.val_lt.le
    generalize g.val = a at *
    norm_num
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ hn, one_mul]
    gcongr
    linarith [pi_le_four]
  have E := h (fun g => v g * 2 * 2)
  rw [show (fun g => v g * 2 * 2 * 2) = goal by funext; unfold v; ring] at E
  linarith [start v hu, h v, h (fun g => v g * 2)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase.Cyclic
