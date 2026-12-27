module

import Mathlib.Algebra.Field.ZMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Power
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Synthetic division in a (possibly incomplete) filtered ring

Suppose `b : A⟦X⟧` integral (all coefficients have shift ≥ 0), `y : A` of strong shift one, and evaluation `b(y) = 0`
(meaning partial sums tend to zero). Then `b = (X-y)c` with `c` integral.
We iterate for many roots to get a factorization useful at an additional point
or for the derivative. We then apply to substitutions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function

namespace BSDSpec.Timepiece.Recognition

namespace Mesh
open PowerSeries

variable {A I : Type*} [CommRing A] (M : Mesh A) {b c : PowerSeries A} {y z d : A}

def Integr (b : A⟦X⟧) : Prop := ∀ n, M.ge 0 (coeff n b)
def cut (b : A⟦X⟧) (z : A) (n : ℕ) : A := ∑ i ∈ Finset.range n, coeff i b * z ^ i
def Eval (b : A⟦X⟧) (z d : A) : Prop := M.Lim (cut b z) d

private theorem succ (b : A⟦X⟧) (z : A) (n : ℕ) :
    cut b z (n + 1) = cut b z n + coeff n b * z ^ n := Finset.sum_range_succ _ _

private theorem shift (y : A) (c : A⟦X⟧) (z : A) (n : ℕ) :
    cut ((X - C y) * c) z (n + 1) + z ^ (n + 1) * coeff n c =
    (z - y) * cut c z (n + 1) := by
  induction n with
  | zero => simp [cut]; ring
  | succ n ih =>
    rw [succ, eq_sub_iff_add_eq.mpr ih, succ c z (n + 1)]
    rw [sub_mul X, map_sub, coeff_succ_X_mul, coeff_C_mul]
    ring

variable {M}

theorem Eval.lim (h : M.Eval b z d) : M.Lim (cut b z) d := h

theorem Eval.gap (h : M.Eval b z d) (hb : M.Integr b) (hz : M.ge 1 z) (n : ℕ) :
    M.ge n (cut b z n - d) := by
  apply h.lim.gap
  intro k hk
  rw [succ, add_sub_cancel_left]
  exact M.down (M.mul (hb k) (M.pow hz k)) (by omega)

theorem Eval.sub (h : M.Eval b z y) (hc : M.Eval c z d) : M.Eval (b - c) z (y - d) :=
  (h.lim.sub hc.lim).congr fun n => by simp [cut, sub_mul, Finset.sum_sub_distrib]

theorem eval_C (M : Mesh A) (z y : A) : M.Eval (C y) z y := by
  apply M.lim_succ.mp
  refine (M.const y).congr fun n => ?_
  simp [cut, coeff_C]

theorem Eval.divide (h : M.Eval b y 0) (hb : M.Integr b) (hy : M.Strong 1 y) :
    ∃ c, b = (X - C y) * c ∧ M.Integr c := by
  have unit : IsUnit (X - C y) := isUnit_iff_constantCoeff.mpr (by simpa using hy.neg.unit)
  obtain ⟨c, rfl⟩ : X - C y ∣ b := unit.dvd
  refine ⟨c, rfl, fun n => (hy.pow (n + 1)).left ?_⟩
  have e := h.gap hb hy.1 (n + 1)
  rw [eq_sub_iff_add_eq.mpr (shift y c y n), sub_self, zero_mul] at e
  simpa using M.neg e

private theorem Integr.tail (hc : M.Integr c) (hz : M.ge 1 z) :
    M.Lim (fun n => z ^ (n + 1) * coeff n c) 0 := by
  refine M.lim_zero.mpr fun i => ?_
  filter_upwards [eventually_ge_atTop i.toNat] with n hn
  exact M.down (M.mul (M.pow hz (n + 1)) (hc n)) (by omega)

private theorem Eval.factor (h : M.Eval ((X - C y) * c) z ((z - y) * d))
    (hc : M.Integr c) (hz : M.ge 1 z) (unit : IsUnit (z - y)) : M.Eval c z d := by
  obtain ⟨w, hw⟩ := unit.exists_left_inv
  have e := (M.const w).mul (h.lim.succ.add (hc.tail hz))
  rw [add_zero, ← mul_assoc, hw, one_mul] at e
  exact M.lim_succ.mp (e.congr fun n => by rw [shift, ← mul_assoc, hw, one_mul])

theorem Integr.eval (hc : M.Integr c) (hy : M.ge 1 y) : M.Eval ((X - C y) * c) y 0 := by
  have e := (M.const 0).sub (hc.tail hy)
  rw [sub_zero] at e
  apply M.lim_succ.mp
  refine e.congr fun n => (eq_sub_iff_add_eq.mpr ?_).symm
  rw [shift, sub_self, zero_mul]

theorem Eval.derive (h : M.Eval (derivative ((X - C y) * c)) y d)
    (hc : M.Integr c) (hy : M.ge 1 y) : M.Eval c y d := by
  have hd : M.Integr (derivative c) := by
    intro n
    rw [coeff_derivative]
    exact M.mul (hc _) (M.add (M.natCast _) M.one)
  simpa [Derivation.leibniz] using h.sub (hd.eval hy)

/-! ### Several roots -/

structure Roots (M : Mesh A) (b : A⟦X⟧) (s : Finset I) (r : I → A) : Prop where
  integ : M.Integr b
  exact' (i) : i ∈ s → M.Strong 1 (r i)
  diff (i) : i ∈ s → ∀ j ∈ s, i ≠ j → IsUnit (r i - r j)
  eval (i) : i ∈ s → M.Eval b (r i) 0

namespace Roots

variable {s : Finset I} {r : I → A}

private theorem step [DecidableEq I] {i : I} (h : M.Roots b (insert i s) r) (hi : i ∉ s) :
    ∃ c, b = (X - C (r i)) * c ∧ M.Roots c s r := by
  have mi := Finset.mem_insert_self i s
  have sub := Finset.subset_insert i s
  obtain ⟨c, rfl, hc⟩ := (h.eval i mi).divide h.integ (h.exact' i mi)
  refine ⟨c, rfl, hc, fun j hj => h.exact' _ (sub hj),
    fun j hj k hk => h.diff _ (sub hj) _ (sub hk), fun j hj => ?_⟩
  have u := h.diff _ (sub hj) i mi (by rintro rfl; contradiction)
  exact Eval.factor (by rw [mul_zero]; exact h.eval _ (sub hj))
    hc (h.exact' _ (sub hj)).1 u

theorem divide (h : M.Roots b s r) :
    ∃ c, b = (∏ i ∈ s, (X - C (r i))) * c ∧ M.Integr c ∧
      ∀ z d, M.ge 1 z → (∀ i ∈ s, IsUnit (z - r i)) →
        M.Eval b z ((∏ i ∈ s, (z - r i)) * d) → M.Eval c z d := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨b, by simp, h.integ, fun _ _ _ _ => ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨c, rfl, hc⟩ := h.step hi
    obtain ⟨p, hp, int, ev⟩ := ih hc
    refine ⟨p, ?_, int, fun z d hz u e => ?_⟩
    · rw [hp, Finset.prod_insert hi, mul_assoc]
    · rw [Finset.prod_insert hi, mul_assoc] at e
      exact ev _ _ hz (fun _ hj => u _ (Finset.mem_insert_of_mem hj))
        (e.factor hc.integ hz (u i (by simp)))

theorem value (h : M.Roots b s r) (hc : M.Strong s.card (constantCoeff b))
    (hz : M.ge 1 z) (u : ∀ i ∈ s, IsUnit (z - r i)) (e : M.Eval b z d) :
    ∃ x x₀ : A, d = (∏ i ∈ s, (z - r i)) * x ∧ M.Strong 0 x₀ ∧ M.ge 1 (x - x₀) := by
  obtain ⟨c, rfl, int, ev⟩ := h.divide
  have un : IsUnit (∏ i ∈ s, (z - r i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one u
  obtain ⟨x, rfl⟩ := un.dvd (a := d)
  refine ⟨x, constantCoeff c, rfl, ?_, ?_⟩
  · have prod := M.strong_prod (fun i hi => (h.exact' i hi).neg)
    rw [map_mul, map_prod] at hc
    simp only [map_sub, constantCoeff_X, constantCoeff_C, zero_sub] at hc
    simpa using prod.cancel_left hc
  · simpa [cut] using M.symm ((ev z x hz u e).gap int hz 1)

theorem derivative_value [DecidableEq I] (h : M.Roots b s r)
    (hc : M.Strong s.card (constantCoeff b)) {i : I} (hi : i ∈ s)
    (e : M.Eval (derivative b) (r i) d) :
    ∃ x x₀ : A, d = (∏ j ∈ s.erase i, (r i - r j)) * x ∧ M.Strong 0 x₀ ∧ M.ge 1 (x - x₀) := by
  have h' : M.Roots b (insert i (s.erase i)) r := (s.insert_erase hi).symm ▸ h
  obtain ⟨c, rfl, hc'⟩ := h'.step (s.notMem_erase i)
  have hi' := h.exact' i hi
  refine hc'.value ?_ hi'.1 ?_ (e.derive hc'.integ hi'.1)
  · rw [map_mul, map_sub, constantCoeff_X, constantCoeff_C, zero_sub] at hc
    rw [s.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨_, hi⟩), Nat.cast_one]
    exact hi'.neg.cancel_left hc
  · intro j hj
    exact h.diff i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm

end Roots

end Mesh

/-! ### Differentiating substitutions -/

open HahnSeries
open scoped LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S]
  {i j : ℤ} {x y : LaurentSeries R}
  {m n : ℕ} {f g : LaurentSeries R →+* LaurentSeries R}

/-- Laurent derivative. -/
def DT : R⸨X⸩ →+ R⸨X⸩ := (LaurentSeries.derivative R).toAddMonoidHom

theorem DT_coeff (x : R⸨X⸩) (i : ℤ) : (DT x).coeff i = (i + 1) * x.coeff (i + 1) := by
  simp [DT, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]

theorem DT_single (i : ℤ) (r : R) :
    DT (single i r) = single (i - 1) (i * r) := by
  simp [DT, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]

theorem Lv.diff (hx : Lv i x) : Lv (i - 1) (DT x) := by
  intro j hj
  rw [DT_coeff, hx _ (by omega), mul_zero]

private theorem Mesh.Lim.diff {u : ℕ → LaurentSeries R} (h : laur.Lim u x) :
    laur.Lim (fun n => DT (u n)) (DT x) := by
  refine h.map laur DT fun i => ⟨i + 1, fun z hz => ?_⟩
  simpa [laur_ge] using Lv.diff hz

theorem DT_mul (x y : R⸨X⸩) : DT (x * y) = DT x * y + x * DT y := by
  induction x using series_induction with
  | single i r =>
    induction y using series_induction with
    | single j s =>
      rw [single_mul_single, DT_single, DT_single, DT_single, single_mul_single,
        single_mul_single, show i - 1 + j = i + j - 1 by omega,
        show i + (j - 1) = i + j - 1 by omega, ← single_add, Int.cast_add]
      congr 1
      ring
    | add _ _ h k =>
      rw [mul_add, map_add, h, k, map_add, mul_add, mul_add]
      abel
    | lim _ _ h k =>
      have a := laur.const (single i r)
      exact (a.mul h).diff.eq ((a.diff.mul h).add (a.mul h.diff)) k
  | add _ _ h k =>
    rw [add_mul, map_add, h, k, map_add, add_mul, add_mul]
    abel
  | lim _ _ h k =>
    have a := laur.const y
    exact (h.mul a).diff.eq ((h.diff.mul a).add (h.mul a.diff)) k

theorem DT_T : DT (T R) = 1 := by simp [T, DT_single]

theorem Substitution.chain (h : Substitution m f) (hm : 0 < m) (x : R⸨X⸩) :
    DT (f x) = f (DT x) * DT (f (T R)) := by
  let P (x : R⸨X⸩) := DT (f x) = f (DT x) * DT (f (T R))
  change P x
  induction x using series_induction with
  | single i r =>
    have step (j : ℤ) : P (single (j + 1) r) ↔ P (single j r) := by
      have e : single (j + 1) r = single j r * T R := by rw [T, single_mul_single, mul_one]
      unfold P
      rw [e, map_mul, DT_mul, DT_mul, DT_T, mul_one, map_add, map_mul, add_mul,
        add_left_inj, mul_right_comm (f (DT _))]
      exact ⟨h.leading.unit.mul_right_cancel, fun e => by rw [e]⟩
    induction i using Int.induction_on with
    | zero => simp [P, h.coeff, DT_single]
    | succ _ ih => exact (step _).2 ih
    | pred _ ih => exact (step _).1 (by simpa using ih)
  | add _ _ a b =>
    unfold P at *
    rw [map_add, map_add, map_add, map_add, add_mul, a, b]
  | lim _ _ a b =>
    exact (h.scales.lim hm a).diff.eq ((h.scales.lim hm a.diff).mul (laur.const _)) b

theorem thin_of_zero (p : Nat.Primes) [CharP R p] (hx : DT x = 0) : Thin p x := by
  intro i hi
  have : (i : ZMod p) ≠ 0 := (CharP.intCast_eq_zero_iff _ p i).not.mpr hi
  have u : IsUnit (i : R) := by
    simpa using this.isUnit.map (ZMod.castHom (dvd_refl (p : ℕ)) R)
  exact u.mul_left_cancel (by simpa [hx] using (DT_coeff x (i - 1)).symm)

/-! ### Applying synthetic division -/

open scoped PowerSeries

/-- Coefficients in the constant subring. Evaluated on a root in the ambient Laurent ring. -/
private def rev (a : R⸨X⸩) : PowerSeries R⸨X⸩ :=
  PowerSeries.mk fun n => single 0 (a.coeff n)

private theorem rev_eval (h : Substitution m f) (hm : 0 < m) (hx : Lv 0 x) :
    laur.Eval (rev x) (f (T R)) (f x) := by
  refine (h.scales.lim hm (initial_lim hx)).congr fun n => ?_
  simp [initial, h.single_nat, Mesh.cut, rev]

private theorem rev_id (hx : Lv 0 x) : laur.Eval (rev x) (T R) x := by
  refine (initial_lim hx).congr fun n => ?_
  simp [initial, Mesh.cut, rev, T_pow, single_mul_single]

private theorem rev_derivative (x : R⸨X⸩) :
    PowerSeries.derivative (R := R⸨X⸩) (rev x) = rev (DT x) := by
  ext n : 1
  have e : (n : R⸨X⸩) + 1 = single 0 ((n : R) + 1) := by
    rw [single_add, single_zero_natCast, single_zero_one]
  rw [PowerSeries.coeff_derivative, rev, rev, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    e, single_mul_single, zero_add, DT_coeff, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
    mul_comm]

private def equation (a : R⸨X⸩) : PowerSeries R⸨X⸩ := rev a - PowerSeries.C a

private theorem equation_integ (hx : Lv 0 x) : laur.Integr (equation x) := by
  intro n
  rw [equation, rev, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  apply laur.sub (lv_single 0 _)
  split
  · exact hx
  · exact laur.zero _

private theorem equation_strong (hx : Exact i x) (hi : 0 < i) :
    laur.Strong i (PowerSeries.constantCoeff (equation x)) := by
  rw [equation, map_sub, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff, rev, PowerSeries.coeff_mk,
    Nat.cast_zero, hx.lv 0 hi, map_zero, zero_sub]
  exact hx.strong.neg

private theorem equation_id (hx : Lv 0 x) : laur.Eval (equation x) (T R) 0 := by
  rw [← sub_self x]
  exact (rev_id hx).sub (laur.eval_C _ _)

private theorem equation_eval (h : Substitution m f) (hm : 0 < m) (hx : Lv 0 x) :
    laur.Eval (equation x) (f (T R)) (f x - x) :=
  (rev_eval h hm hx).sub (laur.eval_C _ _)

/-- Changing parameter doesn't change breaks. -/
theorem Substitution.difference (h : Substitution 1 f)
    (hd : Exact i (f (T R) - T R)) (hx : Exact 1 x) : Exact i (f x - x) := by
  have h₀ := hx.lv.down (by decide : (0 : ℤ) ≤ 1)
  have roots : laur.Roots (equation x) ({()} : Finset Unit) (fun _ => T R) :=
    ⟨equation_integ h₀, fun _ _ => exact_T.strong,
     fun _ _ _ _ ne => (ne (Subsingleton.elim ..)).elim, fun _ _ => equation_id h₀⟩
  obtain ⟨a, b, e, hb, ha⟩ := roots.value
    (by simpa using equation_strong hx (by decide))
    (show Lv 1 (f (T R)) from h.leading.lv)
    (fun _ _ => hd.unit) (equation_eval h Nat.zero_lt_one h₀)
  rw [e, Finset.prod_singleton]
  simpa using hd.mul (hb.exact.near ha)

/-- The different computation for a transition with conjugates (`f` includes
an identity substitution). -/
theorem different {I : Type*} [Fintype I] {a : R⸨X⸩} (ha : Exact (Fintype.card I) a)
    (f : I → (R⸨X⸩ →+* R⸨X⸩)) (hf : ∀ i, Substitution 1 (f i)) (fix : ∀ i, f i a = a)
    (k : I) (hk : f k (T R) = T R)
    {b : ℤ} (diff : ∀ i j, i ≠ j → Exact b (f i (T R) - f j (T R))) :
    Exact (((Fintype.card I : ℤ) - 1) * b) (DT a) := by
  classical
  have hc : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨k⟩
  have h₀ : Lv 0 a := ha.lv.down (by omega)
  have roots : laur.Roots (equation a) Finset.univ (fun i => f i (T R)) := by
    refine ⟨equation_integ h₀, fun i _ => (hf i).leading.strong,
      fun i _ j _ ne => (diff i j ne).unit, fun i _ => ?_⟩
    simpa [fix] using equation_eval (hf i) Nat.zero_lt_one h₀
  have eval : laur.Eval (PowerSeries.derivative (equation a)) (f k (T R)) (DT a) := by
    rw [hk, equation, map_sub, PowerSeries.derivative_C, sub_zero, rev_derivative]
    exact rev_id (ha.lv.diff.down (by omega))
  obtain ⟨x, x₀, e, hx₀, hx⟩ :=
    roots.derivative_value (equation_strong ha (by simpa)) (Finset.mem_univ k) eval
  have prod := laur.strong_prod (s := Finset.univ.erase k)
    (fun j hj => (diff k j (Finset.mem_erase.mp hj).1.symm).strong)
  rw [e]
  simpa [Finset.card_erase_of_mem, nsmul_eq_mul, Nat.cast_sub hc] using
    prod.exact.mul (hx₀.exact.near hx)

end BSDSpec.Timepiece.Recognition

end OAI.NumberTheory.BirchSwinnertonDyer
