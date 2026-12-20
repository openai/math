module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandSamples
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Conditioning by recursive interpolation

Inverse bound on the Kummer list. At testing points the recurrence,
after extracting a scalar, has exactly the triangular-power shape
of `BandSamples`. Interpolation there controls each block at the
parent level at cost polynomial in M (the scalar extraction is
paid for by the degree). Induction. Finally combine the even and
odd parts.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Lattes

variable {E : Curve} {r : RP} {v : Abs r} {M : ℝ}
variable {d h : ℕ} {P T : E.Point KB}

def digit (j : ℕ) : Fin 4 := ⟨j%4, Nat.mod_lt _ (by decide)⟩

lemma Test.pre_shape (t : Test T h) (e : (2:ℕ) • P = T)
    (i : ℕ) (hi : i < 4) (hid : i ≤ d) :
    pre E d i P.x 1 * E.dupScalar P ^ step d i =
      E.dupScalar P ^ (d/4) * shape d i P.x T.x := by
  have s := t.child e
  have a := E.num_toProj P
  have b := E.den_toProj P
  rw [s.toProj_x, s.toProj_z, one_pow, e] at a b
  rw [t.toProj_x] at a
  rw [t.toProj_z, one_pow, mul_one] at b
  have hq : quad E P.x 1 = E.dupScalar P * (P.x - 4*T.x) := by
    calc
      _ = den E P.x 1 * P.x - 4 * num E P.x 1 := by unfold quad num den; ring
      _ = _ := by rw [a, b]; ring
  rw [pre, shape]
  split
  · rw [show step d i = d/4 by unfold step; omega, one_pow, mul_one, mul_comm]
  · rw [show d/4 = step d i + 1 by unfold step; omega, one_pow, mul_one, pow_succ, hq,
      show P.x ^ i = P.x ^ (i-1) * P.x by rw [← pow_succ]; congr 1; omega]
    ring

lemma Test.row_shape (t : Test T h) (e : (2:ℕ) • P = T)
    (hd : d ≠ 0) (j : ℕ) (hj : j ≤ d) :
    row E d j P.x 1 =
      E.dupScalar P ^ (d/4) *
      (shape d (j%4) P.x T.x * row E (step d (j%4)) (j/4) T.x 1) := by
  have s := t.child e
  have a := E.num_toProj P
  have b := E.den_toProj P
  rw [s.toProj_x, s.toProj_z, one_pow, e] at a b
  rw [t.toProj_x] at a
  rw [t.toProj_z, one_pow] at b
  rw [row_rec E hd, a, b, row_scale E (block_le_step hj),
    ← mul_assoc, t.pre_shape e _ (by omega) ((Nat.mod_le ..).trans hj), mul_assoc]

variable {ι : Type}

def combo (s : Finset ι) (j : ι → ℕ) (c : ι → KB) (d : ℕ) (P : E.Point KB) : KB :=
  ∑ i ∈ s, c i * row E d (j i) P.x 1

def block (s : Finset ι) (j : ι → ℕ) (k : Fin 4) :=
  s.filter fun i => digit (j i) = k

section Blocks
variable {s : Finset ι} {j : ι → ℕ} {c : ι → KB} {B : ℝ}

lemma Test.combo_shape (t : Test T h) (e : (2:ℕ) • P = T) (hd : d ≠ 0)
    (hj : ∀ i ∈ s, j i ≤ d) :
    combo s j c d P =
      E.dupScalar P ^ (d/4) *
        ∑ k : Fin 4, shape d k P.x T.x *
          combo (block s j k) (fun i => j i / 4) c (step d k) T := by
  rw [combo, ← Finset.sum_fiberwise s (fun i => digit (j i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [combo, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨his,rfl⟩ := Finset.mem_filter.mp hi
  rw [t.row_shape e hd _ (hj i his)]
  dsimp [digit]
  ring

def Tested (E : Curve) (v : Abs r) (h d : ℕ)
    (s : Finset ι) (j : ι → ℕ) (c : ι → KB) (B : ℝ) : Prop :=
  ∀ P : E.Point KB, Test P h →
    E.greenV v P ^ (2*d) * v.abs (combo s j c d P) ≤ B

lemma Tested.nonneg (hb : Tested E v h d s j c B) : 0 ≤ B := by
  obtain ⟨P,hp⟩ := Test.exists_test E h
  exact (mul_nonneg (pow_nonneg (E.greenV_pos ..).le _) (v.abs.nonneg _)).trans (hb P hp)

lemma Tested.branch (hb : Tested E v (h+1) d s j c B)
    (w : Ready E v M (h+1)) (hd : d ≠ 0) (hj : ∀ i ∈ s, j i ≤ d) (k : Fin 4) :
    Tested E v h (step d k) (block s j k) (fun i => j i / 4) c (M^153 * B) := by
  intro T t
  let z (l : Fin 4) := combo (block s j l) (fun i => j i / 4) c (step d l) T
  let G := E.greenV v T ^ (2 * (d/4))
  have hg : 0 < G := pow_pos (E.greenV_pos ..) _
  have cond (P : E.Point KB) (e : (2:ℕ) • P = T) :
      v.abs (∑ i : Fin 4, shape d i P.x T.x * z i) ≤ G⁻¹ * (M^6 * B) := by
    have hp := t.child e
    have b := w.shrink hp hb.nonneg (d' := 8*(d/4)) (j := 6) (by omega) (by omega) (hb P hp)
    have dpl := E.greenV_dupScalar v P
    rw [e] at dpl
    rw [le_inv_mul_iff₀ hg]
    rw [t.combo_shape e hd hj, map_mul, map_pow, ← mul_assoc, pow_mul _ 8, ← mul_pow,
      mul_comm (_ ^ 8), ← dpl, ← pow_mul] at b
    exact b
  have b := w.interpolate t d cond k
  rw [mul_left_comm _ G⁻¹, le_inv_mul_iff₀ hg] at b
  rw [show (153:ℕ) = 2 + (145 + 6) by rfl, pow_add _ 2, pow_add _ 145, mul_assoc, mul_assoc]
  have := w.pos
  have := hb.nonneg
  exact (w.lower (Nat.le_succ h)).shrink t (by positivity)
    (by unfold step; omega) (by unfold step; omega) b

lemma Tested.estimate (hb : Tested E v h d s j c B)
    (w : Ready E v M h) (hd : d < 4^h)
    (hj : ∀ i ∈ s, j i ≤ d) (hinj : Set.InjOn j s) :
    ∀ i ∈ s, v.abs (c i) ≤ M^(153*h) * B := by
  induction d using Nat.strong_induction_on generalizing h s j B with
  | h d ih =>
    intro i hi
    by_cases hz : d = 0
    · subst d
      refine le_trans ?_ (le_mul_of_one_le_left hb.nonneg (one_le_pow₀ w.one))
      obtain ⟨P,hp⟩ := Test.exists_test E h
      have b := hb P hp
      rw [combo, Finset.sum_eq_single_of_mem i hi] at b
      · simpa using b
      · intro l hl ne
        exact (ne (hinj hl hi (by have := hj i hi; have := hj l hl; omega))).elim
    cases h with
    | zero => simp at hd; contradiction
    | succ h =>
      let k := digit (j i)
      rw [Nat.mul_succ, pow_add, mul_assoc]
      refine ih _ (step_lt hz) (hb.branch w hz hj k) (w.lower (Nat.le_succ h))
        (step_level hd k) ?_ ?_ i (Finset.mem_filter.mpr ⟨hi,rfl⟩)
      · intro l hl
        obtain ⟨hl,he⟩ := Finset.mem_filter.mp hl
        rw [← he]
        exact block_le_step (hj _ hl)
      · intro u hu v hv he
        obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
        obtain ⟨hv,ev⟩ := Finset.mem_filter.mp hv
        apply hinj hu hv
        have : j u % 4 = j v % 4 := congrArg Fin.val (eu.trans ev.symm)
        change j u / 4 = j v / 4 at he
        omega

lemma combo_neg : combo s j c d (-P) = combo s j c d P := by
  simp [combo]

end Blocks

/-! ## Even-odd parts of a band combination -/

open AG AG.Space
variable {n : ℕ}

def small (n) := Finset.univ.filter fun i : Fin n => (i:ℕ) ≤ n/2
def large (n) := Finset.univ.filter fun i : Fin n => ¬ (i:ℕ) ≤ n/2
def shifted (i : Fin n) := i.val - (n/2+1)

lemma split (t : Test P h) (c : Fin n → KB) :
    E.bandSec KB n c (R := LR.self KB) P.toProj =
      combo (small n) Fin.val c (n/2) P +
      P.y * combo (large n) shifted c ((n-3)/2) P := by
  rw [bandSec_eq_sum, Fn.sum_apply, combo, combo, small, large, Finset.mul_sum,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fn.smul_apply, band_apply, t.toProj_x, t.toProj_y, t.toProj_z]
  change c i * form E n i P.x P.y 1 = _
  by_cases hi : (i:ℕ) ≤ n/2
  · simp [form, hi, half]
  · simp [form, hi, half, shifted, mul_left_comm (c i)]

namespace Ready
variable (w : Ready E v M h)
include w

lemma separate {g B : ℝ} (hg : 0 ≤ g) {x y z : KB}
    (hl : (M^5)⁻¹ ≤ v.abs (2*y))
    (hp : g * v.abs (x+y*z) ≤ B)
    (hn : g * v.abs (x+ -y*z) ≤ B) :
    g * v.abs x ≤ M^6 * B ∧ g * v.abs z ≤ M^6 * B := by
  let mx := max (v.abs (x+y*z)) (v.abs (x+ -y*z))
  have hm : g * mx ≤ B := (mul_max_of_nonneg _ _ hg).trans_le (max_le hp hn)
  have go (q a : KB) (hq : (M^5)⁻¹ ≤ v.abs q)
      (h : v.abs (q*a) ≤ archLoss r 2 * mx) : g * v.abs a ≤ M^6 * B := by
    rw [pow_succ, mul_assoc, ← inv_mul_le_iff₀ (pow_pos w.pos _)]
    refine (mul_le_mul_of_nonneg_right hq (mul_nonneg hg (v.abs.nonneg _))).trans ?_
    rw [mul_left_comm, ← map_mul]
    refine (mul_le_mul_of_nonneg_left h hg).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul w.arch' hm (mul_nonneg hg (le_trans (v.abs.nonneg _) (le_max_left ..))) w.pos.le
  constructor
  · apply go 2
    · rw [inv_le_comm₀ (pow_pos w.pos _) (v.abs.pos (by norm_num))]
      exact w.two.trans (le_self_pow₀ w.one (by decide))
    rw [show 2*x = (x+y*z)+(x+ -y*z) by ring]
    exact v.add_le ..
  · apply go (2*y) z hl
    rw [show 2*y*z = (x+y*z)-(x+ -y*z) by ring]
    exact v.sub_le ..

lemma conditioned (hn : n < 4^h) : E.BandBound n v (M^(153*h+(4+6))) where
  upper hB hc P := (w.forward hn hB hc P).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.one (by omega)) hB)
  lower {B} {c} hb i := by
    have sep (P : E.Point KB) (t : Test P h) := w.separate
      (x := combo (small n) Fin.val c (n/2) P)
      (z := combo (large n) shifted c ((n-3)/2) P)
      (pow_nonneg (E.greenV_pos v P).le n) (B := B)
      (w.double_y t)
      (by
        have := hb P.toProj
        rwa [size_nsmul_theta, split t, mul_comm] at this)
      (by
        have := hb (-P).toProj
        rwa [size_nsmul_theta, split t.neg, mul_comm,
          combo_neg, combo_neg, greenV_neg, Point.y_neg] at this)
    have nonneg : 0 ≤ M^6 * B :=
      mul_nonneg (pow_nonneg w.pos.le _) ((Line.size_nonneg ..).trans (hb 0))
    rw [pow_add, pow_add _ 4, mul_assoc, mul_assoc]
    by_cases hi : (i:ℕ) ≤ n/2
    · refine Tested.estimate (j := Fin.val) (s := small n) ?_ w (d := n/2) (by omega)
        (fun _ hi => (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn i (by simpa [small])
      exact fun P t => w.shrink t nonneg (by omega) (by omega) (sep P t).1
    · refine Tested.estimate (j := shifted) (s := large n) ?_ w (d := (n-3)/2) (by omega)
        ?_ ?_ i (by simpa [large] using hi)
      · exact fun P t => w.shrink t nonneg (by omega) (by omega) (sep P t).2
      · intro j _
        unfold shifted
        omega
      · intro j hj k hk he
        have hj := (Finset.mem_filter.mp hj).2
        have hk := (Finset.mem_filter.mp hk).2
        unfold shifted at he
        omega

end Ready

/-! ## Converting the allowance to root-exponential loss -/

lemma exp_sq (j : ℕ) : ((j:ℝ)+2)^2 ≤ 5 * 2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases j.eq_zero_or_pos with rfl|hp
    · norm_num
    rw [pow_succ 2, ← mul_assoc, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    have hj : (1:ℝ) ≤ j := by exact_mod_cast hp
    nlinarith only [hj, sq_nonneg (j:ℝ)]

lemma allowance {C : ℝ} (hc : 1 ≤ C) {j : ℕ} (hn : 4^j ≤ n) :
    (C * 2^(j+1))^(153*(j+1)+(4+6)) ≤ Real.exp ((815*C)*Real.sqrt n) := by
  have hc0 : 0 ≤ C := zero_le_one.trans hc
  have h1 : C ≤ Real.exp C := le_trans (by linarith only) (Real.add_one_le_exp _)
  have h2 : 2 ≤ Real.exp C := le_trans (by linarith only [hc]) (Real.add_one_le_exp _)
  have hm : C * 2^(j+1) ≤ Real.exp (((j:ℝ)+2)*C) := by
    rw [show (j:ℝ)+2 = (↑(j+1):ℝ)+1 by push_cast; ring, add_mul, one_mul, Real.exp_add,
      Real.exp_nat_mul, mul_comm C]
    gcongr
  refine le_trans (pow_le_pow_left₀ (by positivity) hm _) ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  have hs : 2^j ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_right_comm]
    norm_num
    exact_mod_cast hn
  calc
    _ ≤ (163*((j:ℝ)+2))*(((j:ℝ)+2)*C) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg (α := ℝ) j)]) (by positivity)
    _ = (163*C)*((j:ℝ)+2)^2 := by ring
    _ ≤ (163*C)*(5*Real.sqrt n) := by
      gcongr
      exact (exp_sq j).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = _ := by ring

lemma bandBound_zero (E : Curve) (v : Abs r) : E.BandBound 0 v 1 where
  upper hB _ P := by simpa [bandSec_eq_sum]
  lower _ i := Fin.elim0 i

public theorem api : BandAPI where
  bound E := by
    obtain ⟨C,hc,R⟩ := ready_budget E
    have := one_pos.trans_le hc
    refine ⟨815*C, by positivity, fun n r v => ?_⟩
    by_cases hz : n = 0
    · simpa [hz] using bandBound_zero E v
    refine ((R _ v).conditioned (Nat.lt_pow_succ_log_self (by decide) n)).mono ?_
    rw [← clip_pow]
    exact E.clip_mono r (allowance hc (Nat.pow_log_le_self _ hz))

end OAI.NumberTheory.BSD.RADCOM.Curve.Lattes
