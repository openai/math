module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Walk

/-!
# Scalar signals on walks

Low-frequency approximation to analytic functions, and voltage signals
for the harmonic gauges. Voltage realizes a requested log-norm variation
to degree linear in K, normalized exactly at each center packet column.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

open ArithmeticIntersections.Literal (Sheet SheetDom stageImage SheetTheory)
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {s : Scale}
variable {S : Reel.StudyOf p} {A : S.Star} {l : Lot A}

structure Analytic (l : Lot A) (h : SheetDom A → Cp p) : Prop where
  reg : l.L.Reg h
  over : ∀ᶠ E in OC.stages p, l.L.Over (stageImage E) h

lemma sharp [SheetTheory] {a} (h : A.Approx a) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in fine A, ∃ g, Analytic l g ∧ ∀ x, dist (g x) ((a x).val n) ≤ ε := by
  filter_upwards [fine_of_sheet (SheetTheory.approx h n he)] with l k
  obtain ⟨g, reg, over, le⟩ := k
  exact ⟨g, ⟨reg, eventually_map.mp over⟩, le⟩

lemma Analytic.inv {h} (hg : Analytic l h) {b : ℝ} (hb : 0 < b) (hi : ∀ x, b ≤ ‖h x‖) :
    Analytic l (fun x => (h x)⁻¹) where
  reg := l.L.arena.inv hg.reg hb hi
  over := hg.over.mono fun _ m _ k => inv_mem (m k)

/-- Scalar values on packet positions. -/
abbrev Ribbon (w : Walk l s) :=
  ∀ (i : s.ι), Seat i → Cell w.c.J i → QpBar p

namespace Ribbon

variable {w : Walk l s}

def Fixed (r : Ribbon w) : Prop :=
  ∀ᶠ E in OC.stages p, ∀ i k a, r i k a ∈ E

/-- A low-frequency sampling. -/
structure Sample (r : Ribbon w) (h : SheetDom A → Cp p) (d : ℕ) (ε : ℝ) : Prop where
  band (i k) : r i k ∈ (w.c.grid k).band d
  fixed : r.Fixed
  close (i k a) : dist (algebraMap _ _ (r i k a)) (h (w.ref a)) ≤ ε

/-- Voltage signal for a score. -/
structure Voltage (r : Ribbon w) (f : Frame s) (τ : SheetDom A → ℝ) (d : ℕ) (ε : ℝ) : Prop where
  band (i k) : r i k ∈ (w.c.grid k).band (d * s.K i)
  fixed : r.Fixed
  center (i k) : r i k none = 1
  cost : ∀ᶠ i in s.U, ∀ k a, Grade (r i k a) ((τ l.atPt - τ (w.ref a) - ε) * f.k i)

end Ribbon

lemma Analytic.sample (s : Scale) {h} (hg : Analytic l h) {ε : ℝ} (he : 0 < ε) :
    ∃ d, ∀ᶠ w in tight l s, ∃ r : Ribbon w, r.Sample h d ε := by
  obtain ⟨ρ, hp, hi⟩ := l.L.reg_uniform hg.reg _ he
  obtain ⟨c, hc⟩ := l.L.arena.bdd hg.reg
  let H := max c (-Real.log ε)
  obtain ⟨R⟩ := l.good.repair H
  have big (x) : ‖h x‖ ≤ Real.exp (H * (1 : ℕ)) := by
    rw [Nat.cast_one, mul_one]
    exact (hc x).trans ((le_max_left ..).trans (by linarith [Real.add_one_le_exp H]))
  have small : Real.exp (-H * (1 : ℕ)) ≤ ε := by
    rw [Nat.cast_one, mul_one, ← Real.le_log_iff_exp_le he]
    exact neg_le.mp (le_max_right ..)
  use R.d * 1
  filter_upwards [tight_le l s hp] with w hw
  let r : Ribbon w := fun _ k a => descend (R.op 1 h (w.visit k a))
  have over : ∀ᶠ E in OC.stages p, ∀ (i : s.ι) (k : Seat i) a,
      R.op 1 h (w.visit k a) ∈ stageImage E := by
    filter_upwards [hg.over, eventually_map.mp R.over, w.over] with
      E e hr m i k a using hr 1 e (m k a)
  obtain ⟨E, e⟩ := over.exists
  refine ⟨r, ⟨fun i k => w.band k (R.mem 1 h) (fun a => descend_eq (e i k a)),
    over.mono (fun _ m i k a => descend_mem (m i k a)), fun i k a => ?_⟩⟩
  have h1 := (R.bound (Nat.succ_pos 0) hg.reg big (w.core_mem k a)).trans small
  have h2 := hi _ _ (max_le_iff.mp (hw k a)).1 (max_le_iff.mp (hw k a)).2
  dsimp only [r]
  rw [descend_eq (e i k a)]
  exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le h1 h2)

def Tension (l : Lot A) (f : Frame s) (τ : SheetDom A → ℝ) : Prop :=
  ∀ ε > 0, ∃ d, ∀ᶠ w in tight l s, ∃ r : Ribbon w, r.Voltage f τ d ε

namespace Tension

variable {f : Frame s}

lemma const (c : ℝ) : Tension l f (fun _ => c) := by
  intro ε he
  refine ⟨0, .of_forall fun w => ⟨fun _ _ _ => 1,
    ⟨fun i k => (w.c.grid k).const _ _, .of_forall (fun E _ _ _ => E.one_mem),
      fun _ _ => rfl, .of_forall (fun i _ _ => grade_one.mono
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))⟩⟩⟩

lemma add {τ σ} (h : Tension l f τ) (g : Tension l f σ) :
    Tension l f (fun x => τ x + σ x) := by
  intro ε he
  obtain ⟨d, hd⟩ := h _ (half_pos he)
  obtain ⟨e, hg⟩ := g _ (half_pos he)
  use d + e
  filter_upwards [hd, hg] with w hw k
  obtain ⟨r, v⟩ := hw
  obtain ⟨r', v'⟩ := k
  refine ⟨fun i k a => r i k a * r' i k a, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i k
    rw [add_mul]
    exact (w.c.grid k).mul (v.band i k) (v'.band i k)
  · filter_upwards [v.fixed, v'.fixed] with E m n i k a using E.mul_mem (m ..) (n ..)
  · intro i k; rw [v.center, v'.center, one_mul]
  · filter_upwards [v.cost, v'.cost] with i m n k a
    exact ((m k a).mul (n k a)).mono (le_of_eq (by ring))

lemma sum {I : Type} {u : Finset I} {τ : I → SheetDom A → ℝ}
    (h : ∀ i ∈ u, Tension l f (τ i)) :
    Tension l f (fun x => ∑ i ∈ u, τ i x) := by
  classical
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

private lemma band_pow {K Ω : Type} [Field K] (g : Grid K Ω) {d} {x : Ω → K}
    (h : x ∈ g.band d) (n : ℕ) :
    (fun i => x i ^ n) ∈ g.band (d * n) := by
  induction n with
  | zero => simp only [pow_zero]; exact g.const _ _
  | succ n ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact g.mul ih h

end Tension

lemma nearby_norm {x y : Cp p} (h : dist x y < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← dist_zero_right] at h
  rw [← dist_zero_right, ← dist_zero_right,
      IsUltrametricDist.dist_eq_max_of_dist_ne_dist x y 0 h.ne, max_eq_right h.le]

namespace Tension

variable (f : Frame s) {b : ℝ} {g : SheetDom A → Cp p}

lemma log_nonneg_coeff (hg : Analytic l g) (hb : 0 < b) (low : ∀ x, b ≤ ‖g x‖)
    {c : ℝ} (hc : 0 ≤ c) : Tension l f (fun x => c * Real.log ‖g x‖) := by
  intro ε he
  obtain ⟨d, hd⟩ := hg.sample s (half_pos hb)
  obtain ⟨n, hn⟩ := exists_nat_gt c
  let m (i : s.ι) := ⌊c * f.k i⌋₊
  have ml (i) : m i ≤ c * (f.k i : ℝ) := Nat.floor_le (by positivity)
  use d * n
  filter_upwards [hd] with w sample
  obtain ⟨r, v⟩ := sample
  have norm (i k a) : ‖r i k a‖ = ‖g (w.ref a)‖ := by
    rw [← norm_algebraMap' (Cp p)]
    exact nearby_norm ((v.close i k a).trans_lt ((half_lt_self hb).trans_le (low _)))
  have pos (x) := hb.trans_le (low x)
  have r_ne (i k a) : r i k a ≠ 0 :=
    norm_pos_iff.mp (by rw [norm]; exact pos _)
  refine ⟨fun i k a => (r i k a / r i k none) ^ m i, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i k
    have le : m i ≤ n * s.K i := by
      have le' : (m i : ℝ) ≤ n * (s.K i : ℝ) :=
        (ml i).trans (mul_le_mul hn.le (Nat.cast_le.mpr (f.k_le i))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact_mod_cast le'
    rw [mul_assoc]
    apply (w.c.grid k).mono (Nat.mul_le_mul_left d le)
    apply band_pow
    simpa only [div_eq_mul_inv, mul_comm _ (r i k none)⁻¹, Pi.smul_def, smul_eq_mul]
      using ((w.c.grid k).band d).smul_mem (r i k none)⁻¹ (v.band i k)
  · filter_upwards [v.fixed] with E h i k a using pow_mem (E.div_mem (h i k a) (h i k none)) (m i)
  · intro i k; rw [div_self (r_ne i k none), one_pow]
  · let D := Real.log ‖g l.atPt‖ - Real.log b
    filter_upwards [(tendsto_natCast_atTop_atTop.comp f.k_grows).eventually
      (eventually_ge_atTop (D / ε))] with i big k a
    have err : c * f.k i - m i ≤ (1 : ℝ) :=
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
    have le : Real.log ‖g l.atPt‖ - Real.log ‖g (w.ref a)‖ ≤ D :=
      sub_le_sub le_rfl (Real.log_le_log hb (low _))
    have bound := (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (ml i))).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr (Real.log_le_log hb (low _))) err)
    have bound' := bound.trans ((div_le_iff₀ he).mp big)
    rw [Grade, norm_pow, norm_div, norm, norm]
    change (‖g (w.ref a)‖ / ‖g l.atPt‖) ^ m i ≤ _
    rw [← Real.log_le_iff_le_exp (pow_pos (div_pos (pos _) (pos _)) _), Real.log_pow,
      Real.log_div (pos _).ne' (pos _).ne']
    simp only [Function.comp_apply] at bound'
    linarith only [bound']

lemma log (hg : Analytic l g) (hb : 0 < b) (low : ∀ x, b ≤ ‖g x‖)
    (c : ℝ) : Tension l f (fun x => c * Real.log ‖g x‖) := by
  rcases le_total 0 c with h | h
  · exact log_nonneg_coeff f hg hb low h
  obtain ⟨d, hd⟩ := l.L.arena.bdd hg.reg
  have dp := (hb.trans_le (low l.atPt)).trans_le (hd _)
  have hinv x : d⁻¹ ≤ ‖(g x)⁻¹‖ := by
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (hb.trans_le (low _)) (hd _)
  simpa only [norm_inv, Real.log_inv, neg_mul_neg] using
    log_nonneg_coeff f (hg.inv hb low) (inv_pos.mpr dp) hinv (neg_nonneg.mpr h)

lemma sharp_log [SheetTheory] {a} (h : A.Approx a) (hb : 0 < b)
    (low : ∀ x : SheetDom A, b ≤ ‖a x‖) (c : ℝ) :
    ∀ᶠ l in fine A, Tension l f (fun x => c * Real.log ‖a x‖) := by
  filter_upwards [sharp h 0 (half_pos hb)] with l g
  obtain ⟨g, hg, k⟩ := g
  have eq (x) : ‖g x‖ = ‖a x‖ := by
    rw [← Tilt.norm_val_zero (a x)]
    apply nearby_norm
    exact (k x).trans_lt (by simpa using (half_lt_self hb).trans_le (low x))
  simpa only [eq] using log f hg hb (fun x => (low x).trans (eq x).ge) c

lemma harmonic [SheetTheory] (ha : A.Gauged) {τ} (ht : BLine.HarmOn A.dom.set τ) :
    ∀ᶠ l in fine A, Tension l f (fun x => τ x) := by
  obtain ⟨c, n, m, g, d, eq⟩ := ha τ ht
  have k (i) : ∀ᶠ l in fine A, Tension l f (fun x => m i * Real.log ‖g i x‖) := by
    obtain ⟨app, b, hb, low⟩ := d i
    exact sharp_log f app hb (fun x => low x x.property) _
  filter_upwards [eventually_all.mpr k] with l h
  rw [show (fun x : SheetDom A => τ x) =
    (fun x : SheetDom A => c + ∑ i, m i * Real.log ‖g i x‖) from funext fun x => eq x x.property]
  exact add (const _) (sum (fun i _ => h i))

end Tension

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
