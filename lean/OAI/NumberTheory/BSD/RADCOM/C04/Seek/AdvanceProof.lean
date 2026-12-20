module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Edge
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Smooth
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Advancing panels: reverse costs and smoothing

Use the bill funded at the new peak to buy the sweep over old strikes.
Iterating the resulting inequalities along the route bounds the
smoothed gap by a cube integral.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Real

/-! ## Simplex integral iteration

We smooth (separately) in the strike, by `sweep`, and in level,
by a moving average (`avg`).
-/

private def avg (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∫ t, f (u + c * t) ∂Cube.law

section
variable {c d u a : ℝ} {f g : ℝ → ℝ}

private lemma avg_eq (hc : 0 < c) :
    avg c f u = c⁻¹ * ∫ t in u..u+c, f t := by
  rw [avg,Cube.law,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_mul f hc.ne',
    mul_zero,add_zero,mul_one,smul_eq_mul]

private lemma avg_int (hc : 0 < c) (h : Monotone f) :
    Integrable (fun t => f (u+c*t)) Cube.law :=
  (h.comp (monotone_const.add (monotone_id.const_mul hc.le))).intervalIntegrable.1

private lemma ae_cube : ∀ᵐ t ∂Cube.law, t ∈ Set.Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

private lemma avg_le (hc : 0 < c) (hf : Monotone f) (hg : Monotone g)
    (le : ∀ t ≥ u, f t ≤ g t) :
    avg c f u ≤ avg c g u :=
  integral_mono_ae (avg_int hc hf) (avg_int hc hg) <|
    ae_cube.mono fun _ ht => le _ (le_add_of_nonneg_right (mul_pos hc ht.1).le)

private lemma avg_mono (hc : 0 < c) (h : Monotone f) : Monotone (avg c f) :=
  fun _ _ le => integral_mono (avg_int hc h) (avg_int hc h)
    (fun _ => h (add_le_add le le_rfl))

private lemma avg_add_const (hc : 0 < c) (h : Monotone f) :
    avg c (fun t => f t + a) u = avg c f u + a := by
  rw [avg, integral_add (avg_int hc h) (integrable_const _)]
  simp [avg]

private lemma avg_mul :
    avg c (fun t => a * f t) u = a * avg c f u :=
  integral_const_mul ..

private lemma avg_one_sub (hc : 0 < c) (h : Antitone f) :
    avg c (fun t => 1 - f t) u = 1 - avg c f u := by
  have int := (h.comp_monotone
    (monotone_const.add (monotone_id.const_mul hc.le) :
      Monotone (fun t => u+c*t))).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  rw [avg,integral_sub (integrable_const _) (show Integrable (fun t => f (u+c*t)) Cube.law from int.1)]
  simp [avg]

private lemma avg_comm (hc : 0 < c) (hd : 0 < d) (h : Monotone f) :
    avg c (avg d f) u = avg d (avg c f) u := by
  unfold avg
  rw [integral_integral_swap]
  · simp_rw [add_right_comm u (c * _) (d * _)]
  unfold Function.uncurry
  refine Integrable.of_bound
    ((h.measurable.comp (by fun_prop)).aestronglyMeasurable)
    (max (-f u) (f (u+c+d))) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_cube,
    Measure.quasiMeasurePreserving_snd.ae ae_cube] with p hp hq
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨(neg_le.mpr (le_max_left ..)).trans (h ?_), (h ?_).trans (le_max_right ..)⟩
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_pos hc hp.1).le)
      (mul_pos hd hq.1).le
  · exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_right hc.le hp.2))
      (mul_le_of_le_one_right hd.le hq.2)

variable {b k : ℕ} {z : ℝ} {F : ℝ → ℝ → ℝ}

private lemma sweep_right (h : ∀ z, Monotone (F z)) :
    Monotone (fun u => sweep b (fun t => F t u) z) :=
  fun _ _ hu => sweep_mono fun _ _ => h _ hu

private lemma avg_sweep (hc : 0 < c) (h : ∀ z, Monotone (F z)) :
    avg c (fun u => sweep b (fun t => F t u) z) u =
      sweep b (fun t => avg c (F t) u) z := by
  unfold sweep avg
  rw [integral_div, integral_finsetSum _ (fun _ _ => avg_int hc (h _))]

private lemma smooth_right (h : ∀ z, Monotone (F z)) :
    Monotone (fun u => smooth b k (fun t => F t u) z) :=
  fun _ _ hu => smooth_mono fun _ _ => h _ hu

private lemma avg_smooth (hc : 0 < c) (h : ∀ z, Monotone (F z)) :
    avg c (fun u => smooth b k (fun t => F t u) z) u =
      smooth b k (fun t => avg c (F t) u) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp_rw [smooth_succ]
    rw [avg_sweep hc (fun _ => smooth_right h), funext @ih]

end

namespace Play

variable {E : Curve} {g : ℕ} {s : Play E g}

private def probe (s : Play E g) (p : s.Panel) (z u : ℝ) : ℝ :=
  gap (s.peak p.deck z) (s.hcut p.test u) / s.weight p.todo

private lemma watch_avg (p : s.Panel) (z : ℝ) :
    s.watch p z = avg 1 (probe s p z) := by
  ext u
  rw [avg_eq zero_lt_one, inv_one, one_mul, watch, ← intervalIntegral.integral_div]
  rfl

variable (h : s.Ready)
include h

private lemma Ready.disc : discount s.n ∈ Set.Icc (0:ℝ) 1 := by
  rw [discount]; pmoney h only

variable [Bins]

private lemma probe_mono (p : s.Panel) (z) :
    Monotone (probe s p z) :=
  fun _ _ hu => div_le_div_of_nonneg_right (gap_mono_hcut _ _ hu) (h.wp _).le

private lemma watch_right (p : s.Panel) (z) : Monotone (s.watch p z) :=
  watch_avg p z ▸ avg_mono zero_lt_one (probe_mono h ..)

/-! ## Paying for a sweep -/

private def cost (s : Play E g) (p : s.Panel) (z : ℝ) (b k : ℕ) (U : s.B.L) :=
  (∑ j ∈ Finset.range k, gap (s.peak p.deck (z + ((j:ℝ)+1)/b)) U) / b

omit h [Bins] in
private lemma cost_triangle (p : s.Panel) (z : ℝ) (b k : ℕ) (V U : s.B.L) :
    cost s p z b k U ≤ cost s p z b k (V ⊔ U) + k * gap V U / b := by
  rw [cost,cost,← add_div,← nsmul_eq_mul,← Finset.card_range k,← Finset.sum_const]
  simp only [Finset.card_range]
  rw [← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => ?_)) (by positivity)
  exact (gap_triangle _ (V ⊔ U) _).trans_eq (by rw [gap_sup])

omit h [Bins] in
private lemma cost_succ (p : s.Panel) (z : ℝ) (b k : ℕ) (U : s.B.L) :
    let V := s.peak p.deck (z + ((k:ℝ)+1)/b)
    cost s p z b (k+1) U ≤ cost s p z b k (V ⊔ U) + ((k:ℝ)+1)/b * gap V U := by
  intro V
  have e := cost_triangle p z b k V U
  unfold cost at *
  rw [Finset.sum_range_succ]
  linear_combination e

namespace Edge

variable [AngleAPI.{1,0}] {b : ℕ} (hb : (b:ℝ) ∈ Set.Icc 1 (log s.n))
  {p r : s.Panel} {i : Axis g} {β M : ℝ} {y : s.A.X}
  (e : s.Edge p r i β M y) (ok : s.Sound p) (good : s.Sound r)
  {z : ℝ} (hz : Window s.n z)

include hb e ok good hz

private lemma pay (k : ℕ) (le : k ≤ b^2) (U) (l : s.Light U)
    (incl : s.peak r.deck z ≤ U) :
    discount s.n * cost s p z b k U ≤
      K s.n s.j i * s.bill M U + k * (s.weight p.todo / N s.n) := by
  induction k generalizing U with
  | zero =>
    simpa [cost] using mul_nonneg (h.Kp i).le (h.bill_nonneg e.pos l)
  | succ k ih =>
    have span : ((k:ℝ)+1)/b ∈ Set.Icc (10 / √↑s.n) (log s.n) := by
      pmoney h only [hb,le]
    obtain ⟨l',c⟩ := e.raise_peak h good hz span ok l incl
    apply le_trans (mul_le_mul_of_nonneg_left (cost_succ ..) h.disc.1)
    have cp := ih (by omega) _ l' (incl.trans le_sup_right)
    rw [Nat.cast_succ]
    linear_combination cp + c

variable [Orders] (bp : 1 / (s.n:ℝ) ≤ β)
include bp

private lemma probe_step (u : ℝ) :
    discount s.n * sweep b (fun t => probe s p t u) z ≤
      avg β (probe s r z) u + N s.n ^ (-0.2:ℝ) := by
  let Y := s.peak r.deck z
  let Z := s.hcut p.test u
  obtain ⟨l,c⟩ := e.upper h good hz bp u
  have eq : sweep b (fun t => probe s p t u) z = cost s p z b (b^2) Z / s.weight p.todo := by
    unfold sweep probe cost Z
    rw [← Finset.sum_div,div_right_comm]
  rw [eq,← mul_div_assoc,div_le_iff₀' (h.wp _)]
  apply le_trans (mul_le_mul_of_nonneg_left (cost_triangle p z b _ Y Z) h.disc.1)
  rw [mul_add]
  apply le_trans (add_le_add (e.pay h hb ok good hz _ le_rfl _ l le_sup_left) le_rfl)
  apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left c (h.Kp i).le)
    le_rfl) le_rfl)
  rw [avg_eq ((one_div_pos.mpr h.np).trans_le bp)]
  unfold probe
  rw [intervalIntegral.integral_div, ← mul_div_assoc β⁻¹, e.weight_eq,
      mul_add, mul_add, mul_assoc _ (s.weight _) (_ / s.weight _), mul_div_cancel₀ _ (h.wp _).ne',
      add_assoc, add_assoc, add_le_add_iff_left]
  have loss := (gap_le_len Y Z).trans (h.peak_le good.toUsable hz)
  pmoney h only [h.wp r.todo, loss, hb, h.disc]

private lemma watch_step (u : ℝ) :
    discount s.n * sweep b (fun t => s.watch p t u) z ≤
      avg β (s.watch r z) u + N s.n ^ (-0.2:ℝ) := by
  have pos : 0 < β := (one_div_pos.mpr h.np).trans_le bp
  simp_rw [watch_avg]
  rw [← avg_sweep zero_lt_one (probe_mono h p), ← avg_mul,
      avg_comm pos zero_lt_one (probe_mono h r z),
      ← avg_add_const zero_lt_one (avg_mono pos (probe_mono h r z))]
  exact avg_le zero_lt_one ((sweep_right (probe_mono h p)).const_mul h.disc.1)
    ((avg_mono pos (probe_mono h r z)).add monotone_const)
    (fun t _ => e.probe_step h hb ok good hz bp t)

end Edge

/-! ## Iteration along routes -/

omit h [Bins] in
private lemma todo_card (p : s.Panel) : p.todo.card ≤ g+1 := by
  simpa [Axis] using Finset.card_le_univ p.todo

omit h [Bins] in
private lemma Route.sound {β} {p : s.Panel} (r : s.Route β p) : s.Sound p := by
  cases r <;> assumption

private lemma iterate [AngleAPI.{1,0}] [Orders] {b : ℕ} (hb : (b:ℝ) ∈ Set.Icc 1 (log s.n))
    {β} (hβ : ∀ i, 1 / (s.n:ℝ) ≤ β i) {p : s.Panel} (r : s.Route β p)
    {z u : ℝ} (hz : |z| ≤ log s.n) (hu : 0 ≤ u) :
    discount s.n ^ p.todo.card * smooth b p.todo.card (fun t => s.watch p t u) z ≤
      exp (-z) * (1 - Cube.moment 1 p.todo β u) +
      (p.todo.card + 1 : ℝ) * N s.n ^ (-0.1:ℝ) := by
  induction r generalizing u with
  | finish good done pred =>
    rw [done, Finset.card_empty, smooth_zero, pow_zero, one_mul, Cube.moment_empty,
        pow_one, Nat.cast_zero, zero_add, one_mul]
    exact (h.finish_gap (by pmoney h only [hz]) good done pred u hu).trans
      (add_le_add le_rfl (by pmoney h only))
  | @step p r i M y ok e next ih =>
    have lim {t : ℝ} (ht : t ∈ Set.Icc z (z+r.todo.card*b)) : Window s.n t := by
      pmoney h only [ht,hz,todo_card r,hb]
    have count : p.todo.card = r.todo.card + 1 := by
      rw [← e.erase, Finset.card_erase_add_one e.mem]
    have bp : 0 < β i := (one_div_pos.mpr h.np).trans_le (hβ i)
    have step : Cube.moment 1 p.todo β u =
        avg (β i) (Cube.moment 1 r.todo β) u := by
      rw [Cube.moment_step e.mem, e.erase]; rfl
    rw [count, pow_succ, mul_assoc, smooth_succ', ← smooth_mul]
    have nn : 0 ≤ discount s.n ^ r.todo.card := pow_nonneg h.disc.1 _
    apply le_trans (mul_le_mul_of_nonneg_left (smooth_mono
      (fun _ ht => e.watch_step h hb ok next.sound (lim ht) (hβ i) u)) nn)
    rw [smooth_add, smooth_const, mul_add, ← avg_smooth bp (watch_right h r),
        ← avg_mul, Nat.cast_add, Nat.cast_one, add_mul (_ + _) 1, one_mul, ← add_assoc]
    apply add_le_add
    · have mono : Monotone (fun t => exp (-z) * (1 - Cube.moment 1 r.todo β t)) :=
        fun _ _ le => mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (Cube.moment_anti le))
          (exp_pos _).le
      rw [step, ← avg_one_sub bp Cube.moment_anti, ← avg_mul, ← avg_add_const bp mono]
      exact avg_le bp ((smooth_right (watch_right h r)).const_mul nn)
        (mono.add monotone_const) (fun _ le => ih (hu.trans le))
    · pmoney h only [todo_card r,hb,h.disc]

end Play

public theorem advance [AngleAPI.{1,0}] [Bins] [Orders] : Advance where
  bound s h β hβ p r b hb hb' z hz u hu :=
    (Play.iterate h ⟨by exact_mod_cast hb,hb'⟩ (fun i => (hβ i).1) r hz hu).trans
      (add_le_add le_rfl (by pmoney h only [Play.todo_card p]))

end OAI.NumberTheory.BSD.RADCOM.Find
