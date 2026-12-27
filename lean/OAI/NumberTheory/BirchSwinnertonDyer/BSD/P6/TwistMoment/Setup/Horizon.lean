module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First

/-!
# Exact first moment: diagonal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open MeasureTheory ContDiff
open scoped Classical ComplexOrder

namespace Setup

variable (s : Setup) (Φ : Weight)

lemma bill_cheap (a m : ℕ+) : ‖bill a m‖ ≤ 1 := by
  unfold bill
  split
  · rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le m.val) (by positivity)
  · simp

lemma Hzero_cost {x : ℝ} (hx : 0 < x) : ∃ C, ∀ t, Tab (s.Hzero Φ t) (C - x*t) := by
  obtain ⟨P,p⟩ := Φ.cost
  obtain ⟨C,c⟩ := s.W_cost hx
  let K := P + C + x + rexp 1
  refine ⟨2/1 + K,fun t => ?_⟩
  rw [add_sub_assoc]
  refine tab_integral zero_lt_one _ fun y => ?_
  by_cases hy : Φ.f y = 0
  · rw [hy,Complex.ofReal_zero,zero_mul]
    exact tab_zero _
  refine ((p y).mul (c _)).mono ?_
  obtain ⟨l,r⟩ := Φ.supp hy
  have pos := zero_lt_one.trans_le l
  rw [abs_of_pos pos]
  unfold K
  linarith [mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp pos).mpr r) hx.le]

private def mat (z : ℂ) := s.loom z * Φ.mell z

private lemma mat_loft {a b} (ha : -1/2 < a) : Loft a b (s.mat Φ) := by
  obtain ⟨C,c⟩ := Φ.mell_cost b
  exact (s.loom_loft ha).mul_poly _ (fun z _ _ => Φ.diff z) C 0 fun z _ r => by simpa using c z r

private lemma Hzero_line (t : ℝ) :
    Line 2 (pole s.j (damp (s.mat Φ) t)) (s.Hzero Φ t) := by
  refine ⟨((s.mat_loft Φ (by norm_num)).line (by norm_num) _).1, ?_⟩
  let g (v : ℝ) := pole s.j (damp s.loom t) (yard 2 v)
  let f v y := g v * ((Φ.f y : ℂ) * cexp (yard 2 v * Real.log y))
  have left (v) : pole s.j (damp (s.mat Φ) t) (yard 2 v) = ∫ y, f v y := by
    unfold f g pole damp mat Weight.mell
    rw [integral_const_mul]
    ring
  have right (y) :
      (Φ.f y : ℂ) * s.W (t - Real.log y) = (∫ v, f v y) / (2 * π) := by
    rw [← ((s.W_line (x:=2) (by norm_num) _).scale _).2]
    unfold scan
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    unfold f g pole damp
    dsimp only
    rw [Complex.ofReal_sub, show -((t:ℂ)-Real.log y)*yard 2 v =
      -(t:ℂ)*yard 2 v + yard 2 v*Real.log y by ring, Complex.exp_add]
    ring
  simp_rw [Hzero, scan,left,right]
  rw [integral_integral_swap,integral_div]
  have ig : Integrable g := (s.W_line (by norm_num) _).1
  have iy := (Φ.cont.integrable_of_hasCompactSupport Φ.compact (μ:=volume)).norm.mul_const (rexp 2)
  refine (ig.norm.mul_prod iy).mono' ?_ (Eventually.of_forall ?_)
  · have cy := Φ.cont.measurable
    unfold Function.uncurry f
    have l : Loft 2 2 (damp s.loom t) := (s.loom_loft (by norm_num)).damp_loft t
    have cg : Measurable g := ((l.float.pole_pos (by norm_num)).cont le_rfl le_rfl).measurable
    have cyard := (yard_cont 2).measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rintro ⟨v,y⟩
    simp only [Function.uncurry,f,norm_mul,Complex.norm_exp,Complex.re_mul_ofReal,yard_re,
      Complex.norm_real]
    by_cases hy : Φ.f y = 0
    · simp [hy]
    obtain ⟨l,r⟩ := Φ.supp hy
    gcongr
    linarith [(Real.log_le_iff_le_exp (zero_lt_one.trans_le l)).mpr r]

private def chip (X : ℝ) (m : ℕ+) :=
  (2 / s.M0 : ℂ) * s.L (m^2) * cexp (-(ht m : ℂ)) * s.Hzero Φ (2 * ht m - X)

private lemma chip_cost {x : ℝ} (hx : 0 < x) :
    ∃ f, Pays f ∧ ∀ X m, Tab (s.chip Φ X m) (x*X + f m) := by
  obtain ⟨C,g⟩ := s.growth (x/2) (by linarith)
  obtain ⟨D,d⟩ := s.Hzero_cost Φ hx
  refine ⟨_,(pays_ht (-1-x) (by linarith)).const_add (‖(2/s.M0:ℂ)‖+C+D),
    fun X m => ((((tab_self _).mul (g _)).mul (tab_exp _)).mul (d _)).mono ?_⟩
  simp [ht_pow]
  linarith

private lemma row_chip (X : ℝ) (a : ℕ+) :
    (∑' m : Hard s.M0, cexp (-2*ht a) * (s.chip Φ X m.1 * bill a m.1)) =
      s.zeroSlice Φ X a := by
  rw [zeroSlice, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold chip
  ring

lemma zero_cost {x : ℝ} (hx : 0 < x) :
    ∃ C, ∀ X a, Tab (s.zeroSlice Φ X a) (C + x*X - 2*ht a) := by
  obtain ⟨f,h,g⟩ := s.chip_cost Φ hx
  have p := h.sub (fun m => m.Coprime s.M0)
  refine ⟨fee (fun m : Hard s.M0 => f m.1),fun X a => ?_⟩
  rw [← row_chip,add_sub_assoc]
  refine p.total _ fun m => ((tab_exp _).mul ((g _ m.1).mul (tab_unit (bill_cheap ..)))).mono ?_
  simp
  linarith

def zeroTotal (X : ℝ) :=
  ∑' a : Hard s.M0, mob a.1 * s.zeroSlice Φ X a.1

variable {s}

private lemma combination (O : s.Ocean) (X : ℝ) :
    s.zeroTotal Φ X =
      ∑' m : Hard s.M0, s.chip Φ X m.1 * (O.A * O.p m.1) := by
  obtain ⟨f,h,g⟩ := s.chip_cost Φ zero_lt_one
  unfold zeroTotal
  simp_rw [← row_chip, ← tsum_mul_left]
  rw [Summable.tsum_comm]
  · refine tsum_congr fun m => ?_
    rw [← (O.merge _ m.2).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    ring
  · refine (((h.const_add (1*X)).sub _).prod ((pays_ht (-2) (by norm_num)).sub _)).summable ?_
    rintro ⟨m,a⟩
    refine ((tab_mob _).mul ((tab_exp _).mul
      ((g X m.1).mul (tab_unit (bill_cheap ..))))).mono ?_
    simp

namespace Ocean

variable (O : s.Ocean)

/-- Residues governing the moment. -/
def light (z : ℂ) :=
  s.loom z * Φ.mell z * ((2/s.M0 * O.A) * O.D (1+2*z))

lemma light_pos : 0 < O.light Φ 0 := by
  rw [light,loom_zero, Weight.mell_zero,mul_zero,add_zero]
  exact mul_pos (mul_pos s.front_pos (by exact_mod_cast Φ.pos))
    (mul_pos (mul_pos (by positivity) O.posA) O.posD)

private lemma light_loft : Loft (-1/8) 2 (O.light Φ) := by
  obtain ⟨C,R,h⟩ := O.poly 0.75 5 (by norm_num)
  refine (s.mat_loft Φ (by norm_num)).mul_poly
    (fun z => (2/s.M0 * O.A) * O.D (1+2*z)) ?_ (‖2/s.M0 * O.A‖+C) (2*|R|) ?_
  · intro z zl _
    exact differentiableAt_const _ |>.mul ((O.diff _ (by simp;linarith)).comp z (by fun_prop))
  · intro z zl zr
    refine ((tab_self _).mul (h _ (by simp;linarith) (by simp;linarith))).mono ?_
    simp
    have : wind (2*z.im) ≤ wind z.im + wind z.im := by rw [two_mul]; exact wind_add ..
    linarith [mul_le_mul (le_abs_self R) this (wind_nonneg _) (abs_nonneg _)]

private lemma contour (X : ℝ) :
    s.zeroTotal Φ X = kindle 2 s.j (O.light Φ) (-X) := by
  let κ (m : Hard s.M0) :=
    (2/s.M0 * O.A * O.p m.1) * s.L (m.1^2) * cexp (-(ht m.1 : ℂ))
  have k : ∃ K, ∀ m, Tab (κ m) K := by
    obtain ⟨C,c⟩ := s.growth (1/2) (by norm_num)
    refine ⟨‖2/s.M0 * O.A‖+C,fun m =>
      ((((tab_self _).mul (tab_unit (O.cheap m.1))).mul (c _)).mul (tab_exp _)).mono ?_⟩
    simp [ht_pow]
    linarith
  obtain ⟨K,k⟩ := k
  obtain ⟨C,c⟩ := (s.mat_loft Φ (by norm_num)).cost (x:=2) (by norm_num) s.j
  rw [combination Φ O]
  refine (((pays_ht (-4) (by norm_num)).const_add (K+C+2*X)).sub _).scan_sum
    (u := fun m z => κ m * pole s.j (damp (s.mat Φ) (2*ht m.1-X)) z)
    (fun m => ?_) ?_ ?_ |>.tsum_eq
  · convert! (s.Hzero_line Φ (2 * ht m.1 - X)).scale (κ m) using 1
    unfold chip κ
    ring
  · intro z hz
    have e : pole s.j (damp (O.light Φ) (-X)) z =
        (pole s.j (damp (s.mat Φ) (-X)) z * (2/s.M0 * O.A)) * O.D (1+2*z) := by
      unfold pole damp light mat
      ring
    rw [e]
    refine ((O.series (1+2*z) (by simp [hz])).mul_left _).congr_fun fun m => ?_
    unfold κ pole damp
    push_cast
    rw [show -((2:ℂ)*ht m.1-X)*z = -(1+2*z)*ht m.1 + -(-(X:ℂ))*z - -ht m.1 by ring,
      Complex.exp_sub,Complex.exp_add]
    field_simp
  · intro m z hz
    exact ((k m).mul (c _ z hz)).mono (by linarith)

def secondaryTerm :=
  if s.j = 0 then 0 else deriv (O.light Φ) 0

theorem zero_asymptotic :
    ∃ C, ∀ X : ℝ, Tab (s.zeroTotal Φ X -
      (O.light Φ 0 * (X : ℂ)^s.j + O.secondaryTerm Φ)) (C - X/8) := by
  have l := O.light_loft Φ
  obtain ⟨C,c⟩ := (l.shrink le_rfl (by norm_num : (-1:ℝ)/8 ≤ 2)).decay (by norm_num) s.j 0
  refine ⟨C,fun X => ?_⟩
  have g := c (-X)
  rw [iteratedDeriv_zero, ← l.cross (by norm_num) (by norm_num) s.cases_j, Pi.sub_apply,
    dawn, Complex.ofReal_neg, neg_neg, ← O.contour,← secondaryTerm] at g
  exact g.mono (by linarith)

end Ocean
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
