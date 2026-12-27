module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Breeze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical

/-!
# Normalized contours and crossings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open MeasureTheory

def yard (x t : ℝ) : ℂ := x + Complex.I * t

@[simp] lemma yard_re (x t : ℝ) : (yard x t).re = x := by simp [yard]
@[simp] lemma yard_im (x t : ℝ) : (yard x t).im = t := by simp [yard]
@[fun_prop] lemma yard_cont (x : ℝ) : Continuous (yard x) := by unfold yard; fun_prop

/-- Normalized upgoing contour integral. -/
def scan (x : ℝ) (f : ℂ → ℂ) :=
  (∫ t, f (yard x t)) / (2 * π)

/-- Successful integration with given result. -/
def Line (x : ℝ) (f : ℂ → ℂ) (r : ℂ) :=
  Integrable (fun t => f (yard x t)) ∧ scan x f = r

variable {a b x : ℝ} {f g : ℂ → ℂ} {r s : ℂ}

lemma Line.unique (h : Line x f r) (k : Line x f s) : r = s :=
  h.2.symm.trans k.2

lemma Line.congr (h : Line x f r) (e : ∀ z : ℂ, z.re = x → g z = f z) :
    Line x g r := by
  have eq : (fun t => g (yard x t)) = fun t => f (yard x t) :=
    funext fun _ => e _ (yard_re ..)
  rw [Line, scan, eq]
  exact h

lemma Line.add (h : Line x f r) (k : Line x g s) :
    Line x (fun z => f z + g z) (r+s) := by
  rw [Line, ← h.2, ← k.2, scan,scan,scan,integral_add h.1 k.1,add_div]
  exact ⟨h.1.add k.1,rfl⟩


lemma Line.scale (h : Line x f r) (c : ℂ) :
    Line x (fun z => c * f z) (c*r) := by
  rw [Line, ← h.2, scan, scan, integral_const_mul, mul_div_assoc]
  exact ⟨h.1.const_mul c,rfl⟩

lemma Line.sum {α : Type*} {I : Finset α} {u : α → ℂ → ℂ} {v : α → ℂ}
    (h : ∀ i ∈ I, Line x (u i) (v i)) :
    Line x (fun z => ∑ i ∈ I, u i z) (∑ i ∈ I, v i) := by
  rw [← Finset.sum_congr rfl (fun i hi => (h i hi).2)]
  have hi := fun i hi => (h i hi).1
  unfold Line scan
  rw [integral_finsetSum _ hi, Finset.sum_div]
  exact ⟨integrable_finsetSum _ hi,rfl⟩

lemma Line.reflect (h : Line x f r) : Line (-x) (fun z => f (-z)) r := by
  have eq : (fun t => f (-yard (-x) t)) = fun t => f (yard x (-t)) := by
    ext1 t
    congr 1
    simp [yard]; ring
  rw [Line, ← h.2, scan, scan, eq, integral_neg_eq_self (fun t => f (yard x t))]
  exact ⟨h.1.comp_neg,rfl⟩

/-! ## Bounds -/

lemma Line.tab (h : Line x f r) (C : ℝ)
    (hb : ∀ z : ℂ, z.re = x → Tab (f z) (C - 2 * wind z.im)) :
    Tab r C := by
  rw [← h.2, scan, Tab, norm_div]
  have d : 2 ≤ ‖2 * (π : ℂ)‖ := by
    rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
    norm_num
    linarith [Real.two_le_pi]
  rw [div_le_iff₀ (by linarith)]
  refine (norm_integral_le_of_norm_le (wind_integrable C) (Eventually.of_forall fun t => ?_)).trans ?_
  · simpa only [yard_im] using (hb (yard x t) (yard_re ..)).le
  · rw [wind_integral]
    gcongr

/-- Interchange series and contour under absolute bounds. -/
lemma Pays.scan_sum {α : Type*} {c : α → ℝ} {u : α → ℂ → ℂ} {v : α → ℂ}
    (hc : Pays c) (h : ∀ i, Line x (u i) (v i))
    (hs : ∀ z : ℂ, z.re = x → HasSum (fun i => u i z) (f z))
    (hb : ∀ i (z : ℂ), z.re = x → Tab (u i z) (c i - 2 * wind z.im)) :
    HasSum v (scan x f) := by
  let := hc.countable
  rw [← show (fun i => scan x (u i)) = v from funext fun i => (h i).2]
  unfold scan
  apply HasSum.div_const
  refine hasSum_integral_of_dominated_convergence
    (fun i t => rexp (c i) * rexp (0 - 2 * wind t))
    (fun i => (h i).1.aestronglyMeasurable) (fun i => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun _ => hc.exp.mul_right _)
    ?_ (Eventually.of_forall fun _ => hs _ (yard_re ..))
  · rw [← Real.exp_add, ← add_sub_assoc, add_zero]
    simpa only [yard_im] using (hb i (yard x t) (yard_re ..)).le
  · simp only [tsum_mul_right]
    exact (wind_integrable 0).const_mul _


lemma line_scan (C : ℝ)
    (h : Continuous (fun t => f (yard x t)))
    (hb : ∀ z : ℂ, z.re = x → Tab (f z) (C - 2 * wind z.im)) :
    Line x f (scan x f) :=
  ⟨(wind_integrable C).mono' h.aestronglyMeasurable (Eventually.of_forall fun t => by
    simpa only [yard_im] using (hb (yard x t) (yard_re ..)).le),rfl⟩

/-! ## Shifts -/

/-- Holomorphic and decaying at least like 1/t² on a strip. -/
structure FloatOn (a b : ℝ) (f : ℂ → ℂ) : Prop where
  diff : ∀ z, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z
  tab : ∃ C : ℝ, ∀ z, a ≤ z.re → z.re ≤ b → Tab (f z) (C - 2 * wind z.im)

lemma FloatOn.cont (h : FloatOn a b f) (xl : a ≤ x) (xr : x ≤ b) :
    Continuous (fun t => f (yard x t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.diff (yard x t) (by simpa) (by simpa)).continuousAt.comp (yard_cont _).continuousAt

lemma FloatOn.line (h : FloatOn a b f) (xl : a ≤ x) (xr : x ≤ b) :
    Line x f (scan x f) :=
  let ⟨C,hb⟩ := h.tab
  line_scan C (h.cont xl xr) fun z hz => hb z (by rwa [hz]) (by rwa [hz])


lemma FloatOn.slide (h : FloatOn a b f) (hab : a ≤ b) :
    scan a f = scan b f := by
  unfold scan yard
  rw [P1.vertical_shift ?_ (h.line le_rfl hab).1 (h.line hab le_rfl).1 ?_]
  · rw [Set.uIcc_of_le hab]
    exact fun z hz => (h.diff z hz.1 hz.2).differentiableWithinAt
  · obtain ⟨C,hb⟩ := h.tab
    intro ε hε
    rw [Set.uIcc_of_le hab]
    refine ⟨rexp (C - Real.log ε), ?_⟩
    rintro x ⟨xl,xr⟩ y hy
    have g : C - Real.log ε ≤ wind y :=
      Real.exp_le_exp.mp (by rw [exp_wind]; linarith)
    refine (hb (yard x y) (by simpa) (by simpa)).le.trans ?_
    rw [← Real.le_log_iff_exp_le hε, yard_im]
    linarith [wind_nonneg y]

/-! ## Dividing by z or z², and crossing zero -/

def pole (j : ℕ) (f : ℂ → ℂ) (z : ℂ) := f z / z^(1+j)

variable {j : ℕ}

lemma Tab.pole {z : ℂ} {C d : ℝ} (h : Tab (f z) C)
    (hd : 0 < d) (hz : d ≤ |z.re|) :
    Tab (pole j f z) ((d^(1+j))⁻¹ + C) := by
  rw [TwistMoment.pole, div_eq_mul_inv,add_comm _ C]
  refine h.mul (le_trans ?_ (le_fee _))
  rw [norm_inv,norm_pow]
  gcongr
  exact hz.trans (Complex.abs_re_le_norm _)


namespace FloatOn

private lemma cut {l r d : ℝ} (h : FloatOn a b f) (hl : a ≤ l) (hr : r ≤ b) (hd : 0 < d)
    (hm : ∀ x, l ≤ x → x ≤ r → d ≤ |x|) :
    FloatOn l r (pole j f) where
  diff z zl zr := by
    have ne : z ≠ 0 := by
      rintro rfl
      have := hd.trans_le (hm _ zl zr)
      simp at this
    exact (h.diff z (hl.trans zl) (zr.trans hr)).div (by fun_prop) (pow_ne_zero _ ne)
  tab := by
    obtain ⟨C,hb⟩ := h.tab
    refine ⟨(d^(1+j))⁻¹ + C, fun z zl zr => ?_⟩
    rw [add_sub_assoc]
    exact (hb z (hl.trans zl) (zr.trans hr)).pole hd (hm _ zl zr)

lemma pole_pos (h : FloatOn a b f) (ha : 0 < a) :
    FloatOn a b (pole j f) :=
  h.cut le_rfl le_rfl ha fun _ hx _ => hx.trans (le_abs_self _)

lemma line_pole (h : FloatOn a b f) (xl : a ≤ x) (xr : x ≤ b) (hne : x ≠ 0) :
    Line x (pole j f) (scan x (pole j f)) :=
  (h.cut xl xr (abs_pos.mpr hne) (fun _ u v => by rw [le_antisymm v u])).line le_rfl le_rfl

private def plank (x : ℝ) (c : ℂ → ℂ) (w : ℂ) :=
  (∫ t, c (yard x t) / (yard x t - w)) / (2 * π)

private lemma plank_deriv {c : ℂ → ℂ} (hx : x ≠ 0)
    (hc : Continuous (fun t => c (yard x t))) (hi : Integrable (fun t => c (yard x t))) :
    HasDerivAt (plank x c)
      ((∫ t, c (yard x t) / (yard x t)^2) / (2 * π)) 0 := by
  let e := |x|/2
  have pos : 0 < e := by unfold e; positivity
  have bound (w : ℂ) (hw : ‖w‖ < e) (t) : e ≤ ‖yard x t - w‖ := by
    unfold e at *
    linarith [norm_sub_norm_le (yard x t) w,
      (show |x| ≤ ‖yard x t‖ by simpa using Complex.abs_re_le_norm (yard x t))]
  have ne (w : ℂ) (hw : ‖w‖ < e) t := norm_pos_iff.mp (pos.trans_le (bound w hw t))
  have d (w : ℂ) (hw : ‖w‖ < e) (t) :
      HasDerivAt (fun u => c (yard x t) / (yard x t - u))
        (c (yard x t) / (yard x t - w)^2) w := by
    simpa using! (hasDerivAt_const w (c (yard x t))).div
      ((hasDerivAt_id' w).const_sub (yard x t)) (ne w hw t)
  have eq (t) : c (yard x t) / yard x t ^ 2 =
      deriv (fun u => c (yard x t) / (yard x t - u)) 0 := by
    rw [(d 0 (by simpa) t).deriv, sub_zero]
  simp_rw [eq]
  refine (integral_deriv (hi.norm.div_const e) ?_).div_const _
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) pos] with w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  refine ⟨hc.div (by fun_prop) (ne w hw),fun t => ⟨(d w hw t).differentiableAt, ?_⟩⟩
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) pos (bound w hw t)

lemma cross (h : FloatOn a b f) (ha : a < 0) (hb : 0 < b) (hj : j = 0 ∨ j = 1) :
    scan b (pole j f) - scan a (pole j f) = if j=0 then f 0 else deriv f 0 := by
  obtain ⟨C,hC⟩ := h.tab
  have ab := (ha.trans hb).le
  have ia := (h.line le_rfl ab).1
  have ib := (h.line ab le_rfl).1
  have q : (fun w => plank b f w - plank a f w) =ᶠ[𝓝 0] f := by
    filter_upwards [Complex.continuous_re.continuousAt (x := 0) |>.eventually
      (Ioo_mem_nhds ha hb)] with w hw
    unfold plank yard
    rw [← sub_div, P1.vertical_cauchy hw
      (fun z hz => (h.diff z hz.1 hz.2).differentiableWithinAt)
      ia ib ⟨rexp C,fun z hz => ((hC z hz.1 hz.2).mono
        (by linarith [wind_nonneg z.im])).le⟩]
    have pne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rcases hj with rfl | rfl
  · simpa [scan,pole,plank] using q.self_of_nhds
  rw [_root_.ite_eq_right one_ne_zero]
  exact ((plank_deriv hb.ne' (h.cont ab le_rfl) ib).sub
    (plank_deriv ha.ne (h.cont le_rfl ab) ia)).unique
      ((h.diff 0 ha.le hb.le).hasDerivAt.congr_of_eventuallyEq q)


lemma mirror (h : FloatOn (-b) b f) (hb : 0 < b) (hj : j = 0 ∨ j = 1)
    (sym : ∀ z, f (-z) = (-1)^j * f z) :
    2 * scan b (pole j f) = if j=0 then f 0 else deriv f 0 := by
  have ha := neg_neg_of_pos hb
  have ab := (ha.trans hb).le
  have e : scan (-b) (pole j f) = -1 * scan b (pole j f) := by
    refine (h.line_pole le_rfl ab ha.ne).unique
      ((((h.line_pole ab le_rfl hb.ne').reflect).scale _).congr fun z _ => ?_)
    rw [pole,pole,sym]
    rcases hj with rfl|rfl <;> simp [show 1+(1:ℕ)=2 by rfl, div_neg, neg_div]
  rw [← h.cross ha hb hj, e]
  ring

end FloatOn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
