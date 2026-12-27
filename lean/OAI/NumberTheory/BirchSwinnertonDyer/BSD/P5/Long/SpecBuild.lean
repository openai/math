module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.ExponentialBounds


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Long.Fabricate

open P3.Stars P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real MeasureTheory
open Set (Icc)
local notation "U" => unitHeight

variable {T : ℝ}
def Large (T : ℝ) := (1000000000:ℝ) ≤ T

variable (h : Large T)

namespace Large
include h

lemma big : 1000000000 ≤ T := h
lemma pos : 0 < T := by linarith [h.big]

lemma unit : 0 < U T := by
  unfold unitHeight; have := b₀_pos; have := h.pos; positivity

lemma scale : T * U T = 4 * b₀ / 3 := by
  unfold unitHeight; field_simp [h.pos.ne']

lemma inv_pos : 0 < T⁻¹ := _root_.inv_pos.mpr h.pos
lemma inv_le : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.big])
lemma half_growth {x : ℝ} (hx : 0.005*T ≤ x) :
    100*T ≤ exp x := by
  have b : 0.0025*T ≤ exp (x/2) :=
    le_trans (by linarith) (Real.add_one_le_exp (x/2))
  have a : 40000 ≤ exp (x/2) := le_trans (by linarith [h.big]) b
  calc
    _ = 40000 * (0.0025*T) := by ring
    _ ≤ _ := (mul_le_mul a b (by linarith [h.pos]) (exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_halves])


lemma growth {x : ℝ} (hx : 0.01*T ≤ x) :
    10000*T^2 ≤ exp x := calc
  _ = (100*T)^2 := by ring
  _ ≤ exp (x/2)^2 := pow_le_pow_left₀ (by linarith [h.pos]) (h.half_growth (by linarith)) _
  _ = _ := by rw [sq, ← Real.exp_add, add_halves]

lemma sq_big : T ≤ T^2 := by nlinarith [h.big]

lemma small {x : ℝ} (hx : x ≤ -0.01*T) :
    exp x * (10000*T^2) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (h.growth (x := -x) (by linarith)) (exp_pos x).le).trans_eq
    (by rw [← exp_add, add_neg_cancel, exp_zero])

lemma leakage {x : ℝ} (hx : x ≤ -0.01*T) :
    exp x * (10000*T) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (by linarith [h.sq_big]) (exp_pos x).le).trans (h.small hx)

lemma tiny {x : ℝ} (hx : x ≤ -0.01*T) : exp x ≤ 0.01 := by
  have := (mul_le_mul_of_nonneg_left (show 100 ≤ 10000*T by linarith [h.big]) (exp_pos x).le).trans
    (h.leakage hx)
  linarith

/-! Conversions from units of λ back to physical mass. -/

lemma normalize :
    b₀ = U T * (0.75*T) := by linarith only [h.scale]

lemma normalize_branch :
    b₀ * (1 + T⁻¹ ^ 2) = U T * (0.75*(T + T⁻¹)) := by
  rw [h.normalize]
  field_simp [h.pos.ne']

lemma mass_excess {m k : ℝ}
    (hm : m ≤ U T * (0.75*T + 750000*k)) :
    T * (m-b₀) ≤ cap * k := by
  have := mul_le_mul_of_nonneg_left hm h.pos.le
  rw [← mul_assoc, h.scale] at this
  unfold cap; linarith

lemma mass_cap {m : ℝ} (hm : m ≤ U T * (750000*T)) :
    m ≤ cap := hm.trans_eq (by unfold cap; linarith [h.scale])

end Large

/-! ### Flat plateaux -/

lemma mass_upper {w : Window} {a b c : ℝ} (hab : a ≤ b)
    (supp : ∀ x, 0 < w x → x ∈ Icc a b)
    (bound : ∀ x, w x ≤ c) : w.mass ≤ c * (b-a) := by
  have hs : ∀ x ∉ Icc a b, w x = 0 := fun x hx =>
    (w.nonneg x).eq_or_lt.resolve_right (fun h' => hx (supp x h')) |>.symm
  rw [Window.mass, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ ≤ ∫ _x in Icc a b, c :=
      setIntegral_mono_on w.integrable.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun x _ => bound x)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm]

/-- Height λ(T) c on [a,b], margin d. -/
def mesa (T c a b d : ℝ) : Window :=
  (U T * c).toNNReal • Window.plateau a b d

lemma mesa_mono {c a b a' b' d : ℝ} (hd : 0 < d) (ha : a' ≤ a) (hb : b ≤ b') :
    mesa T c a b d ≤ mesa T c a' b' d := by
  intro x
  rw [mesa,mesa,Window.smul_apply,Window.smul_apply,
    Window.plateau_apply hd,Window.plateau_apply hd]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (smoothTransition.monotone ?_)
    (smoothTransition.monotone ?_) (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (NNReal.coe_nonneg _)
  all_goals gcongr

lemma mesa_spec {c a b d x : ℝ} (hd : 0 < d) (hx : 0 < mesa T c a b d x) :
    x ∈ Icc (a-d) (b+d) :=
  Set.Ioo_subset_Icc_self <| (Window.plateau_pos hd).mp
    (pos_of_mul_pos_right hx (NNReal.coe_nonneg _))

namespace Large
include h

lemma mesa_hi {c a b d : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    mesa T c a b d x ≤ U T * c := by
  have e := mul_nonneg h.unit.le hc
  rw [mesa, Window.smul_apply, Real.coe_toNNReal _ e]
  exact mul_le_of_le_one_right e (Window.plateau_le_one ..)


lemma mesa_level {c a b d x : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (hx : x ∈ Icc a b) :
    mesa T c a b d x = U T * c := by
  rw [mesa, Window.smul_apply, Real.coe_toNNReal _ (mul_nonneg h.unit.le hc),
    Window.plateau_one hd hx, mul_one]

lemma mesa_min {c a b d v : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (hab : a ≤ b) (hv : v ≤ c * (b-a)) :
    U T * v ≤ (mesa T c a b d).mass := calc
  _ ≤ (b-a) * (U T * c) := (mul_le_mul_of_nonneg_left hv h.unit.le).trans_eq (by ring)
  _ ≤ _ := Window.area_le_mass _ hab fun _ hx =>
    (h.mesa_level hc hd (Set.Ioo_subset_Icc_self hx)).ge

lemma mesa_max {c a b d v : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (hab : a ≤ b) (hv : c * ((b-a) + 2*d) ≤ v) :
    (mesa T c a b d).mass ≤ U T * v := calc
  _ ≤ (U T * c) * ((b+d)-(a-d)) :=
    mass_upper (by linarith) (fun _ => mesa_spec hd) (h.mesa_hi hc)
  _ ≤ _ := by
    rw [mul_assoc, show (b+d)-(a-d) = (b-a)+2*d by ring]
    exact mul_le_mul_of_nonneg_left hv h.unit.le

end Large

/-! ### Head and tail branch windows -/

/-- One of the two branch pads. -/
inductive Arm | head | tail

namespace Arm

variable (i : Arm)

def c : Arm → ℝ
  | head => 37.5
  | tail => 15/17

def limit : Arm → ℝ
  | head => 40
  | tail => 0.9

def l : Arm → ℝ
  | head => 0.01
  | tail => 0.08

def r : Arm → ℝ
  | head => 0.03
  | tail => 0.93

def boost (i : Arm) (T v : ℝ) := i.c * (1 + v / T^2)

def pad (i : Arm) (T : ℝ) :=
  (mesa T (i.boost T 200) (i.l*T + T⁻¹) (i.r*T - T⁻¹) T⁻¹).scaleDown
    (b₀ * (1 + T⁻¹ ^ 2))

def bin (i : Arm) (T a b : ℝ) :=
  mesa T (i.boost T 201) (a + i.l*T - T⁻¹) (b + i.r*T + T⁻¹) T⁻¹

lemma pad_le : i.pad T ≤ mesa T (i.boost T 200) (i.l*T + T⁻¹) (i.r*T - T⁻¹) T⁻¹ :=
  Window.scaleDown_le _ _

lemma c_lb : (0.8:ℝ) ≤ i.c := by cases i <;> norm_num [c]

lemma limit_le : i.limit ≤ 40 := by cases i <;> norm_num [limit]

lemma boost_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ i.boost T v :=
  mul_nonneg ((by norm_num : (0:ℝ) ≤ 0.8).trans i.c_lb)
    (add_nonneg zero_le_one (div_nonneg hv (sq_nonneg _)))

end Arm

namespace Large
include h

variable (i : Arm)

lemma bin_mono {a b a' b'} (ha : a' ≤ a) (hb : b ≤ b') :
    i.bin T a b ≤ i.bin T a' b' :=
  mesa_mono h.inv_pos (by gcongr) (by gcongr)

lemma boost_area (v : ℝ) :
    i.boost T v * (i.r*T - i.l*T) = 0.75 * (T + v*T⁻¹) := by
  cases i <;> simp only [Arm.boost, Arm.c, Arm.l, Arm.r] <;>
    field_simp [h.pos.ne'] <;> ring


lemma boost_limit {v : ℝ} (hv : v ≤ 201) : i.boost T v ≤ i.limit := by
  have d : v / T^2 ≤ 0.01 :=
    (div_le_iff₀ (pow_pos h.pos _)).mpr (by linarith [h.big,h.sq_big])
  cases i <;> simp only [Arm.boost, Arm.c, Arm.limit] <;> linarith

lemma pad_spec {x : ℝ} (hx : 0 < i.pad T x) : x ∈ Icc (i.l*T) (i.r*T) := by
  simpa only [add_sub_cancel_right, sub_add_cancel] using
    mesa_spec h.inv_pos (hx.trans_le (i.pad_le x))

lemma pad_boost (x : ℝ) : i.pad T x ≤ U T * i.boost T 200 :=
  (i.pad_le x).trans (h.mesa_hi (i.boost_nonneg (by norm_num)) x)

lemma pad_hi (x : ℝ) : i.pad T x ≤ U T * i.limit :=
  (h.pad_boost i x).trans
    (mul_le_mul_of_nonneg_left (h.boost_limit i (by norm_num)) h.unit.le)

lemma interval : i.l*T + T⁻¹ ≤ i.r*T - T⁻¹ := by
  cases i <;> simp only [Arm.l, Arm.r] <;> linarith [h.big,h.inv_le]

lemma pad_mass : (i.pad T).mass = b₀ * (1 + T⁻¹ ^ 2) := by
  apply Window.scaleDown_mass _ (mul_pos b₀_pos (by positivity))
  rw [h.normalize_branch]
  refine h.mesa_min (i.boost_nonneg (by norm_num)) h.inv_pos (h.interval i) ?_
  have := mul_le_mul_of_nonneg_right
    ((h.boost_limit i (v := 200) (by norm_num)).trans i.limit_le) h.inv_pos.le
  linarith only [this, h.boost_area i 200, h.inv_pos]

/-- Branch absorption at the bin plateau. The extra height on the bin
window absorbs the bleed from the attachment window at all relevant times. -/
lemma bin_absorb {y : ℝ} (hy : i.l*T ≤ y) :
    exp (-y) * 1000 + i.boost T 200 ≤ i.boost T 201 := by
  rw [← mul_le_mul_iff_of_pos_right (pow_pos h.pos 2)]
  have eqn : i.boost T 201 * T^2 = i.boost T 200 * T^2 + i.c := by
    unfold Arm.boost
    field_simp [h.pos.ne']; ring
  have h' := h.small (x := -y) (by
    have : 0.01*T ≤ i.l*T := by
      cases i <;> simp only [Arm.l] <;> linarith [h.pos]
    linarith)
  linarith only [eqn, h', i.c_lb]

lemma fineGuard {a b : ℝ} (hab : a ≤ b) {A B : Window}
    (source : ∀ x, A x ≤ U T * 1000)
    (target : ∀ x ∈ Icc (a + i.l*T - 2) (b + i.r*T + 2), U T * i.limit ≤ B x) :
    FineGuard T (i.pad T) A a b (i.bin T a b) B := by
  have v := i.boost_nonneg (T := T) (v := 201) (by norm_num)
  have l : a + i.l*T - T⁻¹ ≤ b + i.r*T + T⁻¹ := by linarith only [hab, h.inv_pos, h.interval i]
  constructor
  · intro x
    rcases le_or_gt (i.bin T a b x) 0 with hx|hx
    · exact hx.trans (B.nonneg x)
    · obtain ⟨x1,x2⟩ := mesa_spec h.inv_pos hx
      apply le_trans _ (target x ⟨by linarith only [x1,h.inv_le], by linarith only [x2,h.inv_le]⟩)
      exact (h.mesa_hi v x).trans (mul_le_mul_of_nonneg_left (h.boost_limit i le_rfl) h.unit.le)
  · rw [h.normalize_branch]
    refine h.mesa_min v h.inv_pos l ?_
    have := mul_nonneg v (show 0 ≤ b-a+2*T⁻¹ by linarith only [hab,h.inv_pos])
    linarith only [this, h.inv_pos, h.boost_area i 201]
  · apply h.mass_excess
    refine h.mesa_max v h.inv_pos l ?_
    have := mul_le_mul_of_nonneg_right ((h.boost_limit i le_rfl).trans i.limit_le)
      (show 0 ≤ b-a+4*T⁻¹ by linarith only [hab,h.inv_pos])
    linarith only [this, h.inv_pos, h.boost_area i 201, hab]
  · rintro x y ⟨xa, xb⟩ _ hy
    obtain ⟨ya, yb⟩ := h.pad_spec i hy
    rw [Arm.bin, h.mesa_level v h.inv_pos ⟨by linarith only [xa,ya], by linarith only [xb,yb]⟩]
    calc
      _ ≤ exp (-y) * (U T * 1000) + U T * i.boost T 200 :=
        add_le_add (mul_le_mul_of_nonneg_left (source x) (exp_pos _).le)
          (h.pad_boost i y)
      _ = U T * (exp (-y) * 1000 + i.boost T 200) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.bin_absorb i ya) h.unit.le

end Large

/-! ### Other windows -/

def F (T : ℝ) := mesa T 0.95 (0.08*T + 1) (0.98*T - 1) 1

def Y (T : ℝ) := mesa T 100 (2*T) (4.04*T) 1

def q (T : ℝ) :=
  (mesa T (10*T) (-2*T + 0.02) (-2*T + 0.23) 0.01).scaleDown (b₀ * 2)

lemma q_le : q T ≤ mesa T (10*T) (-2*T + 0.02) (-2*T + 0.23) 0.01 :=
  Window.scaleDown_le _ _

lemma q_spec {x : ℝ} (hx : 0 < q T x) : x ∈ Icc (-2*T) (-2*T + 0.25) := by
  obtain ⟨a,b⟩ := mesa_spec (by norm_num) (hx.trans_le (q_le x))
  exact ⟨by linarith only [a], by linarith only [b]⟩

namespace Large
include h

lemma F_spec {x : ℝ} (hx : 0 < F T x) :
    x ∈ Icc (0.08*T) (T - 20) ∧ F T x ≤ U T * (1 - 2 * exp (-x)) := by
  obtain ⟨a,b⟩ := mesa_spec zero_lt_one hx
  refine ⟨⟨by linarith only [a], by linarith only [b, h.big]⟩,
    (h.mesa_hi (by norm_num) x).trans (mul_le_mul_of_nonneg_left ?_ h.unit.le)⟩
  linarith only [h.tiny (x := -x) (by linarith only [a,h.big])]

lemma Y_mass : b₀ ≤ (Y T).mass := by
  rw [h.normalize]
  exact h.mesa_min (by norm_num) zero_lt_one (by linarith [h.big]) (by linarith [h.big])

lemma Y_cap : (Y T).mass ≤ cap := by
  apply h.mass_cap
  exact h.mesa_max (by norm_num) zero_lt_one (by linarith [h.big]) (by linarith [h.big])


lemma q_mass : (q T).mass = b₀ * 2 := by
  apply Window.scaleDown_mass _ (mul_pos b₀_pos (by norm_num))
  rw [h.normalize,mul_assoc]
  exact h.mesa_min (by linarith [h.pos]) (by norm_num) (by linarith) (by linarith [h.big])

lemma q_answer {x : ℝ} (hx : 0 < q T x) : exp x * q T x ≤ U T := calc
  _ ≤ exp x * (U T * (10*T)) := mul_le_mul_of_nonneg_left
    ((q_le x).trans (h.mesa_hi (by linarith only [h.pos]) x)) (exp_pos _).le
  _ = U T * (exp x * (10*T)) := by ring
  _ ≤ _ := mul_le_of_le_one_right h.unit.le (by
    linarith only [h.leakage (x := x) (by linarith only [(q_spec hx).2,h.big])])

end Large

def vPeak (T x : ℝ) := U T * (1 + 20 * exp (2*T-x))

def V {T : ℝ} (h : Large T) : Window where
  toFun x := vPeak T x * Window.plateau (2*T - 2) (5*T + 1) 1 x
  nonneg' x := mul_nonneg (mul_nonneg h.unit.le (by positivity)) (Window.nonneg ..)
  smooth' := (show ContDiff ℝ _ (vPeak T) by unfold vPeak; fun_prop).mul (Window.smooth ..)
  compact' := (Window.compact ..).mul_left


namespace Large
include h

lemma vPeak_min (x : ℝ) : U T ≤ vPeak T x :=
  le_mul_of_one_le_right h.unit.le (le_add_of_nonneg_right (by positivity))

lemma V_spec {x : ℝ} (hx : 0 < V h x) : x ∈ Icc (2*T-3) (5*T+2) := by
  obtain ⟨a,b⟩ := (Window.plateau_pos zero_lt_one).mp
    (pos_of_mul_pos_right hx (h.unit.le.trans (h.vPeak_min x)))
  exact ⟨by linarith only [a], by linarith only [b]⟩

lemma V_hi (x : ℝ) : V h x ≤ vPeak T x :=
  mul_le_of_le_one_right (h.unit.le.trans (h.vPeak_min x)) (Window.plateau_le_one ..)

lemma V_level {x : ℝ} (hx : x ∈ Icc (2*T - 2) (5*T + 1)) :
    V h x = vPeak T x :=
  (congrArg (vPeak T x * ·) (Window.plateau_one zero_lt_one hx)).trans (mul_one _)

lemma V_thick {x : ℝ} (hx : x ∈ Icc (2*T - 2) (5*T + 1)) :
    U T ≤ V h x := (h.vPeak_min x).trans_eq (h.V_level hx).symm

lemma V_bound (x : ℝ) : V h x ≤ U T * 1000 := by
  rcases le_or_gt (V h x) 0 with hx|hx
  · exact hx.trans (mul_nonneg h.unit.le (by norm_num))
  apply (h.V_hi x).trans
  apply mul_le_mul_of_nonneg_left _ h.unit.le
  have : exp (2*T-x) ≤ (3:ℝ)^3 := calc
    _ ≤ exp (↑(3:ℕ)) := exp_le_exp.mpr (by norm_num; linarith only [(h.V_spec hx).1])
    _ ≤ _ := by
      rw [← mul_one (↑(3:ℕ):ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le _
  linarith only [this]

lemma V_cap : (V h).mass ≤ cap := by
  apply h.mass_cap
  apply (mass_upper (by linarith [h.big]) (fun _ => h.V_spec) h.V_bound).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [h.big]) h.unit.le

/-! ### Probe entrance and exit -/

lemma entrance {x y : ℝ} (hx : 2.05*T ≤ x) :
    exp (x-y) * V h x + V h y ≤ slope T (y-x) := calc
  _ ≤ exp (x-y) * vPeak T x + vPeak T y :=
    add_le_add (mul_le_mul_of_nonneg_left (h.V_hi x) (exp_pos _).le) (h.V_hi y)
  _ = U T * (1 + (1 + 40 * exp (2*T-x)) * exp (x-y)) := by
    unfold vPeak
    rw [show 2*T-y = 2*T-x+(x-y) by ring, exp_add]
    ring
  _ ≤ _ := by
    rw [slope, neg_sub]
    apply mul_le_mul_of_nonneg_left _ h.unit.le
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    linarith only [h.tiny (x := 2*T-x) (by linarith only [hx,h.big])]

lemma exit_rev {x : ℝ} (hx : 0 < q T x) :
    exp x * q T x ≤ V h (-x) := by
  apply (h.q_answer hx).trans
  obtain ⟨a,b⟩ := q_spec hx
  exact h.V_thick ⟨by linarith only [b], by linarith only [a,h.big]⟩


lemma exit {x y : ℝ} (hx : 0 < q T x) (hy : y ∈ Icc (-0.1) (T + 0.1)) :
    exp (x-y) * q T x + slope T y ≤ V h (y-x) := by
  obtain ⟨a,b⟩ := q_spec hx
  rw [h.V_level ⟨by linarith only [b,hy.1], by linarith only [a,hy.2,h.big]⟩]
  calc
    _ ≤ exp (-y) * U T + slope T y := by
      refine add_le_add ?_ le_rfl
      rw [show x-y = -y+x by ring, exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.q_answer hx) (exp_pos _).le
    _ = U T * (1 + 11 * exp (-y)) := by unfold slope; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h.unit.le
      exact mul_le_mul (by norm_num) (exp_le_exp.mpr (by linarith only [a]))
        (exp_pos _).le (by norm_num)

/-! ### Guards -/

open Arm (head tail)

lemma probe_head {a b : ℝ} (ha : 2*T - 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 4*T + 1) :
    FineGuard T (head.pad T) (V h) a b (head.bin T a b) (Y T) := by
  apply h.fineGuard _ hab h.V_bound
  intro x hx
  have hr : x ∈ Icc (2*T) (4.04*T) := by
    simp only [Arm.l,Arm.r] at hx
    exact ⟨by linarith only [ha,hx.1,h.big], by linarith only [hb,hx.2,h.big]⟩
  rw [Y, h.mesa_level (by norm_num) zero_lt_one hr]
  exact mul_le_mul_of_nonneg_left (by norm_num [Arm.limit]) h.unit.le

lemma probe_tail {a b : ℝ} (ha : 2*T - 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 4.04*T + 1) :
    FineGuard T (tail.pad T) (Y T) a b (tail.bin T a b) (V h) := by
  apply h.fineGuard _ hab
  · intro x
    exact (h.mesa_hi (by norm_num) x).trans (mul_le_mul_of_nonneg_left (by norm_num) h.unit.le)
  · intro x hx
    simp only [Arm.l,Arm.r] at hx
    refine le_trans ?_ (h.V_thick ⟨by linarith only [ha,hx.1,h.big], by linarith only [hb,hx.2,h.big]⟩)
    exact mul_le_of_le_one_right h.unit.le (by norm_num [Arm.limit])


lemma end_tail {a b : ℝ} (ha : 0.01*T ≤ a) (hab : a ≤ b) (hb : b ≤ 0.03*T) :
    FineGuard T (tail.pad T) (head.pad T) a b (tail.bin T a b) (F T) := by
  apply h.fineGuard _ hab
  · intro x
    exact (h.pad_hi head x).trans (mul_le_mul_of_nonneg_left (by norm_num [Arm.limit]) h.unit.le)
  · intro x hx
    have hr : x ∈ Icc (0.08*T + 1) (0.98*T - 1) := by
      simp only [Arm.l,Arm.r] at hx
      exact ⟨by linarith only [ha,hx.1,h.big], by linarith only [hb,hx.2,h.big]⟩
    rw [F, h.mesa_level (by norm_num) zero_lt_one hr]
    exact mul_le_mul_of_nonneg_left (by norm_num [Arm.limit]) h.unit.le

def profile : Profile T where
  W
    | .head => head.pad T
    | .tail => tail.pad T
    | .exit => q T
  F := F T
  V := V h
  Y := Y T
  headBin := head.bin T
  tailBin := tail.bin T
  head_mono := h.bin_mono .head
  tail_mono := h.bin_mono .tail
  F_spec := h.F_spec
  V_spec := h.V_spec
  V_plateau := h.V_thick
  V_bound := h.V_bound
  Y_spec := mesa_spec zero_lt_one
  Y_mass := h.Y_mass
  Y_cap := h.Y_cap
  V_cap := h.V_cap
  W_mass
    | .head => h.pad_mass head
    | .tail => h.pad_mass tail
    | .exit => by simpa [excess,one_add_one_eq_two] using h.q_mass
  head_spec := h.pad_spec head
  tail_spec := h.pad_spec tail
  exit_spec := q_spec
  head_hi := h.pad_hi head
  tail_hi := h.pad_hi tail
  probe_head := h.probe_head
  probe_tail := h.probe_tail
  end_tail := h.end_tail
  entrance := h.entrance
  exit_rev := h.exit_rev
  exit := h.exit

end Large

/-! ### Controls -/

section

variable {I : Type*} {t : I → ℝ} (ht : ∀ i, Large (t i))
include ht

lemma basicHeight : ExpLin t (fun i => U (t i)) := by
  refine (ExpLin.const t (4*b₀/3)).of_le' fun i => ?_
  rw [abs_of_pos (ht i).unit, ← (ht i).scale]
  exact le_mul_of_one_le_left (ht i).unit.le (by linarith only [(ht i).big])

lemma mesa_control {c a b : I → ℝ} (hc : ExpLin t c) (ha : Lin t a) (hb : Lin t b)
    {d : ℝ} (hd : 0 < d) :
    Window.Control t (fun i => mesa (t i) (c i) (a i) (b i) d) :=
  (Window.Control.plateau ha hb (Lin.const _ d) (fun _ => hd) (.const ..)).smul
    (((basicHeight ht).mul hc).max (ExpLin.const t 0))

lemma basicBoost (j : Arm) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 201) :
    ExpLin t (fun i => j.boost (t i) v) := by
  refine (ExpLin.const t j.limit).of_le' fun i => ?_
  rw [abs_of_nonneg (j.boost_nonneg hv.1)]
  exact (ht i).boost_limit j hv.2

lemma inv_control : Lin t (fun i => (t i)⁻¹) :=
  (Lin.const t 1).of_le' (fun i => (abs_of_pos (ht i).inv_pos).trans_le (ht i).inv_le)

lemma thin_control (j : Arm) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 201)
    {a b : I → ℝ} (ha : Lin t a) (hb : Lin t b) :
    Window.Control t (fun i => mesa (t i) (j.boost (t i) v) (a i) (b i) (t i)⁻¹) :=
  (Window.Control.plateau ha hb (inv_control ht) (fun i => (ht i).inv_pos)
    ((Lin.refl t).expLin.congr fun _ => (inv_inv _).symm)).smul
    (((basicHeight ht).mul (basicBoost ht j hv)).max (ExpLin.const t 0))

omit ht in
lemma scale_control {w : I → Window} {m : I → ℝ} (hw : Window.Control t w) :
    Window.Control t (fun i => (w i).scaleDown (m i)) := by
  refine hw.smul ((ExpLin.const t 1).of_le' (fun i => ?_))
  rw [abs_of_nonneg (NNReal.coe_nonneg _)]
  simp

lemma pad_control (j : Arm) :
    Window.Control t (fun i => j.pad (t i)) :=
  scale_control <| thin_control ht j (by constructor <;> norm_num)
    (((Lin.refl t).const_mul j.l).add (inv_control ht))
    (((Lin.refl t).const_mul j.r).sub (inv_control ht))

lemma bin_control (j : Arm) {a b : I → ℝ} (ha : Lin t a) (hb : Lin t b) :
    Window.Control t (fun i => j.bin (t i) (a i) (b i)) :=
  thin_control ht j (by constructor <;> norm_num)
    ((ha.add ((Lin.refl t).const_mul j.l)).sub (inv_control ht))
    ((hb.add ((Lin.refl t).const_mul j.r)).add (inv_control ht))

lemma Y_control :
    Window.Control t (fun i => Y (t i)) :=
  mesa_control ht (.const ..) ((Lin.refl t).const_mul _) ((Lin.refl t).const_mul _) zero_lt_one

lemma q_control :
    Window.Control t (fun i => q (t i)) :=
  scale_control <| mesa_control ht (((Lin.refl t).const_mul 10).expLin)
    (((Lin.refl t).const_mul (-2)).add (.const ..))
    (((Lin.refl t).const_mul (-2)).add (.const ..)) (by norm_num)

lemma V_control :
    Window.Control t (fun i => V (ht i)) := by
  have f : Window.LocalSmooth t (fun i => vPeak (t i)) :=
    (Window.LocalSmooth.const (basicHeight ht)).mul
      ((Window.LocalSmooth.const (.const ..)).add ((Window.LocalSmooth.const (.const ..)).mul
        (((Window.LocalSmooth.exp (-1)).translate (((Lin.refl t).const_mul 2).neg)).congr
          fun i x => congrArg exp (by ring))))
  exact (Window.Control.plateau
    (((Lin.refl t).const_mul 2).sub (Lin.const t 2))
    (((Lin.refl t).const_mul 5).add (Lin.const t 1))
    (Lin.const t 1) (fun _ => zero_lt_one) (.const ..)).times f (fun i x => mul_comm ..)

end

end BSD.P5.Long.Fabricate

namespace BSD.P5.Long
open Fabricate

public def curve : Curve where
  threshold := 1000000000
  large := by norm_num
  profile _ := Large.profile
  ctl_head := pad_control (fun t => t.property) .head
  ctl_tail := pad_control (fun t => t.property) .tail
  ctl_exit := q_control fun t => t.property
  ctl_V := V_control fun t => t.property
  ctl_Y := Y_control fun t => t.property
  ctl_headBin _ g := bin_control g .head
  ctl_tailBin _ g := bin_control g .tail

end BSD.P5.Long

end OAI.NumberTheory.BirchSwinnertonDyer
