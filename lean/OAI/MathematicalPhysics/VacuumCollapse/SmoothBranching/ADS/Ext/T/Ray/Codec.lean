module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Orbit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Spectral decoder: resonance and alignment filter

Masking the recovered spectrum and supplying the matching integral.
A nonzero charged mode allowed *after* this projection selects a line of
modes: although the selected line can vary, there's only ever one line at
a point (by separation and the frequency cutoffs).

Squared integral in the resonant zone is the squared distance from the
action triple to that line (in coordinates along the line, hence simply
the sum of the squares of two action differences). A weighted denominator
trick smooths the switch to axial momentum outside.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section
open ZoomCalc Set Ultra

/-- Box for Fourier synthesis. -/
structure BoxOK {F : Type} [Field F] [LinearOrder F] (t : F) (box : Triple F) : Prop where
  charge : t⁻¹ ≤ box 0 ∧ box 0 ≤ (t^2)⁻¹
  offset : t⁻¹ ≤ box 1 ∧ box 1 ≤ (t^2)⁻¹
  radial : (t^500)⁻¹ ≤ box 2 ∧ box 2 ≤ (t^501)⁻¹

/-! ### Numeric scale arithmetic -/

section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

namespace Rig.Bounds
variable {s : Rig F} (h : s.Bounds)

/-- Numerical upper bound by an integer power. -/
def Caps (_h : s.Bounds) (a : ℤ) (x : F) := |x| ≤ s.t^a

variable {x y : F} {a b : ℤ}
include h

theorem pow_pos' (a : ℤ) : 0 < s.t^a := zpow_pos h.t_pos _

theorem pow_le' (r : a ≤ b) : s.t^b ≤ s.t^a :=
  zpow_le_zpow_right_of_le_one₀ h.t_pos h.tiny.le r

theorem pow_lt' (r : a < b) : s.t^b < s.t^a :=
  zpow_lt_zpow_right_of_lt_one₀ h.t_pos h.tiny r

theorem cPow (a : ℤ) : h.Caps a (s.t^a) := (abs_of_pos (h.pow_pos' _)).le
theorem cN (a : ℕ) : h.Caps a (s.t^a) := by simpa using h.cPow a
theorem cT : h.Caps 1 s.t := by simpa using h.cPow 1
theorem cOne : h.Caps 0 1 := by simpa using h.cPow 0
theorem cZero (a) : h.Caps a 0 := by rw [Caps,abs_zero]; exact (h.pow_pos' _).le
theorem cSmall (r : |x| ≤ 1000) : h.Caps (-1) x := by
  rw [Caps,zpow_neg,zpow_one]
  exact r.trans ((le_inv_comm₀ (by norm_num) h.t_pos).mpr (by simpa using h.small))
theorem cTwo : h.Caps (-1) 2 := h.cSmall (by norm_num)

omit [IsStrictOrderedRing F] in
theorem caps (a) (r : |x| ≤ s.t^a) : h.Caps a x := r

variable {h}

namespace Caps

theorem mono (u : h.Caps a x) (b) (l : b ≤ a := by decide) : h.Caps b x :=
  le_trans u (h.pow_le' l)

theorem lt (u : h.Caps a x) (b) (l : b < a := by decide) : |x| < s.t^b :=
  lt_of_le_of_lt u (h.pow_lt' l)

omit [IsStrictOrderedRing F] in
theorem le (u : h.Caps a x) : x ≤ s.t^a := (le_abs_self _).trans u

omit [IsStrictOrderedRing F] in
theorem of_le (u : h.Caps a x) (q : |y| ≤ |x|) : h.Caps a y := q.trans u

theorem abs (u : h.Caps a x) : h.Caps a |x| := u.of_le (abs_abs _).le

omit [IsStrictOrderedRing F] in
theorem neg (u : h.Caps a x) : h.Caps a (-x) := u.of_le (abs_neg _).le

theorem mul (u : h.Caps a x) (v : h.Caps b y) : h.Caps (a+b) (x*y) := by
  rw [Caps,abs_mul,zpow_add₀ h.t_pos.ne']
  exact mul_le_mul u v (abs_nonneg _) (h.pow_pos' _).le

theorem div (u : h.Caps a x) (b) (v : s.t^b ≤ |y|) : h.Caps (a-b) (x/y) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  apply u.mul
  rw [Caps,abs_inv,zpow_neg]
  exact inv_anti₀ (h.pow_pos' _) v

theorem sq (u : h.Caps a x) : h.Caps (a+a) (x^2) := by rw [pow_two]; exact u.mul u

theorem add (u : h.Caps a x) (v : h.Caps b y) :
    h.Caps (-1 + min a b) (x+y) := by
  apply (h.cTwo.mul (h.cPow _)).of_le
  apply (abs_add_le ..).trans
  apply le_trans _ (le_abs_self _)
  rw [two_mul]
  exact add_le_add (u.mono _ (min_le_left ..)) (v.mono _ (min_le_right ..))

theorem sub (u : h.Caps a x) (v : h.Caps b y) :
    h.Caps (-1 + min a b) (x-y) := by rw [sub_eq_add_neg]; exact u.add v.neg

theorem root (u : h.Caps a (x^2)) (b) (r : b+b ≤ a := by decide) : h.Caps b x := by
  refine abs_le_of_sq_le_sq ?_ (h.pow_pos' _).le
  rw [pow_two (s.t^b), ← zpow_add₀ h.t_pos.ne']
  exact (u.mono _ r).le

end Caps
end Rig.Bounds
end

attribute [local simp] zpow_ofNat
variable [Zoom]

namespace Cipher

/-! ### Decoder -/

open ZoomCalc.K.smoothTransition
local notation "st" => K.smoothTransition

/-- Regularized denominator for nonnegative values. -/
def reserve (x : K) := x + st (2 - 8*x)

def inverse (x : K) := x / reserve (x^2)

def charge (n : C) := st (n 0^2)

def center (n : C) :=
  st (1 - ((n 0)^2 + (n 1)^2 + (n 2)^2))

def μ (box : C) := gridBoxZ (-box) box

variable (s : Rig K) (g : Sheet) (box : C)

def size (z : E) :=
  ((j z - 1)/s.t^90)^2 + sqSize (g.rotor.point s z)

def gap (z : E) (n : C) : K :=
  (j z - s.freq n 1 * inverse (n 0))^2 +
    (g.rotor.I s z / P z - n 2 * inverse (n 0))^2

def rim (z : E) :=
  st (2 - s.t^9 * size s g z)

def note (z : E) (n : C) :=
  charge n * st (2 - s.t^7 * size s g z) *
  st (2 - (g.beat s n z / s.t^998)^2) *
  st (gap s g z n / s.t^4001 - 1)

def count (z : E) := ∫ᶻ n, note s g z n ∂μ box

def total (z : E) := ∫ᶻ n, note s g z n * gap s g z n ∂μ box

def mask (z : E) (n : C) :=
  center n + st (4*count s g box z - 3) * note s g z n

def mix (m G : K) :=
  1 - st (4*m - 1) + st (4*m - 1) * (G / reserve m)

def pitch (z : E) := mix (count s g box z) (total s g box z)

def bell : Bell where
  box := box
  rim := rim s g
  mask := mask s g box
  gain z := (pitch s g box z).sqrt

/-! ### Bounds -/

theorem reserve_lb {x} (h : 0 ≤ x) : (1/8 : K) ≤ reserve x := by
  rw [reserve]
  rcases le_total x (1/8) with l|l
  · rw [one_of_one_le (by linarith)]
    linarith
  · exact l.trans (le_add_of_nonneg_right (nonneg _))

theorem reserve_eq {x} (h : 1/4 ≤ x) : reserve x = x := by
  rw [reserve,zero_of_nonpos (by linarith),add_zero]

theorem isolated {x} (k : IntK x) (n : x ≠ 0) : (1 : K) ≤ |x| := by
  rcases n.lt_or_gt with l | l
  · exact le_trans (by linarith [k.add_one_le .zero l]) (neg_le_abs x)
  · simpa using ((IntK.zero.add_one_le k l).trans (le_abs_self x))

theorem square_lb {x} (k : IntK x) (n : x ≠ 0) : (1 : K) ≤ x^2 := by
  simpa using pow_le_pow_left₀ (by norm_num) (isolated k n) 2

theorem inverse_int {x} (k : IntK x) : inverse x = x⁻¹ := by
  by_cases n : x = 0
  · simp [inverse,n]
  rw [inverse,reserve_eq ((by norm_num : (1/4 : K) ≤ 1).trans (square_lb k n))]
  field_simp

variable {s : Rig K} {g : Sheet} {box : C} {n : C} {z : E}

theorem mode_int (a : CartInt n) (i) : IntK (n i) :=
  cartInt_k.mp (cartInt_pi.mp a i)

theorem center_zero (a : CartInt n) (q : n ≠ 0) : center n = 0 := by
  obtain ⟨i,h⟩ : ∃ i, n i ≠ 0 := by
    by_contra! e; exact q (funext e)
  have r := square_lb (mode_int a i) h
  apply zero_of_nonpos
  have j : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> simp
  rcases j with rfl|rfl|rfl <;> linarith [sq_nonneg (n 0),sq_nonneg (n 1),sq_nonneg (n 2)]

theorem gap_eq (a : CartInt n) : gap s g z n = g.gap s n z := by
  rw [gap,inverse_int (mode_int a 0),← div_eq_mul_inv,← div_eq_mul_inv]
  rfl

theorem note_nonneg : 0 ≤ note s g z n :=
  mul_nonneg (mul_nonneg (mul_nonneg (nonneg _) (nonneg _)) (nonneg _)) (nonneg _)

theorem size_nonneg : 0 ≤ size s g z :=
  add_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem size_mem (h : s.Bounds) {r} (m : size s g z ≤ r^2) :
    g.rotor.onDisk s r z := by
  unfold size at m
  refine ⟨?_, (le_add_of_nonneg_left (sq_nonneg _)).trans m⟩
  rw [mul_comm,← div_le_iff₀ (pow_pos (pow_pos h.t_pos _) _),← div_pow]
  exact (le_add_of_nonneg_right (show 0 ≤ sqSize (g.rotor.point s z) from
    add_nonneg (sq_nonneg _) (sq_nonneg _))).trans m

/-- Activated resonances are in the core where the full wheel projection
is used (and there already we know the gap is positive). -/
structure Active (h : s.Bounds) (g : Sheet) (z : E) (n : C) : Prop where
  int : CartInt n
  rim : rim s g z = 1
  charged : n 0 ≠ 0
  charge : h.Caps (-2) (n 0)
  offset : h.Caps (-2) (n 1)
  beat : h.Caps 997 (g.beat s n z)
  clear : s.t^4001 ≤ g.gap s n z

theorem st_input {x : K} (h : st x ≠ 0) : 0 < x :=
  lt_of_not_ge (mt zero_of_nonpos h)

theorem size_bound (h : s.Bounds) (d : ℤ)
    (u : st (2 - s.t^d * size s g z) ≠ 0) :
    h.Caps (-1-d) (size s g z) := by
  apply (h.cTwo.div d (le_abs_self _)).of_le
  rw [abs_of_nonneg size_nonneg]
  refine le_trans ?_ (le_abs_self _)
  rw [le_div_iff₀ (h.pow_pos' _),mul_comm]
  exact (sub_pos.mp (st_input u)).le

theorem rim_active (h : s.Bounds) (u : rim s g z ≠ 0) :
    g.rotor.onDisk s ((s.t^6)⁻¹) z := by
  apply size_mem h
  rw [inv_pow,← pow_mul]
  have r := size_bound (z := z) (g := g) h 9 (by simpa [rim] using u)
  simpa using (r.mono (-12)).le

theorem active (h : s.Bounds) (b : BoxOK s.t box)
    (m : n ∈ (μ box).set) (u : note s g z n ≠ 0) :
    Active h g z n := by
  have a := (mem_gridBoxZ_set.mp m).1
  have c i : |n i| ≤ box i := abs_le.mpr
    (mem_gridBoxZ_set_k.mp (mem_gridBoxZ_set_pi.mp m i)).2
  rw [note,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at u
  obtain ⟨⟨⟨ch,sz⟩,bt⟩,gp⟩ := u
  refine ⟨a,?_,?_,(c _).trans (by simpa using b.charge.2),
    (c _).trans (by simpa using b.offset.2),?_,?_⟩
  · apply one_of_one_le
    rw [le_sub_comm,show (2 : K)-1 = 1 from by norm_num,← zpow_zero s.t]
    have r := size_bound (z := z) (g := g) h 7 (by simpa using sz)
    exact ((h.cN 9).mul r |>.mono 0).le
  · intro n
    simp [charge,n] at ch
  · have k : h.Caps (-1) ((g.beat s n z / s.t^998)^2) :=
      h.cTwo.of_le (by rw [abs_of_nonneg (sq_nonneg _)]
                       exact (sub_pos.mp (st_input bt)).le.trans (le_abs_self _))
    have r := (k.root (-1)).mul (h.cN 998)
    rwa [div_mul_cancel₀ _ (pow_pos h.t_pos _).ne'] at r
  · rw [← gap_eq a]
    exact (one_le_div₀ (pow_pos h.t_pos _)).mp (sub_pos.mp (st_input gp)).le

theorem size_small (h : s.Bounds) (d : g.rotor.onDisk s ((s.t^3)⁻¹) z) :
    h.Caps (-7) (size s g z) := by
  rw [Rig.Bounds.Caps,abs_of_nonneg size_nonneg,size]
  have k : ((j z - 1)/s.t^90)^2 ≤ (s.t^3)⁻¹^2 := by
    rw [div_pow,div_le_iff₀ (pow_pos (pow_pos h.t_pos _) _),mul_comm]
    exact d.1
  have v : h.Caps (-3) ((s.t^3)⁻¹) := by simpa using h.cPow (-3)
  exact (add_le_add k d.2).trans (v.sq.add v.sq).le

theorem note_capture (h : s.Bounds) (d : g.rotor.onDisk s ((s.t^3)⁻¹) z)
    (a : CartInt n) (r : g.Resonance s n z) : note s g z n = 1 := by
  have p {x : K} (u : h.Caps 0 x) : st (2-x) = 1 := by
    apply one_of_one_le
    have l : x ≤ 1 := by simpa using u.le
    linarith
  have k : h.Caps 999 (g.beat s n z) := h.caps _ (by simpa using r.near)
  have q := k.div 998 (y := s.t^998) (by rw [zpow_ofNat]; exact le_abs_self _)
  have v : 2 ≤ g.gap s n z / s.t^4001 := by
    rw [le_div_iff₀ (pow_pos h.t_pos _)]
    apply le_trans _ r.clear
    simpa using (h.cTwo.mul (h.cN 4001) |>.mono 4000).le
  rw [note,charge, one_of_one_le (square_lb (mode_int a 0) r.charged),
    p ((h.cN 7).mul (size_small h d)),p (q.sq.mono 0), gap_eq a,
    one_of_one_le ((le_sub_iff_add_le).mpr ((by norm_num : (1 : K)+1 ≤ 2).trans v))]
  simp

/-! ### Resonance separation -/

structure Play (h : s.Bounds) (ω : C) : Prop where
  lower : s.t^(2:ℤ) ≤ ω 1
  upper : h.Caps (-2) (ω 1)
  radial : s.t^(221:ℤ) ≤ ω 2

theorem Active.line {h : s.Bounds} {m}
    (a : Active h g z n) (b : Active h g z m) (p : Play h (g.omega s z)) :
    s.freq m 1 / m 0 = s.freq n 1 / n 0 ∧ m 2 / m 0 = n 2 / n 0 := by
  let d i := n 0*m i - m 0*n i
  have small i {c} (x : h.Caps c (d i)) (l : 0 < c) : d i = 0 := by
    by_contra ne
    have k : IntK (d i) := ((mode_int a.int 0).mul (mode_int b.int i)).sub
      ((mode_int b.int 0).mul (mode_int a.int i))
    exact not_lt_of_ge (isolated k ne) (by simpa using x.lt 0 l)
  let w := g.omega s z
  let e := n 0*g.beat s m z - m 0*g.beat s n z
  have split : d 1*w 1/s.L + d 2*w 2 = e := by
    simp only [w,d,e,Sheet.beat,dotProduct,Fin.sum_univ_three,Rig.freq,triple_0,triple_1,triple_2]
    ring
  have w1 : 0 < w 1 := (h.pow_pos' _).trans_le p.lower
  have w2 : 0 < w 2 := (h.pow_pos' _).trans_le p.radial
  have residual : h.Caps 994 e := (a.charge.mul b.beat).sub (b.charge.mul a.beat)
  have radial : d 2 = 0 := by
    have eq : d 2 = (e - d 1*w 1/s.L) / w 2 :=
      (eq_div_iff w2.ne').mpr (by rw [← split]; ring)
    have x : h.Caps (-5) (d 1) := (a.charge.mul b.offset).sub (b.charge.mul a.offset)
    apply small 2 (c := 70) _ (by decide)
    rw [eq]
    exact (residual.sub ((x.mul p.upper).div (-299) (by simpa using h.L.1))).div 221
      (p.radial.trans (le_abs_self _))
  have angle : d 1 = 0 := by
    rw [radial,zero_mul,add_zero,div_eq_iff h.L_ne] at split
    have eq := (eq_div_iff w1.ne').mpr split
    apply small 1 (c := 691) _ (by decide)
    rw [eq]
    exact (residual.mul (h.caps (-301) (by simpa using h.L.2))).div 2
      (p.lower.trans (le_abs_self _))
  unfold d at radial angle
  rw [div_eq_div_iff b.charged a.charged,div_eq_div_iff b.charged a.charged]
  simp only [Rig.freq,triple_1]
  constructor
  · linear_combination angle / s.L
  · linear_combination radial

/-! ### Pointwise filter facts -/

theorem count_witness (q : count s g box z ≠ 0) :
    ∃ n ∈ (μ box).set, note s g z n ≠ 0 := by
  by_contra! e
  apply q
  rw [count,integralZ_congr e]
  simp

theorem mem_box (b : BoxOK s.t box) (a : CartInt n)
    (c : |n 0| ≤ s.t⁻¹) (d : |n 1| ≤ s.t⁻¹) (r : |n 2| ≤ (s.t^500)⁻¹) :
    n ∈ (μ box).set := by
  apply mem_gridBoxZ_set_pi.mpr
  intro i
  refine mem_gridBoxZ_set_k.mpr ⟨mode_int a i, abs_le.mp ?_⟩
  fin_cases i
  · exact c.trans b.charge.1
  · exact d.trans b.offset.1
  · exact r.trans b.radial.1

theorem zero_mem (h : s.Bounds) (b : BoxOK s.t box) :
    0 ∈ (μ box).set := by
  have p := h.t_pos
  apply mem_box b .zero <;> simp only [Pi.zero_apply,abs_zero] <;> positivity

theorem pitch_idle (l : count s g box z ≤ 1/4) :
    pitch s g box z = 1 := by
  rw [pitch,mix,zero_of_nonpos (by linarith)]
  ring

theorem gap_average {h : s.Bounds} (b : BoxOK s.t box)
    (p : Play h (g.omega s z)) (a : Active h g z n)
    (l : 1/4 ≤ count s g box z) :
    total s g box z / reserve (count s g box z) = g.gap s n z := by
  have q : 0 < count s g box z := (by norm_num : (0:K) < 1/4).trans_le l
  rw [reserve_eq l,div_eq_iff q.ne',mul_comm,count,total,← integralZ_mul_const]
  apply integralZ_congr
  intro m k
  dsimp only
  by_cases u : note s g z m = 0
  · rw [u,zero_mul,zero_mul]
  have v := active h b k u
  obtain ⟨α,β⟩ := a.line v p
  rw [gap_eq v.int,Sheet.gap,Sheet.gap,α,β]

theorem mix_lb {m G x : K} (l : x ≤ 1) (u : x ≤ G / reserve m) :
    x ≤ mix m G := by
  set y := st (4*m - 1)
  have p : 0 ≤ 1-y := sub_nonneg.mpr (le_one _)
  calc
    x = (1-y)*x + y*x := by ring
    _ ≤ (1-y) + y*(G/reserve m) :=
      add_le_add (mul_le_of_le_one_right p l)
        (mul_le_mul_of_nonneg_left u (nonneg _))

theorem pitch_lb {h : s.Bounds} (b : BoxOK s.t box) (p : Play h (g.omega s z)) :
    s.t^4001 ≤ pitch s g box z := by
  have l : s.t^4001 ≤ 1 := pow_le_one₀ h.t_pos.le h.tiny.le
  rcases le_total (count s g box z) (1/4) with k | k
  · rwa [pitch_idle k]
  · obtain ⟨n,m,u⟩ := count_witness ((by norm_num : (0 : K) < 1/4).trans_le k).ne'
    have a := active h b m u
    apply mix_lb l
    rw [gap_average b p a k]
    exact a.clear

theorem pitch_gap {h : s.Bounds} (b : BoxOK s.t box)
    (p : Play h (g.omega s z)) (a : Active h g z n)
    (l : 1/2 ≤ count s g box z) :
    pitch s g box z = g.gap s n z := by
  rw [pitch,mix,one_of_one_le (by linarith),gap_average b p a (by linarith)]
  ring

theorem gain_lb {h : s.Bounds} (b : BoxOK s.t box) (p : Play h (g.omega s z)) :
    s.t^4001 ≤ (bell s g box).gain z := by
  have l : s.t^4001 ≤ 1 := pow_le_one₀ h.t_pos.le h.tiny.le
  have u := pitch_lb b p
  have k : 0 < s.t^4001 := pow_pos h.t_pos _
  change _ ≤ (pitch ..).sqrt
  refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
  rw [K.sq_sqrt (k.le.trans u)]
  rw [sq]
  exact (mul_le_of_le_one_right k.le l).trans u

theorem masked {h : s.Bounds} (b : BoxOK s.t box)
    (k : n ∈ (μ box).set) (u : (bell s g box).mask z n ≠ 0) (r : n ≠ 0) :
    note s g z n ≠ 0 ∧ Active h g z n ∧ 3/4 < count s g box z := by
  change mask .. ≠ 0 at u
  rw [mask,center_zero (mem_gridBoxZ_set.mp k).1 r,zero_add,mul_ne_zero_iff] at u
  exact ⟨u.2, active h b k u.2,by linarith [st_input u.1]⟩

theorem note_le [IntegrationTheory] (l : Lifts (note s g z)) (k : n ∈ (μ box).set) :
    note s g z n ≤ count s g box z :=
  le_gridBoxZ (l.mono (subset_univ _)) (fun _ _ => note_nonneg) k

theorem count_nonneg [IntegrationTheory] (h : s.Bounds) (b : BoxOK s.t box)
    (l : Lifts (note s g z)) :
    0 ≤ count s g box z :=
  note_nonneg.trans (note_le l (zero_mem h b))

/-! ### Ringing -/

theorem captures [IntegrationTheory] (h : s.Bounds) (b : BoxOK s.t box)
    (l : ∀ z, 0 < P z → Lifts (note s g z)) :
    (bell s g box).Captures s g where
  core _ _ := rim_active h
  outside := by
    intro z _ u d
    apply u
    apply one_of_one_le
    have q := (h.cN 9).mul (size_small h d)
    have v : s.t^9 * size s g z ≤ 1 := by simpa using (q.mono 0).le
    linarith
  zero _ _ := ⟨zero_mem h b,by simp [bell,mask,center,note,charge]⟩
  charged := by
    intro z n p d a r
    have k := mem_box b a r.charge r.offset r.radial
    refine ⟨k,?_⟩
    have v := note_capture h d a r
    have q := note_le (l _ p) k
    rw [v] at q
    change mask .. = 1
    have m : n ≠ 0 := by rintro rfl; exact r.charged rfl
    rw [mask,center_zero a m,v,one_of_one_le (by linarith),mul_one,zero_add]

theorem near_lt [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f g : A → K} {x}
    (F : HolAt f x) (G : HolAt g x) (l : f x < g x) :
    ∀ᶠ y in nhdsZ x, f y < g y := by
  obtain ⟨p,r⟩ := exists_low (sub_pos.mpr l).ne'
  filter_upwards [(G.sub F).contAtZ.tendsto.eventually (eventually_high_nhdsZ p)] with y e
  have v := e.abs_lt r
  rw [abs_of_pos (sub_pos.mpr l)] at v
  linarith [(abs_lt.mp v).1]

theorem near_P [ArcTheory] (p : 0 < P z) : ∀ᶠ y in nhdsZ z, 0 < P y :=
  near_lt (.const 0) (.apply HolAt.id.snd 0) p

theorem pitch_line_sq {n} (p : 0 < P z)
    (e : pitch s g box z = g.gap s n z) :
    (J z - s.freq n 1/n 0 * P z)^2 + (g.rotor.I s z - n 2/n 0 * P z)^2 =
      (bell s g box).Y z^2 := by
  change _ = ((pitch ..).sqrt * P z)^2
  rw [e,mul_pow,K.sq_sqrt (by unfold Sheet.gap; positivity),Sheet.gap,j]
  generalize s.freq n 1/n 0 = α
  generalize n 2/n 0 = β
  field_simp

variable [IntegrationTheory]

theorem same {w e} (A : g.rotor.Action s e w) (l : Lifts g.tempo)
    {y} (pz : 0 < P z) (py : 0 < P y) (t : g.rotor.Same s z y) :
    rim s g y = rim s g z ∧
    mask s g box y = mask s g box z ∧
    pitch s g box y = pitch s g box z := by
  have sq : size s g y = size s g z := by rw [size,size,t.ratio,t.sq]
  have ω : g.omega s y = g.omega s z := by
    obtain ⟨θ,d⟩ := t.rot
    funext i
    rw [Sheet.omega,Sheet.omega,t.ratio,d]
    exact mean_spin ((l.comp (.pair (.const _) .id) (mapsTo_univ _ _)).apply i) _ _
  have v : gap s g y = gap s g z := by
    funext n
    rw [gap,gap,Rotor.I,Rotor.I,t.moment A,t.ratio,mul_assoc (P y),mul_assoc (P z),
      mul_div_cancel_left₀ _ py.ne',mul_div_cancel_left₀ _ pz.ne']
  have u : note s g y = note s g z := by
    funext n
    rw [note,note,Sheet.beat,Sheet.beat,sq,ω,v]
  refine ⟨by rw [rim,rim,sq],?_,?_⟩
  · funext n; simp only [mask,count,u]
  · simp only [pitch,count,total,u,v]

theorem rings [ArcTheory] {w e} (h : s.Bounds) (b : BoxOK s.t box)
    (A : g.rotor.Action s e w) (l : Lifts g.tempo)
    (play : ∀ z, Play h (g.omega s z))
    (nHol : ∀ n z, 0 < P z → HolAt (fun y => note s g y n) z)
    (cHol : ∀ z, 0 < P z → HolAt (count s g box) z) :
    (bell s g box).Rings s g where
  same _ _ p q t := by
    obtain ⟨u,v,r⟩ := same (box := box) A l p q t
    exact ⟨u,v,congrArg K.sqrt r⟩
  positive _ _ := (pow_pos h.t_pos _).trans_le (gain_lb b (play _))
  outside := by
    intro z p off
    constructor
    · intro n k u
      by_contra ne
      exact off (masked (h := h) b k u ne).2.1.rim
    have v : count s g box z = 0 := by
      by_contra ne
      obtain ⟨n,k,u⟩ := count_witness ne
      exact off (active h b k u).rim
    filter_upwards [near_lt (cHol z p) (.const (1/4)) (by rw [v]; norm_num)] with y d
    change (pitch ..).sqrt = 1
    rw [pitch_idle d.le,K.sqrt_one]
  core := by
    intro z p _
    apply or_iff_not_imp_left.mpr
    intro ns
    unfold Bell.Silent at ns
    push Not at ns
    obtain ⟨n,k,u,ne⟩ := ns
    obtain ⟨v,a,r⟩ := masked (h := h) b k u ne
    refine ⟨s.freq n 1/n 0,n 2/n 0,?_,?_⟩
    · intro m k' u'
      by_cases em : m = 0
      · simp [em,Rig.freq]
      have a' := (masked (h := h) b k' u' em).2.1
      obtain ⟨α,β⟩ := a.line a' (play z)
      simp [← α,← β,mul_div_cancel₀ _ a'.charged]
    · filter_upwards [near_lt (.const 0) (nHol n z p) (lt_of_le_of_ne note_nonneg v.symm),
        near_lt (.const (1/2)) (cHol z p) ((by norm_num : (1/2:K) < 3/4).trans r),
        near_P p] with y v r p
      exact pitch_line_sq p (pitch_gap b (play y) (active h b k v.ne') r.le)

omit [IntegrationTheory] in
theorem table_disk (h : s.Bounds) {w}
    (A : g.rotor.Action s ((s.t^20)⁻¹) w)
    (d : g.rotor.onDisk s ((s.t^6)⁻¹) z) :
    s.Table 1 z := by
  have j0 : h.Caps 84 (j z - 1) := by
    have b : h.Caps (-6) ((s.t^6)⁻¹) := by simpa using h.cPow (-6)
    exact (((h.cN 90).sq.mul b.sq).of_le (by rw [abs_of_nonneg (sq_nonneg _)]
                                             exact d.1.trans (le_abs_self _))).root 84
  have j1 : h.Caps (-1) (j z) := by simpa using j0.add h.cOne
  let v := g.rotor.point s z
  have r (x : K) (l : x^2 ≤ sqSize v) : h.Caps (-6) x := by
    apply h.caps
    simpa only [zpow_neg,zpow_ofNat] using
      abs_le_of_sq_le_sq (l.trans d.2) (inv_pos.mpr (pow_pos h.t_pos _)).le
  have f := r v.1 (le_add_of_nonneg_right (sq_nonneg _))
  have k : h.Caps (-6) (s.k z) := r v.2 (le_add_of_nonneg_left (sq_nonneg _))
  have e : h.Caps (-20) ((s.t^20)⁻¹) := by simpa using h.cPow (-20)
  have x : h.Caps (-27) (pos z) := by
    rw [← A.XY (j z) (pos z)]
    exact (e.add (e.mul f.abs)).of_le ((A.X_le _ v.1).trans (le_abs_self _))
  have u {x} (v : h.Caps (-1) x) : |x| ≤ 1*s.edge := by
    apply le_trans v
    simpa using h.edge
  exact ⟨(show |s.t^60 * pos z| ≤ s.t^(0:ℤ) from ((h.cN 60).mul x).mono 0).trans (by simp),
    u j1,u (((h.cN 100).mul k).mono (-1))⟩

omit [IntegrationTheory] in
theorem play_mk (h : s.Bounds) {ω : C} (l : s.t^2 ≤ ω 1)
    (u : ω 1 ≤ (s.t^2)⁻¹) (r : s.t^221 ≤ ω 2) : Play h ω :=
  ⟨by simpa, h.caps _ (by rwa [abs_of_nonneg ((pow_pos h.t_pos _).le.trans l),
    zpow_neg,zpow_ofNat]), by simpa⟩

theorem play_omega [GenericTheory] {h : s.Bounds} (l : Lifts g.tempo)
    (p : ∀ x, Play h (g.tempo x)) (z) :
    Play h (g.omega s z) := by
  let f (i : Fin 3) (a : K) := g.tempo (j z,spin (circle*a) (g.rotor.point s z)) i
  have v i : Lifts (f i) := by
    unfold f spin
    have a : Lifts (fun a : K => circle*a) := (LiftsOn.const _).mul .id
    exact (l.comp ((LiftsOn.const _).pair
      (((a.cos.mul (.const _)).add (a.sin.mul (.const _))).pair
        ((a.sin.mul (.const _)).neg.add (a.cos.mul (.const _)))))
      (mapsTo_univ ..)).apply i
  obtain ⟨lo,up⟩ := unit_bounds (v 1) (fun _ => ⟨(p _).lower,(p _).upper.le⟩)
  have q : IntegrableZ (f 2) unitZ := ((v 2).mono (subset_univ _)).integrableZ
  have r := integralZ_mono (LiftsOn.const _).integrableZ q (fun _ _ => (p _).radial)
  rw [integralZ_const,unitZ_mass,one_smul] at r
  refine ⟨lo,h.caps _ ?_,r⟩
  have pos : 0 < g.omega s z 1 := (h.pow_pos' _).trans_le lo
  rw [abs_of_pos pos]
  exact up

end Cipher

namespace Bell.Rings
variable {d : Bell} {s : Rig K} {g : Sheet}

theorem H_auto (h : d.Rings s g) (st : Autonomous g.target) :
    Autonomous (d.H s g) := by
  intro z p t
  have u := h.same (y := move t 0 0 z) p p (g.rotor.same_move ..)
  have w a : g.target (g.rotor.wheel s a (move t 0 0 z)) =
      1 * g.target (g.rotor.wheel s a z) := by
    rw [Rotor.wheel_move,one_mul]
    exact st (by exact p) _
  have v x : g.target (move 0 x 0 (move t 0 0 z)) =
      1 * g.target (move 0 x 0 z) := by
    rw [move_comm,one_mul]; exact st (by exact p) _
  rw [H,H,u.1,project_scale w u.2.1,axial_scale v,one_mul,one_mul]

end Bell.Rings

/-- A box prescription robust to reading from the reals. -/
theorem box_round {s : Rig K} (h : s.Bounds) {u v : K}
    (lo : (s.t^1)⁻¹ ≤ u) (hi : u ≤ (s.t^1)⁻¹ + 1)
    (lr : (s.t^500)⁻¹ ≤ v) (hr : v ≤ (s.t^500)⁻¹ + 1) :
    BoxOK s.t (triple u u v) := by
  have l : s.t⁻¹ ≤ u ∧ u ≤ (s.t^2)⁻¹ :=
    ⟨by simpa using lo,hi.trans (by simpa using ((h.cPow (-1)).add h.cOne |>.mono (-2)).le)⟩
  exact ⟨l,l,lr,hr.trans (by simpa using ((h.cPow (-500)).add h.cOne |>.mono (-501)).le)⟩

end

/-!
# Spectral decoder: costs and rendering

Here we also assemble the cylinder conclusions in the "final" (reduced)
coordinates. Essentially, the recalled payload produces via the bell
a new payload and its integral, with the graph unchanged if already
normal. It can all be rendered from quite modest data. The widths needn't
be particularly sharp, it's important they scale linearly in an exponent.
-/

open scoped ZoomCalc.ZRead RealArith
open ZoomCalc Set Ultra

/-- Rendering data for the decoder. -/
structure Score where
  rig : Rig ℝ
  tape : Tape
  tempo : ℝ × (ℝ × ℝ) → Triple ℝ
  target : DeckPt ℝ → ℝ

namespace Score

local notation "st" => Real.smoothTransition

def circle : ℝ := 2*Real.pi
def reserve (x : ℝ) := x + st (2 - 8*x)
def inverse (x : ℝ) := x / reserve (x^2)
def charge (n : Triple ℝ) := st (n 0^2)
def center (n : Triple ℝ) := st (1 - ((n 0)^2 + (n 1)^2 + (n 2)^2))

variable (r : Score)

def box := triple ⌈(r.rig.t^1)⁻¹⌉ ⌈(r.rig.t^1)⁻¹⌉ ⌈(r.rig.t^500)⁻¹⌉

def sum (f : Triple ℝ → ℝ) :=
  ∑ i ∈ Finset.Icc (-r.box) r.box, f (fun j => (i j : ℝ))

def point := r.tape.point r.rig.q
def I := r.tape.I r.rig.q

def wheel (a : Triple ℝ) (z : DeckPt ℝ) :=
  let φ := r.rig.L * (circle * a 1)
  move 0 (circle * a 0 - φ) φ (r.tape.turn r.rig.q (circle * a 2) z)

def omega (z : DeckPt ℝ) : Triple ℝ :=
  fun i => Tape.avg (r.point z) (fun u => r.tempo (j z, u) i)

def size (z : DeckPt ℝ) :=
  ((j z - 1)/r.rig.t^90)^2 + ((r.point z).1^2 + (r.point z).2^2)

def gap (z : DeckPt ℝ) (n : Triple ℝ) : ℝ :=
  (j z - r.rig.freq n 1 * inverse (n 0))^2 +
    (r.I z / P z - n 2 * inverse (n 0))^2

def rim (z : DeckPt ℝ) :=
  st (2 - r.rig.t^9 * r.size z)

def note (z : DeckPt ℝ) (n : Triple ℝ) :=
  charge n * st (2 - r.rig.t^7 * r.size z) *
  st (2 - ((r.rig.freq n ⬝ᵥ r.omega z) / r.rig.t^998)^2) *
  st (r.gap z n / r.rig.t^4001 - 1)

def count (z : DeckPt ℝ) := r.sum (r.note z)
def total (z : DeckPt ℝ) := r.sum (fun n => r.note z n * r.gap z n)

def mask (z : DeckPt ℝ) (n : Triple ℝ) :=
  center n + st (4*r.count z - 3) * r.note z n

def gain (z : DeckPt ℝ) : ℝ :=
  let m := r.count z
  Real.sqrt (1 - st (4*m - 1) + st (4*m - 1) * (r.total z / reserve m))

def mode (n : Triple ℝ) (z : DeckPt ℝ) :=
  Render.boxIntegral 0 1 fun a =>
    Real.cos (circle * ((-n) ⬝ᵥ a)) * r.target (r.wheel a z)

def project (z : DeckPt ℝ) := r.sum (fun n => r.mask z n * r.mode n z)

def axial (z : DeckPt ℝ) :=
  Render.intervalIntegral 0 1 fun a => r.target (move 0 (circle*a) 0 z)

def H (z : DeckPt ℝ) := (1 - r.rim z) * r.axial z + r.rim z * r.project z
def Y (z : DeckPt ℝ) := r.gain z * P z

end Score

/-! ### Setup -/

variable [Zoom]

structure Rig.Link (s : Rig K) (r : Hy (Rig ℝ)) : Prop where
  t : Reads s.t r.t
  q : Reads s.q r.q
  L : Reads s.L r.L
  u : Reads s.u r.u
  slope : Reads s.r r.r
  v : Reads s.v r.v
  edge : Reads s.edge r.edge

structure Rig.Clean (s : Rig K) (w : ℝ) : Prop where
  bd : s.Bounds
  nonneg : 0 ≤ w
  low : Low w s.t
  edge : Price (-w) s.edge

/-- Standard package for a function on the cylinder slit. -/
structure Song (s : Rig K) (w c : ℝ) (F : E → K) (r : Hy (DeckPt ℝ → ℝ)) : Prop where
  conic : Conic F
  deck : Deck s F
  read : ∀ ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄, Reads z y → 0 < P z → Reads (F z) (r y)
  fair : ∀ ⦃z⦄ {p : ℝ}, w ≤ p → Zone p z → 0 < P z → FairZ (c*p) z F

/-- Inputs before decoding. -/
structure Opus (s : Rig K) (w : ℝ) (g : Sheet) (r : Hy Score) : Prop where
  clean : s.Clean w
  link : s.Link r.rig
  engine : Engine g.rotor ((s.t^20)⁻¹) w r.tape s r.rig.q
  tempo : Models g.tempo r.tempo
  tempo_fair : ∀ x, FairZ w x g.tempo
  tempo_play : ∀ x, Cipher.Play clean.bd (g.tempo x)
  target : Song s w (10^20) g.target r.target
  static : Autonomous g.target

/-- Decoded graph and integral. -/
structure Duet (s : Rig K) (w : ℝ) (H Y : E → K)
    (a b : Hy (DeckPt ℝ → ℝ)) : Prop where
  first : Song s w (10^80) H a
  second : Song s w (10^80) Y b
  drift : ∀ z, 0 < P z → Plate.drift H Y z = 0
  lower : ∀ z, 0 < P z → s.t^4001 * P z ≤ Y z
  outer : ∀ z, 0 < P z → ¬ s.Table 1 z → ToricAt H z ∧ Y z = P z

/-! ### Width preliminaries -/

namespace Zone
variable {z : E} {p q : ℝ}

theorem mono (h : Zone p z) (l : p ≤ q) : Zone q z :=
  ⟨h.nonneg.trans l,h.radial.mono (neg_le_neg l),h.mom.mono (neg_le_neg l),h.low.mono l⟩

theorem moved (h : Zone p z) (a b c) : Zone p (move a b c z) :=
  ⟨h.nonneg,by rw [pos_move]; exact h.radial,h.mom,h.low⟩

theorem shift (h : Zone p z) {y : E} (d : Price (-p) (y-z)) (l : Low p (P y)) :
    Zone p y :=
  ⟨h.nonneg,
    sub_add_cancel (pos y) (pos z) ▸ (d.fst.apply 3).add h.radial,
    sub_add_cancel y.2 z.2 ▸ d.snd.add h.mom,l⟩

theorem exists_ge (k : P z ≠ 0) (w) : ∃ p, w ≤ p ∧ Zone p z := by
  obtain ⟨p,h⟩ := some k
  exact ⟨_,le_max_left _ p,h.mono (le_max_right ..)⟩

/-- The positivity and Zone conditions persist throughout the p-disc. -/
theorem discPos (h : Zone p z) (k : 0 < P z) {y} (m : y ∈ disc p z) :
    0 < P y := by
  have v : High p (P y - P z) := (mem_disc.mp m).snd.apply 0
  have r := v.abs_lt h.low
  rw [abs_of_pos k] at r
  linarith [(abs_lt.mp r).1]

theorem onDisc (h : Zone p z) {y} (m : y ∈ disc p z) : Zone p y := by
  have v : High p (P y - P z) := (mem_disc.mp m).snd.apply 0
  apply h.shift ((mem_disc.mp m).price.mono (by rarith [h.nonneg]))
  simpa using h.low.sub v.sub_symm

end Zone

namespace Song
variable {s : Rig K} {w c : ℝ} {F : E → K} {r : Hy (DeckPt ℝ → ℝ)}

theorem hol (h : Song s w c F r) {z} (k : 0 < P z) : HolAt F z := by
  obtain ⟨_,l,u⟩ := Zone.exists_ge k.ne' w
  exact (h.fair l u k).holAt

end Song

namespace Rig.Clean
variable {s : Rig K} {w : ℝ} (h : s.Clean w)
include h

theorem price_t : Price 0 s.t :=
  (Price.one (A := K)).of_abs_le (by simpa [abs_of_pos h.bd.t_pos] using h.bd.tiny.le)

theorem price_L : Price (-(301*w)) s.L :=
  ((h.low.pow 301).inv.of_abs_le (h.bd.L.2.trans (le_abs_self _))).mono (by simp)

theorem low_L : Low 0 s.L := by
  have q := pow_le_one₀ h.bd.t_pos.le h.bd.tiny.le (n := 299)
  exact (ExactPrice.one (A := K)).low.of_abs_le (by
    rw [abs_one]
    exact ((one_le_inv₀ (pow_pos h.bd.t_pos _)).mpr q).trans h.bd.L.1)

theorem low_t_pow (n : ℕ) : Low (n*w) (s.t^n) := h.low.pow n

theorem price_box {box} (b : BoxOK s.t box) : Price (-(501*w)) box := by
  have aux {n : ℕ} (l : (n:ℝ) ≤ 501) {x} (p : 0 ≤ x) (u : x ≤ (s.t^n)⁻¹) :
      Price (-(501*w)) x :=
    ((h.low.pow n).inv.of_abs_le (by rw [abs_of_nonneg p]; exact u.trans (le_abs_self _))).mono
      (neg_le_neg (mul_le_mul_of_nonneg_right l h.nonneg))
  intro i
  have t := (inv_pos.mpr h.bd.t_pos).le
  fin_cases i
  · exact aux (by norm_num) (t.trans b.charge.1) b.charge.2
  · exact aux (by norm_num) (t.trans b.offset.1) b.offset.2
  · exact aux (by norm_num) ((inv_pos.mpr (pow_pos h.bd.t_pos _)).le.trans b.radial.1) b.radial.2

end Rig.Clean

theorem box_mass [IntegrationTheory] {b : C} {p} (l : 0 ≤ p) (u : Price (-p) b) :
    Price (-(3*p)) (Cipher.μ b).mass := by
  let : Fintype (Cart.Index C) := inferInstanceAs (Fintype (Σ _ : Fin 3, Unit))
  have card : Fintype.card (Cart.Index C) = 3 := by
    change Fintype.card (Σ _ : Fin 3, Unit) = _
    simp
  rw [Cipher.μ,gridBoxZ_mass]
  refine (Price.prod (P := fun _ => -p) ?_).mono ?_
  · intro i _
    change Price (-p) (max 0 ((b i.1).floor + (- -b i.1).floor + 1))
    rw [neg_neg]
    have v := u i.1
    apply ((v.add v).add (Price.one.mono (by rarith [l]))).of_abs_le
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le (abs_nonneg _) ((add_le_add_left (add_le_add (K.floor_le _) (K.floor_le _)) _).trans
      (le_abs_self _))
  · simp [card]

/-- Integrate with a fixed domain; the integrand only needs uniform
width as a function of the parameter at each fixed integration point. -/
theorem zone_integral [IntegrationTheory] [GenericTheory]
    {A R : Type} [Reps A R]
    {μ : MeasureZ A} [μ.Finite]
    {f : E → A → K} {p q r : ℝ} {z}
    (u : Zone p z) (k : 0 < P z) (qr : p ≤ q) (r0 : 0 ≤ r)
    (mass : Price (-r) μ.mass)
    (l : ∀ y, 0 < P y → Lifts (f y))
    (h : ∀ x ∈ μ.set, FairZ q z (fun y => f y x)) :
    FairZ (q+r) z (fun y => integralZ μ (f y)) := by
  have s := le_add_of_nonneg_right (a := q) r0
  have a y (v : y ∈ disc (q+r) z) : LiftsOn (f y) μ.set :=
    (l y (u.discPos k (disc_anti (qr.trans s) v))).mono (subset_univ _)
  refine ⟨u.nonneg.trans (qr.trans s),
    hol_integralZ (fun x m => ((h x m).mono s).hol)
      (fun y v => (a y v).integrableZ),fun y v => ?_⟩
  exact (price_integralZ_finite mass (a y v)
    (fun x m => (h x m).bound _ (disc_anti s v))).mono (by rarith)

namespace Score

def edge (r : Hy Score) (n : ℕ) : K :=
  K.of (fun [UIdx] => (⌈(r.rig.t ^ n)⁻¹⌉ : ℝ))

def bin (r : Hy Score) : C := triple (edge r 1) (edge r 1) (edge r 500)

variable {r : Hy Score} {s : Rig K}

theorem edge_spec (f : s.Link r.rig) (h : s.Bounds) (n : ℕ) :
    Reads (edge r n) (fun [UIdx] => (⌈(r.rig.t ^ n)⁻¹⌉ : ℝ)) ∧
    (s.t^n)⁻¹ ≤ edge r n ∧ edge r n ≤ (s.t^n)⁻¹+1 := by
  have v := (f.t.pow n).inv (pow_pos h.t_pos _).ne'
  have u := v.add Reads.one
  have m : Moderate (fun [UIdx] => (⌈(r.rig.t ^ n)⁻¹⌉ : ℝ)) := by
    apply u.moderate.of_bound
    apply Budget.Bound.of_abs_le
    filter_upwards [v.ev_pos (inv_pos.mpr (pow_pos h.t_pos _))] with i p
    rw [abs_of_pos (p.trans_le (Int.le_ceil _))]
    exact (Int.ceil_lt_add_one _).le.trans (le_abs_self _)
  exact ⟨m.reads,v.le m.reads (.of_forall (Int.le_ceil _)),
    m.reads.le u (.of_forall (Int.ceil_lt_add_one _).le)⟩

theorem binOK (f : s.Link r.rig) (h : s.Bounds) : BoxOK s.t (bin r) :=
  box_round h (edge_spec f h 1).2.1 (edge_spec f h 1).2.2
    (edge_spec f h 500).2.1 (edge_spec f h 500).2.2

theorem sumRead [IntegrationTheory] (f : s.Link r.rig) (h : s.Bounds)
    {g : C → K} {F : Hy (Triple ℝ → ℝ)} (m : Models g F) :
    Reads (integralZ (Cipher.μ (bin r)) g) (r.sum F) := by
  have v : Reads (bin r) (fun i => (r.box i : ℝ)) := by
    intro i; fin_cases i
    · exact (edge_spec f h 1).1
    · exact (edge_spec f h 1).1
    · exact (edge_spec f h 500).1
  refine reads_gridBoxZ_pi (a' := -r.box) (b' := r.box)
    (m.mono (subset_univ _)) ?_ v
  intro i
  exact (v i).neg.congr (.of_forall (by simp))

end Score

/-! ### Scalar costs and rendering -/

namespace Cipher

theorem reserve_low {x} (p : 0 ≤ x) : Low 0 (reserve x) := by
  have t : Low 0 (1/8 : K) := by
    simpa only [map_div₀, map_one,map_ofNat] using
      (ExactPrice.real (by norm_num : (1/8:ℝ) ≠ 0)).low
  apply t.of_abs_le
  rw [abs_of_pos (by norm_num : (0:K)<1/8)]
  exact (reserve_lb p).trans (le_abs_self _)

theorem reserveRead ⦃x : K⦄ ⦃y : Hy ℝ⦄ (l : Reads x y) :
    Reads (reserve x) (Score.reserve y) := by
  unfold reserve Score.reserve
  zread [l]

theorem inverseRead ⦃x : K⦄ ⦃y : Hy ℝ⦄ (l : Reads x y) :
    Reads (inverse x) (Score.inverse y) :=
  l.div (reserveRead (l.pow _)) (reserve_low (sq_nonneg _)).ne_zero

theorem inverse_price {p} {x} (h : Price p x) : Price p (inverse x) := by
  rw [inverse,div_eq_mul_inv]
  exact (h.mul (reserve_low (sq_nonneg _)).inv).mono (by simp)

theorem numeral {z : E} (n : ℕ) [n.AtLeastTwo] :
    FairZ 0 z (fun _ => (OfNat.ofNat n : K)) :=
  .const₀ (.ofNat _)

theorem mixFair [ArcTheory] [ElemTheory] {p} {z : E} {f g : E → K}
    (x : FairZ p z f) (y : FairZ p z g) (m : 0 ≤ f z) :
    FairZ (20*p) z (fun y => mix (f y) (g y)) := by
  have u : FairZ (3*p) z (fun y => reserve (f y)) :=
    (x.plus ((numeral 2).minus ((numeral 8).mul x)).smoothTransition).mono (by rarith)
  have k := (((numeral 4).mul x).minus .one).smoothTransition
  exact ((FairZ.one.minus k).plus (k.mul (y.div u (reserve_low m)))).mono (by rarith [x.nonneg])

theorem dotRead ⦃n a : C⦄ ⦃u v : Hy (Triple ℝ)⦄ (x : Reads n u) (y : Reads a v) :
    Reads (n ⬝ᵥ a) (u ⬝ᵥ v) := by
  unfold dotProduct
  zread [x,y]

theorem circleRead : Reads circle Score.circle := by
  unfold circle Score.circle
  zread

end Cipher

namespace Opus
open Cipher
variable {s : Rig K} {g : Sheet} {w : ℝ} {r : Hy Score} (h : Opus s w g r)
include h

theorem play [GenericTheory] [IntegrationTheory] (z) :
    Play h.clean.bd (g.omega s z) :=
  play_omega h.tempo.lifts h.tempo_play _

theorem freqRead ⦃n : C⦄ ⦃u : Hy (Triple ℝ)⦄ (l : Reads n u) :
    Reads (s.freq n) (r.rig.freq u) :=
  tripleRead (l 0) ((l 0).add ((l 1).div h.link.L h.clean.bd.L_ne)) (l 2)

theorem freqPrice {p} {n} (l : Price p n) : Price p (s.freq n) := by
  intro i
  fin_cases i
  exact l 0
  exact (l 0).add (((l 1).div h.clean.low_L).mono (by rarith))
  exact l 2

theorem tcost (z : E) (n : ℕ) : FairZ 0 z (fun _ => s.t ^ n) :=
  FairZ.const₀ ((h.clean.price_t.pow _).mono (by simp))

theorem binOK : BoxOK s.t (Score.bin r) := Score.binOK h.link h.clean.bd

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [RenderIntegrationTheory] [TransferTheory] [FilterTheory]
set_option linter.unusedSectionVars false

variable {z : E} {p : ℝ}

/-! #### Reading the mask and gain -/

theorem omegaRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads (g.omega s z) (r.omega y) := by
  intro i
  refine meanRead (h.engine.pointRead l k.ne') ?_
  zread [jRead l k.ne', h.tempo]

theorem sizeRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads (size s g z) (r.size y) := by
  unfold size Score.size Score.point sqSize
  zread [h.engine.pointRead l k.ne', jRead l k.ne', h.link.t]
  exact pow_ne_zero _ h.clean.bd.t_pos.ne'

theorem rimRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads (rim s g z) (r.rim y) := by
  unfold rim Score.rim
  zread [h.link.t,h.sizeRead l k]

theorem gapRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z)
    ⦃n : C⦄ ⦃u : Hy (Triple ℝ)⦄ (m : Reads n u) :
    Reads (gap s g z n) (r.gap y u) := by
  have p : Reads (P z) (P y) := l.snd.apply 0
  unfold gap Score.gap Score.I
  zread [jRead l k.ne', h.freqRead m,@inverseRead,m,h.engine.IRead l k.ne',p]
  exact k.ne'

theorem noteRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z)
    ⦃n : C⦄ ⦃u : Hy (Triple ℝ)⦄ (m : Reads n u) :
    Reads (note s g z n) (r.note y u) := by
  unfold note Score.note charge Score.charge Sheet.beat
  zread [m,h.gapRead l k m,h.sizeRead l k,h.link.t,dotRead (h.freqRead m) (h.omegaRead l k)]
    <;> exact pow_ne_zero _ h.clean.bd.t_pos.ne'

theorem countRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads (count s g (Score.bin r) z) (r.count y) := by
  apply Score.sumRead h.link h.clean.bd
  zread [h.noteRead l k]

theorem totalRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads (total s g (Score.bin r) z) (r.total y) := by
  apply Score.sumRead h.link h.clean.bd
  zread [h.noteRead l k,h.gapRead l k]

theorem maskRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z)
    ⦃n : C⦄ ⦃u : Hy (Triple ℝ)⦄ (m : Reads n u) :
    Reads (mask s g (Score.bin r) z n) (r.mask y u) := by
  unfold mask Score.mask Cipher.center Score.center
  zread [m,h.countRead l k,h.noteRead l k m]

theorem noteLifts (z) (k : 0 < P z) : Lifts (note s g z) := by
  zread [h.noteRead (.rep z) k]

theorem count_nonneg (k : 0 < P z) :
    0 ≤ count s g (Score.bin r) z :=
  Cipher.count_nonneg h.clean.bd h.binOK (h.noteLifts z k)

theorem gainRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads ((bell s g (Score.bin r)).gain z) (r.gain y) := by
  simp only [bell,pitch,mix,Score.gain]
  zread [h.countRead l k,h.totalRead l k,@reserveRead]
  exact (reserve_low (h.count_nonneg k)).ne_zero

/-! #### Mask and gain widths

Here the index n is a fixed parameter for width; it will be integrated
over the grid. Holomorphicity needed for this integrand is in z. -/

theorem omegaFair (l : w ≤ p) (u : Zone p z) :
    FairZ (10^6*p) z (g.omega s) := by
  apply FairZ.pi'
  intro i
  apply unit_fair
  · intro y; zread [h.tempo,@spinRead]
  intro a m
  have v := u.jFair.zipZ (h.engine.pointFair u)
  have e := v.postZ (fun p q => orbitFair p q m)
  exact (((h.tempo_fair _).comp e).apply i).mono (by rarith [l,u.nonneg])

theorem sizeFair (l : w ≤ p) (u : Zone p z) :
    FairZ (10^6*p) z (size s g) := by
  have v := h.engine.pointFair u
  exact ((((u.jFair.minus .one).div (h.tcost z 90) (h.clean.low_t_pow _)).pow 2).plus
    ((v.fst.pow 2).add (v.snd.pow 2))).mono (by push_cast; rarith [l,u.nonneg])

theorem rimFair (l : w ≤ p) (u : Zone p z) :
    FairZ (10^7*p) z (rim s g) :=
  ((numeral 2).minus ((h.tcost _ 9).mul
    (h.sizeFair l u))).smoothTransition.mono (by rarith [u.nonneg])

theorem gapFair (l : w ≤ p) (u : Zone p z)
    {n : C} (m : Price (-(501*p)) n) :
    FairZ (10^8*p) z (fun y => gap s g y n) := by
  have r : 0 ≤ 501*p := by rarith [u.nonneg]
  have v := FairZ.const (x := z) r (inverse_price (m 0))
  have x := u.jFair.minus ((FairZ.const r ((h.freqPrice m) 1)).mul v)
  have y := ((h.engine.IFair u).div u.PFair u.low).minus ((FairZ.const r (m 2)).mul v)
  exact ((x.pow 2).plus (y.pow 2)).mono (by push_cast; rarith [l,u.nonneg])

theorem noteFair (l : w ≤ p) (u : Zone p z)
    {n : C} (m : Price (-(501*p)) n) :
    FairZ (10^10*p) z (fun y => note s g y n) := by
  have r : 0 ≤ 501*p := by rarith [u.nonneg]
  have b := (FairZ.const r (h.freqPrice m)).dot (h.omegaFair l u)
  have x := ((numeral 2).minus ((h.tcost _ 7).mul (h.sizeFair l u))).smoothTransition
  have y := ((numeral 2).minus ((b.div (h.tcost _ 998) (h.clean.low_t_pow _)).pow 2)).smoothTransition
  have e := (((h.gapFair l u m).div (h.tcost _ 4001)
    (h.clean.low_t_pow _)).minus .one).smoothTransition
  have q : Price 0 (charge n) := .smoothTransition _
  exact ((((FairZ.const₀ q).mul x).mul y).mul e).mono (by push_cast; rarith [l,u.nonneg])

theorem boxFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z)
    {q : ℝ} (pq : p ≤ q)
    {f : E → C → K} (i : ∀ y, 0 < P y → Lifts (f y))
    (c : ∀ n, Price (-(501*p)) n → FairZ q z (fun y => f y n)) :
    FairZ (q+3*(501*p)) z (fun y => integralZ (μ (Score.bin r)) (f y)) := by
  have t := (h.clean.price_box h.binOK).mono
    (show -(501*p) ≤ -(501*w) by rarith [l])
  unfold μ
  exact zone_integral u k pq (by rarith [u.nonneg]) (box_mass (by rarith [u.nonneg]) t)
    i (fun n m => c n (box_price t m))

theorem countFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^11*p) z (count s g (Score.bin r)) :=
  (h.boxFair l u k (by rarith [u.nonneg]) h.noteLifts
    (fun _ => h.noteFair l u)).mono (by rarith [u.nonneg])

theorem totalFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^11*p) z (total s g (Score.bin r)) := by
  apply (h.boxFair l u k (by rarith [u.nonneg]) _
    (fun _ m => (h.noteFair l u m).mul (h.gapFair l u m))).mono (by rarith [u.nonneg])
  intro y t
  zread [h.noteRead (.rep y) t,h.gapRead (.rep y) t]

theorem maskFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z)
    {n : C} (m : Price (-(501*p)) n) :
    FairZ (10^12*p) z (fun y => mask s g (Score.bin r) y n) := by
  have c : Price 0 (Cipher.center n) := .smoothTransition _
  have x := (((numeral 4).mul (h.countFair l u k)).minus (numeral 3)).smoothTransition
  exact ((FairZ.const₀ c).plus (x.mul (h.noteFair l u m))).mono (by rarith [u.nonneg])

theorem gainFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^14*p) z (bell s g (Score.bin r)).gain := by
  have v : FairZ _ z (pitch s g (Score.bin r)) :=
    mixFair (h.countFair l u k) (h.totalFair l u k) (h.count_nonneg k)
  have t : |s.t^4001| ≤ |pitch s g (Score.bin r) z| := by
    rw [abs_of_pos (pow_pos h.clean.bd.t_pos _)]
    exact (pitch_lb h.binOK (h.play z)).trans (le_abs_self _)
  exact (v.sqrt ((h.clean.low_t_pow 4001).of_abs_le t)).mono
    (by push_cast; rarith [l,u.nonneg])

theorem captures : (bell s g (Score.bin r)).Captures s g :=
  Cipher.captures h.clean.bd h.binOK h.noteLifts

theorem rings : (bell s g (Score.bin r)).Rings s g := by
  apply Cipher.rings h.clean.bd h.binOK h.engine.action h.tempo.lifts h.play
  · intro n z k
    obtain ⟨a,a0,m⟩ := any_price n
    obtain ⟨p,l,u⟩ := Zone.exists_ge k.ne' (w+a)
    exact (h.noteFair (by rarith [l,a0]) u (m.mono (by rarith [l,a0,h.clean.nonneg]))).holAt
  · intro z k
    obtain ⟨_,l,u⟩ := Zone.exists_ge k.ne' w
    exact (h.countFair l u k).holAt

end Opus

theorem moves_move {z : E} (a b c) : Moves 0 z (move a b c) := by
  have eq : (move a b c : E → E) = fun y => y + boost a b c := by
    funext y
    exact Prod.ext rfl (add_zero y.2).symm
  rw [eq]; exact (Moves.id le_rfl).add (.const _ le_rfl)

theorem moveRead ⦃a b c : K⦄ ⦃x y z : Hy ℝ⦄ ⦃p : E⦄ ⦃q : Hy (DeckPt ℝ)⦄
    (u : Reads a x) (v : Reads b y) (w : Reads c z) (l : Reads p q) :
    Reads (move a b c p) (move x y z q) :=
  (l.fst.add (baseptRead u v w .zero)).pair l.snd

namespace Opus
open Cipher
variable {s : Rig K} {g : Sheet} {w : ℝ} {r : Hy Score} (h : Opus s w g r)
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [RenderIntegrationTheory] [TransferTheory] [FilterTheory]
variable {z : E} {p : ℝ}
include h
set_option linter.unusedSectionVars false

/-! #### Projection costs -/

theorem shellFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) (a : C) :
    FairZ (10^45*p) z (fun y => g.target (g.rotor.wheel s a y)) := by
  let t := circle * a 2
  have d : FairZ (10^16*p) z (fun y => g.rotor.turn s t y - y) :=
    (((Moves.const t le_rfl).pair (Moves.id le_rfl)).thenFair
      (h.engine.turnFair u t)).mono (by rarith [l,u.nonneg])
  have v := u.mono (show p ≤ 10^16*p by rarith [u.nonneg])
  have n : Zone (10^16*p) (g.rotor.wheel s a z) :=
    (v.shift d.price v.low).moved ..
  have m : Moves (10^16*p) z (g.rotor.turn s t) := by
    simpa using d.moves.add (Moves.id d.nonneg)
  have e : Moves _ z (g.rotor.wheel s a) := m.thenZ (moves_move ..)
  exact (e.thenFair (h.target.fair (by rarith [l,u.nonneg]) n k)).mono (by rarith [u.nonneg])

theorem shellRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z)
    ⦃a : C⦄ ⦃v : Hy (Triple ℝ)⦄ (m : Reads a v) :
    Reads (g.target (g.rotor.wheel s a z)) (r.target (r.wheel v y)) := by
  refine h.target.read ?_ (by exact k)
  unfold Rotor.wheel Score.wheel
  zread [h.link.L,circleRead,m,@moveRead,h.engine.turnRead,l]
  exact k.ne'

theorem modeRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z)
    ⦃n : C⦄ ⦃v : Hy (Triple ℝ)⦄ (m : Reads n v) :
    Reads (realMode g.rotor s g.target n z) (r.mode v y) := by
  rw [realMode_eq]
  apply render_boxZ_pi .zero .one
  zread [circleRead,@dotRead,m,h.shellRead l k]

theorem modeFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) (n) :
    FairZ (10^45*p) z (realMode g.rotor s g.target n) := by
  rw [show realMode g.rotor s g.target n = _ from funext (realMode_eq _ _ _ _)]
  apply (zone_integral u k (show p ≤ 0+10^45*p by rarith [u.nonneg]) le_rfl
    (by rw [unitZ_mass, neg_zero]; exact .one) _ _).mono (by rarith)
  · intro y t
    zread [@dotRead,h.shellRead (.rep y) t]
  · intro a _
    exact (FairZ.const₀ (.cos _)).mul (h.shellFair l u k a)

theorem projectRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads (project g.rotor s g.target (Score.bin r) (mask s g (Score.bin r)) z)
      (r.project y) := by
  apply Score.sumRead h.link h.clean.bd
  zread [h.maskRead l k,h.modeRead l k]

theorem projectFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^46*p) z
      (project g.rotor s g.target (Score.bin r) (mask s g (Score.bin r))) := by
  apply (h.boxFair l u k (by rarith [u.nonneg]) _
    (fun _ m => (h.maskFair l u k m).mul (h.modeFair l u k _))).mono (by rarith [u.nonneg])
  intro y t
  zread [h.maskRead (.rep y) t,h.modeRead (.rep y) t]

theorem axialLift (k : 0 < P z) :
    Lifts (fun a => g.target (move 0 (circle*a) 0 z)) := by
  zread [h.target.read,@moveRead]
  exact fun _ _ => k

theorem axialRead ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄ (l : Reads z y) (k : 0 < P z) :
    Reads (axialMean g.target z) (r.axial y) := by
  apply render_boxZ_k .zero .one
  zread [h.target.read,@moveRead,l,circleRead]
  exact fun _ _ => k

theorem axialFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^21*p) z (axialMean g.target) := by
  apply (zone_integral u k (show p ≤ 2*0+10^20*p by rarith [u.nonneg]) le_rfl
    (by rw [unitZ_mass, neg_zero]; exact .one) (fun _ t => h.axialLift t) _).mono
    (by rarith [u.nonneg])
  intro a _
  exact (moves_move ..).thenFair (h.target.fair l (u.moved ..) k)

/-! #### Assembly -/

theorem graph :
    Song s w (10^80) ((bell s g (Score.bin r)).H s g) r.H where
  conic := h.rings.H_conic h.target.conic
  deck := h.rings.H_deck h.target.deck
  read _ _ l k :=
    ((Reads.one.sub (h.rimRead l k)).mul (h.axialRead l k)).add
      ((h.rimRead l k).mul (h.projectRead l k))
  fair _ := by
    intro p l u k
    have v := h.rimFair l u
    exact (((FairZ.one.minus v).mul (h.axialFair l u k)).plus
      (v.mul (h.projectFair l u k))).mono (by rarith [u.nonneg])

theorem integralSong :
    Song s w (10^80) (bell s g (Score.bin r)).Y r.Y where
  conic := h.rings.Y_conic
  deck := h.rings.Y_deck
  read _ _ l k := (h.gainRead l k).mul (l.snd.apply 0)
  fair _ := by
    intro p l u k
    exact ((h.gainFair l u k).mul u.PFair).mono (by rarith [u.nonneg])

theorem orbit (k : 0 < P z) : Orbit g.rotor s g.target z where
  periodic _ _ m :=
    congrArg KC.ofK (h.engine.action.periodic h.target.deck h.static k _ _ m)
  lifts := LiftsOn.ofK (by zread [h.shellRead (.rep z) k])

variable [FourierTheory]

theorem duet :
    Duet s w ((bell s g (Score.bin r)).H s g) (bell s g (Score.bin r)).Y r.H r.Y where
  first := h.graph
  second := h.integralSong
  drift z k :=
    fill_radial (holDrift (h.integralSong.hol k) (h.graph.hol k)) k
      (fun _ t n => h.rings.drift h.engine.action h.clean.bd h.target.deck h.static
        (h.orbit t) (h.axialLift t) t (h.graph.hol t) (h.integralSong.hol t)
        (h.engine.regular_point t n))
  lower z k := mul_le_mul_of_nonneg_right (gain_lb h.binOK (h.play z)) k.le
  outer z k v := by
    have off : (bell s g (Score.bin r)).rim z ≠ 1 := by
      intro e
      exact v (table_disk h.clean.bd h.engine.action
        (h.captures.core k (by rw [e]; exact one_ne_zero)))
    constructor
    · intro t x
      have eq := h.rings.H_auto h.static (z := move 0 x 0 z) k t
      rw [move_move,zero_add,add_zero,add_zero] at eq
      exact eq.trans (h.rings.outer_shift h.engine.action h.clean.bd h.target.deck h.static
        (h.orbit k) (h.axialLift k) k off x)
    · rw [Bell.Y,of_eventually_nhdsZ (h.rings.outside k off).2, one_mul]

/-- At encoding, decoding gets the original graph exactly. -/
theorem exact_graph (n : g.Normal s) (k : 0 < P z) :
    (bell s g (Score.bin r)).H s g z = g.target z :=
  h.captures.exact h.engine.action (h.orbit k) n k

end Opus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
