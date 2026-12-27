module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Weather

/-!
# Near-segment triangle bound

For zero scores on the base and a nonpositive score at the tip, we bound the
increase in price when the tip is added. We use rotational packing when base
≥4D, giving `Arena.triangle`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open Real MeasureTheory

/-- Hot endpoints at horizontal positions 0 and h;
the cold point horizontally in the middle. Height parameter `y` can be signed. -/
def port (x y : ℝ) : Point := (⟨x,y⟩,0)
def cold (h p : ℝ) : Point := (⟨h/2,0⟩,-p)

def base (h y : ℝ) : Finset Point := {port 0 y,port h y}

def triangle (h y p : ℝ) : Finset Point := insert (cold h p) (base h y)

theorem base_ok (h y) : (base h y).Nonempty := by simp [base]
theorem triangle_ok (h y p) : (triangle h y p).Nonempty := by simp [triangle]

namespace Weather

private def errorAt (h y p : ℝ) (z : ℂ) :=
  payoff (triangle_ok h y p) z - payoff (base_ok h y) z

variable {h y p D : ℝ}

private theorem excess (hh : 0 ≤ h) (z : ℂ) :
    errorAt h y p z = max (-(y*z.im) - p - h/2*|z.re|) 0 := by
  simp [errorAt,payoff,triangle,base,valAt,cold,port]
  rw [← max_sub_sub_right, sub_self]
  congr 1
  rcases le_total 0 z.re with hz|hz
  · rw [max_eq_right (le_add_of_nonneg_left (mul_nonneg hz hh)),abs_of_nonneg hz]
    ring
  · rw [max_eq_left (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hz hh)),
      abs_of_nonpos hz]
    ring

private def len (t : ℝ) := √(1+t^2)
private def turn (t : ℝ) : ℂ := ⟨1/len t, t/len t⟩

private theorem spin (t : ℝ) :
    ‖turn t‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  unfold turn
  change √(1/len t * _ + t/len t * _) = 1
  apply (sqrt_eq_one ..).mpr
  have : 0 < len t := by unfold len; positivity
  field_simp
  simp [len,sq_sqrt (show 0 ≤ 1+t^2 by positivity)]

private theorem axes (t : ℝ) (z : ℂ) :
    z.re - t*z.im = len t * (turn t * z).re ∧
    (turn t * z).im = t * (turn t * z).re + len t * z.im := by
  have e : len t ^ 2 = 1+t^2 := sq_sqrt (by positivity)
  have : 0 < len t := by unfold len; positivity
  simp only [turn,Complex.mul_re,Complex.mul_im]
  constructor
  · field_simp
  · field_simp
    linear_combination -z.im * e

private theorem wedge (hd : 0 < D) (hy : |y| ≤ D) (hh : 4*D ≤ h)
    (z : ℂ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    errorAt h y p (turn t * z) ≤
      max (2*D*|z.im| - p - h/8 * |z.re - t*z.im|) 0 := by
  have h0 : 0 ≤ h := by linarith
  have a : 0 ≤ len t := sqrt_nonneg _
  have b : len t ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  rw [excess h0,(axes t z).1,(axes t z).2, abs_mul,abs_of_nonneg a]
  apply max_le_max_right
  set x := (turn t * z).re
  have u : -(y*(t*x + len t*z.im)) ≤ D*(1*|x|+2*|z.im|) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    calc
      _ ≤ |y| * (|t*x| + |len t*z.im|) :=
        mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_nonneg a]
        gcongr
  have k : h/8*len t + D ≤ h/2 := by nlinarith
  linarith only [u,mul_le_mul_of_nonneg_right k (abs_nonneg x)]

private theorem peaks {ι : Type} (s : Finset ι) (f : ι → ℝ) {M} (mn : 0 ≤ M)
    (h : ∀ i ∈ s, f i ≤ M)
    (unique : ∀ i ∈ s, 0 < f i → ∀ j ∈ s, 0 < f j → i = j) :
    ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases low : ∀ i ∈ s, f i ≤ 0
  · exact (Finset.sum_nonpos low).trans mn
  push Not at low
  obtain ⟨i,hi,p⟩ := low
  rw [← Finset.add_sum_erase _ _ hi]
  apply le_trans _ (h i hi)
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro j hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  by_contra! v
  exact ne (unique j hj v i hi p)

private theorem spacing {x r a b : ℝ} (hp : 0 ≤ p) (hn : 0 < h)
    (u : 0 < max (2*D*|r|-p-h/8*|x-a*r|) 0)
    (v : 0 < max (2*D*|r|-p-h/8*|x-b*r|) 0) :
    |a-b| < 32*D/h := by
  simp only [lt_max_iff,lt_self_iff_false, or_false] at u v
  rw [lt_div_iff₀ hn]
  by_contra! bad
  have tri : |a-b| *|r| ≤ |x-b*r| + |x-a*r| := by
    rw [← abs_mul,show (a-b)*r = (x-b*r)-(x-a*r) by ring]
    exact abs_sub ..
  linarith only [hp,u,v,mul_le_mul_of_nonneg_left tri hn.le,
    mul_le_mul_of_nonneg_right bad (abs_nonneg r)]

private def dir (D : ℝ) : ℂ := ⟨0,2*D⟩

private theorem budget (D p : ℝ) (z : ℂ) :
    max (2*D*|z.im|-p) 0 ≤ call (dir D) p z + call (-dir D) p z := by
  simp only [call,dot,dir, Complex.neg_re, Complex.neg_im,neg_zero,mul_zero,zero_add]
  rcases le_total 0 z.im with e|e
  · rw [abs_of_nonneg e,mul_comm _ z.im]
    exact le_add_of_nonneg_right (le_max_right ..)
  · rw [abs_of_nonpos e,mul_neg,mul_neg,mul_comm _ z.im]
    exact le_add_of_nonneg_left (le_max_right ..)

private theorem packed (hd : 0 < D) (hy : |y| ≤ D) (hh : 4*D ≤ h)
    (hp : 0 ≤ p) (z : ℂ)
    {n : ℕ} (t : ℕ → ℝ)
    (lo : ∀ i < n, 0 ≤ t i) (hi : ∀ i < n, t i ≤ 1)
    (sep : ∀ i j, |t i - t j| < 32*D/h → i = j) :
    ∑ i ∈ Finset.range n, errorAt h y p (turn (t i) * z) ≤
      call (dir D) p z + call (-dir D) p z := by
  have hn : 0 < h := by linarith
  apply le_trans _ (budget ..)
  have k i (hi' : i ∈ Finset.range n) := wedge (p:=p) hd hy hh z
    (lo _ (Finset.mem_range.mp hi')) (hi _ (Finset.mem_range.mp hi'))
  exact peaks _ _ (le_max_right ..)
    (fun i hi => (k _ hi).trans (max_le_max_right _ (sub_le_self _ (by positivity))))
    (fun i hi u j hj v => sep i j (spacing hp hn (u.trans_le (k i hi)) (v.trans_le (k j hj))))

variable (W : Weather)

private theorem call_tail (hd : 0 < D) (p : ℝ) (w : ℂ) (hw : ‖w‖ = 2*D) :
    ∫ z, call w p z ∂W.P ≤ 2*D * exp (-p/(2*D)) := by
  rw [call_rule]
  simp only [logistic,Prod.fst_zero,dist_zero_right,hw,
    _root_.ite_eq_left (by positivity : 0 < 2*D),Prod.snd_zero, zero_div,exp_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (log_le_sub_one_of_pos (by positivity)).trans (by simp)

private theorem rotated {f : ℂ → ℝ} (hf : Integrable f W.P) (t : ℝ) :
    Integrable (fun z => f (turn t * z)) W.P ∧
      ∫ z, f (turn t * z) ∂W.P = ∫ z, f z ∂W.P := by
  have e := W.isotropic _ (spin t)
  have i : Integrable f (W.P.map (fun z => turn t*z)) := by rwa [e]
  exact ⟨i.comp_measurable (by fun_prop),
    ((integral_map (by fun_prop) i.aestronglyMeasurable).symm).trans (by rw [e])⟩

private theorem packed_mean (hd : 0 < D) (hy : |y| ≤ D) (hh : 4*D ≤ h)
    (hp : 0 ≤ p) {n : ℕ} (t : ℕ → ℝ)
    (lo : ∀ i < n, 0 ≤ t i) (hi : ∀ i < n, t i ≤ 1)
    (sep : ∀ i j, |t i - t j| < 32*D/h → i = j) :
    n * (∫ z, errorAt h y p z ∂W.P) ≤ 4*D * exp (-p/(2*D)) := by
  have i : Integrable (errorAt h y p) W.P := (W.integ _).sub (W.integ _)
  have b := integral_mono
    (integrable_finsetSum _ (fun j _ => (W.rotated i (t j)).1))
    ((W.call_integ ..).add (W.call_integ ..))
    (fun z => packed hd hy hh hp z t lo hi sep)
  simp only [Pi.add_apply] at b
  rw [integral_finsetSum _ (fun j _ => (W.rotated i (t j)).1),
    integral_add (W.call_integ ..) (W.call_integ ..)] at b
  simp_rw [(W.rotated i _).2] at b
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b
  have k : ‖dir D‖ = 2*D := by
    simp only [Complex.norm_def,Complex.normSq_apply,dir,mul_zero,zero_add]
    exact sqrt_mul_self (by positivity)
  exact (b.trans (add_le_add (W.call_tail hd p _ k)
    (W.call_tail hd p _ (by rwa [norm_neg])))).trans_eq (by ring)

private theorem err_mean (hd : 0 < D) (hy : |y| ≤ D) (hh : 4*D ≤ h)
    (hp : 0 ≤ p) :
    (∫ z, errorAt h y p z ∂W.P) ≤ 128*D^2/h * exp (-p/(2*D)) := by
  let s := 32*D/h
  have hn : 0 < h := by linarith
  have sn : 0 < s := by unfold s; positivity
  let n := ⌊1/s⌋₊ + 1
  have b := W.packed_mean hd hy hh hp (n:=n) (fun i => i*s)
    (by intros; positivity)
    (by
      intro i hi
      rw [← le_div_iff₀ sn]
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le (by positivity)))
    (by
      intro i j k
      change |(i:ℝ)*s-j*s| < s at k
      rw [← sub_mul,abs_mul,abs_of_pos sn, mul_lt_iff_lt_one_left sn,
         abs_sub_lt_iff] at k
      have a : (i:ℝ) < j+1 := by linarith
      have d : (j:ℝ) < i+1 := by linarith
      norm_cast at a d; omega)
  have nle : 1 ≤ (n:ℝ)*s := by
    rw [← div_le_iff₀ sn]
    simpa [n] using (Nat.lt_floor_add_one (1/s)).le
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by unfold n; positivity)
  apply b.trans
  exact (le_mul_of_one_le_left (by positivity) nle).trans_eq (by unfold s; ring)

private theorem base_price (hn : 0 < h) (y) :
    ∫ z, payoff (base_ok h y) z ∂W.P = h*log 2 := by
  apply (W.pair (port 0 y) (port h y) (base_ok h y)).trans
  have e : dist (port 0 y).1 (port h y).1 = h := by
    simp [port,dist_eq_norm,Complex.norm_def,Complex.normSq_apply,sqrt_mul_self hn.le]
  norm_num [logistic,e,hn,show (port 0 y).2 = 0 from rfl,
    show (port h y).2 = 0 from rfl]

end Weather

theorem Arena.triangle (T : Arena) {h y p D : ℝ}
    (hd : 0 < D) (hy : |y| ≤ D) (hh : 4*D ≤ h) (hp : 0 ≤ p) :
    T.phi (triangle h y p) ≤ h*log 2 + 128*D^2/h * exp (-p/(2*D)) := by
  obtain ⟨W,e⟩ := T.sky (triangle_ok h y p)
  have b := W.err_mean hd hy hh hp
  unfold Weather.errorAt at b
  rw [integral_sub (W.integ _) (W.integ _), e,W.base_price (by linarith)] at b
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
