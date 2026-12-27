module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Shift

/-!
# Two-direction discrepancy on the disk

For the heat sum, `quadrature` compares a weighted lattice sum in
a residue class with its area approximation. At scales A, B > 0,
the error is O(1 + A + B) even with an arbitrary shift in each row.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

namespace Drum

open MeasureTheory Set
open scoped ComplexConjugate

/-! ## Disk weight: variation via the spark map -/

variable {x y t C : ℝ} {f : ℂ → ℂ}

def knot (x t : ℝ) : ℂ := t + Complex.I*x
def beat (f : ℂ → ℂ) (x t : ℝ) : ℂ :=
  if x^2+t^2 ∈ Ioc 0 1 then f (spark (knot x t)) else 0

lemma beat_turn (f : ℂ → ℂ) (x t : ℝ) :
    beat f x t = beat (fun u => f (-u)) (-t) x := by
  have e : knot x t = Complex.I * knot (-t) x := by
    unfold knot; push_cast
    linear_combination (t : ℂ) * Complex.I_sq
  have : spark (knot x t) = -spark (knot (-t) x) := by
    rw [e,spark,map_mul,Complex.conj_I,neg_mul,div_neg,
      mul_div_mul_left _ _ Complex.I_ne_zero]
    rfl
  rw [beat,beat,this,neg_sq,add_comm]

private lemma nn (h : Chime f C) : 0 ≤ C :=
  (norm_nonneg _).trans (h.bulk 0 (by simp))

private lemma flip (h : Chime f C) : Chime (fun u => f (-u)) C := by
  refine ⟨fun u hu => h.bulk _ (by simpa), fun u v hu hv => ?_⟩
  exact (h.swing _ _ (by simpa) (by simpa)).trans_eq
    (by rw [← neg_sub',norm_neg])

lemma beat_bound (h : Chime f C) (x t) : ‖beat f x t‖ ≤ C := by
  rw [beat]; split
  · exact h.bulk _ (spark_le _)
  · simpa using nn h

lemma beat_meas (h : Chime f C) : Measurable (Function.uncurry (beat f)) := by
  let D := {x : ℂ | ‖x‖ ≤ 1}
  have hl : LipschitzWith ⟨C,nn h⟩ (fun x : D => f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    exact h.swing _ _ x.property y.property
  have hm : Measurable (fun p : ℝ × ℝ => spark (knot p.1 p.2)) := by
    unfold spark knot
    fun_prop
  exact Measurable.ite (by measurability)
    (hl.continuous.measurable.comp (hm.subtype_mk (h := fun _ => spark_le _))) measurable_const

private lemma knot_nz (h : 0 < x^2+t^2) : knot x t ≠ 0 :=
  Complex.normSq_pos.mp (by simpa [knot, Complex.normSq_apply,sq,add_comm] using h)

private def dialer (x t : ℝ) := 8 * t / (|x|+|t|)

private lemma dial_span (x t) : |dialer x t| ≤ 8 := by
  rcases eq_or_ne t 0 with rfl|h
  · simp [dialer]
  have h0 : 0 < |x|+|t| := by positivity
  rw [dialer,abs_div,abs_mul,abs_of_pos h0,div_le_iff₀ h0]
  norm_num

private lemma knots (x t) : (|x|+|t|)/2 ≤ ‖knot x t‖ := by
  have hr := Complex.abs_re_le_norm (knot x t)
  have hi := Complex.abs_im_le_norm (knot x t)
  simp [knot] at *
  linarith

private lemma norm_pos₁ (h : 0 < x^2+t^2) : 0 < |x|+|t| := by
  rcases eq_or_ne x 0 with rfl|hn
  · have ht : t ≠ 0 := by rintro rfl; norm_num at h
    positivity
  · positivity

private lemma chord {a b : ℝ} (ha : 0 < x^2+a^2) (hb : 0 < x^2+b^2) (h : a ≤ b) :
    ‖spark (knot x a) - spark (knot x b)‖ ≤ dialer x b - dialer x a := by
  have e : spark (knot x a) - spark (knot x b) =
      2*Complex.I*x * ((b-a : ℝ) : ℂ) / (conj (knot x a) * conj (knot x b)) := by
    rw [spark,spark,div_sub_div _ _ (by simpa using knot_nz ha) (by simpa using knot_nz hb)]
    congr 1
    simp [knot]
    ring
  have h1 := norm_pos₁ ha
  have h2 := norm_pos₁ hb
  have h3 := sub_nonneg.mpr h
  rw [e,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    Complex.norm_conj,Complex.norm_conj,Complex.norm_of_nonneg h3,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  have := norm_pos_iff.mpr (knot_nz hb)
  grw [← knots,← knots]
  unfold dialer
  field_simp
  have : a*|b| ≤ b*|a| := by
    rcases le_total b 0 with hb|hb
    · rw [abs_of_nonpos hb,abs_of_nonpos (h.trans hb)]
      exact le_of_eq (by ring)
    · rw [abs_of_nonneg hb,mul_comm]
      gcongr
      exact le_abs_self _
  linarith

private lemma core {a b : ℝ} (ha : x^2+a^2 ≤ 1) (hb : x^2+b^2 ≤ 1)
    (h : a ≤ b) (hf : Chime f C) :
    ‖beat f x a - beat f x b‖ ≤ C * (dialer x b - dialer x a) := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  rcases lt_or_ge 0 (x^2+a^2) with na|na
  · rcases lt_or_ge 0 (x^2+b^2) with nb|nb
    · rw [beat,beat,_root_.ite_eq_left (show _ ∈ Ioc _ _ from ⟨na,ha⟩),
        _root_.ite_eq_left (show _ ∈ Ioc _ _ from ⟨nb,hb⟩)]
      exact (hf.swing _ _ (spark_le _) (spark_le _)).trans
        (mul_le_mul_of_nonneg_left (chord na nb h) (nn hf))
    · obtain rfl : b = 0 := by nlinarith
      obtain rfl : x = 0 := by nlinarith
      grw [norm_sub_le,beat_bound hf,beat_bound hf]
      have e : dialer 0 a = -8 := by
        rw [dialer,abs_zero,zero_add,abs_of_neg hlt]
        field_simp [hlt.ne]
      rw [e,dialer]; simp; linarith [nn hf]
  · obtain rfl : a = 0 := by nlinarith
    obtain rfl : x = 0 := by nlinarith
    grw [norm_sub_le,beat_bound hf,beat_bound hf]
    have e : dialer 0 b = 8 := by
      rw [dialer,abs_zero,zero_add,abs_of_pos hlt]
      field_simp
    rw [e,dialer]; simp; linarith [nn hf]

private def rise (x t : ℝ) : ℝ :=
  if x^2+t^2 ≤ 1 then dialer x t else if t < 0 then -10 else 10

private lemma rise_span (x t) : |rise x t| ≤ 10 := by
  rw [rise]
  split
  · exact (dial_span x t).trans (by norm_num)
  · split <;> norm_num

private lemma slope {a b : ℝ} (hf : Chime f C) (h : a ≤ b) :
    ‖beat f x a - beat f x b‖ ≤ C * (rise x b - rise x a) := by
  have hC := nn hf
  rw [rise,rise]
  by_cases ha : x^2+a^2 ≤ 1 <;> by_cases hb : x^2+b^2 ≤ 1 <;> simp only [ha,hb,↓reduceIte]
  · exact core ha hb h hf
  · rw [_root_.ite_eq_right (by nlinarith)]
    grw [norm_sub_le,beat_bound hf,beat_bound hf,(abs_le.mp (dial_span x a)).2]
    linarith
  · rw [_root_.ite_eq_left (by nlinarith)]
    grw [norm_sub_le,beat_bound hf,beat_bound hf,← (abs_le.mp (dial_span x b)).1]
    linarith
  · simp only [beat,mem_Ioc,ha,hb,and_false,↓reduceIte,sub_zero,norm_zero]
    refine mul_nonneg hC ?_
    split_ifs <;> linarith

/-! ## Progression quadrature -/

abbrev pad : Set ℝ := Icc (-1) 1

private lemma iv (hf : Chime f C) (x : ℝ) : Integrable (beat f x) := by
  have m : Measurable (beat f x) :=
    (beat_meas hf).comp (measurable_const.prodMk measurable_id)
  have h : IntegrableOn (beat f x) pad :=
    Integrable.of_bound m.aestronglyMeasurable C (Eventually.of_forall (beat_bound hf x))
  refine (h.integrable_indicator measurableSet_Icc).congr
    (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ pad
  · exact indicator_of_mem ht _
  rw [indicator_of_notMem ht,beat,_root_.ite_eq_right]
  rintro ⟨_,h⟩
  exact ht ⟨by nlinarith,by nlinarith⟩

private lemma edge {a b : ℝ} (hab : a ≤ b) (hf : Chime f C) (x : ℝ) :
    ‖(b-a : ℂ) * beat f x a - ∫ t in a..b, beat f x t‖ ≤
      C * (rise x b - rise x a) * (b-a) := by
  have point (t) (ht : t ∈ Ioc a b) :
      ‖beat f x a - beat f x t‖ ≤ C * (rise x b - rise x a) :=
    (slope hf ht.1.le).trans (by
      linarith [(norm_nonneg _).trans (slope (x := x) hf ht.2)])
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top point
  rw [integral_sub (integrable_const _) (iv hf x).integrableOn,setIntegral_const,
    Real.volume_real_Ioc_of_le hab,Complex.real_smul,Complex.ofReal_sub] at h
  rwa [intervalIntegral.integral_of_le hab]

private lemma tally (hf : Chime f C) (x : ℝ) (u : ℕ → ℝ) (n : ℕ)
    {d : ℝ} (hd : 0 < d) (start : u 0 ≤ -1) (stop : 1 ≤ u n)
    (step : ∀ i, u (i+1) - u i = d) :
    ‖∑ i ∈ Finset.range n, beat f x (u i) - (d : ℂ)⁻¹ * ∫ t in pad, beat f x t‖ ≤
      20 * C := by
  have e : ∑ i ∈ Finset.range n, (∫ t in u i..u (i+1), beat f x t)
      = ∫ t in pad, beat f x t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => (iv hf x).intervalIntegrable),
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc start stop) (fun t ht => ?_)
    rw [beat,_root_.ite_eq_right]
    rintro ⟨-,h⟩; exact ht.2 ⟨by nlinarith,by nlinarith⟩
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hd')
  rw [← norm_mul,mul_sub,mul_inv_cancel_left₀ hd',
    Finset.mul_sum,← e,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (g := fun i => C * (rise x (u (i+1)) - rise x (u i)) * d)
    (fun i _ => ?_)).trans ?_)
  · rw [← step i,Complex.ofReal_sub]
    exact edge (by linarith [step i]) hf x
  · rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_range_sub (fun i => rise x (u i)),
      Complex.norm_of_nonneg hd.le,mul_comm d,mul_comm 20]
    have := nn hf
    gcongr
    linarith [(abs_le.mp (rise_span x (u n))).2,(abs_le.mp (rise_span x (u 0))).1]

variable {N : ℕ+} {A B : ℝ}

def base (r : ZMod N) (w A : ℝ) := ⌊(-A-w-r.val)/N⌋
def width (N : ℕ+) (A : ℝ) := ⌊2*A/N⌋₊ + 2

def band (r : ZMod N) (w A : ℝ) : ℕ ↪ ℤ where
  toFun i := N * (base r w A+i) + r.val
  inj' := fun _ _ e => Int.ofNat_inj.mp (add_left_cancel
    (mul_left_cancel₀ (by positivity) (add_right_cancel e)))

def fringe (r : ZMod N) (w A : ℝ) : Finset ℤ :=
  (Finset.range (width N A)).map (band r w A)

lemma fringe_cast {r : ZMod N} {w : ℝ} {c : ℤ} (hc : c ∈ fringe r w A) :
    (c : ZMod N) = r := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp hc
  simp [band]

private lemma sandwich (r : ZMod N) (w A : ℝ) :
    (N : ℝ) * base r w A + r.val + w ≤ -A ∧
    A < (N : ℝ) * ((base r w A : ℝ) + width N A) + r.val + w := by
  have hN : 0 < (N : ℝ) := by positivity
  have l := (le_div_iff₀ hN).mp (Int.floor_le ((-A-w-r.val)/N))
  have u := (div_lt_iff₀ hN).mp (Int.lt_floor_add_one ((-A-w-r.val)/N))
  have n := (div_lt_iff₀ hN).mp (Nat.lt_floor_add_one (2*A/N))
  unfold width base
  push_cast
  constructor <;> linarith

lemma fringe_mem (hA : 0 < A) {r : ZMod N} {w : ℝ} {c : ℤ}
    (hc : (c : ZMod N) = r) (hp : |((c : ℝ)+w)/A| ≤ 1) :
    c ∈ fringe r w A := by
  obtain ⟨i,hi⟩ : (N : ℤ) ∣ c-r.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hc]
  rw [sub_eq_iff_eq_add] at hi
  subst c
  push_cast at hp
  rw [abs_le, le_div_iff₀ hA,div_le_iff₀ hA] at hp
  obtain ⟨l,u⟩ := sandwich r w A
  have hN : 0 < (N : ℝ) := by positivity
  have h : base r w A ≤ i := by
    exact_mod_cast (le_of_mul_le_mul_left (by linarith) hN : (base r w A : ℝ) ≤ i)
  have k : i < base r w A + width N A := by
    exact_mod_cast (lt_of_mul_lt_mul_left (by linarith) hN.le :
      (i:ℝ) < (base r w A : ℝ) + width N A)
  refine Finset.mem_map.mpr ⟨(i-base r w A).toNat,Finset.mem_range.mpr (by omega),?_⟩
  simp [band,Int.toNat_of_nonneg (sub_nonneg.mpr h)]

private lemma size (hA : 0 < A) (r : ZMod N) (w) :
    ((fringe r w A).card : ℝ) ≤ 2*A + 2 := by
  rw [fringe,Finset.card_map,Finset.card_range,width]
  push_cast
  gcongr
  exact (Nat.floor_le (by positivity)).trans
    (div_le_self (by positivity) (by exact_mod_cast N.pos))

private lemma line (hf : Chime f C) (x : ℝ) (hA : 0 < A) (r : ZMod N) (w : ℝ) :
    ‖∑ c ∈ fringe r w A, beat f x ((c+w)/A)
      - (A:ℂ)/N * ∫ t in pad, beat f x t‖ ≤ 20 * C := by
  rw [fringe,Finset.sum_map,
    show (A:ℂ)/N = ((N/A : ℝ) : ℂ)⁻¹ by push_cast; rw [inv_div]]
  obtain ⟨l,u⟩ := sandwich r w A
  refine tally hf x (fun i => ((band r w A i : ℝ)+w)/A) _ (by positivity) ?_ ?_ ?_
  · simpa [div_le_iff₀ hA,band] using l
  · simpa [le_div_iff₀ hA,band] using u.le
  · intro i; simp [band]; ring

private lemma cross (hf : Chime f C) (t : ℝ) (hA : 0 < A) (r : ZMod N) :
    ‖∑ c ∈ fringe r 0 A, beat f (c/A) t
      - (A:ℂ)/N * ∫ x in pad, beat f x t‖ ≤ 20 * C := by
  simp only [beat_turn f _ t]
  simpa only [add_zero] using line (flip hf) (-t) hA r 0

def area (f : ℂ → ℂ) := ∫ t in pad, ∫ x in pad, beat f x t

private lemma ix (hf : Chime f C) :
    IntegrableOn (fun t => ∫ x in pad, beat f x t) pad := by
  exact (Integrable.of_bound (beat_meas hf).aestronglyMeasurable C
    (Eventually.of_forall fun _ => beat_bound hf _ _) :
    Integrable _ ((volume.restrict pad).prod (volume.restrict pad))).integral_prod_right

private lemma sweep (hf : Chime f C) (hA : 0 < A) (r : ZMod N) :
    ‖(∑ c ∈ fringe r 0 A, ∫ t in pad, beat f (c/A) t)
      - (A:ℂ)/N * area f‖ ≤ 40 * C := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := pad) measure_Icc_lt_top (fun t _ => cross hf t hA r)
  rw [integral_sub (integrable_finsetSum _ (fun _ _ => (iv hf _).integrableOn))
    ((ix hf).integrable.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun _ _ => (iv hf _).integrableOn)] at h
  refine h.trans_eq ?_
  norm_num [pad]; ring

def drum (f : ℂ → ℂ) (A B : ℝ) (w : ℤ → ℝ) (r : ZMod N × ZMod N) : ℂ :=
  ∑ c ∈ fringe r.1 0 A, ∑ d ∈ fringe r.2 (w c) B, beat f (c/A) ((d+w c)/B)

lemma quadrature (hf : Chime f C) (hA : 0 < A) (hB : 0 < B)
    (w) (r : ZMod N × ZMod N) :
    ‖drum f A B w r - (A:ℂ)*B/N^2 * area f‖ ≤
      40 * C * (1+A+B) := by
  have hC := nn hf
  rw [show (A:ℂ)*B/N^2 * area f = (B:ℂ)/N * ((A:ℂ)/N * area f) by ring,
      show 40*C*(1+A+B) = (2*A+2)*(20*C) + B*(40*C) by ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((B:ℂ)/N * ∑ c ∈ fringe r.1 0 A, ∫ t in pad, beat f (c/A) t)
    _).trans (add_le_add ?_ ?_)
  · rw [drum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun _ _ => line hf _ hB _ _)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (size hA _ _) (by positivity)
  · rw [← mul_sub,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_of_nonneg hB.le]
    exact mul_le_mul (div_le_self hB.le (by exact_mod_cast N.pos))
      (sweep hf hA _) (norm_nonneg _) hB.le

/-! ## The area for constant colors -/

open scoped ComplexOrder

def mass : ℂ := area (fun _ => 1)

lemma area_const (a : ℂ) : area (fun _ => a) = mass * a := by
  have e (x t) : beat (fun _ => a) x t = beat (fun _ => 1) x t * a := by
    unfold beat; split <;> simp
  simp only [mass,area,e,integral_mul_const]

lemma mass_pos : 0 < mass := by
  have hf : Chime (fun _ => 1) 1 :=
    ⟨by simp, fun _ _ _ _ => by simp⟩
  have hi : IntegrableOn (Function.uncurry (beat (fun _ => 1))) (pad ×ˢ pad) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact Integrable.of_bound (beat_meas hf).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => beat_bound hf _ _)
  let J : Set ℝ := Ioc 0 (1/2)
  have h : J ⊆ pad := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc (by norm_num) (by norm_num))
  have p : 0 < ∫ v in pad ×ˢ pad, Function.uncurry (beat (fun _ => 1)) v := by
    refine lt_of_lt_of_le ?_ (setIntegral_mono_set (s := J ×ˢ J) hi
      (Eventually.of_forall fun v => by
        change 0 ≤ beat _ _ _; unfold beat; split <;> simp)
      (Eventually.of_forall (fun _ hv => ⟨h hv.1,h hv.2⟩)))
    have e : EqOn (Function.uncurry (beat (fun _ => 1))) (fun _ => 1) (J ×ˢ J) := by
      rintro ⟨x,t⟩ ⟨⟨hx,hx'⟩,⟨ht,ht'⟩⟩
      change beat _ x t = 1
      rw [beat, _root_.ite_eq_left]
      constructor <;> nlinarith
    rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) e,
      setIntegral_const]
    simp [Measure.real, Measure.volume_eq_prod]
  rw [IntegrableOn] at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi p
  rwa [integral_prod_symm _ hi] at p

end Drum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
