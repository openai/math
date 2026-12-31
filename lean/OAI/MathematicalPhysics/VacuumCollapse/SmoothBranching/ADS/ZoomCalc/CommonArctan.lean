module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Inverse trigonometry on zoom discs

If sine and cosine are arcs, the angle is an arc too
(given a modest variation bound fixing the branch).
We apply this to arctangent.

For angle derivatives one can just differentiate a trigonometric identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open Ultra

variable [Zoom]

/-! ## Arctangent in K -/

omit [Zoom] in
private lemma real_abs_arctan (x : ℝ) : |Real.arctan x| ≤ Real.pi / 2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

lemma moderate_arctan (x : Hy ℝ) : Moderate (Real.arctan x) :=
  (Moderate.const (Real.pi / 2)).of_bound (.of_abs_le
    (.of_forall ((real_abs_arctan _).trans (le_abs_self _))))

omit [Zoom] in
private lemma real_arctan_lip (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x-y| := by
  rw [← one_mul |x-y|, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine (convex_univ).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (Real.hasDerivAt_arctan x).differentiableAt) (fun x _ => ?_)
    (Set.mem_univ _) (Set.mem_univ _)
  rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg x)) (by positivity)

lemma Reads.arctan {x : K} {r : Hy ℝ} (h : Reads x r) :
    Reads x.arctan (Real.arctan r) := by
  obtain ⟨y, hy⟩ := (moderate_arctan r).exists_value
  have hz : Reads x.arctan (Real.arctan (ZoomCalc.rep x)) := (moderate_arctan _).reads
  have e := (hy.sub hz).abs.le (h.sub (.rep x)).abs (.of_forall (real_arctan_lip ..))
  rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at e
  exact e ▸ hy

lemma LiftsOn.arctan {A R : Type} [Reps A R] {U : Set A} {f : A → K} (h : LiftsOn f U) :
    LiftsOn (fun x => (f x).arctan) U := by
  exact ⟨fun x => Real.arctan (h.model x), fun _ ha _ hx => (h.models ha hx).arctan⟩

namespace K

@[simp] lemma arctan_real (x : ℝ) : arctan (real x) = real (Real.arctan x) :=
  (Reads.real x).arctan.uniq (.real _)

@[simp] lemma arctan_zero : arctan 0 = 0 := by simpa using arctan_real 0

@[simp] lemma arctan_neg (x : K) : arctan (-x) = -arctan x :=
  let h := Reads.rep x
  h.neg.arctan.eq h.arctan.neg (.of_forall (Real.arctan_neg _))

lemma arctan_one : arctan 1 = pi / 4 :=
  Reads.one.arctan.eq (.div .pi_const (.ofNat 4) (by norm_num)) (.of_forall Real.arctan_one)

lemma abs_arctan_sub_arctan_le (x y : K) : |arctan x - arctan y| ≤ |x-y| :=
  let h := Reads.rep x
  let g := Reads.rep y
  (h.arctan.sub g.arctan).abs.le (h.sub g).abs (.of_forall (real_arctan_lip ..))

lemma abs_arctan_le_abs (x : K) : |arctan x| ≤ |x| := by
  simpa using abs_arctan_sub_arctan_le x 0

lemma sqrt_one_add_sq_pos (x : K) : 0 < sqrt (1+x^2) := sqrt_pos.mpr (by positivity)

lemma cos_arctan (x : K) : cos (arctan x) = 1/sqrt (1+x^2) :=
  let h := Reads.rep x
  h.arctan.cos.eq (.div .one (.sqrt (.add .one (h.pow _))) (sqrt_one_add_sq_pos x).ne')
    (.of_forall (Real.cos_arctan _))

lemma sin_arctan (x : K) : sin (arctan x) = x/sqrt (1+x^2) :=
  let h := Reads.rep x
  h.arctan.sin.eq (.div h (.sqrt (.add .one (h.pow _))) (sqrt_one_add_sq_pos x).ne')
    (.of_forall (Real.sin_arctan _))

lemma cos_arctan_pos (x : K) : 0 < cos (arctan x) := by
  rw [cos_arctan]; exact one_div_pos.mpr (sqrt_one_add_sq_pos x)

lemma sin_arctan' (x : K) : sin (arctan x) = x * cos (arctan x) := by
  rw [sin_arctan, cos_arctan, mul_one_div]

lemma tan_arctan (x : K) : sin (arctan x) / cos (arctan x) = x :=
  (div_eq_iff (cos_arctan_pos x).ne').mpr (sin_arctan' x)

lemma arctan_lt_pi_div_two (x : K) : arctan x < pi/2 := by
  refine lt_of_le_of_ne ((Reads.rep x).arctan.le (.div .pi_const (.ofNat 2) two_ne_zero)
    (.of_forall (Real.arctan_lt_pi_div_two _).le)) ?_
  intro e
  apply (cos_arctan_pos x).ne'
  rw [e, cos_pi_div_two]

lemma neg_pi_div_two_lt_arctan (x : K) : -(pi/2) < arctan x := by
  rw [neg_lt, ← arctan_neg]
  exact arctan_lt_pi_div_two _

lemma abs_arctan_lt (x : K) : |arctan x| < pi/2 :=
  abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

lemma cos_pos_of_abs_lt_pi_div_two {x : K} (h : |x| < pi/2) : 0 < cos x := by
  rw [← sin_pi_div_two_sub]
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  refine sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₂) ?_
  calc
    _ < pi/2 - -(pi/2) := by gcongr
    _ = pi := by rw [sub_neg_eq_add, add_halves]

lemma arctan_tan {x : K} (h : |x| < pi/2) :
    arctan (sin x / cos x) = x := by
  have hs := Reads.rep x
  refine (hs.sin.div hs.cos (cos_pos_of_abs_lt_pi_div_two h).ne').arctan.eq hs ?_
  filter_upwards [hs.abs.ev_lt (.div .pi_const (.ofNat 2) two_ne_zero) h] with i hi
  rw [← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (abs_lt.mp hi).1 (abs_lt.mp hi).2

lemma arctan_eq {x y : K} (hy : |y| < pi/2) (h : sin y = x * cos y) :
    arctan x = y :=
  let e : sin y / cos y = x := (div_eq_iff (cos_pos_of_abs_lt_pi_div_two hy).ne').mpr h
  e ▸ arctan_tan hy

lemma arctan_strictMono : StrictMono arctan := by
  intro x y h
  have hx := Reads.rep x
  have hy := Reads.rep y
  refine lt_of_le_of_ne (hx.arctan.le hy.arctan
    ((hx.ev_lt hy h).mono fun g => Real.arctan_mono g.le)) ?_
  intro e
  exact h.ne (by rw [← tan_arctan x, e, tan_arctan y])

lemma arctan_pos {x : K} : 0 < arctan x ↔ 0 < x := by
  simpa using (arctan_strictMono.lt_iff_lt (a:=0) (b:=x))

end K

/-! ## Recovering an arc from cosine and sine -/

lemma Price.arctan (x : K) : Price 0 (K.arctan x) :=
  price_abs_iff.mp ((show Price 0 (K.pi / 2) by zprice []).of_le
    (abs_nonneg _) (K.abs_arctan_lt x).le)

lemma Price.arctan_sub {x y : K} {p : ℝ} (h : Price p (x-y)) :
    Price p (K.arctan x - K.arctan y) :=
  h.of_abs_le (K.abs_arctan_sub_arctan_le ..)

lemma Price.sub_sin {x : K} {p : ℝ} (h : Price p x) :
    Price (3*p) (x - K.sin x) := by
  rw [← price_abs_iff]
  exact Price.of_le (by zprice [h]) (abs_nonneg _) (K.abs_sub_sin_le x)

lemma High.of_one_sub_cos {x : K} (hx : |x| ≤ K.pi) (h : High 0 (1 - K.cos x)) : High 0 x := by
  have e := K.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ x two_ne_zero] at e
  rw [e, sub_sub_cancel] at h
  have hs : High 0 (K.sin (x/2)) := by zprice [h]
  obtain ⟨p, hp, hs⟩ := hs
  have hx' : Price p (x/2) :=
    hs.of_sin (by rw [abs_div, abs_of_pos (zero_lt_two' K)]; gcongr)
  exact ⟨p, hp, by zprice [hx']⟩

open Filter

private noncomputable def recover (a b : K) : ℕ → K
  | 0 => a
  | n+1 => recover a b n + K.sin (b - recover a b n)

private lemma recover_price (a b : K) : ∀ n, Price 0 (recover a b n - a)
  | 0 => by rw [recover, sub_self]; exact .zero
  | n+1 => by
    rw [recover, add_sub_right_comm]
    exact (recover_price a b n).add (.sin _)

private lemma recover_lim {a b : K} (h : High 0 (b-a)) :
    LimZ atTop (recover a b) b := by
  obtain ⟨p, hp, h⟩ := h
  have g (n : ℕ) : Price (3^n*p) (b - recover a b n) := by
    induction n with
    | zero => simpa only [pow_zero, one_mul, recover]
    | succ n ih =>
      rw [pow_succ', mul_assoc, recover, ← sub_sub]
      exact ih.sub_sin
  intro q
  have he : ∀ᶠ n : ℕ in atTop, q/p ≤ (3:ℝ)^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).eventually
      (eventually_ge_atTop (q/p))
  exact he.mono fun n hn => (g n).sub_symm.mono ((div_le_iff₀ hp).mp hn)

variable [ArcTheory] [ElemTheory]
variable {f : K → K}

/-- Recover an angle arc from its sine and cosine. -/
lemma arc_of_sin_cos
    (hs : Arc (fun t => K.sin (f t))) (hc : Arc (fun t => K.cos (f t)))
    (hw : ∀ t ∈ delta, |f t - f 0| ≤ K.pi) :
    Arc f := by
  refine arc_of_limZ (l := atTop) (g := fun n t => recover (f 0) (f t) n)
    (.of_forall fun n => ?_) (fun t ht => recover_lim ?_)
  · induction n with
    | zero => exact .const _
    | succ n ih =>
      simp only [recover, K.sin_sub]
      have hp (t) (_ : t ∈ delta) : Price 0
          (recover (f 0) (f t) n - recover (f 0) (f 0) n) :=
        (recover_price ..).sub_trans (recover_price ..).sub_symm
      exact ih.add ((hs.mul (ih.cos hp)).sub (hc.mul (ih.sin hp)))
  · have g : Arc (fun t => K.cos (f t - f 0)) := by
      simp only [K.cos_sub]
      exact (hc.mul (.const _)).add (hs.mul (.const _))
    have h := g.high_sub (fun _ _ => Price.cos _) zero_mem_delta ht
    rw [sub_self, K.cos_zero] at h
    exact h.of_one_sub_cos (hw _ ht)

/-! ## Arctangent arcs -/

omit [ArcTheory] [ElemTheory] in
lemma price_arctan_width {p : ℝ} {x : K} :
    Price p (K.sqrt (1+x^2)) ↔ p ≤ 0 ∧ Price p x := by
  zprice +sign []

omit [ArcTheory] [ElemTheory] in
lemma low_arctan_width {p : ℝ} {x : K} :
    Low p (K.sqrt (1+x^2)) ↔ 0 ≤ p ∨ Low p x := by
  zprice +sign []

lemma Arc.arctan_width {p : ℝ} (hf : Arc f)
    (h0 : 0 ≤ p ∨ Low p (f 0))
    (hw : ∀ t ∈ delta, Price p (f t - f 0)) :
    Arc (fun t => K.arctan (f t)) := by
  obtain ⟨q, hq⟩ := exists_exact (K.sqrt_one_add_sq_pos (f 0)).ne'
  have hqp := hq.price.le (low_arctan_width.mpr h0)
  obtain ⟨hle, h00⟩ := price_arctan_width.mp hq.price
  have hy (t : K) (ht : t ∈ delta) : Price q (f t) := by zprice [h00, hw _ ht, hqp]
  have hs (t : K) (ht : t ∈ delta) : Price q (K.sqrt (1+(f t)^2)) :=
    price_arctan_width.mpr ⟨hle, hy _ ht⟩
  have hy2 (t : K) (ht : t ∈ delta) : Price (2*q) (1+(f t)^2) := by zprice [hle, hy _ ht]
  have hlow : Low (2*q) (1+(f 0)^2) := by zprice [hq]
  have hs' := ((Arc.const _).add (hf.pow _)).sqrt hlow
    (fun _ ht => (hy2 _ ht).sub (hy2 _ zero_mem_delta))
  apply arc_of_sin_cos
  · simp only [K.sin_arctan]
    exact hf.div hs' hs hq.low
  · simp only [K.cos_arctan]
    exact (Arc.const _).div hs' hs hq.low
  · intro t _
    exact (abs_sub ..).trans ((add_le_add (K.abs_arctan_lt _).le
      (K.abs_arctan_lt _).le).trans (add_halves _).le)

/-- In particular arctangent preserves arcs whose oscillation has price zero. -/
lemma Arc.arctan (hf : Arc f) (hw : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => K.arctan (f t)) :=
  hf.arctan_width (.inl le_rfl) hw

lemma hol_arctan_width {p : ℝ} {x : K} (hx : 0 ≤ p ∨ Low p x) :
    Hol K.arctan (disc p x) := by
  intro f hf hw
  have h0 : High p (f 0 - x) := hw zero_mem_delta
  exact hf.arctan_width (p := p) (by zprice [h0, hx]) (fun t ht =>
    ((show High p (f t - x) from hw ht).sub_trans h0.sub_symm).price)

lemma hol_arctan (x : K) : Hol K.arctan (disc 0 x) := hol_arctan_width (.inl le_rfl)
lemma holAt_arctan (x : K) : HolAt K.arctan x := ⟨_, hol_arctan x⟩

/-! ## Derivative -/

lemma difZ_arctan (x v : K) : difZ K.arctan x v = v / (1+x^2) := by
  have h := (holAt_arctan x).hasDifZ v
  have hid : HasDifZ (fun x => x) x v v := .id
  have h₁ := h.sin
  simp only [K.sin_arctan'] at h₁
  have e := h₁.uniq (hid.mul h.cos)
  rw [K.sin_arctan'] at e
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (K.cos_arctan_pos x).ne'
  linear_combination e

lemma hasDifZ_arctan (x v : K) : HasDifZ K.arctan x v (v / (1+x^2)) := by
  rw [← difZ_arctan]
  exact (holAt_arctan x).hasDifZ _

lemma HasDifZ.arctan {X : Type} [Add X] [SMul K X] {g : X → K} {x v : X} {a : K}
    (h : HasDifZ g x v a) :
    HasDifZ (fun t => K.arctan (g t)) x v (a / (1+(g x)^2)) := by
  rw [← difZ_arctan]
  exact (holAt_arctan _).hasDifZ_comp h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
