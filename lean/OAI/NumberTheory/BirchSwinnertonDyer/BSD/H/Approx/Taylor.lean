module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
open H2 Set _root_.Filter Filter MeasureTheory
open scoped Topology

section Stochastic

variable {X : Type*} [Lattice X] [Shifted X] [FiniteArea X] {y z : X}

/-- Inclusive tail comparison (argument as in `P2` calls). -/
lemma displacement_tail (x : X) (h : y ≤ z) (t : ℝ) :
    disp x y (Ici t) ≤ disp x z (Ici t) := by
  have grad (v : X) (a b : ℝ) :
      (b-a) * -((disp x v (Ici a)).toReal) ≤ gap v (shift b x) - gap v (shift a x) := by
    rw [← disp_call, ← disp_call]
    exact P2.subgradient_call measurable_id' (disp_integrable ..) _ _
  obtain ⟨s, sm, l, hs⟩ := exists_seq_strictMono_tendsto t
  have eq : Ici t = ⋂ n, Ici (s n) := by
    ext
    rw [mem_iInter]
    exact ⟨fun e n => (l n).le.trans e, fun e => le_of_tendsto' hs e⟩
  have anti : Antitone (fun n => Ici (s n)) :=
    fun _ _ e => Ici_subset_Ici.mpr (sm.monotone e)
  conv_rhs => rw [eq, anti.measure_iInter
    (fun _ => measurableSet_Ici.nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  refine le_iInf fun n => (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (le_of_mul_le_mul_left ?_ (sub_pos.mpr (l n)))
  linarith only [grad y t (s n), grad z (s n) t,
    gap_rect h (monotone_shift_left x (l n).le)]

lemma displacement_upper (x : X) (h : y ≤ z) {S : Set ℝ} (m : MeasurableSet S)
    (up : IsUpperSet S) : disp x y S ≤ disp x z S := by
  rw [m.measure_eq_iSup_isCompact (disp x y)]
  refine iSup_le fun K => iSup_le fun hs => iSup_le fun hc => ?_
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨t, mem, low⟩ := hc.exists_isLeast ne
  exact le_trans (measure_mono low) ((displacement_tail x h t).trans
    (measure_mono fun _ he => up he (hs mem)))

lemma displacement_lower (x : X) (h : y ≤ z) {S : Set ℝ} (m : MeasurableSet S)
    (lo : IsLowerSet S) : disp x z S ≤ disp x y S := by
  rw [← compl_compl S, measure_compl m.compl (measure_ne_top _ _),
    measure_compl m.compl (measure_ne_top _ _), disp_univ, disp_univ]
  exact tsub_le_tsub_left (displacement_upper x h m.compl lo.compl) _

private lemma integral_layer_le {μ ν : Measure ℝ} {f : ℝ → ℝ}
    (i : Integrable f μ) (j : Integrable f ν) (pos : ∀ r, 0 ≤ f r)
    (h : ∀ t, μ {r | t ≤ f r} ≤ ν {r | t ≤ f r}) :
    ∫ r, f r ∂μ ≤ ∫ r, f r ∂ν := by
  have step (p : Measure ℝ) (a : Integrable f p) :=
    (ofReal_integral_eq_lintegral_ofReal a (.of_forall pos)).trans
      (lintegral_eq_lintegral_meas_le p (.of_forall pos) a.aemeasurable)
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg pos), step μ i, step ν j]
  exact lintegral_mono h

lemma displacement_mono {x : X} (h : y ≤ z) {f : ℝ → ℝ} (m : Monotone f)
    (i : Integrable f (disp x y)) (j : Integrable f (disp x z)) :
    ∫ r, f r ∂disp x y ≤ ∫ r, f r ∂disp x z := by
  have step (μ : Measure ℝ) (hi : Integrable f μ) :
      (∫ r, f r ∂μ) = (∫ r, max (f r) 0 ∂μ) - (∫ r, max (-f r) 0 ∂μ) := by
    refine Eq.trans ?_ (integral_sub hi.pos_part hi.neg.pos_part)
    exact integral_congr_ae (.of_forall fun _ => (posPart_sub_negPart _).symm)
  rw [step _ i, step _ j]
  refine sub_le_sub (integral_layer_le i.pos_part j.pos_part (fun _ => le_max_right ..) ?_)
    (integral_layer_le j.neg.pos_part i.neg.pos_part (fun _ => le_max_right ..) ?_)
  · intro t
    exact displacement_upper x h
      (measurableSet_le measurable_const (m.measurable.max measurable_const))
      (fun _ _ e l => l.trans (max_le_max (m e) le_rfl))
  · intro t
    exact displacement_lower x h
      (measurableSet_le measurable_const (m.measurable.neg.max measurable_const))
      (fun _ _ e l => l.trans (max_le_max (neg_le_neg (m e)) le_rfl))

end Stochastic

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
  {x y z : X} {u d j a b c C : ℝ}

/-- `a` is the pressure at separation `d`. -/
structure Moment (x y : X) (d a : ℝ) : Prop where
  integrable : Integrable (fun r => Real.exp (r/d)) (disp x y)
  integral : (∫ r, Real.exp (r/d) ∂disp x y) = Real.exp (a/d)

namespace Moment

open Real (exp)

lemma shift_both (h : Moment x y d a) (r s : ℝ) :
    Moment (shift r x) (shift s y) d (a + (s-r)) := by
  constructor
  · rw [disp_shift, integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, add_div, Real.exp_add]
    exact h.integrable.mul_const _
  · rw [disp_shift, integral_map (by fun_prop) (by fun_prop)]
    simp only [add_div, Real.exp_add, integral_mul_const, h.integral]

lemma shift_right (h : Moment x y d a) (s : ℝ) :
    Moment x (shift s y) d (a + s) := by simpa using h.shift_both 0 s

lemma shift_left (h : Moment x y d a) (s : ℝ) :
    Moment (shift s x) y d (a - s) := by simpa [sub_eq_add_neg] using h.shift_both s 0

lemma mono (hd : 0 < d) (h : Moment x y d a) (k : Moment x z d b)
    (l : y ≤ z) : a ≤ b := by
  rw [← div_le_div_iff_of_pos_right hd, ← Real.exp_le_exp,
    ← h.integral, ← k.integral]
  exact displacement_mono l (fun _ _ e =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right e hd.le)) h.integrable k.integrable

private def rem (d r : ℝ) : ℝ := exp (r/d) - 1 - r/d - r^2/(2*d^2)

private lemma rem_mono (hd : 0 < d) : Monotone (rem d) := by
  refine monotone_of_hasDerivAt_nonneg
    (f' := fun r => (exp (r/d)-1-r/d)/d) (fun r => ?_)
    (fun r => div_nonneg (by linarith [Real.add_one_le_exp (r/d)]) hd.le)
  have D := (hasDerivAt_id' r).div_const d
  convert!  ((D.exp.sub_const 1).sub D).sub
    (((hasDerivAt_id' r).pow 2).div_const (2*d^2)) using 1
  field_simp
  ring

private lemma irem (h : Moment x y d a) : Integrable (rem d) (disp x y) :=
  ((h.integrable.sub (integrable_const 1)).sub
    ((disp_integrable ..).div_const _)).sub ((disp_integrable_sq ..).div_const _)

variable (mass1 : mass X = 1)
include mass1

private lemma rem_eq [Tight X] (h : Moment x y d a) :
    (∫ r, rem d r ∂disp x y) =
      exp (a/d) - 1 - (vol y - vol x)/d - dist x y ^ 2 / (2*d^2) := by
  have I := h.integrable
  have U := integrable_const (μ:=disp x y) (1:ℝ)
  have V := (disp_integrable x y).div_const d
  unfold rem
  erw [integral_sub ((I.sub U).sub V) ((disp_integrable_sq ..).div_const _),
    integral_sub (I.sub U) V, integral_sub I U,
    integral_div, integral_div, h.integral, disp_mean,
    (near x y).disp_sq, integral_const, disp_real_univ, mass1, one_smul]

private lemma bracket [Tight X] (hd : 0 < d) (h : Moment x y d a) (k : Moment x z d a)
    (center : vol x = vol z) (hc : 0 ≤ c) (cs : c ≤ d)
    (lo : shift (-c) z ≤ y) (hi : y ≤ shift c z) :
    |d * (vol z - vol y) - (dist x y ^ 2 - dist x z ^ 2)/2| ≤
      2*d*c * (exp (a/d) - 1) + 2*c^2 * exp (a/d) := by
  let R (w : X) := d^2 * ∫ r, rem d r ∂disp x w
  have mono {v w : X} {p q : ℝ} (l : Moment x v d p) (r : Moment x w d q) (e : v ≤ w) :
      R v ≤ R w :=
    mul_le_mul_of_nonneg_left (displacement_mono e (rem_mono hd) l.irem r.irem) (sq_nonneg _)
  have rform {v : X} {p} (l : Moment x v d p) :
      R v = d^2*(exp (p/d)-1) - d*(vol v - vol z) - dist x v ^ 2/2 := by
    unfold R
    rw [l.rem_eq mass1, center]
    field_simp
  have eq : R y - R z =
      d * (vol z - vol y) - (dist x y ^ 2 - dist x z ^ 2)/2 := by rw [rform h,rform k]; ring
  rw [← eq]
  have H := k.shift_right c
  have L := k.shift_right (-c)
  calc |R y - R z|
    _ ≤ R (shift c z) - R (shift (-c) z) := by
      rw [abs_sub_le_iff]
      exact ⟨sub_le_sub (mono h H hi) (mono L k (shift_le_self (neg_nonpos.mpr hc) z)),
        sub_le_sub (mono k H (le_shift_self hc z)) (mono L h lo)⟩
    _ = d^2 * exp (a/d) * (exp (c/d) - exp (-c/d)) - 2*d*c := by
      rw [rform H, rform L, dist_sq_shift_right, dist_sq_shift_right,
        center, vol_shift, vol_shift, mass1, add_div a, add_div a, Real.exp_add, Real.exp_add]
      ring
    _ ≤ d^2 * exp (a/d) * (2*(c/d) + 2*(c/d)^2) - 2*d*c := by
      gcongr
      have hb : |c/d| ≤ 1 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ c/d)]
        exact (div_le_one hd).mpr cs
      linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hb)).2,
        Real.add_one_le_exp (-c/d), sq_nonneg (c/d), neg_div d c]
    _ = _ := by field_simp; ring

omit mass1 in
private lemma small_exp (hj : 2 ≤ j) (w : ℝ) :
    exp (w/j) ≤ 1 + w/j + 4/j^2*(exp w + exp (-w)) := by
  have jpos : 0 < j := by linarith
  have f (v : ℝ) (hv : 0 ≤ v) :
      exp (v/j) + exp (-(v/j)) - 2 ≤ 4/j^2*exp v := by
    have low : 1 ≤ exp (v/j) := Real.one_le_exp (by positivity)
    have h : exp (v/j) - 1 ≤ (2/j)*exp (v/2) := by
      have hc := convexOn_exp.2 (mem_univ (v/2)) (mem_univ 0)
        (show 0 ≤ 2/j from by positivity) (sub_nonneg.mpr ((div_le_one jpos).mpr hj))
        (add_sub_cancel ..)
      rw [smul_eq_mul, show (2/j)*(v/2) = v/j by ring,
        smul_zero, add_zero, smul_eq_mul, smul_eq_mul, Real.exp_zero] at hc
      linarith [show 0 ≤ 2/j from by positivity]
    calc
      _ = (exp (v/j) - 1)^2 / exp (v/j) := by
        rw [Real.exp_neg]
        field_simp
        ring
      _ ≤ (exp (v/j) - 1)^2 := div_le_self (sq_nonneg _) low
      _ ≤ ((2/j)*exp (v/2))^2 := pow_le_pow_left₀ (sub_nonneg.mpr low) h _
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hn := Real.add_one_le_exp (-(w/j))
  rcases le_total 0 w with hw|hw
  · linarith [f w hw, show 0 ≤ 4/j^2 * exp (-w) by positivity]
  · have h := f (-w) (by linarith)
    rw [neg_div, neg_neg] at h
    linarith [show 0 ≤ 4/j^2 * exp w by positivity]

private lemma small (hj : 2 ≤ j) (center : vol x = vol z)
    (f : Moment x z (u*j) a) (g : Moment x z u b) (h : Moment z x u c) :
    exp (a/(u*j)) ≤ 1 + 4/j^2 * (exp (b/u) + exp (c/u)) := by
  have k : Integrable (fun r => exp (-(r/u))) (disp x z) := by
    have := h.integrable
    rw [disp_swap x z, integrable_map_measure (by fun_prop) (by fun_prop)] at this
    simpa [Function.comp_def, neg_div] using this
  rw [← f.integral, ← g.integral, ← h.integral, disp_swap x z,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [neg_div]
  have p := integrable_const (μ:=disp x z) (1:ℝ)
  have q := (disp_integrable x z).div_const (u*j)
  have le := integral_mono f.integrable
    ((p.add q).add ((g.integrable.add k).const_mul (4/j^2)))
    (fun r => by simpa only [Pi.add_apply, ← div_div] using small_exp hj (r/u))
  erw [integral_add (p.add q) ((g.integrable.add k).const_mul _),
    integral_add p q, integral_div, disp_mean, center, sub_self, zero_div, add_zero,
    integral_const, disp_real_univ, mass1, one_smul,
    integral_const_mul, integral_add g.integrable k] at le
  exact le

variable [Tight X] {B : ℝ}

private lemma matching (hj : 2 ≤ j) (upos : 0 < u) (center : vol x = vol z)
    (h : Moment x y (u*j) a) (k : Moment x z (u*j) a)
    (plus : Moment x z u b) (minus : Moment z x u c)
    (hp : b ≤ u*C) (hm : c ≤ u*C)
    (bp : 0 ≤ B) (big : 2*B ≤ u*j)
    (lo : shift (-(2*B)) z ≤ y) (hi : y ≤ shift (2*B) z) :
    |j * (vol z - vol y) - (dist x y ^ 2 - dist x z ^ 2)/(2*u)| ≤
      (4*B*(8*exp C))/j + (8*B^2*(1+8*exp C))/u := by
  have jp : 0 < j := by linarith
  have m : exp (a/(u*j)) - 1 ≤ 8*exp C / j^2 := by
    have l := small mass1 hj center k plus minus
    apply (sub_le_iff_le_add'.mpr l).trans
    calc
      _ ≤ 4/j^2 * (exp C + exp C) := by
        gcongr
        · exact (div_le_iff₀' upos).mpr hp
        · exact (div_le_iff₀' upos).mpr hm
      _ = _ := by ring
  have m' : exp (a/(u*j)) ≤ 1+8*exp C :=
    sub_le_iff_le_add'.mp (m.trans (div_le_self (by positivity) (by nlinarith [hj])))
  apply le_of_mul_le_mul_left _ upos
  conv_lhs => lhs; rw [← abs_of_pos upos]
  rw [← abs_mul, mul_sub, ← mul_assoc]
  rw [← div_div, mul_div_cancel₀ _ upos.ne']
  apply (bracket mass1 (by positivity) h k center (by positivity) big lo hi).trans
  calc
    _ ≤ 2*(u*j)*(2*B) * (8*exp C / j^2) + 2*(2*B)^2 * (1+8*exp C) :=
      add_le_add (mul_le_mul_of_nonneg_left m (by positivity))
        (mul_le_mul_of_nonneg_left m' (by positivity))
    _ = _ := by field_simp; ring

omit [Tight X] in
lemma volume (hd : 0 < d) (h : Moment x y d a) :
    vol y - vol x ≤ a := by
  -- Remove itself to normalize exponential moment.
  have k := h.shift_right (-a)
  rw [add_neg_cancel] at k
  have t := (disp_integrable x (shift (-a) y)).div_const d
  have le := integral_mono (t.add (integrable_const (1:ℝ))) k.integrable
    (fun r => Real.add_one_le_exp (r/d))
  erw [integral_add t (integrable_const _), integral_div, disp_mean, integral_const,
    k.integral, zero_div, Real.exp_zero, disp_real_univ, vol_shift, mass1,
    one_smul, mul_one] at le
  have g := (div_le_iff₀ hd).mp (add_le_iff_nonpos_left.mp le)
  linarith

/-- Uniform approximation. We compare `y` to reference `z` both via the
common left partner at `x`. `a` and `b` are their pressures at distance `u*j`.
Only moments against the reference in both directions at shorter distance `u`
are needed for the estimates.

Thus `j` need only be large independently of `u` (even if `u` grows much faster). -/
lemma estimate {p q v : ℝ} (hj : 2 ≤ j) (upos : 0 < u)
    (h : Moment x y (u*j) a) (k : Moment x z (u*j) b)
    (plus : Moment x z u p) (minus : Moment z x u q)
    (hp : p ≤ u*C) (hm : q ≤ u*C)
    (vx : vol x - vol z = u*v)
    (bp : 0 ≤ B) (big : 2*B ≤ u*j)
    (lo : shift (-B) z ≤ y) (hi : y ≤ shift B z) :
    |j * (a - b) - (j+v) * (vol y - vol z) -
      (dist x y ^ 2 - dist x z ^ 2)/(2*u)| ≤
      (4*B*(8*exp (2*C)))/j + (8*B^2*(1+8*exp (2*C)))/u + (2*B^2)/u := by
  have dp : 0 < u*j := mul_pos upos (by linarith)
  let r := -(u*v)
  let s := b - a
  have vr : vol (shift r x) = vol z := by rw [vol_shift,mass1]; dsimp [r]; linarith
  have sr : |s| ≤ B := by
    have l := mono dp (k.shift_right _) h lo
    have u' := mono dp h (k.shift_right _) hi
    rw [abs_le]; dsimp [s]; constructor <;> linarith
  have vy : |vol y - vol z| ≤ B := by
    have l := vol_mono lo; have u' := vol_mono hi
    rw [vol_shift,mass1] at l u'
    rw [abs_le]; constructor <;> linarith
  have n := h.shift_both r s
  rw [show a + (s-r) = b-r by dsimp [s]; ring] at n
  have l : shift (-(2*B)) z ≤ shift s y := by
    apply le_trans _ (monotone_shift _ lo)
    rw [shift_shift]; apply monotone_shift_left; linarith [(abs_le.mp sr).1]
  have u' : shift s y ≤ shift (2*B) z := by
    apply (monotone_shift _ hi).trans
    rw [shift_shift]; apply monotone_shift_left; linarith [(abs_le.mp sr).2]
  have main := matching mass1 (C:=2*C) hj upos vr n (k.shift_left r)
    (plus.shift_left r) (minus.shift_right r)
    (by dsimp [r]; linarith only [vx,hp,hm,minus.volume mass1 upos])
    (by dsimp [r]; linarith only [vx,hp,hm,plus.volume mass1 upos])
    bp big l u'
  let err := (2*s*(vol y - vol z) + s^2)/(2*u)
  have e : |err| ≤ 2*B^2/u := by
    dsimp [err]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*u), ← div_div]
    apply div_le_div_of_nonneg_right _ upos.le
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    refine (abs_add_le ..).trans ?_
    calc
      _ ≤ 2*B*B + B^2 := by rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr
      _ ≤ _ := by nlinarith
  apply le_trans _ (add_le_add main e)
  apply le_trans _ (abs_add_le ..)
  rw [dist_sq_shift_right, vr, dist_sq_shift, dist_sq_shift, vol_shift, mass1]
  apply le_of_eq
  congr 1
  dsimp [r,s,err]
  field_simp
  ring
end Moment
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
