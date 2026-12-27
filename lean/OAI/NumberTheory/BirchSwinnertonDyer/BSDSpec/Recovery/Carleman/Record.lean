module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Q

/-!
# Keeping a list of logarithmic singularities

Each list entry gives a point of ℂ and the coefficient of its logarithmic
term. We use these lists for both the potential and the Carleman primitive.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Filter InnerProductSpace
open BSD.P5.Behavior (twPartial twPartial_add twPartial_const twPartial_smul twPartial_log_norm
  twPartial_log_norm_sub twPartial_congr)
open scoped Topology

abbrev Sheet := List (ℂ × ℝ)

section Sum

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

def evalSum (ps : Sheet) (f : ℂ → E) : E :=
  (ps.map fun p => p.2 • f p.1).sum

lemma evalSum_nil (f : ℂ → E) : evalSum [] f = 0 := rfl
lemma evalSum_cons (p : ℂ × ℝ) (ps : Sheet) (f : ℂ → E) :
    evalSum (p :: ps) f = p.2 • f p.1 + evalSum ps f := by simp [evalSum]
lemma evalSum_append (ps qs : Sheet) (f : ℂ → E) :
    evalSum (ps ++ qs) f = evalSum ps f + evalSum qs f := by simp [evalSum]

lemma evalSum_toList {ι : Type*} (s : Finset ι) (e : ι → ℂ × ℝ) (f : ℂ → E) :
    evalSum (s.toList.map e) f = ∑ i ∈ s, (e i).2 • f (e i).1 := by
  rw [evalSum, List.map_map, Finset.sum_map_toList]
  rfl

lemma evalSum_zero (ps : Sheet) (f : ℂ → E) (h : ∀ p ∈ ps, f p.1 = 0) :
    evalSum ps f = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    rw [evalSum_cons, h.1, smul_zero, zero_add, ih h.2]

lemma evalSum_congr (ps : Sheet) {f g : ℂ → E} (h : ∀ p ∈ ps, f p.1 = g p.1) :
    evalSum ps f = evalSum ps g := by
  unfold evalSum
  exact congrArg _ (List.map_congr_left fun p hp => by rw [h p hp])

lemma evalSum_add (ps : Sheet) (f g : ℂ → E) :
    evalSum ps (fun z => f z + g z) = evalSum ps f + evalSum ps g := by
  induction ps with
  | nil => simp [evalSum_nil]
  | cons p ps ih =>
    simp only [evalSum_cons, smul_add, ih]
    abel

end Sum

lemma evalSum_mul (ps : Sheet) (a : ℂ) (f : ℂ → ℂ) :
    evalSum ps (fun z => a * f z) = a * evalSum ps f := by
  induction ps with
  | nil => simp [evalSum_nil]
  | cons p ps ih =>
    rw [evalSum_cons, evalSum_cons, ih, mul_add, mul_smul_comm]

def Away (ps : Sheet) (z : ℂ) : Prop := ∀ p ∈ ps, z ≠ p.1

def pulse (z w : ℂ) : ℝ := if z = w then 1 else 0

structure Current (f : ℂ → ℝ) (z b : ℂ) : Prop where
  harmonic : HarmonicAt f z
  value : twPartial f z = b

variable {f g : ℂ → ℝ} {q r : ℂ → ℂ} {s : Set ℂ} {z a b : ℂ} {ps qs : Sheet}

namespace Current

lemma const (c : ℝ) (z : ℂ) : Current (fun _ => c) z 0 :=
  ⟨harmonicAt_const c, twPartial_const ..⟩

lemma add (h : Current f z a) (k : Current g z b) :
    Current (f+g) z (a+b) :=
  ⟨h.harmonic.add k.harmonic, by rw [twPartial_add h.harmonic k.harmonic, h.value, k.value]⟩

lemma smul (h : Current f z a) (c : ℝ) : Current (c • f) z ((c:ℂ) * a) :=
  ⟨h.harmonic.const_smul, by rw [twPartial_smul h.harmonic, h.value]⟩

lemma sub (h : Current f z a) (k : Current g z b) :
    Current (f-g) z (a-b) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma congr (h : Current f z a) (he : g =ᶠ[𝓝 z] f) : Current g z a :=
  ⟨(harmonicAt_congr_nhds he).mpr h.harmonic, (twPartial_congr he).trans h.value⟩

lemma re (h : AnalyticAt ℂ q z) : Current (fun w => (q w).re) z (deriv q z) :=
  ⟨h.harmonicAt_re, BSD.P5.Behavior.twPartial_eq_deriv h.differentiableAt.hasDerivAt⟩

end Current

/-- A potential and its logarithmic derivative with singularity sheet
on `s`. Values of the potential at singularities are regularized
(pointwise removal of the logarithm itself, with its coefficient).
Derivative values on the listed set are irrelevant. -/
structure Record (s : Set ℂ) (f : ℂ → ℝ) (q : ℂ → ℂ) (ps : Sheet) : Prop where
  regular (z : ℂ) (hz : z ∈ s) :
    HarmonicAt (fun w => f w - evalSum ps (pulse z) * Real.log ‖w-z‖) z
  current (z : ℂ) (hz : z ∈ s) : Away ps z → Current f z (q z)

namespace Record

lemma mono (h : Record s f q ps) {t : Set ℂ} (ht : t ⊆ s) : Record t f q ps where
  regular z hz := h.regular z (ht hz)
  current z hz := h.current z (ht hz)

lemma zero (s : Set ℂ) : Record s (fun _ => 0) (fun _ => 0) [] where
  regular _ _ := by simp only [evalSum_nil, zero_mul, sub_zero]; exact harmonicAt_const 0
  current z _ _ := Current.const 0 z

lemma add (h : Record s f q ps) (k : Record s g r qs) :
    Record s (f+g) (q+r) (ps ++ qs) where
  regular z hz := by
    simp only [Pi.add_apply, evalSum_append]
    convert! (h.regular z hz).add (k.regular z hz) using 1
    funext w
    rw [Pi.add_apply]
    ring
  current z hz ha := (h.current z hz fun p hp => ha p (List.mem_append_left _ hp)).add
    (k.current z hz fun p hp => ha p (List.mem_append_right _ hp))

lemma difference (h : Record s f q ps) (k : Record s g r ps) {z : ℂ} (hz : z ∈ s) :
    HarmonicAt (f-g) z := by
  convert! (h.regular z hz).sub (k.regular z hz) using 1
  funext w
  simp only [Pi.sub_apply]
  ring

lemma analytic_difference (h : Record s f q ps) (k : Record s g r ps) :
    AnalyticOnNhd ℂ (twPartial (f-g)) s :=
  fun _ hz => HarmonicAt.analyticAt_complex_partial (h.difference k hz)

lemma sheet (s : Set ℂ) (ps : Sheet) (u : ℂ → ℂ → ℝ) (l : ℂ → ℂ → ℂ)
    (h : ∀ p ∈ ps, Record s (p.2 • u p.1) (p.2 • l p.1) [p]) :
    Record s (fun z => evalSum ps (fun w => u w z))
      (fun z => evalSum ps (fun w => l w z)) ps := by
  induction ps with
  | nil => exact zero s
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    simp only [evalSum_cons]
    exact h.1.add (ih h.2)

lemma single (p : ℂ × ℝ)
    (h : p.1 ∈ s → HarmonicAt (fun w => f w - Real.log ‖w-p.1‖) p.1)
    (k : ∀ z ∈ s, z ≠ p.1 → Current f z (q z)) :
    Record s (p.2 • f) (p.2 • q) [p] := by
  refine ⟨fun z hz => ?_, fun z hz ha => (k z hz (ha p (by simp))).smul p.2⟩
  rw [evalSum_cons, evalSum_nil, add_zero, pulse]
  split
  · subst z
    simpa [Pi.smul_def, mul_sub] using (h hz).const_smul (c := p.2)
  · simp only [smul_zero, zero_mul, sub_zero]
    exact (k z hz ‹_›).harmonic.const_smul

private lemma point (p : ℂ × ℝ) :
    Record s (p.2 • fun z => Real.log ‖z-p.1‖) (p.2 • fun z => (z-p.1)⁻¹) [p] :=
  single p (fun _ => by simp only [sub_self]; exact harmonicAt_const 0)
    (fun _ _ hz => ⟨(analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (sub_ne_zero.mpr hz), by rw [twPartial_log_norm_sub hz, one_div]⟩)

lemma principal (h : Record s f q ps) :
    ∃ g, AnalyticOnNhd ℂ g s ∧ ∀ z ∈ s, Away ps z →
      q z = g z + evalSum ps (fun w => (z-w)⁻¹) := by
  have k := sheet s ps (fun w z => Real.log ‖z-w‖) (fun w z => (z-w)⁻¹)
    (fun p _ => point p)
  exact ⟨_, h.analytic_difference k, fun z hz ha => by
    rw [((h.current z hz ha).sub (k.current z hz ha)).value, sub_add_cancel]⟩

end Record

lemma dslope_analytic (h : AnalyticAt ℂ q z) (a : ℂ) :
    AnalyticAt ℂ (dslope q a) z := by
  obtain rfl | hz := eq_or_ne z a
  · obtain ⟨_,hh⟩ := h
    exact ⟨_,hh.has_fpower_series_dslope_fslope⟩
  have k : AnalyticAt ℂ (fun w => (q w - q a) / (w-a)) z :=
    (h.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz)
  exact k.congr (by
    filter_upwards [eventually_ne_nhds hz] with w hw
    rw [dslope_of_ne _ hw, slope_def_field])

def regLog (q : ℂ → ℂ) (z : ℂ) : ℝ :=
  if q z = 0 then Real.log ‖deriv q z‖ else Real.log ‖q z‖

lemma regLog_current (h : AnalyticAt ℂ q z) (hz : q z ≠ 0) :
    Current (regLog q) z (deriv q z / q z) := by
  have k : Current (fun w => Real.log ‖q w‖) z (deriv q z / q z) :=
    ⟨h.harmonicAt_log_norm hz, twPartial_log_norm h.differentiableAt hz⟩
  exact k.congr ((h.continuousAt.eventually_ne hz).mono (fun _ hw => _root_.ite_eq_right hw))

lemma regLog_split (ha : q a = 0) (hz : dslope q a z ≠ 0) :
    regLog q z = Real.log ‖z-a‖ + Real.log ‖dslope q a z‖ := by
  obtain rfl | hn := eq_or_ne z a
  · simp [regLog, ha]
  have e := sub_smul_dslope q a z
  rw [ha, sub_zero, smul_eq_mul] at e
  have h := sub_ne_zero.mpr hn
  rw [regLog, ← e, _root_.ite_eq_right (mul_ne_zero h hz), norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr hz)]

lemma regLog_zero (h : AnalyticAt ℂ q z) (hz : q z = 0) (hd : deriv q z ≠ 0) :
    HarmonicAt (fun w => regLog q w - Real.log ‖w-z‖) z := by
  rw [← dslope_same] at hd
  have k := dslope_analytic h z
  apply (harmonicAt_congr_nhds _).mpr (k.harmonicAt_log_norm hd)
  filter_upwards [k.continuousAt.eventually_ne hd] with w hw
  rw [regLog_split hz hw, add_sub_cancel_left]

/-- Fundamental theorem estimate for potentials on a horizontal segment. -/
lemma horizontal {B B' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (zero : B 0 = 0) (der : ∀ t, HasDerivAt B (B' t) t)
    (reg : ∀ t : ℝ, 0 ≤ t → t ≤ x → HarmonicAt f (z+t))
    (bound : ∀ t : ℝ, 0 ≤ t → t ≤ x → ‖twPartial f (z+t)‖ ≤ B' t) :
    |f (z+x) - f z| ≤ B x := by
  have d (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ x) :
      HasDerivAt (fun u : ℝ => f (z+u) - f z) (twPartial f (z+t)).re t := by
    have p : HasDerivAt (fun u : ℝ => z+u) 1 t := by
      simpa using (ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_add z
    have h := (reg t ht ht').1.differentiableAt two_ne_zero
    simpa [twPartial] using (h.hasFDerivAt.comp_hasDerivAt t (f := fun u => z + (u:ℝ)) p).sub_const (f z)
  rw [← Real.norm_eq_abs]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f' := fun t => (twPartial f (z+t)).re)
    (fun t ht => (d t ht.1 ht.2).continuousAt.continuousWithinAt)
    (fun t ht => (d t ht.1 ht.2.le).hasDerivWithinAt)
    (by simp [zero]) der ?_ (Set.right_mem_Icc.mpr hx)
  intro t ht
  exact (abs_re_le_norm _).trans (bound t ht.1 ht.2.le)

lemma anchored {C u L : ℝ} (hC : 0 ≤ C) (hL : 1/2 ≤ L)
    (reg : ∀ t : ℝ, 0 ≤ t → HarmonicAt f (z+t))
    (bound : ∀ t : ℝ, 0 ≤ t → ‖twPartial f (z+t)‖ ≤ C * Real.exp ((u-t)*L))
    (anchor : Tendsto (fun t : ℝ => f (z+t)) atTop (𝓝 0)) :
    |f z| ≤ 2 * C * Real.exp (u*L) := by
  rw [← abs_neg, ← zero_sub]
  apply le_of_tendsto (anchor.sub_const (f z)).abs
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  let B (x : ℝ) := 2 * C * Real.exp (u*L) - 2 * C * Real.exp ((u-x)*L)
  have d (t : ℝ) : HasDerivAt B (2 * L * (C * Real.exp ((u-t)*L))) t :=
    (((((hasDerivAt_id' t).const_sub u).mul_const L).exp.const_mul
      (2*C)).const_sub _).congr_deriv (by ring)
  refine (horizontal hx (by simp [B]) d (fun t ht _ => reg t ht) ?_).trans
    (sub_le_self _ (by positivity))
  exact fun t ht _ => (bound t ht).trans (le_mul_of_one_le_left (by positivity) (by linarith))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
