module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Chord
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Locker
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Determine P up to its constant
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar Filter
open scoped ENNReal Topology ComplexConjugate
open Real

variable {ι : Type} {u c : ι → ℝ} {m : ℂ → ℝ} {d : ℝ}

open intervalIntegral
open MeasureTheory (volume)

variable {a b : ℝ}

private lemma parts_norm (hab : a ≤ b) {g g' : ℝ → ℝ} {f f' : ℝ → ℂ}
    (dg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
    (df : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (ig : IntervalIntegrable g' volume a b) (jf : IntervalIntegrable f' volume a b)
    (gp : ∀ x ∈ Set.uIcc a b, 0 ≤ g x)
    (gn : ∀ x ∈ Set.uIcc a b, g' x ≤ 0)
    {C : ℝ} (hf : ∀ x ∈ Set.uIcc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, g x • f' x‖ ≤ 2 * g a * C := by
  rw [integral_smul_deriv_eq_deriv_smul dg df ig jf]
  have e x (hx : x ∈ Set.uIcc a b) : ‖g x • f x‖ ≤ g x * C := by
    rw [norm_smul, Real.norm_of_nonneg (gp x hx)]
    exact mul_le_mul_of_nonneg_left (hf x hx) (gp x hx)
  refine (norm_sub_le ..).trans ?_
  have l := (norm_sub_le ..).trans (add_le_add (e b Set.right_mem_uIcc)
    (e a Set.left_mem_uIcc))
  rw [show 2*g a*C = (g b*C+g a*C) + -(g b-g a)*C by ring]
  refine add_le_add l ((norm_integral_le_integral_norm hab).trans ?_)

  have cf : ContinuousOn f (Set.uIcc a b) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  rw [← integral_eq_sub_of_hasDerivAt dg ig, ← integral_neg, ← integral_mul_const]
  refine integral_mono_on hab (ig.smul_continuousOn cf).norm (ig.neg.mul_const C) ?_
  intro x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (gn x (Set.Icc_subset_uIcc hx))]
  exact mul_le_mul_of_nonneg_left (hf x (Set.Icc_subset_uIcc hx))
    (neg_nonneg.mpr (gn x (Set.Icc_subset_uIcc hx)))

private lemma pipes_budget {h : Shoal m d} {F : ℝ → ℝ} (hf : Render h F) :
    ∃ C : ℝ, ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → ∀ {g g' : ℝ → ℝ},
      (∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) →
      IntervalIntegrable g' volume a b →
      (∀ x ∈ Set.uIcc a b, 0 ≤ g x) →
      (∀ x ∈ Set.uIcc a b, g' x ≤ 0) →
      ‖∫ x in a..b, F x * g x‖ ≤ C * g a := by
  obtain ⟨K,k⟩ := h.total_extra zero_lt_one
  refine ⟨2*K, ?_⟩
  intro a b ha hab g g' dg ig gp gn
  have t := hf.integral (by linarith) hab (g := fun x => (g x : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt))
  simp_rw [← Complex.ofReal_mul, integral_ofReal] at t
  rw [← Complex.norm_real]
  refine le_of_tendsto (Filter.Tendsto.norm t) (.of_forall (fun s => ?_))
  rw [mul_right_comm 2 K]
  have h0 := gp a Set.left_mem_uIcc
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (k s) (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun z _ => ?_)
  have df x : HasDerivAt (fun y => slice m z y / z) (slice m z x) x := by
    by_cases hz : z = 0
    · subst z; simp [slice]; exact hasDerivAt_const ..
    convert! (deriv_slice m hz x).div_const z using 1
    unfold slice
    ring
  simp_rw [mul_comm (slice m z _) _, ← Complex.real_smul]
  refine parts_norm hab dg (fun y _ => df y) ig
    ((continuous_slice ..).intervalIntegrable ..) gp gn (fun x hx => ?_)
  rw [Set.uIcc_of_le hab] at hx
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h.norm_slice_le x (Or.inl (ha.trans hx.1))) (by positivity)

private def bass (u c : ι → ℝ) (r C x : ℝ) : ℝ :=
  front u c x - wake u c r C x / x - r * log x

private theorem bass_sub (h : Ladder u) (c : ι → ℝ) (r C : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
    bass u c r C b - bass u c r C a =
    ∫ x in a..b, wake u c r C x * (x^2)⁻¹ := by
  let g (x : ℝ) := (x^2)⁻¹
  let φ (x : ℝ) := -x⁻¹
  have pos (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x :=
    ha.trans_le ((Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)
  have gg : ContinuousOn g (Set.uIcc a b) := by
    unfold g; fun_prop (disch := intro x hx; exact pow_ne_zero _ (pos x hx).ne')
  have d (x) (hx : x ∈ Set.uIcc a b) : HasDerivAt φ (g x) x := by
    simpa [φ,g] using! (hasDerivAt_inv (pos x hx).ne').neg
  have ds := h.abel (u*c) hab d gg
  have P y : front u (fun i => (u*c) i * φ (u i)) y = -front u c y := by
    rw [h.front_self,h.front_self, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := h.pos i
    dsimp [φ]; field_simp
  rw [P,P] at ds
  let j (x : ℝ) := (r*x - C)*g x
  have dj x (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun y => r * log y + C*y⁻¹) (j x) x := by
    have p := pos x hx
    convert! ((Real.hasDerivAt_log p.ne').const_mul r).add
      ((hasDerivAt_inv p.ne').const_mul C) using 1
    dsimp [j,g]; field_simp; ring
  have ij : IntervalIntegrable j volume a b :=
    ContinuousOn.intervalIntegrable ((show ContinuousOn (fun x => r*x-C) _ by fun_prop).mul gg)
  rw [show (fun x => wake u c r C x * _) =
      fun x => front u (u*c) x * g x - j x by funext; dsimp [wake,g,j]; ring,
    integral_sub ((h.int_front _ hab).mul_continuousOn gg) ij, ds,
    integral_eq_sub_of_hasDerivAt dj ij]
  have ca : r * a * a⁻¹ = r := by field_simp
  have cb : r * b * b⁻¹ = r := by have := ha.trans_le hab; field_simp
  dsimp [bass,wake,φ]
  linear_combination cb-ca

open MeasureTheory Set in
lemma sink {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hc : ∀ Y : ℝ, 1 ≤ Y → Pays (tile Y) 1 f C) :
    IntegrableOn (fun y => f y * (y^2)⁻¹) (Ioi 1) := by
  let g y := f y * (y^2)⁻¹
  have p (n : ℕ) : Pays (tile (n+1)) 1 g (C * ((n+1 : ℝ)^2)⁻¹) := by
    have w := hc (n+1) (by linarith)
    let k := ((n+1 : ℝ)^2)⁻¹
    have hk : 0 ≤ k := by positivity
    have e : Pays (tile (n+1)) 1 (fun y => ‖f y‖ * k) (C * k) := by
      refine pays_of_int (w.int.norm.mul_const k) ?_
      simp_rw [norm_mul, norm_norm, Real.norm_of_nonneg hk, MeasureTheory.integral_mul_const]
      exact mul_le_mul_of_nonneg_right w.cost hk
    refine e.mono (by unfold g; fun_prop) ?_
    filter_upwards [tile_mem (n+1)] with y hy
    unfold g
    rw [norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg hk,
      Real.norm_of_nonneg (by positivity : 0 ≤ (y^2)⁻¹)]
    unfold k
    gcongr
    exact hy.1.le
  have s : Summable (fun n : ℕ => ∫ y, ‖g y‖ ∂tile (n+1)) :=
    Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))
      (fun n => (p n).cost) (Summable.mul_left C (by
        simpa using (summable_nat_add_iff 1).mpr
          (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))))
  have i n : IntegrableOn g (Ioc ((n:ℕ)+1) ((n:ℝ)+1+1)) := (p n).int
  refine (integrableOn_iUnion_of_summable_integral_norm i s).mono_set ?_
  intro y hy
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (sub_pos.mpr hy : 0 < y-1)).ne'
  refine mem_iUnion.mpr ⟨n,(lt_sub_iff_add_lt).mp (Nat.lt_ceil.mp (by omega)),?_⟩
  exact sub_le_iff_le_add.mp (by simpa [hn] using Nat.le_ceil (y-1))

/-- Sharp prime-power asymptotic, up to determining B. -/
theorem Chord.asymptotic (h : Chord u c m d) :
    ∃ C B K : ℝ, Banker h.shoal (wake u c (m 0) C) ∧
      ∀ y : ℝ, 1 ≤ y →
        ‖y * (front u c y - (m 0 * log y + B)) - wake u c (m 0) C y‖ ≤ K * y⁻¹ := by
  obtain ⟨C,k⟩ := h.banker
  obtain ⟨K,g⟩ := pipes_budget k.render
  obtain ⟨_,_,bulk⟩ := k.render.bulk
  have i := sink k.meas (bulk 1 one_ne_zero)
  let f x := wake u c (m 0) C x * (x^2)⁻¹
  let B := bass u c (m 0) C 1 + ∫ x in Set.Ioi 1, f x
  refine ⟨C,B,K,k,fun a ha => ?_⟩
  have ap : 0 < a := zero_lt_one.trans_le ha
  have ia := i.mono_set (Set.Ioi_subset_Ioi ha)
  have formula : bass u c (m 0) C a = B - ∫ x in Set.Ioi a, f x := by
    unfold B f
    rw [← integral_interval_add_Ioi i ia, ← bass_sub h.toLadder _ _ _ zero_lt_one ha]
    ring
  have est : ‖∫ x in Set.Ioi a, f x‖ ≤ K * (a^2)⁻¹ := by
    refine le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi _ ia
      tendsto_id).norm ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    have pos x (hx : x ∈ Set.uIcc a b) : 0 < x :=
      zero_lt_one.trans_le (ha.trans ((Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1))
    refine g ha hab (g' := fun x => -(2/x^3)) (fun x hx => ?_)
      (ContinuousOn.intervalIntegrable (by
        fun_prop (disch := intro x hx; exact pow_ne_zero _ (pos x hx).ne')))
      (fun x _ => by positivity) (fun x hx => neg_nonpos.mpr
        (div_nonneg (by norm_num) (pow_nonneg (pos x hx).le _)))
    have p := pos x hx
    convert! ((hasDerivAt_id' x).pow 2).inv (pow_ne_zero _ p.ne') using 1
    norm_num; field_simp
  rw [show a * _ - wake u c (m 0) C a = a * (bass u c (m 0) C a - B) by
    unfold bass; field_simp; ring, formula, sub_sub_cancel_left, norm_mul,
    Real.norm_of_nonneg ap.le, norm_neg]
  exact (mul_le_mul_of_nonneg_left est ap.le).trans (by apply le_of_eq; field_simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
