module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Tones
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Bounds and execution of harmonic parameters

See Cr3. In particular the small linear detunings are separated even on
the whole box: one coefficient slightly dominates by enough once the harmonic
radius is taken into account. And we can actually loop over the box at the
required precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.UPar

open Ultra Cal Param Feas Matrix
open scoped Matrix.Norms.Elementwise

variable [Device]

/-- Geometry-adjusted angular frame. The offset is a polynomial even as raw
data; it will only be used locally for the geometry. -/
class AngularOK [Angular] : Prop where
  shear_lim [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ‖shear k l‖ ≲[Budget.level YY] 1
  shear_det [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    (shear k l).det ≐[Budget.level YY] 1
  offset_poly [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    Ev (Taylor.IsPoly (giant 1242) (fun x : Unit → ℝ => offset k l (x ())))
  offset_bound [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ t : Hy ℝ, t ≲[sub] 1 → ‖offset k l t‖ ≲[sub] 1

class AngularExec [Angular] : Prop where
  shear_comp [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} {l : Hy Lane} :
    WriteHere W k b s → Ev (l ∈ lanes laneN laneR) → Comp (plan .low) W (shear k l)
  offset_comp [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} {l : Hy Lane} :
    WriteHere W k b s → Ev (l ∈ lanes laneN laneR) →
    ∀ {t : Var ℝ}, Comp (plan .low) W t → Comp (plan .low) W (offset k l t)

/-- Bounds and execution of payload calibration. -/
class InkOK [Ink] : Prop where
  norm [Scale] {i : Hy ℤ} {l : Hy Lane} : Job i l →
    ‖ink i l‖ ≐[Budget.level YY] 1
  comp [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W i b s → ∀ {l : Hy Lane}, Ev (l ∈ lanes laneN laneR) →
    Comp (plan .low) W (ink i l)

/-! ## Harmonic box -/

lemma h_pos [UIdx] (k : ℤ) : 0 < h k := cal.h_pos _

lemma radius_pos [UIdx] (k : ℤ) : 0 < radius k := pow_pos (by decide) _

/-- The integer division in `radius` is exact: calendar grid resolution is a
multiple of this lower-level denominator. -/
lemma radius_eq : Ev (∀ k, (radius k : ℝ) = (h k) ^ (-(1.01*α))) := by
  have hm : Std 1000 (50 * (2 * invHalf + 1)) := by upar
  filter_upwards [hm.dvd_giant (show 1000 < 1020 by decide) (by upar)] with _ hd k
  have hb : 50 * (2 * invHalf + 1) ∣ cal.b := dvd_mul_of_dvd_left hd _
  have hd' : 50 * (2 * invHalf + 1) ∣ cal.level (cal.yearOfStack k) * 256 * 101 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _) _
  rw [radius, Real.rpow_neg_eq_inv_rpow, h, Calendar.h, inv_inv, Calendar.H,
    Calendar.base_eq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
    ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast]
  apply congrArg ((2 : ℝ) ^ ·)
  rw [Nat.cast_div hd' (by positivity), α]
  push_cast
  field_simp
  ring

lemma card_harmonics [UIdx] (k : ℤ) : (harmonics k).card = (2*radius k+1)^2 := by
  have hk : ((radius k : ℤ) + 1 - -(radius k : ℤ)).toNat = 2*radius k+1 := by omega
  simp only [harmonics, Fintype.card_piFinset, Int.card_Icc, hk, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma mem_harmonics [UIdx] {k : ℤ} {n : Harm} :
    n ∈ harmonics k ↔ ‖freq n‖ ≤ radius k := by
  simp only [harmonics, Fintype.mem_piFinset, Finset.mem_Icc,
    pi_norm_le_iff_of_nonneg (Nat.cast_nonneg (α := ℝ) _), freq, Real.norm_eq_abs, abs_le]
  exact_mod_cast Iff.rfl

section
variable [Scale] {k : Hy ℤ} {n : Hy Harm}

lemma h_same (hk : AliveStack k) : h k ≐[Budget.level YY] hh := hk.same

lemma h_same_rpow (hk : AliveStack k) {a : Hy ℝ} (ha : Std YY a) :
    (h k) ^ a ≐[Budget.level YY] hh ^ a :=
  hk.same_rpow ha

lemma radius_size (hk : AliveStack k) :
    ↑(radius k) ≐[Budget.level YY] hh ^ (-(1.01*α)) := by
  have e := h_same_rpow hk (a := -(1.01*α)) (by upar)
  have he := radius_eq.mono (fun h => h k)
  exact ⟨(Budget.Bound.of_ev_eq he).trans e.1, e.2.trans (.of_ev_eq (he.mono Eq.symm))⟩

lemma freq_bound (hk : AliveStack k) (hn : Ev (n ∈ harmonics k)) :
    ‖freq n‖ ≲[Budget.level YY] hh ^ (-(1.01*α)) :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hn.mono mem_harmonics.mp)).trans
    (radius_size hk).1

lemma harmonics_size (hk : AliveStack k) :
    ↑(harmonics k).card ≐[Budget.level YY] hh ^ (-(2.02*α)) := by
  simp only [card_harmonics, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  have e : Ev (1 ≤ (radius k : ℝ)) := .of_forall (by intro; exact_mod_cast radius_pos k)
  ugrow [radius_size hk, hk.ok.pos, e]

omit [Scale] in
lemma darkScale_clear {l : Hy Lane} (hl : Ev (l.2 = none)) :
    Ev (darkScale k l = 1) := hl.mono fun e => ite_eq_left e

lemma darkScale_dark {l : Hy Lane} (hk : AliveStack k) (hl : Ev (l.2 ≠ none)) :
    darkScale k l ≐[Budget.level YY] hh ^ (1-ι) := by
  have e := h_same_rpow hk (a := 1-ι) (by upar)
  have d : Ev (darkScale k l = h k ^ (1-ι)) := hl.mono fun h => ite_eq_right h
  ugrow [d, e]

/-! ## Carrier separation -/

omit [Device] [Scale] in
private lemma dot_bound (x y : V 2) : |x ⬝ᵥ y| ≤ 2 * (‖x‖ * ‖y‖) := by
  unfold dotProduct
  have ha (i : Fin 2) : ‖x i * y i‖ ≤ ‖x‖ * ‖y‖ := (norm_mul_le ..).trans <|
    mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
  simpa using norm_sum_le_of_le Finset.univ (fun i _ => ha i)

omit [Device] [Scale] in
private lemma mulVec_bound (A : Mat 2 2) (x : V 2) :
    ‖A *ᵥ x‖ ≤ 2 * (‖A‖ * ‖x‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (dot_bound (A i) x).trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (norm_nonneg _)) (by norm_num)

lemma slope_bound (hk : AliveStack k) :
    ‖slope k‖ ≲[Budget.level YY] hh ^ (0.02-3*α) := by
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
    (h_same_rpow hk (a := 0.02-3*α) (by upar)).1
  filter_upwards [show Ev (0.02-3*α ≤ 0.02) from by upar] with _ e
  have p := h_pos k
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i <;> simp [slope, abs_of_pos (Real.rpow_pos_of_pos p _)]
  exact Real.rpow_le_rpow_of_exponent_ge p (cal.h_le_one _) e

lemma Q_close (hk : AliveStack k) (hn : Ev (n ∈ harmonics k)) :
    Q k n - 1 ≲[Budget.level YY] hh ^ (0.02-4.01*α) := by
  simp only [Q, add_sub_cancel_left]
  have d := Budget.Bound.of_abs_le (b := Budget.level YY)
    (.of_forall ((dot_bound (slope k) (freq n)).trans (le_abs_self _)))
  apply d.trans
  ugrow [hk.ok.pos, slope_bound hk, freq_bound hk hn]

lemma Q_near (hk : AliveStack k) (hn : Ev (n ∈ harmonics k)) :
    Ev (|Q k n - 1| < (h k) ^ (0.019:ℝ)) := by
  have g : hh ^ (0.02-4.01*α) ≺[sub] hh ^ (0.019:ℝ) :=
    (hk.ok.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
  have p : Ev (0 < (h k) ^ (0.019:ℝ)) := .of_forall (Real.rpow_pos_of_pos (h_pos k) _)
  ugrow [Q_close hk hn, level_le_sub, g, h_same_rpow hk (.const 0.019), p]

omit [Device] [Scale] in
private lemma int_sep {m n : ℤ} (hne : m ≠ n) : (1:ℝ) ≤ |(m:ℝ) - n| := by
  exact_mod_cast (Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr hne)))

omit [Device] [Scale] in
private lemma pair_sep {s t R : ℝ} (hs : 0 < s) (ht : s * (2*R+1) ≤ t)
    {m n : Harm} (hm : ‖freq m‖ ≤ R) (hn : ‖freq n‖ ≤ R) (he : m ≠ n) :
    s ≤ |(s * m 0 + t * m 1) - (s * n 0 + t * n 1)| := by
  by_cases eq : m 1 = n 1
  · have ne : m 0 ≠ n 0 := fun h => he (funext <| by intro i; fin_cases i <;> assumption)
    rw [eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hs]
    exact le_mul_of_one_le_right hs.le (int_sep ne)
  have hr := (norm_nonneg _).trans hm
  have htp : 0 ≤ t := le_trans (by positivity) ht
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  have g (x y : ℝ) : |y| - |x| ≤ |x+y| :=
    sub_le_iff_le_add.mpr (by simpa using norm_sub_le (x+y) x)
  apply le_trans _ (g ..)
  rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg htp]
  have hr' : |(m 0 : ℝ) - n 0| ≤ 2*R := by
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add
      ((norm_le_pi_norm (freq m) 0).trans hm) ((norm_le_pi_norm (freq n) 0).trans hn))
  linarith only [ht, le_mul_of_one_le_right htp (int_sep eq), mul_le_mul_of_nonneg_left hr' hs.le]

lemma Q_sep (hk : AliveStack k) {m : Hy Harm} (hm : Ev (m ∈ harmonics k))
    (hn : Ev (n ∈ harmonics k)) (hne : Ev (m ≠ n)) :
    Ev ((h k) ^ (0.02:ℝ) ≤ |Q k m - Q k n|) := by
  have e : 2 * (radius k : ℝ) + 1 ≲[Budget.level YY] hh ^ (-(1.01*α)) := by
    have hp : Ev (1 ≤ (radius k : ℝ)) := .of_forall (by intro; exact_mod_cast radius_pos k)
    ugrow [hp, radius_size hk]
  have hp : Ev (h k ^ (0.02:ℝ) * (2 * (radius k : ℝ) + 1) ≤ h k ^ (0.02-3*α)) := by
    have g : hh ^ (0.02-1.01*α) ≺[sub] hh ^ (0.02-3*α) :=
      (hk.ok.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
    have p : Ev (0 < h k) := .of_forall (h_pos _)
    ugrow [p, g, hk.ok.pos, level_le_sub, e, h_same_rpow hk (.const 0.02),
      h_same_rpow hk (a := 0.02-3*α) (by upar)]
  filter_upwards [hp, hm, hn, hne] with _ p hm hn hne
  simpa [Q, dotProduct, Fin.sum_univ_two, slope, freq] using
    pair_sep (Real.rpow_pos_of_pos (h_pos k) _) p
      (mem_harmonics.mp hm) (mem_harmonics.mp hn) hne

/-! ## Angular bounds and identity -/

omit [Device] [Scale] in
private lemma adj_bound (A : Mat 2 2) : ‖A.adjugate‖ ≤ ‖A‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg _), Matrix.adjugate_fin_two]
  intro i j
  fin_cases i <;> fin_cases j
  · exact Matrix.norm_entry_le_entrywise_sup_norm A (i := 1) (j := 1)
  · exact (norm_neg _).trans_le (Matrix.norm_entry_le_entrywise_sup_norm A (i := 0) (j := 1))
  · exact (norm_neg _).trans_le (Matrix.norm_entry_le_entrywise_sup_norm A (i := 1) (j := 0))
  · exact Matrix.norm_entry_le_entrywise_sup_norm A (i := 0) (j := 0)

variable [Angular] [AngularOK] {l : Hy Lane}

lemma shear_det_ne (hj : Job k l) : Ev ((shear k l).det ≠ 0) :=
  (AngularOK.shear_det hj).2.nz (.of_forall one_ne_zero)

lemma inv_shear_bound (hj : Job k l) : ‖(shear k l)⁻¹‖ ≲[Budget.level YY] 1 := by
  simp only [Matrix.inv_def, norm_smul, Ring.inverse_eq_inv, Real.norm_eq_abs]
  have g : Ev (‖(shear k l).adjugate‖ ≤ ‖shear k l‖) := .of_forall (adj_bound _)
  ugrow [AngularOK.shear_det hj, AngularOK.shear_lim hj, g]

lemma ν_bound (hj : Job k l) (hn : Ev (n ∈ harmonics k)) :
    ‖ν k l n‖ ≲[Budget.level YY] hh ^ (-(1.01*α)) := by
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (mulVec_bound _ _))).trans ?_
  simp only [Matrix.norm_transpose]
  ugrow [AngularOK.shear_lim hj, freq_bound hj.year hn]

lemma ell_bound (hj : Job k l) (hn : Ev (n ∈ harmonics k)) :
    ‖ell k l n‖ ≲[Budget.level YY] hh ^ (1.99*α) := by
  simp only [ell, norm_smul, Real.norm_eq_abs]
  ugrow [hj.year.ok.pos, ν_bound hj hn, h_same_rpow hj.year (a := 3*α) (by upar)]

lemma tilt_bound (hj : Job k l) :
    ‖tilt k l‖ ≲[Budget.level YY] hh ^ (0.02-6*α) := by
  simp only [tilt, norm_smul, Real.norm_eq_abs]
  have g : Ev (‖(shear k l)⁻¹ *ᵥ slope k‖ ≤ 2 * (‖(shear k l)⁻¹‖ * ‖slope k‖)) :=
    .of_forall (mulVec_bound ..)
  ugrow [hj.year.ok.pos, g, inv_shear_bound hj, slope_bound hj.year,
    h_same_rpow hj.year (a := -(3*α)) (by upar)]

lemma Q_eq (hj : Job k l) :
    Ev (∀ n, Q k n = 1 + tilt k l ⬝ᵥ ell k l n) := by
  filter_upwards [shear_det_ne hj] with _ hdet n
  rw [Q, tilt, ell, ν, smul_dotProduct, dotProduct_smul,
    dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Real.rpow_add (h_pos _),
    neg_add_cancel, Real.rpow_zero, one_mul]

end

/-! ## Execution -/

omit [Device] in
/-- Closure of execution under powers with safe positive base and moderate result. -/
class RpowAPI : Prop where
  comp {P : Plan} {W : Work} {x y : Var ℝ} :
    Comp P W x → Comp P W y → Here W (0 < x) →
    (∀ [Point], Active W → 1 ≲[P.poly] x) →
    (∀ [Point], Active W → x ^ y ≲[P.poly] 1) →
    Comp P W (x ^ y)

variable [Session] {p : Precision} {W : Work}

omit [Device] in
lemma alpha_comp : Comp (plan p) W α := by
  have hs : Std TicketLvl invHalf := by upar
  unfold α
  refine ((Comp.nat_std hs).add .decimal).inv fun _ => ?_
  have hp : Ev (1 ≤ (invHalf : ℝ) + 0.5) := by upar
  exact .of_le (.of_forall zero_le_one) hp

omit [Device] in
lemma iota_comp : Comp (plan p) W ι := by
  have hs : Std TicketLvl D := by upar
  exact (Comp.nat_std hs).inv fun _ => .of_le (.of_forall zero_le_one) (by upar)

variable [DeviceOK] {k : Var ℤ} {l : Hy Lane} {n : Var Harm}

lemma h_comp (hk : PrintHere W k) : Comp (plan p) W (h k) :=
  hk.year.wavelength

section
open scoped FilterAll
variable [RpowAPI]

lemma h_pow_comp {a : Hy ℝ} (hk : PrintHere W k)
    (hs : Std p.level a) (ha : Comp (plan p) W a) :
    Comp (plan p) W ((h k) ^ a) := by
  refine RpowAPI.comp (h_comp hk) ha (.of_all (h_pos _)) ?_ ?_
  · exact fun e => p.hh_same.2.trans ((h_same (hk.alive e)).2.mono (level_le_sub.trans p.sub_le))
  · intro _ e
    have hp := h_same_rpow (hk.alive e) (hs.mono p.max)
    exact (hp.1.mono (level_le_sub.trans p.sub_le)).trans (p.hh_rpow hs).1

private lemma third_pow (hk : PrintHere W k) :
    Comp (plan p) W ((h k) ^ (3*α)) :=
  h_pow_comp hk (.mono (by upar) p.min) (.mul .ofNat alpha_comp)

lemma darkScale_comp (hk : PrintHere W k) (l : Hy Lane) :
    Comp (plan p) W (darkScale k l) := by
  by_cases e : Ev (l.2 = none)
  · exact Comp.one.congr (here_all (ite_eq_left ¡e).symm)
  · exact (h_pow_comp hk (a := 1-ι) (.mono (by upar) p.min) (.sub .one iota_comp)).congr
      (here_all (ite_eq_right (¡(ev_not.mpr e))).symm)

lemma radius_comp (hk : PrintHere W k) :
    Comp (plan p) W (E := ℝ) (radius k) :=
  (h_pow_comp hk (a := -(1.01*α)) (.mono (by upar) p.min)
    (.neg (.mul .decimal alpha_comp))).congr (here_all ((¡radius_eq) k).symm)

lemma slope_comp (hk : PrintHere W k) : Comp (plan p) W (slope k) := by
  refine Comp.pi_fixed fun i => ?_
  fin_cases i
  · exact h_pow_comp hk (.const 0.02) .decimal
  · exact h_pow_comp hk (a := 0.02-3*α) (.mono (by upar) p.min)
      (.sub .decimal (.mul .ofNat alpha_comp))

lemma Q_comp (hk : PrintHere W k) (hn : Comp (plan p) W (freq n)) :
    Comp (plan p) W (Q k n) :=
  Comp.one.add (.sum_univ _ fun i => ((slope_comp hk).app i).mul (hn.app i))

end

section
variable [Angular] [AngularExec] {b : Hy Bool} {s : Hy ℕ}

omit [DeviceOK] in
lemma ν_comp (hk : WriteHere W k b s) (hl : Ev (l ∈ lanes laneN laneR))
    (hn : Comp (plan .low) W (freq n)) : Comp (plan .low) W (ν k l n) :=
  let A : Comp (plan .low) W (shear k l)ᵀ :=
    Comp.matrix_fixed fun i j => (AngularExec.shear_comp hk hl).entry j i
  A.mulVec hn

variable [RpowAPI]

lemma ell_comp (hk : WriteHere W k b s) (hl : Ev (l ∈ lanes laneN laneR))
    (hn : Comp (plan .low) W (freq n)) : Comp (plan .low) W (ell k l n) :=
  (third_pow hk.toPrintHere).smul (ν_comp hk hl hn)

lemma tilt_comp [AngularOK] (hk : WriteHere W k b s)
    (hl : Ev (l ∈ lanes laneN laneR)) : Comp (plan .low) W (tilt k l) := by
  have powc : Comp (plan .low) W (h k ^ (-(3*α))) :=
    h_pow_comp hk.toPrintHere (.mono (by upar) Precision.low.min)
      (.neg (.mul .ofNat alpha_comp))
  refine powc.smul (((AngularExec.shear_comp hk hl).mat_inv ?_).mulVec
    (slope_comp hk.toPrintHere))
  intro _ e
  ugrow [AngularOK.shear_det (hk.job hl e), level_le_sub, Precision.low.sub_le]

end

omit [Device] [DeviceOK] [Session] in
private lemma sum_box {E : Type} [AddCommMonoid E] (f : Harm → E) (s : Finset ℤ) :
    ∑ n ∈ Fintype.piFinset (fun _ => s), f n = ∑ i ∈ s, ∑ j ∈ s, f ![i,j] := by
  refine Eq.trans ?_ (Finset.sum_product s s (fun p => f ![p.1,p.2]))
  refine Finset.sum_bij (fun n _ => (n 0, n 1)) ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hn _, Fintype.mem_piFinset.mp hn _⟩
  · intro x _ y _ e
    funext i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · rintro ⟨i, j⟩ h
    exact ⟨![i,j], Fintype.mem_piFinset.mpr (by
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
      intro a; fin_cases a <;> assumption), rfl⟩
  · intro x _
    exact congrArg f (by funext i; fin_cases i <;> rfl)

/-- Iterate over all harmonics. Only need computability of summands inside
the box, given their frequencies (as real vectors). -/
lemma sum_harmonics [RpowAPI] (hk : PrintHere W k)
    {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    (f : Vars (Harm → E))
    (hf : ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ n : Var Harm,
      Comp (plan p) U (freq n) → Here U (n ∈ harmonics k) → Comp (plan p) U (f n)) :
    Comp (plan p) W (∑ n ∈ harmonics k, f n) := by
  have hb : Comp (plan p) W (E := ℝ) ↑(radius k : ℤ) := by
    simpa only [Int.cast_natCast] using radius_comp (p := p) hk
  have ha : Comp (plan p) W (E := ℝ) ↑(-(radius k : ℤ)) := by
    simpa only [Int.cast_neg] using hb.neg
  simp only [harmonics, sum_box]
  refine Comp.sum_int_Icc ha hb _ fun U e i hi mi => ?_
  refine Comp.sum_int_Icc (ha.mono e) (hb.mono e) _ fun V d j hj mj => ?_
  refine hf (d.trans e) ![i,j] (Comp.pi_fixed ?_) ?_
  · intro z; fin_cases z
    · exact hi.mono d
    · exact hj
  · exact here_all Fintype.mem_piFinset.mpr (by
      intro z; fin_cases z
      · exact (¿(mi.mono d))
      · exact (¿mj))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
