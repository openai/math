module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Blue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Speeds and haze

We compute limiting (or limiting rescaled) values of the scalar delay.
See `book` for the design formulae and `PrimeOK` for the tuned solution.
Note the finite term in the majority delay from the minority energy
multiplying an opposite-ruling large log. We also give haze estimates for
the actual geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

section
variable [Zoom] {x : K} {a : ℝ}

theorem soft (h : Shadows x a) : x ≲ₖ[haze] 1 := by
  have hx := h.abs.lt (Shadows.real (|a|+1)) (lt_add_one _)
  exact KBound.trans (.of_abs_le (hx.le.trans (le_abs_self _))) (.real _)

theorem firm (h : Shadows x a) (ha : a ≠ 0) : x ≐ₖ[haze] 1 := by
  kgrow [soft h, soft (h.inv ha), h.ne_zero ha]

theorem vanish (h : x ≺ₖ[haze] 1) : Shadows x 0 := by
  rw [shadows_zero_iff]
  intro c hc
  kgrow [h,hc]

end

theorem expense [Request] [Design] : 0 < 1-a₀ := by kgrow []

section
variable [Request] [Design] [Book]

lemma multiplier_pos : 0 < book.factor := by
  refine div_pos ?_ (Finset.sum_pos (fun i _ => book_good.m_pos i) Finset.univ_nonempty)
  kgrow []

lemma weight_pos (i) : 0 < book.factor * book.m i :=
  mul_pos multiplier_pos (book_good.m_pos _)

def signed (i : Side) : ℝ := if i.2 then -book.R i.1 else book.R i.1

lemma signed_ne (i : Side) : signed i ≠ 0 := by
  rw [signed]
  split <;> simp [(book_good.R_pos i.1).ne']

def dt (i j : Side) : ℝ := book.T i.1 - book.T j.1
def sr (i j : Side) : ℝ := signed i + signed j

lemma gap_pos {i j : Side} (hn : j ≠ other i) : 0 < dt i j^2 + sr i j^2 := by
  by_cases h : i.1 = j.1
  · have he : j = i := by
      rcases i with ⟨i, _|_⟩ <;> rcases j with ⟨j, _|_⟩ <;>
        simp only at h <;> subst j <;> first | rfl | exact (hn rfl).elim
    rw [he, sr, ← two_mul]
    have := signed_ne i
    positivity
  · have : dt i j ≠ 0 := sub_ne_zero.mpr (fun e => h (book_good.T_inj e))
    positivity

variable [Block]

lemma signed_shadow (i : Side) : Shadows (beta i) (signed i) := by
  rw [Pose.beta, signed]; split
  · exact (Shadows.real _).neg
  · exact .real _

end

section

variable [Request] [Design] [Book] [Block] [Loom] [PoseTheory]

lemma log_facts : 0 < logPlume ∧ 1 ≺ₖ[haze] logPlume ∧ ExactPrice 0 logPlume := by
  rw [PoseTheory.logPlume_eq]; kgrow []

lemma h_shadow : Shadows Pose.haze 0 := by
  rw [shadows_zero_iff, abs_of_pos PoseTheory.haze_pos]
  exact fun ε => PoseTheory.haze_small ε

lemma f_size (i : Side) : f i ≐ₖ[haze] 1 := by
  have target : Pose.aim i ≐ₖ[haze] 1 := by
    rw [Pose.aim]
    split
    · have : 1 ≤ slip⁻¹ := by simpa using (slip_large 1).le
      kgrow [haze_slip_inv, slip_pos, this, book_good.fm_pos i.1]
    · have hp : 0 < book.fp i.1 :=
        div_pos (pow_pos (book_good.ip_pos _) _) (book_good.R_pos _)
      kgrow [hp]
  have : f i - Pose.aim i ≺ₖ[haze] 1 := by kgrow [PoseTheory.f_err i]
  kgrow [this, target]

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through] [Preset] [PrimeOK] [PoseTheory]

lemma mass_lim (i : Chamber) :
    Shadows (mass (major i)) (book.factor * book.m i) ∧
    Shadows (mass (minor i)) 0 ∧
    Shadows (mass (minor i) * logPlume) (book.factor * book.lock i / 2) := by
  have large := log_facts
  have hm : Shadows (Pose.mass i) (book.factor * book.m i) := .real _
  have ht := PrimeOK.b i
  have h : Shadows (pose.b i / logPlume) 0 := by
    rw [div_eq_mul_inv]
    simpa only [mul_zero] using ht.mul (vanish (show logPlume⁻¹ ≺ₖ[haze] 1 by kgrow [large]))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sub_zero, mul_one] using! hm.mul (Shadows.one.sub h)
  · simpa only [mul_zero] using! hm.mul h
  · change Shadows (Pose.mass i * (pose.b i / logPlume) * logPlume) _
    rw [mul_assoc, div_mul_cancel₀ _ large.1.ne']
    convert hm.mul ht using 1
    have := (book_good.m_pos i).ne'
    field_simp

variable [PrimeLaws]

theorem makeBlue : Blue where
  log_pos := log_facts.1
  log_big := log_facts.2.1
  log_price := log_facts.2.2
  time i := by
    simpa using (h_shadow.of_abs_le (PrimeLaws.valid.time i)).add (Shadows.real (book.T i))
  mass_pos := PoseTheory.energy_pos PrimeLaws.valid
  mass_price := PoseTheory.energy_price PrimeLaws.valid
  mass_major i := firm (mass_lim i).1 (weight_pos i).ne'
  mass_minor i := by
    have : 0 < book.factor * book.lock i / 2 :=
      div_pos (mul_pos multiplier_pos (book_good.lock_pos i)) (by norm_num)
    kgrow [firm (mass_lim i).2.2 this.ne']
  beta_size i := firm (signed_shadow i) (signed_ne _)
  f_pos := PoseTheory.f_pos
  f_size := Pale.f_size

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Pale.makeBlue

/-! ## Limiting drift -/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Blue]

omit [Blue] in
lemma opposite (i) : (bowl i).Opp (bowl (other i)) := by
  obtain ⟨i, _|_⟩ := i <;> simp [Bowl.Opp, other, bowl, Pose.beta]

lemma span_shadow (i j : Side) :
    Shadows ((bowl i).span (bowl j)) (Real.sqrt (dt i j^2 + sr i j^2)) := by
  rw [Bowl.span, add_comm (((bowl i).β + _) ^ 2)]
  exact (((Blue.time i.1).sub (Blue.time j.1)).pow 2 |>.add
    (((signed_shadow i).add (signed_shadow j)).pow 2)).sqrt

variable [CLogTheory]

lemma opp_iff (i j : Side) : (bowl i).Opp (bowl j) ↔ j = other i := by
  refine ⟨fun h => ?_, fun e => e ▸ opposite i⟩
  by_contra hn
  exact (span_shadow i j).ne_zero (Real.sqrt_pos.2 (gap_pos hn)).ne'
    ((CLogTheory.span_eq_zero _ _).mpr h)

omit [Blue] in
lemma delay_opp (i : Side) : delay i (other i) = -1/2 + logPlume := by
  rw [delay, CLogTheory.flatDelay_const, smul_eq_mul, mul_one,
    flatMean, ite_eq_left (opposite i), Pose.logPlume, sub_eq_add_neg]

lemma delay_lim {i j : Side} (hn : j ≠ other i) :
    Shadows (delay i j) (Pair.F (dt i j) (sr i j) + (Real.log 2 - 1)) := by
  rw [delay, CLogTheory.flatDelay_const, smul_eq_mul, mul_one, flatMean,
    ite_eq_right ((opp_iff _ _).not.mpr hn)]
  have hs := span_shadow i j
  have hd : Shadows ((bowl i).τ - (bowl j).τ) (dt i j) :=
    (Blue.time _).sub (Blue.time _)
  have pos := gap_pos hn
  have nz := (Real.sqrt_pos.2 pos).ne'
  refine Shadows.add ?_ (((Shadows.ofNat 2).log (by norm_num)).sub .one)
  convert (hs.log nz).neg.add ((hd.div hs nz).pow 2) using 1
  rw [Pair.F, div_pow, Real.sq_sqrt pos.le, Real.log_sqrt pos.le, neg_div]

end

section

variable [Request] [Design] [Book]

lemma sum_sides {M : Type} [AddCommMonoid M] (v : Side → M) :
    ∑ i, v i = (∑ i, v (major i)) + ∑ i, v (minor i) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  exact add_comm ..

private theorem book_identity (i : Chamber) :
    book.factor * book.R i * book.wind i =
      -book.factor * (book.level + book.total * (Real.log 2 - 1)) +
        ((∑ j, (book.factor * book.m j) *
          (Pair.F (book.T i - book.T j) (book.R i + book.R j) + (Real.log 2 - 1))) +
          book.factor * book.lock i / 2) := by
  simp only [Pattern.wind, Pattern.lock, Pattern.total, mul_assoc, ← Finset.mul_sum]
  -- split the constant term
  rw [show (∑ j, book.m j * (Pair.F (book.T i - book.T j) (book.R i + book.R j) +
      (Real.log 2 - 1))) =
      (∑ j, book.m j * Pair.F (book.T i - book.T j) (book.R i + book.R j)) +
      (∑ j, book.m j) * (Real.log 2 - 1) by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => mul_add ..]
  have := (book_good.R_pos i).ne'
  field_simp
  ring

variable [Block] [Loom] [Prime] [Through] [Preset] [PrimeOK]
variable [PoseTheory] [Blue] [CLogTheory]

lemma major_lim (i : Chamber) :
    Shadows (drift (major i)) (book.factor * book.R i * book.wind i) := by
  rw [book_identity, drift, sum_sides]
  refine PrimeOK.pot.add ((Shadows.sum fun j _ => (mass_lim j).1.mul ?_).add ?_)
  · exact delay_lim (by simp [Pose.major, other])
  rw [show book.factor * book.lock i / 2 =
    ∑ j, if j = i then book.factor * book.lock j / 2 else 0 by simp]
  refine Shadows.sum fun j _ => ?_
  change Shadows (mass (minor j) * _) _
  split
  · subst j
    rw [show minor i = other (major i) from rfl, delay_opp, mul_add]
    simpa only [zero_mul, zero_add] using!
      ((mass_lim i).2.1.mul (Shadows.one.neg.div (.ofNat 2) (by norm_num))).add (mass_lim i).2.2
  · rename_i hn
    have ne : minor j ≠ other (major i) := fun e => hn (congrArg Prod.fst e)
    simpa only [zero_mul] using (mass_lim j).2.1.mul (delay_lim ne)

lemma minor_lim (i : Chamber) : Shadows (drift (minor i) / logPlume) (book.factor * book.m i) := by
  have hz {x : K} {y} (h : Shadows x y) : Shadows (x / logPlume) 0 := by
    rw [div_eq_mul_inv]
    simpa only [mul_zero] using h.mul (vanish (x := logPlume⁻¹) (by kgrow [Blue.log_big]))
  rw [drift, add_div, Finset.sum_div, sum_sides]
  rw [show book.factor * book.m i = 0 + ((∑ j, if j = i then book.factor * book.m j else 0)
      + ∑ _j : Chamber, 0) by simp]
  refine (hz PrimeOK.pot).add ((Shadows.sum fun j _ => ?_).add (Shadows.sum fun j _ => hz
    ((mass_lim j).2.1.mul (delay_lim (by simp [Pose.minor, other])))))
  split
  · subst j
    rw [show major i = other (minor i) from rfl, delay_opp,
      mul_add, add_div, mul_div_cancel_right₀ _ Blue.log_pos.ne']
    simpa only [zero_add] using!
      (hz ((mass_lim i).1.mul (Shadows.one.neg.div (.ofNat 2) (by norm_num)))).add (mass_lim i).1
  · rename_i hn
    exact hz ((mass_lim j).1.mul (delay_lim fun e => hn (congrArg Prod.fst e)))

theorem makeSpeed : Speed where
  major := major_lim
  minor := minor_lim
  major_ne i := mul_ne_zero (mul_pos multiplier_pos (book_good.R_pos i)).ne' (book_good.wind_ne i)
  minor_pos := weight_pos

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Pale.makeSpeed

/-! ## Geometry -/

section
variable [Request] [Design] [Book]

theorem major_minor (i : Side) : i = major i.1 ∨ i = minor i.1 := by
  rcases i with ⟨i,_|_⟩
  · exact .inl rfl
  · exact .inr rfl

lemma other_major (i) : other (major i) = minor i := rfl
lemma other_minor (i) : other (minor i) = major i := rfl
lemma other_other (i : Side) : other (other i) = i := by simp [other]
lemma other_ne (i : Side) : other i ≠ i := by rcases i with ⟨i,_|_⟩ <;> simp [other]

variable [Block]

lemma beta_major (i) : beta (major i) = K.real (book.R i) := rfl
lemma beta_minor (i) : beta (minor i) = -K.real (book.R i) := rfl

lemma beta_ne (i) : beta i ≠ 0 := (signed_shadow i).ne_zero (signed_ne i)
lemma beta_positive (i) : 0 < beta (major i) :=
  (Shadows.real _).pos (book_good.R_pos i)

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Blue]

lemma time_apart {i j : Chamber} (h : i ≠ j) :
    1 ≲ₖ[haze] pose.T i - pose.T j :=
  (firm ((Blue.time _).sub (Blue.time _))
    (sub_ne_zero.mpr (fun e => h (book_good.T_inj e)))).2

lemma time_inj : Function.Injective pose.T :=
  fun _ _ e => by_contra fun h => (time_apart h).nz one_ne_zero (sub_eq_zero.mpr e)

omit [Blue] in
lemma toggle (i : Side) : (Fan.line i).τ = (Fan.line (other i)).τ ∧
    (Fan.line i).β = -(Fan.line (other i)).β := opposite i

lemma facing (i j : Side) :
    i = j ∨ i = other j ∨ 1 ≲ₖ[haze] (Fan.line i).τ - (Fan.line j).τ := by
  by_cases h : i.1 = j.1
  · rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;> simp only at h <;> subst j
      <;> first | exact .inl rfl | exact .inr (.inl rfl)
  · exact .inr (.inr (time_apart h))

lemma line_inj : Function.Injective Fan.line := by
  intro i j e
  rcases facing i j with h | rfl | h
  · exact h
  · have f := (toggle j).2
    rw [e] at f
    exact (beta_ne j (eq_zero_of_neg_eq f.symm)).elim
  · exact (h.nz one_ne_zero (by rw [e, sub_self])).elim

lemma spaced (i j) (r s) : Sideband.Spaced (key i r) (key j s) := by
  rcases facing i j with rfl | h | h
  · exact .inl rfl
  · rw [show j = other i by rw [h, other_other]]
    exact .inr (.inl (toggle i))
  · exact .inr (.inr h)

lemma minor_small (i : Chamber) : mass (minor i) ≺ₖ[haze] 1 := by
  kgrow [Blue.log_big, Blue.mass_minor i]

lemma mass_small (i) : mass i ≲ₖ[haze] 1 := by
  rcases i with ⟨i,_|_⟩
  · exact (Blue.mass_major i).1
  · exact (minor_small i).bound

lemma mass_both (i : Side) :
    mass i * mass (other i) ≐ₖ[haze] logPlume⁻¹ := by
  obtain ⟨i,_|_⟩ := i
  · change mass (major i) * mass (minor i) ≐ₖ[haze] _
    kgrow [Blue.mass_minor i, Blue.mass_major i]
  · change mass (minor i) * mass (major i) ≐ₖ[haze] _
    kgrow [Blue.mass_minor i, Blue.mass_major i]

end

/-! ## Speed separation -/

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Blue] [Through] [Speed]

def Slips (w : Side → K) : Prop :=
  ∀ i, w i - drift i / beta i ≲ₖ[haze] mass (other i)

namespace Slips

variable {w : Side → K}

lemma major_speed (h : Slips w) (i : Chamber) :
    Shadows (w (major i)) (book.factor * book.wind i) := by
  have hp := (book_good.R_pos i).ne'
  have hm := (Speed.major i).div (Shadows.real _) hp
  rw [← beta_major, mul_right_comm book.factor, mul_div_cancel_right₀ _ hp] at hm
  simpa only [sub_add_cancel, zero_add] using
    (vanish ((h (major i)).trans_strict (minor_small i))).add hm

lemma minor_speed (h : Slips w) (i : Chamber) :
    Shadows (w (minor i) / logPlume) (-book.factor * (book.m i / book.R i)) := by
  have hp := neg_ne_zero.mpr (book_good.R_pos i).ne'
  have hm := (Speed.minor i).div (Shadows.real _).neg hp
  rw [← beta_minor, div_right_comm (drift _), div_neg, mul_div_assoc, ← neg_mul] at hm
  have e := h (minor i)
  rw [other_minor] at e
  have err : (w (minor i) - drift (minor i) / beta (minor i)) / logPlume ≺ₖ[haze] 1 := by
    kgrow [e, Blue.mass_major i, Blue.log_big]
  simpa only [sub_div, sub_add_cancel, zero_add] using (vanish err).add hm

lemma major_gap (h : Slips w) {i j : Chamber} (hne : i ≠ j) :
    w (major i) - w (major j) ≐ₖ[haze] 1 :=
  firm ((h.major_speed _).sub (h.major_speed _)) (by
    rw [← mul_sub]
    exact mul_ne_zero multiplier_pos.ne' (sub_ne_zero.mpr fun e => hne (book_good.wind_inj e)))

lemma minor_gap (h : Slips w) {i j : Chamber} (hne : i ≠ j) :
    w (minor i) - w (minor j) ≐ₖ[haze] logPlume := by
  have z := firm ((h.minor_speed i).sub (h.minor_speed j)) (by
    rw [← mul_sub]
    exact mul_ne_zero (neg_ne_zero.mpr multiplier_pos.ne')
      (sub_ne_zero.mpr fun e => hne (book_good.minority e)))
  rw [← sub_div] at z
  kgrow [z]

lemma minor_size (h : Slips w) (i) : w (minor i) ≐ₖ[haze] logPlume := by
  have z := firm (h.minor_speed i) (mul_ne_zero (neg_ne_zero.mpr multiplier_pos.ne')
    (div_ne_zero (book_good.m_pos i).ne' (book_good.R_pos i).ne'))
  kgrow [z]

lemma mixed_gap (h : Slips w) (i j) : w (major i) - w (minor j) ≐ₖ[haze] logPlume := by
  kgrow [soft (h.major_speed i), h.minor_size j, Blue.log_big]

lemma price (h : Slips w) (i : Side) : Price 0 (w i) := by
  rcases i with ⟨i,_|_⟩
  · exact (h.major_speed i).price
  · change Price 0 (w (minor i))
    kgrow [h.minor_size i, Blue.log_price]

end Slips

end

/-! ## Sideband keys -/

section
variable [Request] [Design] [Block]

variable {k : K}

lemma good_range (hk : GoodK k) : Sideband.Range (1-a₀) k :=
  ⟨hk.1, by kgrow [hk.price]⟩

lemma step_tiny (hk : GoodK k) : High 0 (plank*k) := by
  kgrow [(good_range hk).2, plank_price]

lemma freq_one (hk : IntK k) (hne : k ≠ 0) : 1 ≤ |k| := by
  rcases hne.lt_or_gt with h|h
  · linarith [hk.add_one_le .zero h, neg_le_abs k]
  · simpa using (IntK.zero.add_one_le hk h).trans (le_abs_self _)

variable [Book]

lemma center_eq (i : Side) : g i 0 = f i * beta i := by
  rw [Pose.f, g, freq, add_zero, div_mul_cancel₀ _ (beta_ne i), mul_comm]
  rfl

lemma from_center (i : Side) (k) : g i k = g i 0 + plank*k := by
  rw [g, g, freq, freq, add_zero, mul_add]

variable [Loom] [Prime] [Blue]

lemma center_size (i : Side) : g i 0 ≐ₖ[haze] 1 := by
  rw [center_eq]
  kgrow [Blue.f_size i, Blue.beta_size i]

lemma g_size (i : Side) (hk : GoodK k) : g i k ≐ₖ[haze] 1 := by
  rw [from_center]
  kgrow [step_tiny hk, center_size i]

lemma freq_size (i : Side) (hk : GoodK k) : g i k / beta i ≐ₖ[haze] 1 := by
  kgrow [g_size i hk, Blue.beta_size i]

lemma freq_pos (i : Side) (hk : GoodK k) : 0 < g i k / beta i := by
  rw [from_center, center_eq, add_div, mul_div_cancel_right₀ _ (beta_ne i)]
  kgrow [step_tiny hk, Blue.beta_size i, Blue.f_size i, Blue.f_pos i]

lemma ok [PoseTheory] (i : Side) (j) (hk : GoodK k) : (key i j).Ok plume (g i k) where
  frm := rfl
  time := soft (Blue.time i.1)
  radius := Blue.beta_size i
  pos := freq_pos i hk
  freq := freq_size i hk
  wind := by
    rw [g, ← plank, mul_div_cancel_left₀ _ plank_pos.ne']
    exact (PoseTheory.omega_int _).add hk.1

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
