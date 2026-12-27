module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Rate


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

structure Rota (r : Realization) (p : Nat.Primes) (y : Type) (w k : ℕ) where
  Y (a : ℕ) (i : Fin w) : Q r y ⟶ Q r y
  f (a : ℕ) (i : Fin w) : A r p y ⟶ A r p y
  L (a : ℕ) (i : Fin w) : A r p y ⟶ A r p y
  square (a i) : Y a i ≫ ad r p y = ad r p y ≫ f a i
  integral_f (a i m) : (depth r p y m).image (f a i) ≤ depth r p y m
  integral_L (a i m) : (depth r p y m).image (L a i) ≤ depth r p y m
  cover (a) : ∑ i, f a i ≫ L a i = p.val ^ k • 𝟙 _
  fresh {a b} (h : b < a) (i j) : f b j ≫ L a i = L a i ≫ f b j
  width : 0 < w

namespace Rota

variable {r : Realization} {p : Nat.Primes} {y : Type} {w k : ℕ}
  (R : Rota r p y w k)

section
variable {P : Probe.{0}} {X : P.RAb} {ι : Type}

private lemma sum_group (s : Finset ι) (T : ι → X.Part) (H : ∀ i, (T i).IsGroup) :
    (∑ i ∈ s, T i).IsGroup := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Part.IsGroup.bot
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (H i).plus ih

private lemma sum_const_le (s : Finset ι) {T : X.Part} (H : T.IsGroup) :
    ∑ _i ∈ s, T ≤ T := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bot_le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans_eq H.add_self

private lemma sum_add_le (s : Finset ι) {T : X.Part} (H : T.IsGroup)
    {U V : ι → X.Part} (h : ∀ i ∈ s, U i ≤ V i + T) :
    ∑ i ∈ s, U i ≤ ∑ i ∈ s, V i + T :=
  (Finset.sum_le_sum h).trans (by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl (sum_const_le s H))

end

/-- Image sum in the chart after `a` trials (preimage under reduction). -/
def span (m a : ℕ) :=
  depth r p y m + ∑ b ∈ Finset.range a, ∑ j, (depth r p y 0).image (R.f b j)

lemma span_start (m) : R.span m 0 = depth r p y m := by simp [span]

lemma span_group (m a) : (R.span m a).IsGroup :=
  (depth_group ..).plus (sum_group _ _ (fun _ => sum_group _ _ fun _ => (depth_group ..).image _))

lemma span_succ (m a) :
    R.span m (a+1) = R.span m a + ∑ j, (depth r p y 0).image (R.f a j) := by
  simp [span,Finset.sum_range_succ,add_assoc]

lemma span_le (m a) : R.span m a ≤ depth r p y 0 := by
  unfold span
  apply le_trans (add_le_add (depth_anti m.zero_le) _) (depth_group ..).add_self.le
  exact (Finset.sum_le_sum (fun b _ =>
    (Finset.sum_le_sum (fun j _ => R.integral_f ..)).trans (sum_const_le _ (depth_group ..)))).trans
    (sum_const_le _ (depth_group ..))

lemma stable (m a i) : (R.span m a).image (R.L a i) ≤ R.span m a := by
  unfold span
  rw [Part.image_add,Part.image_sum]
  apply add_le_add (R.integral_L ..)
  apply Finset.sum_le_sum
  intro b hb
  rw [Part.image_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Part.image_comp,R.fresh (Finset.mem_range.mp hb),Part.image_comp]
  exact Part.image_mono _ (R.integral_L ..)

lemma reduce (a) :
    depth r p y k ≤ ∑ i, (depth r p y 0).image (R.f a i ≫ R.L a i) := by
  intro U x hx
  obtain ⟨z,rfl⟩ := (depth_iff _).mp hx
  rw [show p.val ^ k • chartIn r p y z = (p.val ^ k • 𝟙 (A r p y)) (chartIn r p y z) from rfl]
  rw [← R.cover a,sum_apply]
  exact Part.mem_sum fun _ _ => Part.mem_image _ (chart_depth z)

lemma cost_gain (m a) :
    h (depth r p y k) (R.span m a) ≤ w * h (R.span m (a+1)) (R.span m a) := by
  refine (h_mono (R.reduce a) (sum_const_le (ι := Fin w) Finset.univ (R.span_group ..))).trans ?_
  refine (h_sum_sum_le ..).trans ?_
  conv_rhs =>
    rw [show (w : ℝ≥0∞) * h (R.span m (a+1)) (R.span m a) =
      ∑ _ : Fin w, h (R.span m (a+1)) (R.span m a) by simp]
  apply Finset.sum_le_sum
  intro i hi
  rw [Part.image_comp]
  refine (h_anti_right _ (R.stable m a i)).trans ((h_image_le ..).trans (h_mono_left ?_ _))
  rw [span_succ]
  exact (Finset.single_le_sum (f := fun i => (depth r p y 0).image (R.f a i))
    (fun _ _ => bot_le) hi).trans (Part.le_add_r ..)

/-- Remaining quotient length. -/
def rem (m a) := h (depth r p y 0) (R.span m a)

lemma step (m a) :
    R.rem m a = R.rem m (a+1) + h (R.span m (a+1)) (R.span m a) :=
  h_trans_group ((add_le_add le_rfl (R.span_le ..)).trans_eq (depth_group ..).add_self)
    (R.span_group ..) (by rw [span_succ]; exact Part.le_add_l ..)

private lemma decay_step {x z g : ℝ≥0∞} {K e : ℝ} (hk : 0 ≤ K) (he : 0 ≤ e)
    (hw : 0 < w) (eq : x = z + g) (gain : x ≤ ENNReal.ofReal K + w * g)
    (ih : x ≤ ENNReal.ofReal (K + e)) :
    z ≤ ENNReal.ofReal (K + e * exp (-(w : ℝ)⁻¹)) := by
  subst x
  have fin := (lt_of_le_of_lt ih ENNReal.ofReal_lt_top).ne
  obtain ⟨hz,hg⟩ := ENNReal.add_ne_top.mp fin
  have wg : (w:ℝ≥0∞) * g ≠ ⊤ := ENNReal.mul_ne_top (by simp) hg
  rw [← ENNReal.toReal_le_toReal fin (by simp [wg]), ENNReal.toReal_add hz hg,
    ENNReal.toReal_add ENNReal.ofReal_ne_top wg, ENNReal.toReal_ofReal hk,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at gain
  rw [← ENNReal.toReal_le_toReal fin (by simp), ENNReal.toReal_add hz hg,
    ENNReal.toReal_ofReal (by positivity)] at ih
  rw [← ENNReal.toReal_le_toReal hz (by simp), ENNReal.toReal_ofReal (by positivity)]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) he))
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  field_simp
  nlinarith

variable [Fintype y]

def mass (p : Nat.Primes) (y : Type) [Fintype y] (m : ℕ) :=
  Fintype.card y * ((m : ℝ) * log p.val)

lemma mass_nonneg (m : ℕ) : 0 ≤ mass p y m := by
  have := log_prime p
  unfold mass
  positivity

lemma decay (m a) :
    R.rem m a ≤ ENNReal.ofReal (mass p y k + mass p y m * exp (-a / w)) := by
  induction a with
  | zero =>
    rw [rem,span_start,h_depth,Nat.cast_zero,neg_zero,zero_div,exp_zero,mul_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (mass_nonneg k))
  | succ a ih =>
    rw [Nat.cast_succ, neg_add,add_div,neg_div _ (1 : ℝ),one_div,exp_add,← mul_assoc]
    apply decay_step (mass_nonneg k) (mul_nonneg (mass_nonneg m) (exp_pos _).le)
      R.width (R.step m a) _ ih
    exact (h_triangle ..).trans (add_le_add (h_depth k).le (R.cost_gain m a))

def trials (w n : ℕ) := ⌈2 * w * log (n + 2)⌉₊

lemma excess (m n) :
    R.rem m (trials w n) ≤ ENNReal.ofReal (mass p y k + mass p y m / (n + 2)^2) := by
  refine (R.decay ..).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
  rw [div_eq_mul_inv (mass ..)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_inv,log_pow,
    div_le_iff₀ (by exact_mod_cast R.width)]
  have : 2 * w * log (n + 2) ≤ (trials w n : ℝ) := Nat.le_ceil _
  norm_num
  linarith

lemma small_excess {m n} (mn : m ≤ n) :
    R.rem m (trials w n) ≤ ENNReal.ofReal (mass p y (k+1)) := by
  refine (R.excess ..).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show mass p y (k+1) = mass p y k + mass p y 1 by simp [mass]; ring]
  rw [mass,mass,mass]
  apply add_le_add le_rfl
  have := log_prime p
  rw [div_le_iff₀ (by positivity),mul_assoc,Nat.cast_one,one_mul,mul_comm (log _) _]
  gcongr
  exact (Nat.cast_le.mpr mn).trans (by nlinarith)

def output (m a : ℕ) :=
  ∑ b ∈ Finset.range a, ∑ i,
    (ball r y (exp (m * log p.val))).image (R.Y b i)

lemma fill (m a) : R.span m a ≤ (R.output m a).image (ad r p y) + depth r p y m := by
  rw [span,add_comm,output,Part.image_sum,exp_log_prime]
  conv_rhs => rw [← (depth_group ..).add_self,← add_assoc]
  apply add_le_add _ le_rfl
  apply sum_add_le _ (depth_group ..)
  intro b _
  rw [Part.image_sum]
  apply sum_add_le _ (depth_group ..)
  intro i _
  refine (Part.image_mono _ (fills m)).trans ?_
  rw [Part.image_add, ← Part.image_comp, ← R.square, Part.image_comp]
  exact add_le_add le_rfl (R.integral_f ..)

lemma count {m n} (mn : m ≤ n) :
    ENNReal.ofReal (mass p y m) ≤
      ENNReal.ofReal (mass p y (k+1)) + h (R.output m (trials w n)) 0 := by
  rw [mass,← h_depth (r := r)]
  refine (h_triangle ..).trans (add_le_add (R.small_excess mn)
    ((h_mono_left (R.fill ..) _).trans ?_))
  simpa [h_image_zero] using h_add_add_le
    ((R.output m (trials w n)).image (ad r p y)) (depth r p y m) 0 (depth r p y m)

lemma eventually_trial_size (w : ℕ) : ∀ᶠ n in atTop, trials w n * w ≤ n := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => log (n+2) / (n+2) * (2*w*w)) atTop (nhds 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp t).mul_const (2*w*w : ℝ)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)), eventually_ge_atTop (2*w+2)]
    with n hn large
  have le : 2 * (w : ℝ) + 2 ≤ n := by exact_mod_cast large
  change _ < _ at hn
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hn
  have pos : 0 ≤ log (n+2) := log_nonneg (by linarith)
  have lt : (trials w n : ℝ) < 2 * w * log (n+2) + 1 := Nat.ceil_lt_add_one (by positivity)
  exact_mod_cast (show (trials w n : ℝ) * w ≤ n by nlinarith)

end Rota

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
