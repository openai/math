module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Affordable

/-!
# Rapid decay and pricing by approximation
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real Filter BSD.Bound

namespace BSD.P5

variable {ι κ : Type*} {T f g : ι → ℝ}

/-- Large parameter values. -/
def large (T : ι → ℝ) : Filter ι := comap (fun i => pace (T i)) atTop

theorem eventually_large {p : ι → Prop} :
    (∀ᶠ i in large T, p i) ↔ ∃ c, ∀ i, c ≤ pace (T i) → p i := by
  rw [large, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun i hi => h _ hi i rfl⟩
  · rintro ⟨a,h⟩
    exact ⟨a, by rintro _ hi i rfl; exact h _ hi⟩

theorem tendsto_pace (T : ι → ℝ) : Tendsto (fun i => pace (T i)) (large T) atTop :=
  tendsto_comap

theorem eventually_le_pace (T : ι → ℝ) (c : ℝ) : ∀ᶠ i in large T, c ≤ pace (T i) :=
  (tendsto_pace T).eventually (eventually_ge_atTop c)

theorem large_comp (T : ι → ℝ) (r : κ → ι) :
    Tendsto r (large (fun j => T (r j))) (large T) := by
  simpa [large, Filter.comap_comap, Function.comp_def] using
    (tendsto_comap : Tendsto r (comap r (large T)) _)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Poly.eventually_le_exp
    (h : Poly T f) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in large T, |f i| ≤ exp (a * pace (T i)) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨n,hn⟩ := P.power
  have ht := (tendsto_exp_div_pow_atTop n).comp
    ((tendsto_pace T).const_mul_atTop ha)
  filter_upwards [ht.eventually (eventually_ge_atTop ((2/a)^n))] with i hi
  refine (hP i).trans <| (hn _ (abs_nonneg _)).trans ?_
  refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp hi)
  rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
  unfold pace
  gcongr
  linarith [abs_nonneg (T i)]

/-- Uniformly bounded on bounded parameter ranges. -/
def SmallBdd (T f : ι → ℝ) : Prop :=
  ∀ A : ℝ, ∃ c : ℝ, ∀ i, pace (T i) ≤ A → |f i| ≤ c

theorem SmallBdd.comp (h : SmallBdd T f) (r : κ → ι) :
    SmallBdd (fun j => T (r j)) (fun j => f (r j)) := by
  intro A
  obtain ⟨c,h⟩ := h A
  exact ⟨c,fun j => h _⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpLin.smallBdd (h : ExpLin T f) : SmallBdd T f := by
  obtain ⟨a,ha,h⟩ := h.bound
  exact fun A => ⟨exp (a*A), fun i hi => (h i).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ha))⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Poly.smallBdd (h : Poly T f) : SmallBdd T f :=
  h.expLin.smallBdd

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.smallBdd (h : Lin T f) : SmallBdd T f :=
  h.expLin.smallBdd

theorem SmallBdd.bound (h : SmallBdd T f) (hn : ∀ i, 0 ≤ g i)
    (hl : ∀ᶠ i in large T, |f i| ≤ g i) : ∃ c, ∀ i, |f i| ≤ g i + c := by
  obtain ⟨A,hA⟩ := eventually_large.mp hl
  obtain ⟨c,hc⟩ := h A
  refine ⟨|c|, fun i => ?_⟩
  rcases le_total A (pace (T i)) with hi|hi
  · exact (hA i hi).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (hc i hi).trans ((le_abs_self _).trans (le_add_of_nonneg_left (hn _)))

private theorem SmallBdd.weight (h : SmallBdd T f) (hn : ∀ i, 1 ≤ g i)
    (hl : ∃ c, ∀ᶠ i in large T, |f i| ≤ c * g i) :
    ∃ c, ∀ i, |f i| ≤ c * g i := by
  obtain ⟨c,hl⟩ := hl
  obtain ⟨A,hA⟩ := eventually_large.mp hl
  obtain ⟨b,hb⟩ := h A
  refine ⟨max c |b|, fun i => ?_⟩
  rcases le_total A (pace (T i)) with hi|hi
  · exact (hA i hi).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (zero_le_one.trans (hn i)))
  · exact (hb i hi).trans (((le_abs_self _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans (le_max_right _ _)) (hn i)))

theorem SmallBdd.sublin (h : SmallBdd T f)
    (hl : ∃ c, ∀ᶠ i in large T, |f i| ≤ c * spiral (T i)) :
    Sublin T f :=
  h.weight (fun _ => one_le_spiral _) hl

theorem SmallBdd.subquad (h : SmallBdd T f)
    (hl : ∃ c, ∀ᶠ i in large T, |f i| ≤ c * (spiral (T i) * pace (T i))) :
    Subquad T f :=
  h.weight (fun _ => one_le_mul_of_one_le_of_one_le (one_le_spiral _) (one_le_pace _)) hl

theorem tendsto_logpace (T : ι → ℝ) : Tendsto (fun i => logpace (T i)) (large T) atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
    (tendsto_log_atTop.comp (tendsto_pace T))

theorem Sublin.eventually (h : Sublin T f) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in large T, |f i| ≤ a * pace (T i) := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [(tendsto_logpace T).eventually (eventually_ge_atTop (c/a))] with i hi
  refine (hc i).trans ?_
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hi) (spiral_pos _).le).trans_eq
    (by rw [← spiral_mul_logpace]; ring)

theorem Sublin.eps (h : Sublin T f) (a : ℝ) (ha : 0 < a) :
    ∃ c, ∀ i, |f i| ≤ a * pace (T i) + c :=
  h.lin.smallBdd.bound (fun _ => by positivity) (h.eventually ha)

theorem Subquad.eventually (h : Subquad T f) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in large T, |f i| ≤ a * pace (T i)^2 := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [((sublin_spiral T).const_mul c).eventually ha] with i hi
  refine (hc i).trans ?_
  rw [sq, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hi) (pace_pos _).le

theorem Subquad.eps (h : Subquad T f) (a : ℝ) (ha : 0 < a) :
    ∃ c, ∀ i, |f i| ≤ a * pace (T i)^2 + c :=
  h.poly.smallBdd.bound (fun _ => by positivity) (h.eventually ha)

theorem sublin_logpace_pow (T : ι → ℝ) (n : ℕ) :
    Sublin T (fun i => logpace (T i) ^ n) := by
  refine ⟨exp 1 * (n+1).factorial, fun i => ?_⟩
  rw [abs_of_pos (by positivity), spiral, ← mul_div_assoc,
      le_div_iff₀ (logpace_pos _), ← pow_succ]
  have := pow_div_factorial_le_exp (logpace (T i)) (logpace_pos _).le (n+1)
  rw [show exp (logpace (T i)) = exp 1 * pace (T i) by
        rw [logpace, exp_add, exp_log (pace_pos _)],
      div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)] at this
  exact this.trans_eq (by ring)

theorem sublin_logpace (T : ι → ℝ) : Sublin T (fun i => logpace (T i)) := by
  simpa only [pow_one] using sublin_logpace_pow T 1

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Poly.sublin_ell (h : Poly T f) :
    Sublin T (fun i => ell (f i)) := by
  obtain ⟨P,h⟩ := h
  obtain ⟨c,_,hc⟩ := P.ell_le
  refine ((sublin_logpace T).const_mul c).of_le (fun i => ?_)
  rw [abs_of_nonneg (ell_nonneg _)]
  exact (ell_le_iff.mpr ((h i).trans (le_abs_self _))).trans <|
    (hc _).trans (by rw [ell_abs]; exact le_abs_self _)

namespace Flat

theorem comp (h : Flat T f) (r : κ → ι) : Flat (fun i => T (r i)) (fun i => f (r i)) := by
  intro M
  obtain ⟨c,h⟩ := h M
  exact ⟨c, fun i => h _⟩

theorem add (h : Flat T f) (k : Flat T g) : Flat T (fun i => f i + g i) := by
  intro M
  obtain ⟨a,ha⟩ := h M
  obtain ⟨b,hb⟩ := k M
  exact ⟨a+b,fun i => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (ha i) (hb i))⟩

theorem mul_expLin (h : Flat T f) (k : ExpLin T g) : Flat T (fun i => f i * g i) := by
  intro M
  obtain ⟨a,_,ha⟩ := k.bound
  obtain ⟨c,hc⟩ := h (M+a)
  refine ⟨c,fun i => ?_⟩
  rw [abs_mul]
  calc
    _ ≤ |f i| * exp (a * pace (T i)) := by gcongr; exact ha _
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (hc _) (exp_pos _).le).trans ?_
      rw [mul_assoc, ←exp_add, show -(M+a) * _ + _ = -M * pace (T i) by ring]

theorem of_le (h : Flat T f) (lh : ∀ i, |g i| ≤ |f i|) : Flat T g := by
  intro M
  obtain ⟨c,h⟩ := h M
  exact ⟨c,fun i => (lh i).trans (h i)⟩

theorem abs (h : Flat T f) : Flat T (fun i => |f i|) :=
  h.of_le (by simp)

theorem bounded (h : Flat T f) : ∃ c, ∀ i, |f i| ≤ c := by simpa using h 0

theorem lin (h : Flat T f) : Lin T f := by
  obtain ⟨c,h⟩ := h.bounded
  exact (Lin.const T c).of_le' h

theorem eventually (h : Flat T f) (M : ℝ) :
    ∀ᶠ i in large T, |f i| ≤ exp (-M * pace (T i)) := by
  obtain ⟨c,hc⟩ := h (M+1)
  filter_upwards [eventually_le_pace T c] with i hi
  refine (hc i).trans ?_
  have : c ≤ exp (pace (T i)) := by linarith [Real.add_one_le_exp (pace (T i))]
  refine (mul_le_mul_of_nonneg_right this (exp_pos _).le).trans ?_
  rw [←exp_add, exp_le_exp]
  linarith

end Flat

theorem SmallBdd.flat (h : SmallBdd T f)
    (hl : ∀ M : ℝ, ∀ᶠ i in large T, |f i| ≤ exp (-M * pace (T i))) :
    Flat T f := by
  intro M
  obtain ⟨A,hA⟩ := eventually_large.mp (hl M)
  obtain ⟨c,hc⟩ := h A
  refine ⟨max 1 (|c| * exp (|M| * A)), fun i => ?_⟩
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  rcases le_total A (pace (T i)) with hi|hi
  · apply le_max_of_le_left
    refine (mul_le_mul_of_nonneg_right (hA i hi) (exp_pos _).le).trans ?_
    rw [←exp_add, neg_mul, neg_add_cancel, exp_zero]
  · apply le_max_of_le_right
    exact mul_le_mul ((hc i hi).trans (le_abs_self _))
      (by gcongr; exact le_abs_self _) (exp_pos _).le (abs_nonneg _)


section shrink

variable {C : Type*} [Category* C] [Preadditive C] [Price C]
variable {X Y : ι → C} {F : ∀ i, X i ⟶ Y i} {R : Rate}

def CanShrink {X Y : C} (f : X ⟶ Y) (r : ℝ) : Prop :=
  ∀ ⦃s b⦄, price f s b → price f 0 (b + r * (|s| + 1))

theorem CanShrink.mono {X Y : C} {f : X ⟶ Y} {r R : ℝ} (h : CanShrink f r) (le : r ≤ R) :
    CanShrink f R := fun _ _ p => price_mono (h p) le_rfl (by gcongr)

/-- For a mild map, one can check affordability eventually (in size). -/
theorem Affordable.of_eventually (m : Mild T F)
    (h : ∀ M, ∃ s, R.Allows T s ∧
      ∀ᶠ i in large T, price (F i) (s i) (exp (-M * pace (T i)))) :
    Affordable R T F := by
  intro M
  obtain ⟨s,hs,h⟩ := h M
  obtain ⟨c,h⟩ := eventually_large.mp h
  obtain ⟨t,ht,p⟩ := m M
  obtain ⟨b,hb⟩ := ht.poly.smallBdd c
  refine ⟨_,hs.abs.add (.const _ _ |b|),fun i => ?_⟩
  rcases le_total c (pace (T i)) with hi|hi
  · exact price_mono (h i hi) ((le_abs_self _).trans (by simp)) le_rfl
  · refine price_mono (p i) ?_ le_rfl
    linarith [hb i hi, le_abs_self b, abs_nonneg (s i), le_abs_self (t i)]

/-- Approximation in rank at any fixed exponential precision suffices.
Rank bounds only needed eventually, and approximants themselves need not be uniform
as precision varies. -/
theorem Affordable.of_approx (m : Mild T F)
    (h : ∀ L, ∃ G : ∀ i, X i ⟶ Y i, Affordable R T G ∧
      ∀ᶠ i in large T, CanShrink (F i - G i) (exp (-L * pace (T i)))) :
    Affordable R T F := by
  refine .of_eventually m (fun M => ?_)
  obtain ⟨A,hA⟩ := allocation (ExpLin.const T 3) M
  obtain ⟨G,g,hg⟩ := h (A + 1)
  obtain ⟨s,hs,p⟩ := g A
  obtain ⟨t,ht,q⟩ := (m.sub g.mild) A
  refine ⟨_,hs.abs.add (.const _ _ (log 2)),?_⟩
  filter_upwards [hg, (ht.poly.abs.add (Poly.const T 1)).eventually_le_exp zero_lt_one] with i d b
  have sz : exp 0 + exp (s i) ≤ exp (|s i| + log 2) := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<2),mul_two]
    gcongr
    · exact abs_nonneg _
    · exact le_abs_self _
  have a := price_add (d (q i)) (p i) sz
  rw [sub_add_cancel] at a
  refine price_mono a le_rfl (le_trans ?_ (hA i))
  have : exp (-(A+1) * pace (T i)) * (|t i| + 1) ≤ exp (-A * pace (T i)) := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans b) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith
  linarith

theorem Affordable.of_flat (m : Mild T F) {G : ∀ i, X i ⟶ Y i} (g : Affordable R T G)
    {r : ι → ℝ} (hr : Flat T r) (h : ∀ i, CanShrink (F i - G i) (r i)) :
    Affordable R T F := by
  refine .of_approx m (fun L => ⟨G,g,?_⟩)
  filter_upwards [hr.eventually L] with i hi
  exact (h i).mono ((le_abs_self _).trans hi)

end shrink

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
