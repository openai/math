module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rattle.Rattle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Arithmetic tuning via Weyl differencing

Cf. "Integral lifting" in `jfabric` of the auxiliary reflecting-space
construction. Proves `Rattle.Law`. We implement a variant of the Fourier
argument there, in Zoom calculus:

* Want to hit `z` very closely by a sum of curve evaluations on independent
  grids. If this fails, every possible choice has a small value of the
  Fejér kernel centered at `z`. Tune mod a period `P`; even for absolute
  tuning this suffices (use period 1, since the displacements in this case
  are all small).
* On each grid use a triangular distribution (difference of two random
  points). **Add a small positive point mass at zero.** The Fourier test is
  the expected Fejér kernel value, where expectation denotes integration
  against these modified distributions. In `Block.response_prod` we do
  not write an expectation over the product; we just insert the Fourier
  multipliers one at a time, averaging translates of the test.
* On the Fourier side of the kernel test:
  * Detect the zero frequency.
  * At low frequencies all the expectations are in an infinitesimal sector
    around the positive axis, also after multiplication and target shift.
    This replaces comparison to a continuous average via Poisson summation.
    For linear phases one gets exact positivity (square kernel); the errors
    in approximating by linear phases are much smaller than the added point
    mass. There is no need for a preliminary tuning step, given a target
    small compared to the displacement range. See `Warm`, `Tune.low`.
  * Higher frequencies use an individual power saving. After multiplying,
    this suffices to beat the number of frequencies.
  * Thus this test isn't as small as predicted. See `Block.detected`,
    `Tune.solve`.

For the higher-frequency power saving:

* At valuation `-x` of the frequency (including period factor), choose
  rank `r` with `x/r` safely inside the interval (`d` to `s`) from
  displacement range valuation to mesh valuation. On the grid the
  corresponding degree in the phase then has coefficient valuation `v`
  with `v/r` safely between 0 and `s-d`. This is our main coefficient.
  Higher terms are subordinate.
* `Block.weyl`: exponential sum estimate using van der Corput
  differencing, down to rank one. Track `v` in `[rβ, rβ+ε]`. We can choose
  grid shifts at the appropriate valuation to preserve this criterion
  off-diagonal at rank `r-1`, because there is room to tune according to the
  actual `v`. The shifts are also short enough not to change the average
  significantly (proved by reindexing tables). Cauchy-Schwarz then gives
  a saving according to the previous rank.
* At rank one use a shift giving almost a sign flip throughout.
* We phrase all this using a recursive hypothesis `Top` (rank-fold
  differences approximated well by the main coefficient times a product);
  `Top.polynomial` verifies this once with `r!` multiplier.
  Application in `Tune.high`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rattle

set_option autoImplicit false

noncomputable section

section
open scoped ZoomCalc.KGrow ZoomCalc.ZRead RealArith

open ZoomCalc J
open scoped ComplexConjugate ZoomCalc.Tablet

variable [Zoom]
section Reindex

variable [GenericTheory] {A R B S : Type} [Reps A R] [Reps B S] [Tabular A] [Tabular B]

private theorem price_change {e : A → B} (le' : Lifts e) (he : Function.Injective e)
    {f : B → KC} (lf : Lifts f) (hf : ∀ i, Price 0 (f i))
    {p : ℝ} (hc : Price p (tabCard B - tabCard A)) :
    Price p (integralZ (tabZ B) f - ∫ᶻ i, f (e i) ∂tabZ A) := by
  classical
  have lp : Lifts (fun b => b ∈ Set.range e) :=
    LiftsOn.ex_tab ((LiftsOn.id.snd.post le').eq LiftsOn.id.fst)
  let g (b : B) : K := if b ∈ Set.range e then 0 else 1
  have lg : Lifts g := lp.if_then_else (.const _) (.const _)
  have pg : Price p (∫ᶻ b, |g b| ∂tabZ B) := by
    have E : tabCard A = ∫ᶻ b, 1 - |g b| ∂tabZ B := by
      rw [← tabInt_one]
      apply tabInt_inj le' he (.const _)
      · intro i; simp [g]
      · intro i hi; simp [g, hi, -Set.mem_range]
    rwa [E, integralZ_sub, tabInt_one, sub_sub_cancel] at hc
  have E : ∫ᶻ i, f (e i) ∂tabZ A = ∫ᶻ b, f b - g b • f b ∂tabZ B := by
    apply tabInt_inj le' he (le'.post lf)
    · intro i; simp [g]
    · intro i hi; simp [g, hi, -Set.mem_range]
  rw [E, integralZ_sub, sub_sub_cancel]
  simpa using price_tabInt_smul lg lf pg hf

end Reindex

/-! ## The normalized average over an integer interval -/

structure Block where
  n : Zed
  n_pos : 0 < n
  w : ℝ
  pos : 0 < w
  exact : ExactPrice (-w) n.val

namespace Block

variable (I J : Block)

abbrev Domain := ↥I.n.set

def x (i : I.Domain) : K := i.1.val

def size := tabCard I.Domain

lemma size_eq : I.size = I.n.val + I.n.val + 1 := by
  have hn : (0 : Zed).val < I.n.val := I.n_pos
  rw [Zed.val_zero] at hn
  exact (Zed.card_set _).trans (max_eq_left (by positivity))

lemma size_pos : 0 < I.size := by
  have hn : (0 : Zed).val < I.n.val := I.n_pos
  rw [Zed.val_zero] at hn
  rw [size_eq]; positivity

lemma size_exact : ExactPrice (-I.w) I.size := by
  rw [size_eq, ← two_mul]
  zprice [I.exact, I.pos]

lemma x_int (i : I.Domain) : IntK (I.x i) := i.1.int

lemma x_abs (i : I.Domain) : |I.x i| ≤ I.n.val := by
  rw [x, ← Zed.val_abs]
  exact i.2

lemma x_price (i : I.Domain) : Price (-I.w) (I.x i) :=
  I.exact.price.of_abs_le ((I.x_abs i).trans (le_abs_self _))

lemma x_lift : Lifts I.x := Zed.lifts_val_iff.mpr LiftsOn.id.val

lemma discrete {x : K} (hx : IntK x) (hne : x ≠ 0) : Low 0 x := by
  refine Low.of_abs_le (a := 1) (by zprice []) ?_
  rw [abs_one]
  rcases hne.lt_or_gt with h | h
  · simpa [abs_of_neg h] using IntK.add_one_le .zero hx.neg (neg_pos.mpr h)
  · simpa [abs_of_pos h] using IntK.add_one_le .zero hx h

lemma diff_low {i j : I.Domain} (h : i ≠ j) : Low 0 (I.x i - I.x j) :=
  discrete ((I.x_int _).sub (I.x_int _)) (sub_ne_zero.mpr fun e =>
    h (Subtype.ext (Zed.val_injective e)))

lemma floor_diff (x : K) : Price 0 (x.floor - x) := by
  refine Price.of_abs_le (b := 1) (by zprice []) ?_
  rw [abs_one, abs_le]
  constructor
  · have := x.lt_floor_add_one
    linarith
  · have := x.floor_le
    linarith

lemma floor_exact {p : ℝ} {x : K} (hp : p < 0) (hx : ExactPrice p x) :
    ExactPrice p x.floor := by zprice [hp, hx, floor_diff x]

def make (w : ℝ) (hw : 0 < w) : Block where
  n := Zed.floor (mon (-w)/2)
  n_pos := by
    refine lt_of_lt_of_le zero_lt_one (Zed.le_floor.mpr ?_)
    rw [Zed.val_one]
    kgrow [hw]
  w := w
  pos := hw
  exact := floor_exact (neg_neg_of_pos hw) (by zprice [])

def avg (f : I.Domain → KC) : KC :=
  I.size⁻¹ • integralZ (tabZ I.Domain) f

lemma avg_add (f g : I.Domain → KC) :
    I.avg (fun i => f i + g i) = I.avg f + I.avg g := by
  unfold avg
  rw [integralZ_add, smul_add]

lemma avg_sub (f g : I.Domain → KC) :
    I.avg (fun i => f i - g i) = I.avg f - I.avg g := by
  unfold avg
  rw [integralZ_sub, smul_sub]

lemma avg_left (c : KC) (f : I.Domain → KC) :
    I.avg (fun i => c * f i) = c * I.avg f := by
  unfold avg
  rw [integralZ_const_mul_c, mul_smul_comm]

lemma avg_right (f : I.Domain → KC) (c : KC) :
    I.avg (fun i => f i * c) = I.avg f * c := by
  unfold avg
  rw [integralZ_mul_const_c, smul_mul_assoc]

lemma avg_conj (f : I.Domain → KC) :
    I.avg (fun i => conj (f i)) = conj (I.avg f) := by
  unfold avg
  rw [← conj_integralZ]
  simp [Algebra.smul_def]

lemma avg_re (f : I.Domain → KC) :
    (I.avg f).re = I.size⁻¹ * ∫ᶻ i, (f i).re ∂tabZ I.Domain := by
  unfold avg
  rw [← re_integralZ]
  generalize I.size⁻¹ = a
  simp [Algebra.smul_def]

lemma congr {f g : I.Domain → KC} (h : ∀ i, f i = g i) :
    I.avg f = I.avg g := congrArg _ (funext h)

variable [GenericTheory]

lemma avg_const (c : KC) : I.avg (fun _ => c) = c := by
  rw [avg, tabInt_const]
  exact inv_smul_smul₀ I.size_pos.ne' _

lemma swap (f : I.Domain → J.Domain → KC)
    (lf : Lifts (fun z : _ × _ => f z.1 z.2)) :
    I.avg (fun i => J.avg (f i)) = J.avg (fun j => I.avg (fun i => f i j)) := by
  unfold avg
  rw [integralZ_smul, integralZ_smul, smul_comm, tabInt_swap lf]

lemma lift_avg {A R : Type} [Reps A R] {f : A → I.Domain → KC}
    (lf : Lifts (fun z : _ × _ => f z.1 z.2)) :
    Lifts (fun x => I.avg (f x)) := (LiftsOn.const _).smul (LiftsOn.tabInt lf)

lemma price {f : I.Domain → KC} {p : ℝ} (lf : Lifts f) (h : ∀ i, Price p (f i)) :
    Price p (I.avg f) := by
  unfold avg
  zprice [price_tabInt I.size_exact.price lf h, I.size_exact]

lemma mono {f g : I.Domain → KC} (lf : Lifts f) (lg : Lifts g)
    (h : ∀ i, (f i).re ≤ (g i).re) :
    (I.avg f).re ≤ (I.avg g).re := by
  rw [avg_re, avg_re]
  exact mul_le_mul_of_nonneg_left (tabInt_mono lf.re lg.re h)
    (inv_nonneg.mpr I.size_pos.le)

open Classical in
lemma price_diag {f : I.Domain → KC} {p : ℝ} (lf : Lifts f)
    (i : I.Domain) (h : ∀ j, i ≠ j → Price p (f j))
    (hi : Price 0 (f i)) (hp : p ≤ I.w) : Price p (I.avg f) := by
  let g j := if i = j then f j else 0
  have lg : Lifts g := ((LiftsOn.const _).eq LiftsOn.id).if_then_else lf (.const _)
  have P : Price p (I.avg f - I.avg g) := by
    rw [← avg_sub]
    refine I.price (lf.sub lg) ?_
    intro j
    by_cases e : i = j
    · simp [g, e]
    · simpa [g, e] using h j e
  have Q : Price p (I.avg g) := by
    unfold avg g
    rw [tabInt_ite_eq]
    zprice [hp, I.size_exact, hi]
  exact sub_add_cancel (I.avg f) (I.avg g) ▸ P.add Q

lemma shift (f : K → KC) (lf : Lifts f) (hf : ∀ x, Price 0 (f x))
    {p : ℝ} {h : K} (ih : IntK h) (ph : Price (p - I.w) h) :
    Price p (I.avg (fun i => f (I.x i + h)) - I.avg (fun i => f (I.x i))) := by
  let k : Zed := ⟨h, ih⟩
  let n := I.n + |k|
  have pc : Price (p - I.w) (tabCard n.set - tabCard I.Domain) := by
    have N : (0 : Zed).val < I.n.val := I.n_pos
    rw [Zed.val_zero] at N
    rw [Zed.card_set, ← size, size_eq]
    unfold n
    rw [Zed.val_add, Zed.val_abs, max_eq_left (by positivity)]
    change Price _ (_ + |h| + _ + _ - _)
    convert ph.abs.add ph.abs using 1
    have : k.val = h := rfl
    rw [this]
    ring
  let g (i : n.set) := f i.val.val
  have lg : Lifts g := (Zed.lifts_val_iff.mpr LiftsOn.id.val).post lf
  let c := I.size⁻¹ • integralZ (tabZ n.set) g
  have H (u : Zed) (hu : |u| ≤ |k|) :
      Price p (c - I.avg (fun i => f (I.x i + u.val))) := by
    let e (i : I.Domain) : n.set :=
      ⟨i.1 + u, (abs_add_le _ _).trans (add_le_add i.2 hu)⟩
    have le : Lifts e := (Zed.lifts_val_iff.mp (I.x_lift.add (.const _))).subtype_mk _
    have he : Function.Injective e := fun _ _ eq => Subtype.ext
      (add_right_cancel (congrArg Subtype.val eq))
    unfold c avg
    rw [← smul_sub]
    change Price _ (_ • (_ - ∫ᶻ i, g (e i) ∂tabZ I.Domain))
    zprice [price_change le he lg (fun _ => hf _) pc, I.size_exact]
  have A := H 0 (by simp)
  simp only [Zed.val_zero, add_zero] at A
  simpa only [sub_sub_sub_cancel_left] using A.sub (H k le_rfl)

lemma price_variance (g : I.Domain → KC) (lg : Lifts g) {p : ℝ}
    (h : Price p (I.avg (fun i => g i * conj (g i)))) :
    Price (p/2) (I.avg g) := by
  let a := I.avg g
  have e : (a * conj a).re ≤ (I.avg (fun i => g i * conj (g i))).re := by
    calc _ = (I.avg (fun i => g i * conj a + a * conj (g i) - a * conj a)).re := by
            rw [avg_sub, avg_add, avg_right, avg_left, avg_conj, avg_const]
            rw [show I.avg g = a from rfl, add_sub_cancel_right]
         _ ≤ _ := by
            refine I.mono (by zread [lg]) (by zread [lg]) ?_
            intro i
            rw [← sub_nonneg, ← KC.sub_re]
            have nonneg (z : KC) : 0 ≤ (z * conj z).re := by
              rw [KC.mul_conj]
              simpa using KC.normSq_nonneg z
            convert nonneg (g i - a) using 2
            rw [map_sub]; ring
  rw [KC.mul_conj, KC.ofK_re] at e
  have Q := h.re.of_le (KC.normSq_nonneg _) e
  exact price_norm_iff.mp Q.sqrt

/-- Van der Corput: the shifts using block `J` have small off-diagonal
correlations, and approximate the original mean. -/
lemma differencing (f : J.Domain → I.Domain → KC)
    (lf : Lifts (fun z : _ × _ => f z.1 z.2))
    (hf : ∀ j i, Price 0 (f j i)) {p : ℝ} (hp : p ≤ J.w)
    (hoff : ∀ j k, j ≠ k → Price p (I.avg (fun i => f j i * conj (f k i))))
    {a : KC} (ha : ∀ j, Price (p/2) (I.avg (f j) - a)) :
    Price (p/2) a := by
  let g i := J.avg (fun j => f j i)
  have lg : Lifts g := J.lift_avg (by zread [lf])
  have Q : Price (p/2) (I.avg g - a) := by
    rw [show I.avg g = _ from (J.swap I f lf).symm, ← J.avg_const a, ← J.avg_sub]
    exact J.price ((I.lift_avg lf).sub (.const _)) ha
  suffices P : Price (p/2) (I.avg g) by simpa using P.sub Q
  apply I.price_variance _ lg
  have E : I.avg (fun i => g i * conj (g i)) =
      J.avg (fun j => I.avg (fun i => f j i * conj (g i))) := by
    rw [J.swap I _ (by zread [lf, lg])]
    exact I.congr fun i => (J.avg_right _ _).symm
  rw [E]
  refine J.price (I.lift_avg (by zread [lf, lg])) ?_
  intro j
  rw [show (fun i => f j i * conj (g i)) =
      (fun i => J.avg (fun k => f j i * conj (f k i))) from
      funext fun i => by rw [J.avg_left, J.avg_conj],
    I.swap J _ (by zread [lf])]
  refine J.price_diag (I.lift_avg (by zread [lf])) j (hoff _) ?_ hp
  refine I.price (by zread [lf]) fun i => ?_
  simpa using (hf _ _).mul (hf _ _).conj

end Block

/-! ## Finite differences

Hypothesis for `r`-fold differencing. One can think of this as saying
that the `r`-fold difference of `f` is the `r`-linear map with coefficient
`c`, up to an error (`t`) also gaining a product of increments.
-/

def Top (w : ℝ) : ℕ → ℝ → (K → K) → K → Prop
  | 0, t, f, c => ∀ x, Price (-w) x → Price t (f x - c)
  | r+1, t, f, c => ∀ y z, Price (-w) y → Price (-w) z →
    ∀ p, Price p (y-z) →
      Top w r (t + p) (fun x => f (x+y) - f (x+z)) (c * (y-z))

namespace Top

variable {w : ℝ}

lemma sum {ι : Type} (s : Finset ι) {r : ℕ} {t : ℝ} (f : ι → K → K) (c : ι → K)
    (h : ∀ i ∈ s, Top w r t (f i) (c i)) :
    Top w r t (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) := by
  induction r generalizing t f c with
  | zero =>
    intro x hx
    rw [← Finset.sum_sub_distrib]
    exact Price.sum fun i hi => h i hi x hx
  | succ r ih =>
    intro y z hy hz p hp
    simp only [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact ih _ _ (fun i hi => h i hi y z hy hz p hp)

open Finset

private lemma telescoping (s : Finset ℕ) (f g : ℕ → K) :
    ∏ i ∈ s, f i - ∏ i ∈ s, g i =
    ∑ i ∈ s, (f i - g i) * ∏ j ∈ s.erase i, (if j < i then g j else f j) := by
  have e := prod_sub_ordered s f (fun i => f i - g i)
  simp only [sub_sub_cancel] at e
  rw [e, sub_sub_cancel]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  congr 1
  rw [prod_filter, prod_filter, ← prod_mul_distrib, show s.erase i = s.filter (· ≠ i) by ext; simp [and_comm], prod_filter]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h|h|h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

private lemma linear_product (s : Finset ℕ) (d : ℕ → K) (a : K) {r : ℕ} {t : ℝ}
    (hd : ∀ i, Price (-w) (d i))
    (ha : r < s.card → Price (t + w * (s.card - (r:ℝ))) a) :
    Top w r t (fun x => a * ∏ i ∈ s, (x + d i))
      (if s.card = r then a * r.factorial else 0) := by
  induction r generalizing s d a t with
  | zero =>
    intro x hx
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    rw [ite_eq_right h.card_pos.ne', sub_zero]
    have e := (ha h.card_pos).mul
      (Price.prod (s := s) fun i _ => hx.add (hd i))
    convert e using 1
    simp; ring
  | succ r ih =>
    intro y z hy hz p hp
    let d' i j := (if j < i then z else y) + d j
    have E (x) : a * ∏ i ∈ s, (x+y+d i) - a * ∏ i ∈ s, (x+z+d i) =
        ∑ i ∈ s, a*(y-z) * ∏ j ∈ s.erase i, (x + d' i j) := by
      rw [← mul_sub, telescoping, mul_sum]
      simp [d', ← add_assoc, apply_ite, ite_add, mul_assoc]
    simp only [E]
    rw [show (if s.card = r+1 then a * (r+1).factorial else 0) * (y-z) =
        ∑ _i ∈ s, if s.card = r+1 then a*(y-z)*r.factorial else 0 from by
      rw [sum_const]
      split
      · rename_i e
        rw [e, Nat.factorial_succ, nsmul_eq_mul]
        push_cast
        ring
      · simp]
    refine Top.sum _ _ _ fun i hi => ?_
    have e : (s.erase i).card + 1 = s.card := card_erase_add_one hi
    simp only [show s.card = r+1 ↔ (s.erase i).card = r by omega]
    refine ih _ _ _ ?_ ?_
    · intro j; unfold d'
      split <;> exact Price.add (by assumption) (hd _)
    intro hr
    convert (ha (by omega)).mul hp using 1
    rw [← e]
    push_cast
    ring

lemma polynomial {s : Finset ℕ} (a : ℕ → K) {d : K} (hd : Price (-w) d)
    {r : ℕ} (hr : r ∈ s) {t : ℝ}
    (ha : ∀ n ∈ s, r < n → Price (t + w * (n - (r:ℝ))) (a n)) :
    Top w r t (fun x => ∑ n ∈ s, a n * (x + d)^n) (a r * r.factorial) := by
  have h (n) (hn : n ∈ s) : Top w r t (fun x => a n * (x + d)^n)
      (if n = r then a n * r.factorial else 0) := by
    simpa using linear_product (r:=r) (t:=t) (range n) _ (a n) (fun _ => hd)
      (by simpa using ha n hn)
  simpa [hr] using Top.sum s _ _ h

end Top

variable [GenericTheory]

lemma Block.cancel (I : Block) (f : K → K) (lf : Lifts f)
    {p q : ℝ} {h : K} (ih : IntK h) (ph : Price (p - I.w) h)
    {θ : K} (hθ : Low q (KC.wave θ - 1))
    (hf : ∀ i, Price p (f (I.x i + h) - (θ + f (I.x i)))) :
    Price (p - q) (I.avg (fun i => KC.wave (f (I.x i)))) := by
  have h₁ := I.shift (fun x => KC.wave (f x)) (by zread [lf])
    (fun _ => Price.wave _) ih ph
  have h₂ : Price p (I.avg (fun i => KC.wave (f (I.x i + h)) -
      KC.wave θ * KC.wave (f (I.x i)))) := by
    refine I.price (by zread [lf, I.x_lift]) ?_
    intro i
    rw [← KC.wave_add]
    exact (hf i).wave_sub
  rw [I.avg_sub, I.avg_left] at h₂
  have h₃ := h₁.sub h₂
  rw [sub_sub_sub_cancel_left, ← sub_one_mul] at h₃
  zprice [h₃, hθ]

/-- The differencing estimate when the top difference almost doesn't vary. -/
lemma Block.weyl (I : Block) {ε β : ℝ} (he : 0 < ε)
    (hlo : 3*ε ≤ β) (hhi : β ≤ I.w - 3*ε)
    {r : ℕ} (hr : 1 ≤ r) {f : K → K} (lf : Lifts f)
    {v : ℝ} (hv : β*r ≤ v) (hv' : v ≤ β*r + ε)
    {c : K} (hc : ExactPrice v c) (ht : Top I.w r (v+ε) f c) :
    Price (ε/2^r) (I.avg (fun i => KC.wave (f (I.x i)))) := by
  induction r, hr using Nat.le_induction generalizing f v c with
  | base =>
    simp only [Nat.cast_one, mul_one] at hv hv'
    let s := 1/2/c
    have es : ExactPrice (-v) s := by unfold s; zprice [hc]
    have e : ExactPrice (-v) s.floor :=
      Block.floor_exact (by rarith [hv, hlo, he]) es
    rw [← sub_zero (ε/_)]
    refine I.cancel _ lf (IntK.floor s) (by zprice [e, he, hhi, hv'])
      (θ := 1/2) (.wave_sub_one (by zprice []) (by norm_num)) ?_
    intro i
    have cs : c * s = 1/2 := by
      rw [mul_comm]; exact div_mul_cancel₀ _ (by zprice [hc])
    have H := ht s.floor 0 (by zprice [e, he, hhi, hv']) .zero (-v)
      (by simpa using e.price) (I.x i) (I.x_price i)
    simp only [add_zero, sub_zero] at H
    rw [add_comm (1/2), ← sub_sub, ← cs]
    have P : Price v (c*s.floor - c*s) := by
      rw [← mul_sub]
      simpa using hc.price.mul (Block.floor_diff s)
    have Q := (H.mono (q:=ε) (by rarith [])).add (P.mono (by rarith [he, hlo, hv]))
    rw [sub_add_sub_cancel] at Q
    zprice [Q, he]
  | succ r hr ih =>
    let J := Block.make ε he
    have jw : J.w = ε := rfl
    push_cast at hv hv'
    let d : ℝ := β*r + ε - v
    have hd : d < 0 := by unfold d; rarith [hv, hlo, he]
    have hd' : -β ≤ d := by unfold d; rarith [hv']
    let m := (mon d).floor
    have em : ExactPrice d m := Block.floor_exact hd (by zprice [])
    let u j := m * J.x j
    have pu (j) : Price (ε - I.w) (u j) := by
      unfold u
      zprice [em, J.x_price j, jw, hhi, hd', he]
    have pp : ε/2^r ≤ ε := div_le_self he.le (one_le_pow₀ (by norm_num))
    rw [pow_succ, ← div_div]
    have lu : Lifts u := (LiftsOn.const _).mul J.x_lift
    refine I.differencing J (fun j i => KC.wave (f (I.x i + u j)))
      (by zread [lf, I.x_lift, lu]) (fun _ _ => Price.wave _) pp ?_ ?_
    · intro j k hjk
      have e : u j - u k = m * (J.x j - J.x k) := (mul_sub ..).symm
      have pe : Price (d-ε) (u j - u k) := by
        rw [e]; zprice [em, jw, J.x_price j, J.x_price k]
      have le : Low d (u j - u k) := by rw [e]; zprice [em, J.diff_low hjk]
      obtain ⟨p, ep⟩ := between pe le
      simp only [KC.conj_wave, ← KC.wave_add, ← sub_eq_add_neg]
      have pt := ht _ _ (by zprice [pu j, he]) (by zprice [pu k, he]) p ep.price
      rw [add_right_comm v] at pt
      refine ih (f := fun x => f (x + u j) - f (x + u k)) (by zread [lf]) ?_ ?_ (hc.mul ep) pt
      · have := pe.le ep.low; unfold d at *; rarith [this]
      · have := ep.price.le le; unfold d at *; rarith [this]
    · intro j
      exact I.shift (fun x => KC.wave (f x)) (by zread [lf]) (fun _ => Price.wave _)
        ((IntK.floor _).mul (J.x_int j)) (by zprice [pu j, pp, he])

/-! ## The Fejér kernel test -/

namespace Block

variable (I J : Block)

omit [GenericTheory] in
def pair (f : I.Domain → I.Domain → KC) : KC :=
  I.avg (fun i => I.avg (f i))

lemma pair_lift {A R : Type} [Reps A R] {f : A → I.Domain → I.Domain → KC}
    (lf : Lifts (fun z : (_ × _) × _ => f z.1.1 z.1.2 z.2)) :
    Lifts (fun a => I.pair (f a)) :=
  I.lift_avg (I.lift_avg lf)

omit [GenericTheory] in
lemma pair_congr {f g : I.Domain → I.Domain → KC} (h : ∀ i j, f i j = g i j) :
    I.pair f = I.pair g := congrArg _ (by funext; apply h)

omit [GenericTheory] in
lemma pair_add (f g : I.Domain → I.Domain → KC) :
    I.pair (fun i j => f i j + g i j) = I.pair f + I.pair g := by
  simp only [pair, avg_add]

omit [GenericTheory] in
lemma pair_sub (f g : I.Domain → I.Domain → KC) :
    I.pair (fun i j => f i j - g i j) = I.pair f - I.pair g := by
  simp only [pair, avg_sub]

omit [GenericTheory] in
lemma pair_left (c : KC) (f : I.Domain → I.Domain → KC) :
    I.pair (fun i j => c * f i j) = c * I.pair f := by
  simp only [pair, avg_left]

lemma pair_price {p : ℝ} {f : I.Domain → I.Domain → KC}
    (lf : Lifts (fun z : _ × _ => f z.1 z.2))
    (h : ∀ i j, Price p (f i j)) : Price p (I.pair f) :=
  I.price (I.lift_avg lf) fun i => I.price (by zread [lf]) (h i)

lemma pair_swap₁ (f : I.Domain → J.Domain → J.Domain → KC)
    (lf : Lifts (fun z : _ × _ × _ => f z.1 z.2.1 z.2.2)) :
    I.avg (fun i => J.pair (f i)) = J.pair (fun j k => I.avg (fun i => f i j k)) := by
  unfold pair
  rw [I.swap J _ (J.lift_avg (by zread [lf]))]
  refine J.congr fun j => ?_
  exact I.swap _ _ (by zread [lf])

lemma pair_swap (f : I.Domain → I.Domain → J.Domain → J.Domain → KC)
    (lf : Lifts (fun z : _ × _ × _ × _ => f z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    I.pair (fun a b => J.pair (f a b)) =
      J.pair (fun j k => I.pair (fun a b => f a b j k)) := by
  refine Eq.trans ?_ (I.pair_swap₁ J (fun a j k => I.avg (fun b => f a b j k))
    (I.lift_avg (by zread [lf])))
  exact I.congr fun a => I.pair_swap₁ _ (f a) (by zread [lf])

omit [GenericTheory] in
lemma pair_linear (θ : K) :
    I.pair (fun i j => KC.wave ((I.x i - I.x j) * θ)) =
      (I.avg (fun i => KC.wave (I.x i * θ))).normSq := by
  simp only [pair, add_mul, neg_mul, sub_eq_add_neg, KC.wave_add, ← KC.conj_wave,
    avg_left, avg_conj, avg_right, KC.mul_conj]

lemma fejer_small {p : ℝ} {θ : K} (h : Low p (KC.wave θ - 1)) :
    Price ((I.w-p)+(I.w-p)) (I.pair (fun i j => KC.wave ((I.x i - I.x j) * θ))) := by
  rw [pair_linear, price_ofK_iff]
  refine Price.normSq (I.cancel (fun x => x * θ) (by zread []) .one (by zprice []) h ?_)
  intro i
  rw [add_comm, add_mul, one_mul, sub_self]
  exact .zero

lemma pair_mono {f g : I.Domain → I.Domain → KC}
    (lf : Lifts (fun z : _ × _ => f z.1 z.2))
    (lg : Lifts (fun z : _ × _ => g z.1 z.2))
    (h : ∀ i j, (f i j).re ≤ (g i j).re) :
    (I.pair f).re ≤ (I.pair g).re :=
  I.mono (I.lift_avg lf) (I.lift_avg lg) fun i =>
    I.mono (by zread [lf]) (by zread [lg]) (h i)

lemma detected {p : ℝ} (hp : I.w < p) {f : I.Domain → I.Domain → KC}
    (lf : Lifts (fun z : _ × _ => f z.1 z.2))
    (hd : ∀ i, 1 ≤ (f i i).re)
    (ho : ∀ i j, i ≠ j → 0 ≤ (f i j).re ∨ Price p (f i j)) :
    ¬ Price p (I.pair f) := by
  intro h
  classical
  let d (i j : I.Domain) : KC := if i = j then 1 else 0
  have ld : Lifts (fun z : _ × _ => d z.1 z.2) :=
    (LiftsOn.id.fst.eq LiftsOn.id.snd).if_then_else (.const _) (.const _)
  have ed : I.pair d = I.size⁻¹ • (1 : KC) := by
    rw [pair, ← I.avg_const (I.size⁻¹ • (1 : KC))]
    refine I.congr fun i => ?_
    unfold avg d
    rw [tabInt_ite_eq i (fun _ => (1 : KC))]
  let e := mon ((I.w+p)/2)
  have he : 0 ≤ e := (mon_pos _).le
  have H : (I.pair d).re ≤ (I.pair (fun i j => f i j + e)).re := by
    refine I.pair_mono ld (lf.add (.const _)) ?_
    intro i j
    rw [KC.add_re, KC.ofK_re]
    unfold d
    split
    · subst j
      simpa using (hd i).trans (le_add_of_nonneg_right he)
    · rename_i hne
      rw [KC.zero_re]
      rcases ho i j hne with hp' | hp'
      · exact add_nonneg hp' he
      · unfold e
        kgrow [hp'.re, hp]
  rw [ed, KC.smul_def, mul_one, KC.ofK_re, I.pair_add, KC.add_re,
    show I.pair (fun _ _ => (e:KC)) = _ from (avg_const ..).trans (avg_const ..), KC.ofK_re] at H
  unfold e at H
  kgrow [H, h.re, hp, I.size_exact, I.size_pos]

omit [GenericTheory] in
def response (u : K → KC) (z : K) :=
  I.pair (fun i j => u (I.x i - I.x j) * KC.wave ((I.x i - I.x j) * z))

omit [GenericTheory] in
def factor (δ : KC) (g : J.Domain → J.Domain → K) (ξ : K) :=
  δ + J.pair (fun i j => KC.wave (ξ * g i j))

lemma factor_lift {δ : KC} {g : J.Domain → J.Domain → K}
    (lg : Lifts (fun z : _ × _ => g z.1 z.2)) :
    Lifts (J.factor δ g) :=
  (LiftsOn.const _).add (J.pair_lift (by zread [lg]))

lemma response_step {u : K → KC} {g : J.Domain → J.Domain → K}
    (lu : Lifts u) (lg : Lifts (fun z : _ × _ => g z.1 z.2))
    {δ : KC} (pδ : Price 0 δ) {p : ℝ} {z : K}
    (a : Price p (I.response u z)) (b : ∀ i j, Price p (I.response u (z + g i j))) :
    Price p (I.response (fun ξ => J.factor δ g ξ * u ξ) z) := by
  have h : Price p (δ * I.response u z + J.pair (fun i j => I.response u (z + g i j))) :=
    (by zprice [a, pδ] : Price p (_*_)).add
      (J.pair_price (I.pair_lift (by zread [lu, lg, I.x_lift])) b)
  convert h using 1
  unfold response
  rw [J.pair_swap I _ (by zread [lu, lg, I.x_lift]), ← I.pair_left, ← I.pair_add]
  refine I.pair_congr fun i j => ?_
  simp only [factor, mul_add, KC.wave_add, pair_left]
  ring

lemma lift_factors {ι : Type} (s : Finset ι) (g : ι → J.Domain → J.Domain → K)
    (lg : ∀ i, Lifts (fun z : _ × _ => g i z.1 z.2)) (δ : KC) :
    Lifts (fun ξ => ∏ i ∈ s, J.factor δ (g i) ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (J.factor_lift (lg i)).mul ih

lemma response_prod {ι : Type} (s : Finset ι) (g : ι → J.Domain → J.Domain → K)
    (lg : ∀ i, Lifts (fun z : _ × _ => g i z.1 z.2)) (hg : ∀ i a, g i a a = 0)
    {δ : KC} (pδ : Price 0 δ) {p : ℝ} (z : K)
    (h : ∀ a b : ι → J.Domain,
      Low p (KC.wave ((∑ i ∈ s, g i (a i) (b i)) + z) - 1)) :
    Price ((I.w-p)+(I.w-p)) (I.response (fun ξ => ∏ i ∈ s, J.factor δ (g i) ξ) z) := by
  classical
  let o : J.Domain := ⟨0, by simpa using J.n_pos.le⟩
  induction s using Finset.induction_on generalizing z with
  | empty =>
    specialize h (fun _ => o) (fun _ => o)
    simp only [Finset.sum_empty, zero_add] at h
    simp only [Finset.prod_empty, response, one_mul]
    exact I.fejer_small h
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have H (x y) (a b : ι → J.Domain) :
        Low p (KC.wave ((∑ j ∈ s, g j (a j) (b j)) + (z + g i x y)) - 1) := by
      specialize h (Function.update a i x) (Function.update b i y)
      rw [Finset.sum_insert hi, Function.update_self, Function.update_self,
        add_assoc, add_comm (g i x y), add_assoc] at h
      convert h using 4
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [show j ≠ i from by rintro rfl; contradiction]
    refine I.response_step J (J.lift_factors s g lg _) (lg i) pδ ?_
      (fun x y => ih _ (H x y))
    simpa [hg] using ih _ (H o o)

end Block

omit [GenericTheory]

/-- In the infinitesimal sector about the positive real axis. -/
def Warm (x : KC) : Prop := ∃ y : K, 0 < y ∧ High 0 (x / y - 1)

namespace Warm

lemma one : Warm 1 :=
  ⟨1, one_pos, by simp⟩

lemma mul {x y : KC} (hx : Warm x) (hy : Warm y) : Warm (x*y) := by
  obtain ⟨a, pa, ha⟩ := hx
  obtain ⟨b, pb, hb⟩ := hy
  refine ⟨_, mul_pos pa pb, ?_⟩
  rw [KC.ofK_mul, ← div_mul_div_comm,
    show x / a * (y / b) - 1 = (x/a - 1) * (y/b) + (y/b - 1) by ring]
  zprice [ha, hb]

lemma re {x : KC} (h : Warm x) : 0 ≤ x.re := by
  obtain ⟨a, pa, ha⟩ := h
  have hx := ha.re
  rw [KC.sub_re, div_eq_mul_inv, ← KC.ofK_inv, KC.mul_re, KC.ofK_re,
    KC.ofK_im, KC.one_re, mul_zero, sub_zero] at hx
  have H : 0 ≤ x.re * a⁻¹ := by kgrow [hx]
  exact nonneg_of_mul_nonneg_left H (inv_pos.mpr pa)

lemma prod {ι : Type} {f : ι → KC} (h : ∀ i, Warm (f i)) (s : Finset ι) :
    Warm (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert _ _ hi ih => rw [Finset.prod_insert hi]; exact (h _).mul ih

lemma near {x : KC} {a : K} (pa : 0 < a) {p : ℝ}
    (ha : Low p a) (hx : High p (x - a)) : Warm x := by
  refine ⟨a, pa, ?_⟩
  rw [div_sub_one (by zprice [ha])]
  zprice [ha, hx]

end Warm

/-! ## Scales and curves -/

namespace Tune

/-- Fixed positive rate for the differencing step. -/
abbrev ε (w : ℝ) := w/100000

def f (b : ℕ) (c : ℕ → K) (s : ℝ) (x : K) :=
  value b c (mon s * x)

def g (J : Block) (b : ℕ) (s : ℝ) (P : K) (c : ℕ → K)
    (i j : J.Domain) := f b c s (J.x i - J.x j) * P⁻¹

variable {w d s : ℝ} {b l : ℕ} {J : Block} {P : K}

lemma g_zero (c : ℕ → K) (i : J.Domain) :
    g J b s P c i i = 0 := by
  rw [g, f, sub_self, mul_zero, value, Finset.sum_eq_zero, zero_mul]
  intro r hr
  rw [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hr).1), mul_zero]

lemma lg (c : ℕ → K) : Lifts (fun z : _ × _ => g J b s P c z.1 z.2) := by
  unfold g f value
  zread [J.x_lift]

variable (hw : 0 < w) (hd : w/10 ≤ d) (hb : 10000 ≤ b)
include hw hd

include hb in
lemma tail {c : ℕ → K} (hc : Window b 1 w c)
    {t : K} (ht : Price d t) : Price (d + 8*w/100) (value b c t - c 1 * t) := by
  have h : 1 ∈ Finset.Icc 1 (degree b) := Finset.mem_Icc.mpr
    ⟨le_rfl, by unfold degree; omega⟩
  rw [value, ← Finset.sum_erase_add _ _ h, pow_one, add_sub_cancel_right]
  refine Price.sum fun r hr => ?_
  obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hr
  have r₂ : (2:ℝ) ≤ r := by exact_mod_cast show 2 ≤ r by omega
  refine ((hc.price _ lo hi).mul (ht.pow r)).mono ?_
  rarith [mul_nonneg (sub_nonneg.mpr r₂)
    (show 0 ≤ d - w/1000000 from by rarith [hw, hd]), hd, hw]

include hb in
lemma small {c : ℕ → K} (hc : Window b 1 w c)
    {t : K} (ht : Price d t) : High 0 (value b c t) := by
  have h := hc.price 1 le_rfl (by unfold degree; omega)
  push_cast at h
  zprice [tail hw hd hb hc ht, h, ht, hd, hw]

include hb in
lemma low [GenericTheory] {c : ℕ → K} (hc : Window b 1 w c) (jw : J.w = s-d)
    (ξ : K) (hx : Price (-(d + w/100)) (ξ * P⁻¹)) :
    Warm (J.factor (mon (ε w)) (g J b s P c) ξ) := by
  let θ := ξ * P⁻¹ * (c 1 * mon s)
  let a := J.avg (fun i => KC.wave (J.x i * θ))
  have ha := KC.normSq_nonneg a
  have pm := mon_pos (ε w)
  refine Warm.near (add_pos_of_pos_of_nonneg pm ha) (p:=ε w) (by kgrow [ha]) ?_
  rw [Block.factor, KC.ofK_add, add_sub_add_left_eq_sub]
  unfold a
  rw [← J.pair_linear, ← J.pair_sub]
  refine Price.high (p:=w/100) ?_ ?_
  · refine J.pair_price (by zread [lg (J:=J) (b:=b) (s:=s) (P:=P) c, J.x_lift]) ?_
    intro i j
    refine Price.wave_sub ?_
    rw [g, f]
    have e : Price d (mon s * (J.x i - J.x j)) := by
      zprice [J.x_price i, J.x_price j, jw]
    convert (hx.mul (tail hw hd hb hc e)).mono (q:=w/100) (by rarith [hw]) using 1
    unfold θ; ring
  · unfold ε; rarith [hw]

omit hw hd in
lemma climb {c : ℕ → K} (hc : Window b l w c)
    {r : ℕ} (hl : l ≤ r) {v : ℝ} (hv : Price v (c r))
    (k : ℕ) (hk : r ≤ k) (hk' : k ≤ degree b) :
    Price (v - w/1000 * (k - (r:ℝ))) (c k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hv
  | succ k hk ih =>
    have h := (hc.ratio k (hl.trans hk) hk').mul (ih (by omega))
    have n := hc.lowPrice k (hl.trans hk) (by omega)
    rw [div_mul_cancel₀ _ (by zprice [n])] at h
    convert h using 1
    push_cast; ring

lemma high [GenericTheory] {r : ℕ} (hr : r ∈ Finset.Icc 1 (degree b)) (hl : l ≤ r)
    {c : ℕ → K} (hc : Window b l w c) (jw : J.w = s-d)
    {x : ℝ} (ξ : K) (hx : ExactPrice (-x) (ξ * P⁻¹))
    (lo : (d + w/10000)*r ≤ x) (hi : x ≤ (s - w/10000)*r) :
    Price (ε w / 2^r) (J.factor (mon (ε w)) (g J b s P c) ξ) := by
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  have a := hc.price r hl hr2
  have a' := hc.lowPrice r hl hr2
  obtain ⟨u, eu⟩ := between a a'
  let v : ℝ := -x+u+r*s
  have er : 0 < (r:ℝ) := by exact_mod_cast hr1
  have ep : 0 < ε w := by unfold ε; positivity
  have hlo : 3 * ε w ≤ v/r := by
    rw [le_div_iff₀ er]; unfold ε v
    rarith [hi, a.le eu.low, mul_pos hw er]
  have hhi : v/r ≤ J.w - 3*ε w := by
    rw [jw, div_le_iff₀ er]; unfold ε v
    rarith [lo, eu.price.le a', mul_pos hw er]
  let a₀ k := ξ * P⁻¹ * c k * (mon s)^k
  have m : ExactPrice s (mon s) := by zprice []
  have cv : ExactPrice v (a₀ r) := (hx.mul eu).mul (m.pow r)
  have cf : ExactPrice v (a₀ r * r.factorial) := by
    have fac : ExactPrice 0 ((r.factorial:ℕ) : K) :=
      ⟨.natCast _, Block.discrete (.natCast _) (by exact_mod_cast r.factorial_ne_zero)⟩
    simpa using cv.mul fac
  have tail₀ (k) (hk : k ∈ Finset.Icc 1 (degree b)) (h : r < k) :
      Price (v + ε w + J.w * (k - (r:ℝ))) (a₀ k) := by
    have R := climb hc hl eu.price k h.le (Finset.mem_Icc.mp hk).2
    refine ((hx.price.mul R).mul (m.pow k).price).mono ?_
    rw [jw]; unfold v ε
    have K1 : (r:ℝ)+1 ≤ k := by exact_mod_cast h
    rarith [hw, hd, mul_nonneg (show 0 ≤ d-w/1000 by rarith [hw, hd]) (sub_nonneg.mpr K1)]
  unfold Block.factor Block.pair
  have le : ε w / 2^r ≤ ε w := div_le_self ep.le (one_le_pow₀ (by norm_num))
  refine Price.add (by zprice [le]) ?_
  rw [J.swap J _ ((LiftsOn.const _).mul (lg c) |>.wave)]
  refine J.price (J.lift_avg (by unfold g f value; zread [J.x_lift])) ?_
  intro j
  refine J.weyl ep hlo hhi hr1
    (f:=fun y => ξ * (f b c s (y - J.x j) * P⁻¹))
    (by unfold f value; zread [])
    ?_ ?_ cf ?_
  · rw [div_mul_cancel₀ _ er.ne']
  · rw [div_mul_cancel₀ _ er.ne']; exact le_add_of_nonneg_right ep.le
  · convert Top.polynomial a₀ (J.x_price j).neg hr tail₀ using 1
    funext y
    simp only [f, value, a₀, Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, mul_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

omit hw hd

omit [Zoom] in
lemma rank {A B x : ℝ} {r n : ℕ} (hr : r ≤ n) (hab : A ≤ B)
    (h : A*((r:ℝ)+1) ≤ B*r) (lo : A*r ≤ x) (hi : x ≤ B*n) :
    ∃ k ∈ Finset.Icc r n, A*k ≤ x ∧ x ≤ B*k := by
  induction n, hr using Nat.le_induction with
  | base => exact ⟨r, by simp, lo, hi⟩
  | succ n hn ih =>
    rcases le_total x (B*n) with hx | hx
    · obtain ⟨k, hk, hl, hu⟩ := ih hx
      rw [Finset.mem_Icc] at hk
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans n.le_succ⟩, hl, hu⟩
    · refine ⟨n+1, Finset.mem_Icc.mpr ⟨hn.trans n.le_succ, le_rfl⟩, ?_, hi⟩
      push_cast
      rarith [hx, h, mul_nonneg (sub_nonneg.mpr hab)
        (sub_nonneg.mpr (show (r : ℝ) ≤ n from by exact_mod_cast hn))]

include hw hb in
omit [Zoom] in
lemma many {n k : ℕ} (hn : 2 ^ (1000*b) ≤ n) (hk : k ≤ degree b) :
    4*(w*b) ≤ n * (ε w / 2^k) := by
  have b₂ : (b : ℝ) ≤ 2^b := by exact_mod_cast Nat.lt_two_pow_self.le
  have N : (400000:ℝ) * (2^b * 2^k) ≤ n := by
    calc
      _ ≤ (2:ℝ)^20 * (2^b * 2^k) := by gcongr; norm_num
      _ ≤ 2^(1000*b) := by
        rw [← pow_add, ← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        unfold degree at hk; omega
      _ ≤ _ := by exact_mod_cast hn
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have N' : (400000:ℝ) * (b * 2^k) ≤ n := le_trans (by gcongr) N
  unfold ε
  rarith [mul_le_mul_of_nonneg_left N' hw.le]

include hw hb hd

/-- Modular tuning, common form. `r` is the start rank for the
differencing estimates. The hypotheses on `r` ensure the bands overlap
and cover the frequency range; in the low-frequency exception
(the first alternative in `pre`), a near positivity argument applies. -/
lemma solve [GenericTheory] (hs : w/4 ≤ s) (hds : d+w/10000 < s-w/10000)
    (hp : Price 0 P) (hp' : Low (w*2100) P)
    {r n : ℕ} (hr : 1 ≤ r) (hl : l ≤ r) (hr' : r ≤ degree b)
    (hov : (d+w/10000)*((r:ℝ)+1) ≤ (s-w/10000)*r)
    (hn : 2 ^ (1000*b) ≤ n)
    (c : Fin n → ℕ → K) (hc : ∀ i, Window b l w (c i))
    (z : K)
    (pre : (r = 1 ∧ l = 1 ∧ Price (d+w/50) z) ∨ Price ((d+w/10000)*r) P) :
    ∃ k : Fin n → K, (∀ i, IntK (k i) ∧ |k i| ≤ mon (d-s)) ∧
      ∃ L : K, IntK L ∧ Price (w*b) ((∑ i, f b (c i) s (k i)) - z - L*P) := by
  have bw : (10000:ℝ) * w ≤ w*b := by
    rw [mul_comm _ w]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hw.le
  let I := Block.make (3*(w*b)) (by rarith [hw, bw])
  have iw : I.w = 3*(w*b) := rfl
  let J := Block.make (s-d) (by rarith [hw, hds])
  have jw : J.w = s-d := rfl
  let curve i := g J b s P (c i)
  let u ξ := ∏ i, J.factor (mon (ε w)) (curve i) ξ

  have diag : 1 ≤ (u 0).re := by
    have E : u 0 = ((mon (ε w) + 1 : K) : KC)^n := by
      simp [u, Block.factor, Block.pair, Block.avg_const]
    rw [E, ← KC.ofK_pow, KC.ofK_re]
    exact one_le_pow₀ (le_add_of_nonneg_left (mon_pos _).le)

  have off (i j : I.Domain) (h : i ≠ j) :
      let ξ := I.x i - I.x j
      let y := u ξ * KC.wave (ξ*(-z*P⁻¹))
      0 ≤ y.re ∨ Price (4*(w*b)) y := by
    intro ξ y
    have e : Low 0 ξ := I.diff_low h
    have pe : Price (-(3*(w*b) + w*2100)) (ξ * P⁻¹) := by
      unfold ξ
      zprice [I.x_price i, I.x_price j, iw, hp']
    obtain ⟨a, ea⟩ := between pe (show Low 0 (ξ * P⁻¹) from by zprice [hp, hp', e])
    by_cases ha : (d+w/10000)*r ≤ -a
    · right
      have X : -a ≤ (s-w/10000)*degree b := by
        have hsq : w/5 ≤ s-w/10000 := by rarith [hs, hw]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hsq (by positivity))
        unfold degree
        push_cast
        rarith [hw, bw, pe.le ea.low]
      obtain ⟨k, hk, lo, hi⟩ := rank hr' hds.le hov ha X
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      have F := Price.prod (s:=Finset.univ) fun t _ =>
        high hw hd (Finset.mem_Icc.mpr ⟨hr.trans hk₁, hk₂⟩)
          (hl.trans hk₁) (hc t) jw ξ (by simpa using ea) lo hi
      have G : Price (4*(w*b)) (u ξ) := by
        refine F.mono ?_
        simpa using many hw hb hn hk₂
      unfold y
      simpa using G.mul (Price.wave _)
    · left
      replace ha := lt_of_not_ge ha
      rcases pre with ⟨rfl, rfl, hz⟩|pp
      · rw [Nat.cast_one, mul_one] at ha
        refine Warm.re (Warm.mul (Warm.prod (fun t =>
          low hw hd hb (hc t) jw ξ (by zprice [ea, ha, hw])) Finset.univ) ?_)
        apply Warm.near (a:=1) (p:=0) zero_lt_one (by zprice [])
        rw [KC.ofK_one, ← KC.wave_zero]
        refine Price.high (Price.wave_sub (p:=w/100) ?_) (by rarith [hw])
        rw [sub_zero, mul_comm (-z), ← mul_assoc]
        zprice [hz, ea, ha, hw]
      · exfalso
        zprice [pp, hp', e, ea, ha]

  have main : ¬ Price (4*(w*b)) (I.response u (-z*P⁻¹)) := by
    have lu : Lifts u := J.lift_factors _ _ (fun _ => lg _) _
    refine I.detected (by rarith [iw, bw, hw]) ?_ ?_ off
    · zread [lu, I.x_lift]
    · intro i; simpa using diag
  by_contra fail
  apply main
  rw [show 4*(w*b) = (I.w - w*b) + (I.w - w*b) by rw [iw]; ring]
  have ep : 0 < ε w := by unfold ε; positivity
  refine I.response_prod J Finset.univ curve (fun _ => lg _) (fun _ => g_zero _)
    (by zprice [ep]) _ ?_
  intro x y
  let k i := J.x (x i) - J.x (y i)
  let z' := (∑ i, f b (c i) s (k i)) - z
  have e : (∑ i, curve i (x i) (y i)) + -z*P⁻¹ = z'*P⁻¹ := by
    simp [z', k, curve, g, ← Finset.sum_mul, sub_eq_add_neg, add_mul]
  rw [e]
  let t := z'*P⁻¹ + 1/2
  have iq := IntK.floor t
  rw [← KC.wave_sub_int _ iq]
  have ht : |z'*P⁻¹ - t.floor| ≤ 1/2 := by
    apply abs_le.mpr
    have h := t.floor_le
    have h' := t.lt_floor_add_one
    unfold t at *
    constructor <;> linarith only [h, h']
  refine Low.wave_sub_one ?_ ht
  intro H
  apply fail
  refine ⟨k, ?_, t.floor, iq, ?_⟩
  · intro i
    refine ⟨(J.x_int _).sub (J.x_int _),
      (abs_sub _ _).trans ((add_le_add (J.x_abs _) (J.x_abs _)).trans ?_)⟩
    change (mon (-(s-d))/2).floor + (mon (-(s-d))/2).floor ≤ _
    rw [neg_sub]
    have H' := (mon (d-s)/2).floor_le
    exact (add_le_add H' H').trans (add_halves _).le
  · have R := H.price.mul hp
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ (by zprice [hp']), mul_one, add_zero] at R
    exact R

end Tune

open Tune

omit [Zoom] in
public theorem law [GenericTheory] : Law := by
  constructor
  · intro _ w hw b n hb hn d hd c hc z hz
    have dlo : w/10 ≤ w*d := by rcases hd with rfl|rfl <;> linarith
    have dhi : w*d ≤ w*0.15 := by rcases hd with rfl|rfl <;> linarith
    have hz' : Price (w*d+w/50) z := by
      convert hz using 1; ring
    obtain ⟨k, hk, L, hL, h⟩ := solve hw dlo hb (s:=w*0.35)
      (by linarith) (by linarith) (P:=1) (by zprice []) (by zprice [hw])
      (r:=1) le_rfl le_rfl (by unfold degree; omega)
      (by linarith) hn c hc z (Or.inl ⟨rfl, rfl, hz'⟩)
    refine ⟨k, fun i => by unfold Admissible; rw [mul_sub]; exact hk i, ?_⟩
    have S : High 0 (∑ i, f b (c i) (w*0.35) (k i)) := by
      refine High.sum fun i _ => small hw dlo hb (hc i) ?_
      have p : Price (w*d-w*0.35) (k i) := by kgrow [(hk i).2]
      zprice [p]
    have hwb : 0 < w*b := mul_pos hw (by exact_mod_cast show 0 < b by omega)
    rw [mul_one] at h
    have e : L = 0 := by
      by_contra ne; zprice [Block.discrete hL ne, S, h, hz', dlo, hwb, hw]
    rw [e, sub_zero] at h
    exact h
  · intro _ w hw b n hb hn c hc z P hp hp'
    have H := solve hw (d:=w*0.489) (by linarith)
      hb (s:=w*0.491) (by linarith) (by linarith)
      (hp.mono (by positivity)) hp'
      (r:=1000) (by norm_num) (by norm_num) (by unfold degree; omega)
      (by linarith) hn c hc z (Or.inr (hp.mono (by linarith)))
    obtain ⟨k, hk, L, hL, h⟩ := H
    refine ⟨k, L, ?_, hL, h⟩
    intro i; unfold Admissible; rw [mul_sub]; exact hk i

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Rattle.law

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rattle
