module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.FinitePart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Jensen

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Scrolls

Density formulation of an edge singularity. This is used both for
determinant terms and for the mixer. The log is exact; in particular
we may regularize before manipulating it, even on arbitrarily small
scales.

* The basic object `scroll ℓ a ρ` integrates log|a+ℓ y|. `smoothScroll`
  is its regularization; we have price limits and support-based bounds on
  the error of freezing the log.
* Control of arcs of scrolls (`arc_scroll`). Here we can avoid differentiating
  a singular kernel: center change relative to ℓ+|a| is high enough that we
  can pass it onto a small dilation and translation in the y variable.
* The angular case, `pulse`. We put it in an amenable form for Fourier
  analysis: `tape_uniform`. This deals with two subtleties: the density need
  not be periodic even if the pulse is; and we should only use the regularized
  kernel when exchanging integrals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

@[expose] public section

section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

open ZoomCalc Pack Set
open scoped ComplexConjugate

variable [Zoom]

variable {p q n r : ℝ} {a ℓ ε : K} {ρ : Y → KC}

section Tight

variable {X R : Type} [Reps X R] [Prices X] {f g : X → KC}

/-- Support and liftability, with no frequency assumption. -/
structure Tight (p : ℝ) (f : X → KC) : Prop where
  lifts : Lifts f
  support (x : X) : f x ≠ 0 → Price (-p) x

namespace Tight

theorem band [Sub X] [Arcs X] (h : PhaseBand p q f) : Tight p f := ⟨h.lifts, h.support⟩

theorem mono (h : Tight p f) (hp : p ≤ q) : Tight q f :=
  ⟨h.lifts, fun _ hx => (h.support _ hx).mono (neg_le_neg hp)⟩

theorem zero : Tight p (0 : X → KC) := ⟨.const _, fun _ hx => (hx rfl).elim⟩

theorem sub (h : Tight p f) (hg : Tight p g) : Tight p (f - g) := by
  refine ⟨h.lifts.sub hg.lifts, fun x hx => ?_⟩
  by_cases hn : f x = 0
  · exact hg.support _ (fun hh => hx (by rw [Pi.sub_apply, hn, hh, sub_zero]))
  · exact h.support _ hn

theorem smul (h : Tight p f) {u : X → K} (hu : Lifts u) :
    Tight p (fun x => u x • f x) :=
  ⟨hu.smul h.lifts, fun _ hx => h.support _ (right_ne_zero_of_smul hx)⟩

theorem mul (h : Tight p f) (hg : Lifts g) : Tight p (fun x => g x * f x) :=
  ⟨hg.mul h.lifts, fun _ hx => h.support _ (right_ne_zero_of_mul hx)⟩

variable [AddCommGroup X] [Module K X] [Arcs X] [Cart X]
  [AddCommGroup R] [Module ℝ R] [RepsCart X R] [IntegrationTheory]

theorem integrable (h : Tight p f) : IntegrableZ f volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.lifts, _, h.support⟩

theorem price (h : Tight p f) (hp : ∀ x, Price (-p) x → Price q (f x)) :
    Price (q - Nat.card (Cart.Index X) * p) (∫ᶻ x, f x) := by
  rw [sub_eq_add_neg, ← mul_neg]
  refine price_volumeZ h.lifts (fun x => ?_) h.support
  by_cases hn : f x = 0
  · rw [hn]; exact .zero
  · exact hp x (h.support _ hn)

theorem priceY (h : Tight p ρ) (hp : ∀ y, Price (-p) y → Price q (ρ y)) :
    Price (q - 2*p) (∫ᶻ y, ρ y) := by
  have e : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card ((_ : Fin 2) × Unit) = 2
    simp [Nat.card_eq_fintype_card]
  simpa only [e, Nat.cast_ofNat] using h.price hp

end Tight

end Tight

/-! ## Scroll definition and regularization -/

def pole (a : K) : Y := a • yAxis 0

/-- Integral of `log |a + ℓ y|` against ρ. -/
def scroll (ℓ a : K) (ρ : Y → KC) : KC :=
  K.log ℓ • (∫ᶻ y, ρ y) + logPair (fun y => ρ (y - pole (a/ℓ)))

def smoothLog (ℓ a ε : K) (y : Y) : K :=
  clipL ε (knorm (pole a + ℓ • y))

def smoothScroll (ℓ a ε : K) (ρ : Y → KC) : KC :=
  ∫ᶻ y, smoothLog ℓ a ε y • ρ y

theorem scroll_sub (ℓ a : K) (ρ ν : Y → KC) :
    scroll ℓ a (ρ-ν) = scroll ℓ a ρ - scroll ℓ a ν := by
  unfold scroll
  simp_rw [Pi.sub_apply, integralZ_sub, smul_sub]
  rw [add_sub_add_comm, ← logPair_sub]
  rfl

theorem scroll_add (ℓ a : K) (ρ ν : Y → KC) :
    scroll ℓ a (ρ+ν) = scroll ℓ a ρ + scroll ℓ a ν := by
  rw [← sub_eq_iff_eq_add, ← scroll_sub, add_sub_cancel_right]

theorem scroll_smul (ℓ a t : K) (ρ : Y → KC) :
    scroll ℓ a (t • ρ) = t • scroll ℓ a ρ := by
  unfold scroll
  simp_rw [Pi.smul_apply, integralZ_smul, smul_add]
  rw [smul_comm, ← logPair_smul]
  rfl

@[simp] theorem pole_zero : pole 0 = 0 := zero_smul _ _

@[simp] theorem pole_norm (a : K) : knorm (pole a) = |a| := by
  rw [← sq_eq_sq₀ (knorm_nonneg _) (abs_nonneg _), sq_abs, knorm_sq, pole,
    pairZ_smul_left, pairZ_smul_right, pairZ_yAxis_left, yAxis, Pi.single_eq_same, mul_one, sq]

theorem scroll_zero (ℓ : K) (ρ : Y → KC) :
    scroll ℓ 0 ρ = K.log ℓ • (∫ᶻ y, ρ y) + logPair ρ := by simp [scroll]

theorem Tight.shift (h : Tight p ρ) {z : Y} (hz : Price (-p) z) :
    Tight p (fun y => ρ (y-z)) :=
  ⟨(LiftsOn.id.sub (.const z)).post h.lifts, fun y hy =>
    sub_add_cancel y z ▸ (h.support _ hy).add hz⟩

theorem smoothLog_sub (hl : ℓ ≠ 0) (he : ε ≠ 0) (a : K) (y : Y) :
    smoothLog ℓ a ε (y - pole (a/ℓ)) = K.log ℓ + regLog (ε/ℓ) y := by
  rw [smoothLog, clipL, regLog, smul_sub, pole, pole, smul_smul, mul_div_cancel₀ a hl,
    add_sub_cancel, knorm_smulK, mul_pow, sq_abs, ← knorm_sq]
  have e : ε^2 + ℓ^2 * knorm y ^ 2 = ℓ^2 * ((ε/ℓ)^2 + knorm y ^ 2) := by
    rw [mul_add, ← mul_pow ℓ (ε/ℓ), mul_div_cancel₀ ε hl]
  rw [e, K.log_mul (pow_ne_zero _ hl)
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero he hl)) (sq_nonneg _)).ne',
    K.log_pow]
  push_cast
  ring

section
variable [CLogTheory]

theorem lifts_smoothLog (he : 0 < ε) : Lifts (smoothLog ℓ a ε) :=
  ((LiftsOn.const _).add ((LiftsOn.const _).smul .id)).knorm.post (lifts_clipL he)

variable [IntegrationTheory]

theorem smoothScroll_eq (hl : ℓ ≠ 0) (he : 0 < ε) (h : Tight p ρ) :
    smoothScroll ℓ a ε ρ =
      K.log ℓ • (∫ᶻ y, ρ y) + regPair (ε/ℓ) (fun y => ρ (y - pole (a/ℓ))) := by
  rw [smoothScroll, ← volumeZ_translate (-pole (a/ℓ))
    (h.smul (lifts_smoothLog he)).integrable,
    ← volumeZ_translate (-pole (a/ℓ)) h.integrable]
  simp only [← sub_eq_add_neg, smoothLog_sub hl he.ne', add_smul, integralZ_add, integralZ_smul,
    regPair]

variable [PolarTheory]

theorem smoothScroll_error {b d : ℝ}
    (hl : Low r ℓ) (he : 0 < ε) (he' : Price b ε)
    (ha : Price d a) (h : Tight p ρ) (hp : Price q ρ) :
    Price (b-r-max p (r-d)+q) (smoothScroll ℓ a ε ρ - scroll ℓ a ρ) := by
  rw [smoothScroll_eq hl.ne_zero he h, scroll, add_sub_add_left_eq_sub]
  have hz : Price (-(max p (r-d))) (pole (a/ℓ)) := by
    rw [← price_knorm_iff, pole_norm]
    exact (ha.div hl).abs.mono (by linarith only [le_max_right p (r-d)])
  have ht := (h.mono (le_max_left _ _)).shift hz
  exact price_regPair_error ht.lifts ht.support (fun _ => hp _)
    (div_ne_zero he.ne' hl.ne_zero) (he'.div hl)

open Filter

/-- Uniformly over densities and centers with specified prices. -/
theorem smoothScroll_uniform {s : K} (hl : ℓ ≠ 0) (hs : 0 < s) (p q d R : ℝ) :
    ∀ᶠ j : ℝ in atTop, ∀ {ρ : Y → KC}, Tight p ρ → Price q ρ →
      ∀ a : K, Price d a → Price R (smoothScroll ℓ a (s * mon j) ρ - scroll ℓ a ρ) := by
  obtain ⟨b,hb⟩ := exists_price s
  obtain ⟨r,hr⟩ := exists_low hl
  filter_upwards [eventually_ge_atTop (R+r+max p (r-d)-q-b)] with j hj ρ h hp a ha
  exact (smoothScroll_error hr (mul_pos hs (mon_pos j)) (hb.mul (.mon j)) ha h hp).mono
    (by linarith only [hj])

theorem smoothScroll_lim (hl : ℓ ≠ 0) (h : Tight p ρ) (hp : Price q ρ) :
    LimZ atTop (fun j => smoothScroll ℓ a (mon j) ρ) (scroll ℓ a ρ) := by
  obtain ⟨d,hd⟩ := exists_price a
  intro R
  filter_upwards [smoothScroll_uniform hl one_pos p q d R] with j hj
  simpa only [one_mul] using hj h hp a hd

theorem scroll_price (hl : ℓ ≠ 0) (h : Tight p ρ) (hp : Price q ρ) :
    Price (q-2*p) (scroll ℓ a ρ) :=
  (smoothScroll_lim hl h hp).price (Eventually.of_forall fun j =>
    (h.smul (lifts_smoothLog (mon_pos j))).priceY fun y _ =>
      ((price_clipL ..).smul (hp y)).mono (by simp))

omit [CLogTheory] [IntegrationTheory] [PolarTheory] in
theorem knorm_add_price (x : Y) {y : Y} (hy : Price p y) :
    Price p (knorm x - knorm (x+y)) := by
  have h := knorm_add_le (x+y) (-y)
  rw [add_neg_cancel_right, knorm_neg] at h
  exact hy.knorm.of_abs_le (abs_sub_le_iff.mpr
    ⟨(sub_le_iff_le_add'.mpr h).trans (le_abs_self _),
     (sub_le_iff_le_add'.mpr (knorm_add_le x y)).trans (le_abs_self _)⟩)

omit [IntegrationTheory] [PolarTheory] in
theorem smoothLog_estimate (hl : 0 < ℓ) (hp : Price p ℓ)
    {η : K} (he : 0 < ε) (hle : ε ≤ η) (ha : Price p η)
    {y : Y} (hy : Price p (ℓ • y)) :
    Price p ((ℓ + |a|) * (smoothLog ℓ a ε y - clipL η a)) := by
  let x := K.sqrt (a^2 + (η^2 - ε^2))
  have he' : ε^2 ≤ η^2 := pow_le_pow_left₀ he.le hle _
  have hx0 : 0 ≤ x := K.sqrt_nonneg _
  have hx : x^2 = _ := K.sq_sqrt (add_nonneg (sq_nonneg a) (sub_nonneg.mpr he'))
  have hxa : Price p (|a| - x) := by
    have hx1 : |a| ≤ x := by
      rw [← sq_le_sq₀ (abs_nonneg _) hx0, sq_abs, hx]
      exact le_add_of_nonneg_right (sub_nonneg.mpr he')
    apply ha.of_abs_le
    rw [abs_of_nonpos (sub_nonpos.mpr hx1), neg_sub, sub_le_iff_le_add,
      ← sq_le_sq₀ hx0 (by positivity), hx, add_sq, sq_abs, sq_abs]
    linear_combination sq_nonneg ε + mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η))
      (abs_nonneg a)
  have e : clipL η a = clipL ε x := by
    rw [clipL, clipL, hx, add_comm _ (_ - _), ← add_assoc, add_sub_cancel]
  have hky := knorm_add_price (pole a) hy
  rw [pole_norm] at hky
  have h := (price_clipL_sub he hp hxa).sub (price_clipL_sub he hp hky)
  rw [abs_abs, abs_of_pos hl, ← mul_sub, sub_sub_sub_cancel_left, ← e] at h
  exact h

/-- Weighted error, without splitting at a root. -/
theorem scroll_estimate (hl : 0 < ℓ) (hl' : Price r ℓ) (hp : 0 ≤ p)
    (he : 0 < ε) (he' : Price r ε)
    (h : Tight p ρ) (hq : Price q ρ) :
    Price (r - p + q - 2*p)
      ((ℓ + |a|) • (scroll ℓ a ρ - clipL ε a • (∫ᶻ y, ρ y))) := by
  have e := ((LimZ.const (ℓ + |a|)).smul ((smoothScroll_lim (a := a) hl.ne' h hq).sub
    (.const (clipL ε a • (∫ᶻ y, ρ y)))))
  refine e.price ?_
  obtain ⟨d,hd⟩ := exists_low he.ne'
  filter_upwards [eventually_gt_atTop d] with j hj
  rw [smoothScroll, ← integralZ_smul, ← integralZ_sub, ← integralZ_smul]
  simp_rw [← sub_smul, ← mul_smul]
  have hm : mon j ≤ ε := (hd.mon_lt_abs hj).le.trans_eq (abs_of_pos he)
  refine (h.smul ((LiftsOn.const _).mul
    ((lifts_smoothLog (mon_pos j)).sub (.const _)))).priceY fun y hy => ?_
  exact (smoothLog_estimate hl (hl'.mono (sub_le_self _ hp)) (mon_pos j) hm
    (he'.mono (sub_le_self _ hp)) (hl'.smul hy)).smul (hq y)

end

/-! ## Integration helpers -/

variable [IntegrationTheory]

section

variable {X R α : Type} [Reps X R] [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
  [Cart X] [AddCommGroup R] [Module ℝ R] [RepsCart X R] {S : Set α} {f : α → X → KC}

theorem fam_price (h : ∀ a ∈ S, ∀ x, f a x ≠ 0 → Price p x) :
    SupportFamilyZ f S univ := by
  have hc : HasCompactSupportZ (fun x (a : S) => f a x) := by
    refine hasCompactSupportZ_iff_bound.mpr ⟨p, fun x hx => ?_⟩
    by_contra hn
    exact hx (funext fun a => not_ne_iff.mp (mt (h a a.property x) hn))
  obtain ⟨t,ht,hu,hs⟩ := hc
  exact ⟨t,ht,hu, fun a ha x hx hn => hs x hx (fun he => hn (congrFun he ⟨a,ha⟩))⟩

variable {B : Type} [Reps α B] [GenericTheory]

theorem lifts_vol (hl : LiftsOn (Function.uncurry f) (S ×ˢ univ))
    (h : ∀ a ∈ S, ∀ x, f a x ≠ 0 → Price p x) :
    LiftsOn (fun a => ∫ᶻ x, f a x) S :=
  hl.integralZ (fam_price h)

theorem swap_vol {μ : MeasureZ α} [μ.Finite]
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ))
    (h : ∀ a ∈ μ.set, ∀ x, f a x ≠ 0 → Price p x) :
    (∫ᶻ a, (∫ᶻ x, f a x) ∂μ) = ∫ᶻ x, ∫ᶻ a, f a x ∂μ :=
  integralZ_swap hl ((fam_price h).uncurry_of_compact MeasureZ.Finite.compact_set)

end

theorem lifts_scroll [PolarTheory] [GenericTheory]
    {a : K → K} (ha : Lifts a) (hp : Price p a) (ℓ : K)
    {ρ : K → Y → KC} (hl : Lifts (Function.uncurry ρ))
    (ht : ∀ u, Tight q (ρ u)) :
    Lifts (fun u => scroll ℓ (a u) (ρ u)) := by
  refine LiftsOn.add ((LiftsOn.const _).smul
    (lifts_vol (hl.restrict _) (fun u _ => (ht u).support))) ?_
  obtain ⟨r,hr⟩ := exists_price (ℓ⁻¹)
  refine liftsOn_logPair ?_ (p := min (p+r) (-q)) ?_
  · simp only [pole, div_eq_mul_inv]
    zmove [ha,hl] <;> zside
  · intro u _ y hn
    have hz : Price (p+r) (pole (a u / ℓ)) := by
      rw [← price_knorm_iff, pole_norm, div_eq_mul_inv]
      exact ((hp u).mul hr).abs
    rw [← sub_add_cancel y (pole _)]
    exact (((ht u).support _ hn).mono (min_le_right _ _)).add
      (hz.mono (min_le_left _ _))

/-! ## Moving the pole -/

omit [IntegrationTheory] in
theorem undo_unit {x : Y} {t : K} (ht : Low 0 t) (hx : Price p (t • x)) : Price p x := by
  have h := ht.inv.smul hx
  rwa [inv_smul_smul₀ ht.ne_zero, neg_zero, zero_add] at h

omit [IntegrationTheory] in
theorem Tight.scaleUnit (h : Tight p ρ) {t : K} (ht : Low 0 t) :
    Tight p (fun y => ρ (t • y)) :=
  ⟨((LiftsOn.const t).smul .id).post h.lifts, fun _ hn => undo_unit ht (h.support _ hn)⟩

variable {c : K → K} {ρ : K → Y → KC}

omit [IntegrationTheory] in
theorem arc_scale_unit [ArcTheory]
    (hp : 0 ≤ p) (h : Arc ρ) (hb : ∀ u ∈ delta, Band p (ρ u))
    (hc : Arc c) (hi : ∀ u ∈ delta, High (2*p) (c u - 1))
    {z : Y} (hz : Price (-p) z) (y : Y) :
    Arc (fun u => ρ u (c u • y + z)) := by
  by_cases hy : Price (-p) y
  · refine arc_diag (fun v u => ρ v (c u • y + z)) (fun v hv => ?_) (fun _ _ => h _)
    refine (hb v hv).hol (y + z) ((hc.smul (.const y)).add (.const z)) (fun u hu => ?_)
    rw [mem_disc, add_sub_add_right_eq_sub]
    have hi := (hi u hu).smul_price hy
    rw [sub_smul, one_smul] at hi
    exact hi.mono (by linarith only)
  · refine (Arc.const 0).congr (fun u hu => Eq.symm (not_ne_iff.mp fun hn => hy ?_))
    have hl := ExactPrice.one.low.add ((hi u hu).mono (by positivity))
    rw [add_sub_cancel] at hl
    exact undo_unit hl ((add_sub_cancel_right (c u • y) z) ▸ ((hb u hu).support _ hn).sub hz)

variable [PolarTheory] [ArcTheory] [ElemTheory]

theorem arc_pair_scale (hp : 0 ≤ p) (h : Arc ρ) (hb : ∀ u ∈ delta, Band p (ρ u))
    (hc : Arc c) (hi : ∀ u ∈ delta, High (2*p) (c u - 1)) (h0 : c 0 = 1)
    {z : Y} (hz : Price (-p) z) (x : Y) :
    Arc (fun u => logPair (fun y => ρ u (y - (c u • x - z)))) := by
  have hl (u) (hu : u ∈ delta) : Low 0 (c u) := by
    simpa using ExactPrice.one.low.add ((hi u hu).mono (by positivity))
  let F (u : K) (y : Y) := ρ u (y - (c u • x - z))
  have ht u (hu : u ∈ delta) : Tight p (ρ u) := .band (hb u hu)
  have hf u (hu : u ∈ delta) : ∃ q, Tight q (F u) := by
    obtain ⟨q,hq⟩ := exists_price (c u • x - z)
    exact ⟨max p (-q), ((ht u hu).mono (le_max_left _ _)).shift
      (hq.mono (neg_le.mp (le_max_right _ _)))⟩
  have ha : Arc (fun u => logPair (fun y => F u (c u • y))) := by
    apply arc_logPair
    · intro y
      refine (arc_scale_unit hp h hb hc hi hz (y-x)).congr (fun u _ => ?_)
      dsimp only [F]
      rw [smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    · intro u hu
      obtain ⟨_,hf⟩ := hf u hu
      exact (hf.scaleUnit (hl u hu)).integrable
  have hlog := hc.log (hl 0 zero_mem_delta) fun u hu => by
    rw [h0]
    exact ((hi u hu).mono (by positivity)).price
  refine (((hc.pow 2).smul ha).add (hlog.smul
    (arc_integralZ (fun y _ => h y) (fun u hu => (ht u hu).integrable)))).congr (fun u hu => ?_)
  obtain ⟨_,hf⟩ := hf u hu
  have e : (∫ᶻ y, F u y) = ∫ᶻ y, ρ u y := by
    simp only [F, sub_eq_add_neg]
    exact volumeZ_translate _ (ht u hu).integrable
  dsimp only
  rw [logPair_scale hf.integrable (hl u hu).ne_zero, e, sub_add_cancel]

/-- Arc law, including center motion with a small relative increment
(up to a small absolute increment on scale ℓ). -/
theorem arc_scroll {a : K → K} (hl : 0 < ℓ)
    (hp : 0 ≤ p) (h : Arc ρ) (hb : ∀ u ∈ delta, Band p (ρ u))
    (ha : Arc a)
    (hd : ∀ u ∈ delta, High (2*p) ((a u - a 0)/(ℓ + |a 0|))) :
    Arc (fun u => scroll ℓ (a u) (ρ u)) := by
  obtain ⟨s,hs,hs2,hs0⟩ : ∃ s : K, Price 0 s ∧ s*s = 1 ∧ s*|a 0| = a 0 := by
    rcases le_total 0 (a 0) with e | e
    · exact ⟨1, .one, one_mul _, by rw [one_mul, abs_of_nonneg e]⟩
    · exact ⟨-1, .neg .one, by simp, by rw [abs_of_nonpos e, neg_mul_neg, one_mul]⟩
  let D := ℓ + |a 0|
  have hD : D ≠ 0 := (add_pos_of_pos_of_nonneg hl (abs_nonneg _)).ne'
  let c u := 1 + (a u - a 0)/D*s
  have hc : Arc c := by
    simp only [c, div_eq_mul_inv]
    zmove [ha]
  have hi (u) (hu : u ∈ delta) : High (2*p) (c u - 1) := by
    simp only [c, add_sub_cancel_left]
    simpa only [add_zero] using (hd u hu).mul_price hs
  have hz : Price (-p) (pole s) := by
    rw [← price_knorm_iff, pole_norm]
    exact hs.abs.mono (neg_nonpos.mpr hp)
  have e (u) : c u • pole (s*D/ℓ) - pole s = pole (a u / ℓ) := by
    have e1 : c u * s = s + (a u - a 0)/D := by
      unfold c
      rw [add_mul, one_mul, mul_assoc, hs2, mul_one]
    have e2 : s*D = s*ℓ + a 0 := by unfold D; rw [mul_add, hs0]
    rw [pole, pole, pole, smul_smul, ← sub_smul, ← mul_div_assoc, ← mul_assoc, e1,
      add_mul, div_mul_cancel₀ _ hD, e2, add_assoc, add_sub_cancel, add_div,
      mul_div_cancel_right₀ _ hl.ne', add_sub_cancel_left]
  have v := arc_pair_scale hp h hb hc hi (by simp [c]) hz (pole (s*D/ℓ))
  simp_rw [e] at v
  exact ((Arc.const _).smul
    (arc_integralZ (fun y _ => h y) (fun u hu => (Tight.band (hb u hu)).integrable))).add v

end

/-!
## Angular scrolls: windowing

The angular scroll is periodic but the density giving it need not be.
Here we turn it into a periodic amplitude in the representation against
the Jensen kernel. This setup is used for both high and low harmonics.
-/

open ZoomCalc Pack Set
open scoped ComplexConjugate

variable [Zoom]

variable {p : ℝ} {ρ : K → Y → KC}

structure Amplitude (p : ℝ) (ρ : K → Y → KC) : Prop where
  lifts : Lifts (Function.uncurry ρ)
  price : Price (-p) ρ
  support (t : K) (y : Y) : ρ t y ≠ 0 → Price (-p) y
  hol (t : K) : Hol ρ (disc p t)

theorem Amplitude.tight (h : Amplitude p ρ) (t : K) : Tight p (ρ t) :=
  ⟨((LiftsOn.const t).pair .id).post h.lifts, h.support t⟩

theorem Amplitude.hol_at (h : Amplitude p ρ) (y : Y) (t : K) :
    Hol (fun t => ρ t y) (disc p t) :=
  fun _ ha hd => h.hol t ha hd y

/-- Also with frequency band in y. -/
structure Sheet (p : ℝ) (ρ : K → Y → KC) : Prop extends Amplitude p ρ where
  band (t : K) : Band p (ρ t)

/-- Angular scroll at normalized separation. -/
def pulse (v : K) (ρ : K → Y → KC) (t : K) : KC :=
  scroll v (2*K.sin (t/2)) (ρ t)

structure Quiet (q r : ℝ) (ν : Y → KC) : Prop where
  mass : Price q (∫ᶻ y, ν y)
  first {z : Y} (hz : Price 0 z) : Price r (∫ᶻ y, pairZ y z • ν y)

/-! ## Rolling coordinates -/

def xc : Y →ₗ[K] KC where
  toFun y := KC.mk (y 0) (y 1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

def xy : KC →ₗ[K] Y where
  toFun z := arr2 z.re z.im
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

@[simp] theorem xc_re (y : Y) : (xc y).re = y 0 := by simp [xc]
@[simp] theorem xc_im (y : Y) : (xc y).im = y 1 := by simp [xc]
@[simp] theorem xy_re (z : KC) : xy z 0 = z.re := rfl
@[simp] theorem xy_im (z : KC) : xy z 1 = z.im := rfl

@[simp] theorem xc_xy (z : KC) : xc (xy z) = z := by ext <;> simp
@[simp] theorem xy_xc (y : Y) : xy (xc y) = y := by ext i; fin_cases i <;> simp

theorem xc_pole (a : K) : xc (pole a) = KC.ofK a := by
  apply KC.ext <;> simp [pole, yAxis]

theorem xc_pair (y z : Y) : pairZ y z = (xc y * conj (xc z)).re := by
  simp [pairZ_y]

theorem xc_norm (y : Y) : (xc y).abs = knorm y := by
  simp [KC.abs, KC.normSq_apply, knorm, pairZ_y, sq]

theorem price_xc {y : Y} : Price p (xc y) ↔ Price p y := by
  rw [← price_norm_iff, xc_norm, price_knorm_iff]

theorem high_xc {y : Y} : High p (xc y) ↔ High p y := by simp only [High, price_xc]

/-- Coordinates `z` are physical `y` rolled forward by t/2. Here is the inverse. -/
def unroll (t : K) (z : Y) : Y :=
  xy (KC.phase (-(t/2)) * xc z)

theorem unroll_orth (t : K) : KOrth (unroll t) := by
  intro x y
  rw [xc_pair, xc_pair x y, unroll, unroll, xc_xy, xc_xy, map_mul, mul_mul_mul_comm,
    KC.mul_conj, ← KC.sq_abs]
  simp

theorem lowTwo : Low 0 (2 : K) := by
  simpa only [map_ofNat] using (ExactPrice.real (two_ne_zero' ℝ)).low

theorem unroll_inc {t s : K} (h : High (2*p) (t-s)) {z : Y} (hz : Price (-p) z) :
    High p (unroll t z - unroll s z) := by
  have h' : High (2*p) (-(t/2) - -(s/2)) := by
    rw [← neg_sub', ← sub_div]
    exact (h.div lowTwo).neg.mono (by simp)
  have he := high_wrapAngle_sub_iff.mp h'.wrap_angle
  rw [← high_xc, map_sub, unroll, unroll, xc_xy, xc_xy, ← sub_mul]
  exact (he.mul_price (price_xc.mpr hz)).mono (by linarith only)

/-- Density after rolling forward. -/
def rolled (ρ : K → Y → KC) (t : K) (z : Y) : KC :=
  ρ t (unroll t z)

theorem rolled_zero : rolled ρ 0 = ρ 0 := by
  funext z
  simp [rolled, unroll]

theorem Sheet.roll [ArcTheory] [ElemTheory] (h : Sheet p ρ) (hp : 0 ≤ p) :
    Amplitude (2*p) (rolled ρ) where
  lifts := by
    have e : Lifts (fun a : K × Y => unroll a.1 a.2) :=
      (((LiftsOn.id.fst.div (.const 2) (fun _ _ => two_ne_zero)).neg.phase.mul
        (LiftsOn.id.snd.linear xc)).linear xy)
    exact (LiftsOn.id.fst.pair e).post h.lifts
  price := fun t z => (h.price t _).mono (by linarith only [hp])
  support t z hn := ((unroll_orth t).price_iff.mp (h.support _ _ hn)).mono
    (by linarith only [hp])
  hol t := by
    intro f hf hd z
    by_cases hz : Price (-p) z
    · refine arc_diag (fun v u => ρ (f v) (unroll (f u) z)) (fun v _ => ?_) (fun u _ =>
        h.hol t hf (fun _ hx => (mem_disc.mp (hd hx)).mono (by linarith only [hp])) _)
      refine (h.band _).hol (unroll t z) ?_ (fun _ hu => unroll_inc (hd hu) hz)
      have a : Arc (fun u => -(f u/2)) := by
        simp only [div_eq_mul_inv]; exact (hf.mul (.const _)).neg
      refine ((a.phase (fun u hu => ?_)).mul (.const _)).linear xy
      rw [← neg_sub', ← sub_div]
      have d := (mem_disc.mp (hd hu)).sub_trans (mem_disc.mp (hd zero_mem_delta)).sub_symm
      exact (d.price.div lowTwo).neg.mono (by linarith only [hp])
    · exact (Arc.const 0).congr (fun u _ => Eq.symm (not_ne_iff.mp
        (fun hn => hz ((unroll_orth _).price_iff.mp (h.support (f u) _ hn)))))

namespace Quiet

variable {q r : ℝ} {ν μ : Y → KC}

theorem roll [IntegrationTheory] [LinChangeTheory] {t : K}
    (h : Quiet q r (ρ t)) (ht : Tight p (ρ t)) :
    Quiet q r (rolled ρ t) := by
  let ho := unroll_orth t
  constructor
  · unfold rolled
    rw [ho.integralZ_comp ht.integrable]
    exact h.mass
  · intro z hz
    have e := h.first (ho.price_iff.mpr hz)
    rw [← ho.integralZ_comp
      (ht.smul (LiftsOn.id.pairZ (.const _))).integrable] at e
    simp_rw [ho _ z] at e
    exact e

theorem add (h : Quiet q r ν) (g : Quiet q r μ) : Quiet q r (ν + μ) where
  mass := by simp_rw [Pi.add_apply, integralZ_add]; exact h.mass.add g.mass
  first hz := by
    simp_rw [Pi.add_apply, smul_add, integralZ_add]
    exact (h.first hz).add (g.first hz)

theorem smul (h : Quiet q r ν) {t : K} (ht : Price 0 t) : Quiet q r (t • ν) where
  mass := by simp_rw [Pi.smul_apply, integralZ_smul]; exact (ht.smul h.mass).mono (by simp)
  first hz := by
    simp_rw [Pi.smul_apply, smul_comm _ t, integralZ_smul]
    exact (ht.smul (h.first hz)).mono (by simp)

end Quiet

/-! ## Periodizing the amplitude -/

def shade (t : K) : K := K.smoothTransition ((1+K.cos t)/2)

def readAt (t s : K) : K := wrapAngle (t-s) + s

def part (s : K) (ρ : K → Y → KC) (t : K) : Y → KC :=
  shade (t-s) • ρ (readAt t s)

def win (ρ : K → Y → KC) (t : K) : Y → KC :=
  part 0 (rolled ρ) t + part K.pi (rolled ρ) t

theorem price_shade (t : K) : Price 0 (shade t) := Price.smoothTransition _

theorem periodic_shade : PeriodicAngle shade :=
  PeriodicAngle.cos.post (fun x => K.smoothTransition ((1+x)/2))

theorem shade_sum (t : K) : shade (t-0) + shade (t-K.pi) = 1 := by
  rw [sub_zero, shade, shade, K.cos_sub, K.cos_pi, K.sin_pi, mul_zero, add_zero]
  rw [show (1 + K.cos t * -1)/2 = 1 - (1 + K.cos t)/2 by ring,
    K.smoothTransition.one_sub, add_sub_cancel]

theorem readAt_eq {A : Type} {f : K → A} (hp : PeriodicAngle f) (t s : K) :
    f (readAt t s) = f t := by
  have e := (hp.translate s).wrapAngle_eq (t-s)
  simpa only [readAt, sub_add_cancel] using e

theorem periodic_part (s : K) : PeriodicAngle (part s ρ) := by
  intro t k hk
  rw [part, part, readAt, readAt, add_sub_right_comm,
    periodic_shade _ hk, periodicAngle_wrapAngle _ hk]

theorem periodic_win : PeriodicAngle (win ρ) :=
  (periodic_part _).add (periodic_part _)

theorem high_cos {x y : K} (h : High 0 (x-y)) : High 0 (x.cos-y.cos) :=
  let ⟨_,hp,hq⟩ := h; hq.cos_sub.high hp

theorem shade_cross {x y : K} (hx : |x| ≤ K.pi) (hy : High 0 (y-x))
    (h : K.pi ≤ |y|) : shade y = 0 := by
  have ha : High 0 (|y| - K.pi) := by
    refine hy.of_abs_le ?_
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub_left hx _).trans (abs_sub_abs_le_abs_sub y x)
  have e : K.cos |y| = K.cos y := by rcases abs_cases y with h|h <;> simp [h.1]
  have hc := high_cos ha
  rw [e, K.cos_pi, sub_neg_eq_add, add_comm] at hc
  exact K.smoothTransition.zero_of_small ((hc.div lowTwo).mono (by simp))

theorem shade_origin {t : K} (h : High 0 t) : shade t = 1 := by
  apply K.smoothTransition.one_of_small
  have d := high_cos (show High 0 (t-0) by rwa [sub_zero])
  rw [K.cos_zero] at d
  rw [show 1 - (1+t.cos)/2 = (1-t.cos)/2 by ring]
  exact (d.sub_symm.div lowTwo).mono (by simp)

theorem hol_shade [ElemTheory] (t : K) : Hol shade (disc 0 t) := by
  intro f hf hd
  have w u (hu : u ∈ delta) := ((mem_disc.mp (hd hu)).sub_trans
    (mem_disc.mp (hd zero_mem_delta)).sub_symm).price
  simp only [shade, div_eq_mul_inv]
  refine (((Arc.const 1).add (hf.cos w)).mul (.const _)).smoothTransition (fun u hu => ?_)
  rw [← sub_mul, add_sub_add_left_eq_sub]
  exact ((w u hu).cos_sub.mul lowTwo.inv).mono (by simp)

theorem hol_part [ElemTheory] (h : Amplitude p ρ) (hp : 0 ≤ p) (s t : K) :
    Hol (part s ρ) (disc p t) := by
  intro f hf hd y
  let g u := readAt t s + (f u - t)
  have hg : Arc g := (Arc.const _).add (hf.sub (.const t))
  have he (u) (hu : u ∈ delta) : g u ∈ disc p (readAt t s) := by
    rw [mem_disc]
    simpa [g] using mem_disc.mp (hd hu)
  have hw := hol_shade (t-s) (hf.sub (.const s))
    (fun u hu => mem_disc.mpr (by
      rw [sub_sub_sub_cancel_right]; exact (mem_disc.mp (hd hu)).mono hp))
  refine (hw.smul (h.hol _ hg he y)).congr (fun u hu => ?_)
  dsimp only [part, Pi.smul_apply]
  have w : wrapAngle (f u - s) = wrapAngle (g u - s) := by
    rw [show g u - s = wrapAngle (t-s) + (f u-t) by unfold g readAt; abel,
      wrapAngle_add (wrapAngle _), wrapAngle_idem, ← wrapAngle_add, add_comm (t-s)]
    congr 1; abel
  by_cases hy : |g u - s| < K.pi
  · rw [readAt, w, wrapAngle_eq_of_abs_lt hy, sub_add_cancel]
  · have d := mem_disc.mp (he u hu)
    rw [readAt, add_comm, ← sub_sub] at d
    rw [← periodic_shade.wrapAngle_eq (f u - s), w, periodic_shade.wrapAngle_eq,
      shade_cross (abs_wrapAngle_le_pi (t-s)) (d.mono hp) (le_of_not_gt hy)]
    simp

theorem Amplitude.window [ElemTheory] (h : Amplitude p ρ) (hp : 0 ≤ p) (s : K) :
    Amplitude p (part s ρ) where
  price t y := ((price_shade _).smul (h.price (readAt t s) y)).mono (by simp)
  support t y hn := by
    rw [part, Pi.smul_apply] at hn
    exact h.support _ _ (right_ne_zero_of_smul hn)
  hol := hol_part h hp s
  lifts := by
    refine (LiftsOn.id.fst.sub (.const s)).post_wrap_angle
      (g := fun a x => shade (a.1-s) • ρ (x+s) a.2) ?_ ?_
    · have hl : Lifts shade :=
        (((LiftsOn.const 1).add LiftsOn.id.cos).div (.const 2)
          (fun _ _ => two_ne_zero)).smoothTransition
      exact ((LiftsOn.id.fst.fst.sub (.const s)).post hl).smul
        (((LiftsOn.id.snd.add (.const s)).pair LiftsOn.id.fst.snd).post h.lifts)
    · intro _ _ e
      rw [← periodic_shade.wrapAngle_eq, e]
      simp [shade]

theorem Amplitude.add {ν : K → Y → KC} (h : Amplitude p ρ) (g : Amplitude p ν) :
    Amplitude p (ρ + ν) where
  lifts := h.lifts.add g.lifts
  price := fun t y => (h.price t y).add (g.price t y)
  support t y hn := by
    by_cases h0 : ρ t y = 0
    · exact g.support _ _ (by simpa [h0] using hn)
    · exact h.support _ _ h0
  hol t := fun _ ha hd y => (h.hol t ha hd y).add (g.hol t ha hd y)

theorem Sheet.window [ArcTheory] [ElemTheory] (h : Sheet p ρ) (hp : 0 ≤ p) :
    Amplitude (2*p) (win ρ) :=
  let g := (h.roll hp).window (by positivity)
  (g 0).add (g K.pi)

theorem win_origin {t : K} (h : High 0 t) : win ρ t = rolled ρ t := by
  have h1 : shade (t-K.pi) = 0 := by
    have e := shade_sum t
    rw [sub_zero, shade_origin h, add_eq_left] at e
    exact e
  rw [win, part, part, h1, readAt, sub_zero, shade_origin h, h.wrap_angle_eq,
    add_zero, zero_smul, add_zero, one_smul]

@[simp] theorem win_zero : win ρ 0 = ρ 0 := (win_origin .zero).trans rolled_zero

theorem Amplitude.quiet_win [IntegrationTheory] [LinChangeTheory] (h : Amplitude p ρ)
    {q r : ℝ} (hq : ∀ t, Quiet q r (ρ t)) (t : K) :
    Quiet q r (win ρ t) :=
  let hp (s) : Quiet q r (part s (rolled ρ) t) :=
    ((hq _).roll (h.tight (readAt t s))).smul (price_shade _)
  (hp 0).add (hp K.pi)

/-! ## Jensen kernel representation -/

def center (v : K) (z : Y) : KC := 1 - KC.I * (v • xc z)

def ringLog (v ε t : K) (z : Y) : K :=
  WGeo.logRing (center v z) (-1) ε t

theorem ring_periodic (v ε : K) : PeriodicAngle (ringLog v ε) := by
  intro t k hk
  funext z
  rw [ringLog, ringLog, WGeo.logRing, WGeo.logRing, PeriodicAngle.phase _ hk]

def tape (v ε : K) (R : K → Y → KC) (t : K) : KC :=
  ∫ᶻ z, ringLog v ε t z • R t z

theorem sine_pole (t : K) :
    KC.I * KC.ofK (2*K.sin (t/2)) = KC.phase (t/2) - KC.phase (-(t/2)) := by
  apply KC.ext
  · simp
  · simp [two_mul]

theorem turn_pole (t v : K) (z : Y) :
    center v z + KC.phase t * (-1) =
      -KC.phase (t/2) * (KC.I * xc (pole (2*K.sin (t/2)) + v • unroll t z)) := by
  rw [center, map_add, map_smul, xc_pole, unroll, xc_xy, mul_add, sine_pole, mul_add]
  have e : KC.phase (t/2) * KC.phase (-(t/2)) = 1 := by
    rw [← KC.phase_add, add_neg_cancel, KC.phase_zero]
  have e' : KC.phase (t/2) * KC.phase (t/2) = KC.phase t := by
    rw [← KC.phase_add, add_halves]
  rw [neg_mul, mul_sub, e, e', neg_mul, mul_left_comm (KC.phase _) KC.I,
    mul_smul_comm v (KC.phase _), ← mul_assoc (KC.phase _), e, one_mul, mul_neg_one]
  abel

theorem ring_unroll (t v ε : K) (z : Y) :
    smoothLog v (2*K.sin (t/2)) ε (unroll t z) = ringLog v ε t z := by
  rw [smoothLog, clipL, ringLog, WGeo.logRing, turn_pole, ← KC.sq_abs]
  simp [xc_norm, -map_add]

variable {ε v : K}

theorem lifts_center : Lifts (center v) :=
  (LiftsOn.const 1).sub ((LiftsOn.const KC.I).mul ((LiftsOn.const v).smul
    (LiftsOn.id.linear xc)))

theorem lifts_ring (hr : 0 < ε) : Lifts (Function.uncurry (ringLog v ε)) := by
  have e : Lifts (fun z : K × Y => center v z.2 + KC.phase z.1 * (-1)) :=
    (LiftsOn.id.snd.post lifts_center).add (LiftsOn.id.fst.phase.mul (.const _))
  exact (((LiftsOn.const (ε^2)).add e.normSq).log
    (fun _ _ => (add_pos_of_pos_of_nonneg (pow_pos hr _) (KC.normSq_nonneg _)).ne')).div
      (.const 2) (fun _ _ => two_ne_zero)

namespace Amplitude

variable [IntegrationTheory]

theorem lifts_tape [GenericTheory] (h : Amplitude p ρ) (hr : 0 < ε) :
    Lifts (tape v ε ρ) :=
  lifts_vol (((lifts_ring hr).smul h.lifts).restrict _)
    (fun _ _ _ hn => h.support _ _ (right_ne_zero_of_smul hn))

theorem lifts_pulse [PolarTheory] [GenericTheory] (h : Amplitude p ρ) (v : K) :
    Lifts (pulse v ρ) :=
  lifts_scroll ((LiftsOn.const _).mul
    (LiftsOn.id.div (.const 2) (fun _ _ => two_ne_zero)).sin)
    (fun _ => (Price.ofNat 2).mul (.sin _)) v h.lifts h.tight

variable [CLogTheory] [LinChangeTheory]

theorem tape_roll (h : Amplitude p ρ) (hr : 0 < ε) (t : K) :
    tape v ε (rolled ρ) t = smoothScroll v (2*K.sin (t/2)) ε (ρ t) := by
  rw [smoothScroll, ← (unroll_orth t).integralZ_comp
    ((h.tight t).smul (lifts_smoothLog hr)).integrable]
  simp only [ring_unroll, rolled, tape]

theorem tape_part (h : Amplitude p ρ) (hr : 0 < ε) (t s : K) :
    tape v ε (part s (rolled ρ)) t =
      shade (t-s) • smoothScroll v (2*K.sin (readAt t s/2)) ε (ρ (readAt t s)) := by
  rw [← h.tape_roll hr]
  unfold tape
  rw [← integralZ_smul, readAt_eq (ring_periodic v ε)]
  simp only [part, Pi.smul_apply, smul_comm _ (shade _)]

open Filter

theorem tape_uniform [PolarTheory] (h : Amplitude p ρ) (hv : v ≠ 0)
    (hp : PeriodicAngle (pulse v ρ)) (q : ℝ) :
    ∀ᶠ j in atTop, Price q (tape v (mon j) (win ρ) - pulse v ρ) := by
  filter_upwards [smoothScroll_uniform hv one_pos p (-p) (0+0) q] with j hj t
  have ht (s) : Price q (tape v (mon j) (part s (rolled ρ)) t - shade (t-s) • pulse v ρ t) := by
    rw [h.tape_part (mon_pos j), ← smul_sub, ← readAt_eq hp t s]
    simp only [one_mul] at hj
    exact ((price_shade _).smul
      (hj (h.tight _) (h.price _) _ ((Price.ofNat 2).mul (.sin _)))).mono (by simp)
  have e := (ht 0).add (ht K.pi)
  rw [sub_add_sub_comm, ← add_smul, shade_sum, one_smul] at e
  simp only [Pi.sub_apply, tape, win, Pi.add_apply, smul_add, integralZ_add]
  exact e

end Amplitude

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge
