module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# Proofs for `FourierTheory`

1. Fourier series detect arcs via Fejér kernels.
2. Continuum analogue (and inversion) by an exact Poisson trick.
3. Characterize arcs along lines by the width of the spectrum.
4. Calculus, convolution formulas, Parseval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

-- Private implementation namespace. Keep a uniform parameter list
-- (the eventual provider abstracts over these four contracts).

set_option linter.unusedSectionVars false

noncomputable section

section
namespace FFTProof

open Filter
open scoped ComplexConjugate Fast
open Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [Zoom]

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

section
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

section
variable [Module KC B] [IsScalarTower K KC B]

/-! ## Coefficients -/

theorem lifts_wave (k : A) {s : Set A} : LiftsOn (waveZ k) s :=
  .wave (.pairZ (.const k) .id)

theorem liftsOn_fourierCoeffZ {D T : Type} [Reps D T] {s : Set D}
    {f : D → A → B} {k : D → A}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ unitZ.set)) (hk : LiftsOn k s) :
    LiftsOn (fun d => fourierCoeffZ (f d) (k d)) s := by
  simp only [fourierCoeffZ_apply]
  exact .integralZ_finite (.csmul (.wave (.pairZ
    (hk.neg.comp (.fst .id) (fun _ h => h.1)) (.snd .id))) hf)

theorem lifts_fourierCoeffZ {f : A → B} (hf : Lifts f) : Lifts (fourierCoeffZ f) :=
  liftsOn_fourierCoeffZ (f := fun _ => f) (.post (p := f) (.snd .id) hf) .id

theorem price_fourierCoeffZ [PriceSMul KC B] {f : A → B} {p : ℝ}
    (hf : LiftsOn f unitZ.set) (hp : ∀ x ∈ unitZ.set, Price p (f x)) (k : A) :
    Price p (fourierCoeffZ f k) := by
  rw [fourierCoeffZ_apply]
  have hm : Price 0 (unitZ : MeasureZ A).mass := by rw [unitZ_mass]; exact Price.one
  simpa only [zero_add] using price_integralZ_finite hm ((lifts_wave (-k)).csmul hf)
    (fun x hx => (Price.waveZ _ _).smul (hp x hx))

theorem mod_periodic {k : A} (hk : CartInt k) {f : A → B} (hp : PeriodicZ f) :
    PeriodicZ fun x => waveZ k x • f x := fun x z hz => by
  dsimp only
  rw [periodicZ_waveZ hk x z hz, hp x z hz]

theorem fourierCoeffZ_translate {f : A → B} (hf : Lifts f) (hp : PeriodicZ f)
    (y : A) {k} (hk : CartInt k) :
    fourierCoeffZ (fun x => f (x + y)) k = waveZ k y • fourierCoeffZ f k := by
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply,
    ← unitZ_translate y (mod_periodic hk.neg hp) ((lifts_wave _).csmul hf), ← integralZ_csmul]
  refine integralZ_congr fun x _ => ?_
  rw [waveZ_add_right, mul_comm, waveZ_neg_left k y, ← mul_smul, mul_inv_cancel_left₀]
  exact waveZ_ne_zero _ _

theorem fourierCoeffZ_reflect {f : A → B} (hf : Lifts f) (hp : PeriodicZ f)
    {k} (hk : CartInt k) :
    fourierCoeffZ (fun x => f (-x)) k = fourierCoeffZ f (-k) := by
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply, neg_neg,
    ← unitZ_neg (mod_periodic hk hp) ((lifts_wave _).csmul hf)]
  simp only [waveZ_neg_left, waveZ_neg_right]

include R in
theorem unitZ_waveZ {k : A} (hk : CartInt k) :
    ∫ᶻ x, waveZ k x ∂unitZ = if k = 0 then 1 else 0 := by
  split
  · subst k
    simp only [waveZ_zero_left, unitZ_const]
  rename_i hn
  obtain ⟨y, hy⟩ := exists_waveZ_neg_one hn
  have e := unitZ_translate y (periodicZ_waveZ hk) (lifts_wave _)
  simp only [waveZ_add_right, hy, mul_neg_one, integralZ_neg] at e
  exact neg_eq_self.mp e

/-! ## Synthesis -/

theorem price_cube {p : ℝ} {x : A} (h : Price p x) :
    Cart.LE (Cart.const (-mon (p - 1))) x ∧ Cart.LE x (Cart.const (mon (p - 1))) := by
  have hc i := abs_le.mp
    (price_mon_all_iff.mp (Cart.price_iff.mp h i) _ (sub_one_lt p)).le
  exact ⟨fun i => by rw [Cart.coord_const]; exact (hc i).1,
    fun i => by rw [Cart.coord_const]; exact (hc i).2⟩

theorem liftsOn_synthZ {D T : Type} [Reps D T] {s : Set D} {g : D → A → B} {x : D → A}
    (hg : LiftsOn (Function.uncurry g) (s ×ˢ gridZ.set))
    (hc : ∃ p, ∀ d ∈ s, ∀ k, CartInt k → g d k ≠ 0 → Price p k)
    (hx : LiftsOn x s) :
    LiftsOn (fun d => synthZ (g d) (x d)) s := by
  obtain ⟨p, hp⟩ := hc
  simp only [synthZ_apply]
  refine .integralZ (.csmul (.wave (.pairZ (.snd .id)
    (hx.comp (.fst .id) (fun _ h => h.1)))) hg) ?_
  refine ⟨_, (gridBoxZ _ _).compact_set,
    fun k hk => (mem_gridBoxZ_set.mp hk).1, fun d hd k hk hn =>
    mem_gridBoxZ_set.mpr ⟨hk, price_cube (hp d hd k hk (right_ne_zero_of_smul hn))⟩⟩

theorem lifts_synthZ {g : A → B} (hg : LiftsOn g gridZ.set) (hc : GridSupportZ g) :
    Lifts (synthZ g) :=
  liftsOn_synthZ (g := fun _ => g) (hg.comp (.snd .id) (fun _ h => h.2))
    (hc.imp (fun _ h _ _ => h)) .id

theorem price_synthZ [PriceSMul KC B] {g : A → B} {p q : ℝ}
    (hg : LiftsOn g gridZ.set) (hc : ∀ k, CartInt k → g k ≠ 0 → Price q k)
    (hp : ∀ k, CartInt k → Price p (g k)) (x : A) :
    Price (p + Nat.card (Cart.Index A) * min q 0) (synthZ g x) := by
  rw [synthZ_apply]
  exact price_gridZ (.csmul (.wave (.pairZ .id (.const _))) hg)
    (fun k hk => by simpa only [zero_add] using (Price.waveZ k x).smul (hp k hk))
    (fun k hk hn => hc k hk (right_ne_zero_of_smul hn))

theorem synth_integrable {g : A → B} (hg : LiftsOn g gridZ.set)
    (hc : GridSupportZ g) (x : A) :
    IntegrableZ (fun k => waveZ k x • g k) gridZ :=
  ⟨.csmul (.wave (.pairZ .id (.const _))) hg,
    (hg.integrable_gridZ hc).support.smul_left _⟩

theorem synthZ_translate {g : A → B} (hg : LiftsOn g gridZ.set)
    (hc : GridSupportZ g) {l : A} (hl : CartInt l) (x : A) :
    synthZ (fun k => g (k + l)) x = waveZ (-l) x • synthZ g x := by
  rw [synthZ_apply, synthZ_apply, ← gridZ_translate (synth_integrable hg hc x) hl,
    ← integralZ_csmul]
  refine integralZ_congr fun k _ => ?_
  rw [← mul_smul, ← waveZ_add_left, add_comm k, neg_add_cancel_left]

theorem synthZ_reflect {g : A → B} (hg : LiftsOn g gridZ.set)
    (hc : GridSupportZ g) (x : A) :
    synthZ (fun k => g (-k)) x = synthZ g (-x) := by
  rw [synthZ_apply, synthZ_apply, ← gridZ_neg (synth_integrable hg hc (-x))]
  simp only [waveZ_neg_left, waveZ_neg_right, inv_inv]

theorem fourierCoeffZ_synthZ {g : A → B} (hg : LiftsOn g gridZ.set)
    (hc : GridSupportZ g) {k} (hk : CartInt k) :
    fourierCoeffZ (synthZ g) k = g k := by
  simp only [fourierCoeffZ_apply, synthZ_apply, ← integralZ_csmul, ← mul_smul, ← waveZ_add_left]
  rw [integralZ_swap]
  · simp only [integralZ_csmul_const]
    rw [gridZ_eq_single hk]
    · rw [neg_add_cancel, unitZ_waveZ .zero, ite_eq_left rfl, one_smul]
    · intro l hl hn
      rw [unitZ_waveZ (hk.neg.add hl), add_comm, ← sub_eq_add_neg,
        ite_eq_right (sub_ne_zero.mpr hn), zero_smul]
  · exact .csmul (.wave (.pairZ (.add (.const _) (.snd .id)) (.fst .id)))
      (hg.comp (.snd .id) (fun _ h => h.2))
  · obtain ⟨s, hs, hs', h⟩ := (hg.integrable_gridZ hc).support
    exact ⟨_, unitZ.compact_set.prod hs, Set.prod_mono le_rfl hs', fun z hz hn =>
      ⟨hz.1, h _ hz.2 (right_ne_zero_of_smul hn)⟩⟩

/-! ## Fejér means detect arcs

In one variable, approximate `f 0` by integrating `f` against the
(nonnegative) Fejér kernel. This approximation is made from Fourier
coefficients, by lattice integration. Therefore if all the lattice
coefficients vary along arcs, so does the evaluation, by `arc_integralZ`
and sequential closure.

No compatibility with real Fourier series or integrals is necessary.
-/

def D (N x : K) : KC :=
  ∫ᶻ k, waveZ k x ∂gridBoxZ 0 (N - 1)

def kernel (N x : K) : K :=
  N⁻¹ * (D N x).normSq

theorem lifts_D (N : K) : Lifts (D N) :=
  .integralZ_finite (.wave (.pairZ (.snd .id) (.fst .id)))

theorem fejer (N : K) {f : K → B} (hf : Lifts f) :
    ∫ᶻ x, kernel N x • f x ∂unitZ =
      N⁻¹ • ∫ᶻ k, (∫ᶻ l, fourierCoeffZ f (l - k) ∂gridBoxZ 0 (N - 1))
        ∂gridBoxZ 0 (N - 1) := by
  simp only [kernel, mul_smul, integralZ_smul]
  congr 1
  calc
    _ = ∫ᶻ x, (∫ᶻ k, waveZ k x • conj (D N x) • f x ∂gridBoxZ 0 (N - 1)) ∂unitZ := by
      refine integralZ_congr fun x _ => ?_
      rw [integralZ_csmul_const, ← mul_smul]
      change _ = (D N x * conj (D N x)) • f x
      rw [KC.mul_conj]
      exact (algebraMap_smul KC _ _).symm
    _ = _ := by
      rw [integralZ_swap_finite]
      · refine integralZ_congr fun k _ => ?_
        simp only [D, conj_integralZ, ← integralZ_csmul_const, ← integralZ_csmul,
          conj_waveZ, ← mul_smul, ← waveZ_add_left]
        rw [integralZ_swap_finite]
        · simp only [fourierCoeffZ_apply, neg_sub, ← sub_eq_add_neg]
        · exact .csmul (.wave (.pairZ (.add (.const _) (.neg (.snd .id))) (.fst .id)))
            (.post (.fst .id) hf)
      · exact .csmul (.wave (.pairZ (.snd .id) (.fst .id)))
          (.csmul (.conj (.post (.fst .id) (lifts_D N))) (.post (.fst .id) hf))

theorem arc_fejer {f : K → K → B} (hf : ∀ t ∈ delta, Lifts (f t))
    (ha : ∀ k, CartInt k → Arc (fun t => fourierCoeffZ (f t) k)) (N : K) :
    Arc (fun t => ∫ᶻ x, kernel N x • f t x ∂unitZ) := by
  refine Arc.congr ?_ (fun t ht => (fejer N (hf t ht)).symm)
  refine .smul (.const _) (arc_integralZ_finite (fun k hk => arc_integralZ_finite
    (fun l hl => ha _ ((mem_gridBoxZ_set.mp hl).1.sub (mem_gridBoxZ_set.mp hk).1))
    (fun t ht => .post (.sub .id (.const k)) (lifts_fourierCoeffZ (hf t ht)))) (fun t ht => ?_))
  exact .integralZ_finite (.post (p := fourierCoeffZ (f t))
    (.sub (.snd .id) (.fst .id)) (lifts_fourierCoeffZ (hf t ht)))

theorem kernel_integral {N : K} (hN : IntK N) (hp : 0 < N) :
    integralZ unitZ (kernel N) = 1 := by
  have hf := fejer N (f := fun _ => (1 : KC)) (.const _)
  rw [integralZ_smul_const] at hf
  have e k (hk : k ∈ (gridBoxZ 0 (N - 1)).set) :
      ∫ᶻ l, fourierCoeffZ (fun _ => (1 : KC)) (l - k) ∂gridBoxZ 0 (N - 1) = 1 := by
    rw [gridBoxZ_eq_single hk]
    · rw [sub_self, fourierCoeffZ_zero_index, unitZ_const]
    · intro l hl hn
      rw [fourierCoeffZ_apply, integralZ_csmul_const,
        unitZ_waveZ ((mem_gridBoxZ_set.mp hl).1.sub (mem_gridBoxZ_set.mp hk).1).neg,
        ite_eq_right (neg_ne_zero.mpr (sub_ne_zero.mpr hn)), zero_smul]
  have fl {r : K} (hr : IntK r) : r.floor = r := r.floor_le.antisymm (hr.le_floor_iff.mpr le_rfl)
  rw [integralZ_congr' e, integralZ_const, gridBoxZ_mass_k, neg_zero, fl (hN.sub .one), fl .zero,
    add_zero, sub_add_cancel, max_eq_right hp.le, inv_smul_smul₀ hp.ne', KC.smul_def, mul_one] at hf
  exact (KC.ofK_eq_one _).mp hf

theorem price_D {N x : K} {q : ℝ} (hN : IntK N) (hp : 0 < N)
    (hx : Low q (KC.wave x - 1)) : Price (-q) (D N x) := by
  have e : D N x = (waveZ N x - 1) / (KC.wave x - 1) := by
    rw [eq_div_iff hx.ne_zero, D, ← integralZ_mul_const_c, ← waveZ_zero_left x]
    -- telescoping
    rw [← gridBoxZ_telescope (f := fun k => waveZ k x)
      .zero hN hp.le (.wave (.pairZ .id (.const x)))]
    refine integralZ_congr fun k _ => ?_
    rw [waveZ_add_left, waveZ_zero_left, mul_sub, mul_one]
    simp only [waveZ, pairZ_k, one_mul]
  rw [e]
  simpa only [zero_sub] using ((Price.waveZ N x).sub Price.one).div hx

theorem convs_fejer {f : K → B} (hf : Lifts f) (hp : PeriodicZ f)
    (N : ℕ → K) (hN : ∀ n, IntK (N n)) (hM : ∀ n : ℕ, mon (-n) ≤ N n) :
    Convs (fun n => ∫ᶻ x, kernel (N n) x • f x ∂unitZ) (f 0) := by
  intro p
  have hg : LiftsOn (fun x => f x - f 0) unitZ.set :=
    (hf.sub (.const _)).mono (Set.subset_univ _)
  obtain ⟨b, hb⟩ := unitZ.compact_set.exists_price_image hg
  obtain ⟨q, hq⟩ := unitZ.compact_set.price_imp_price
    (.sub (.wave .id) (.const 1)) hg (fun x _ hx => sub_eq_zero.mpr (by
      have hi := KC.wave_eq_one_iff.mp (sub_eq_zero.mp hx)
      simpa only [zero_add] using hp 0 x (cartInt_k.mpr hi))) (p + 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (p + q + q - b))] with n hn
  have ht := (mon_pos _).trans_le (hM n)
  have hv : Price n (N n)⁻¹ := by
    have hl : Low (-n) (N n) :=
      (ExactPrice.mon _).low.of_abs_le ((abs_of_pos (mon_pos _)).le.trans
        ((hM n).trans (le_abs_self _)))
    simpa only [neg_neg] using hl.inv
  let d := kernel (N n)
  have d0 (x) : 0 ≤ d x := mul_nonneg (inv_nonneg.mpr ht.le) (KC.normSq_nonneg _)
  have d1 : integralZ unitZ d = 1 := kernel_integral (hN n) ht
  have dl : LiftsOn d unitZ.set := .mul (.const _)
    (((lifts_D _).mono (Set.subset_univ _)).normSq)
  -- Pointwise bound near the integer lattice by `d x * mon p`,
  -- away by `mon p`.
  have bound (x) (hx : x ∈ unitZ.set) :
      Cart.size (d x • (f x - f 0)) ≤ d x * mon p + mon p := by
    by_cases h : Price q (KC.wave x - 1)
    · have he := price_mon_all_iff.mp (Cart.price_size.mpr (hq x hx h)) p (lt_add_one _)
      rw [Cart.size_smul, abs_of_nonneg (d0 _)]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he.le) (d0 _)).trans
        (le_add_of_nonneg_right (mon_pos _).le)
    · have he : Price (n + (-q + -q) + b) (d x • (f x - f 0)) :=
        (hv.mul (price_D (hN n) ht (.of_not h)).normSq).smul (hb x hx)
      have hs := price_mon_all_iff.mp (Cart.price_size.mpr he) p (by linarith only [hn])
      exact ((le_abs_self _).trans hs.le).trans
        (le_add_of_nonneg_left (mul_nonneg (d0 _) (mon_pos _).le))
  have he := (size_integralZ_le_integralZ_size (dl.smul hg).integrableZ).trans
    (integralZ_mono ((dl.smul hg).post Cart.lifts_size).integrableZ
      ((dl.mul (.const _)).add (.const _)).integrableZ bound)
  simp only [smul_sub, integralZ_sub, integralZ_smul_const, integralZ_add, integralZ_mul_const,
    unitZ_const, d1, one_smul, one_mul] at he
  exact Cart.price_size.mp (((Price.mon p).add (.mon p)).of_le (Cart.size_nonneg _) he)

theorem detect_k {f : K → K → B} (hf : ∀ t ∈ delta, Lifts (f t))
    (hp : ∀ t ∈ delta, PeriodicZ (f t))
    (ha : ∀ k, CartInt k → Arc (fun t => fourierCoeffZ (f t) k)) :
    Arc (fun t => f t 0) :=
  arc_of_convs (fun n => arc_fejer hf ha ((mon (-n)).floor + 1)) (fun t ht =>
    convs_fejer (hf t ht) (hp t ht) _ (fun _ => (IntK.floor _).add .one)
      (fun _ => (K.lt_floor_add_one _).le))

/-! ### Higher dimensions

Upgrade detection of averages to detection at the origin by freezing
one coordinate at a time and using the one-variable result.
-/

def freeze (s : Finset (Cart.Index A)) (x : A) : A :=
  Cart.coord.symm (fun i => if i ∈ s then 0 else Cart.coord x i)

theorem lifts_freeze (s : Finset (Cart.Index A)) : Lifts (freeze s) := by
  refine LiftsOn.linear (f := fun x i => if i ∈ s then 0 else Cart.coord x i)
    (.pi (fun i => ?_)) Cart.coord.symm.toLinearMap
  by_cases hi : i ∈ s
  · simp only [ite_eq_left hi]
    exact .const _
  · simp only [ite_eq_right hi]
    exact .apply (.linear .id Cart.coord.toLinearMap) _

theorem ci_unit (i : Cart.Index A) {k : K} (hk : CartInt k) :
    CartInt (k • Cart.unit i) := by
  intro j
  rw [map_smul, Cart.coord_unit, Pi.smul_apply]
  by_cases h : j = i
  · rw [h, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact cartInt_k.mp hk
  · rw [Pi.single_eq_of_ne h, smul_zero]
    exact .zero

theorem detect_s (s : Finset (Cart.Index A)) {f : K → A → B}
    (hf : ∀ t ∈ delta, Lifts (f t)) (hp : ∀ t ∈ delta, PeriodicZ (f t))
    (ha : ∀ k, CartInt k → Arc (fun t => fourierCoeffZ (f t) k)) :
    Arc (fun t => ∫ᶻ x, f t (freeze s x) ∂unitZ) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simpa [freeze, fourierCoeffZ_zero_index] using ha _ .zero
  | @insert i s hi ih =>
    let g (t u : K) := ∫ᶻ x, f t (freeze (insert i s) x + u • Cart.unit i) ∂unitZ
    suffices Arc (fun t => g t 0) by simpa only [g, zero_smul, add_zero] using this
    apply detect_k
    · intro t ht
      exact .integralZ_finite (.post (p := f t)
        (.add (.post (.snd .id) (lifts_freeze _)) (.smul (.fst .id) (.const _))) (hf t ht))
    · intro t ht u k hk
      simp only [g, add_smul, ← add_assoc]
      exact integralZ_congr fun _ _ => hp t ht _ _ (ci_unit i hk)
    intro k hk
    -- The kth coefficient is obtained by modulating f then freezing only s.
    let l := (-k) • Cart.unit i
    have hl : CartInt l := ci_unit i hk.neg
    have hlift t ht := (lifts_wave l).csmul (hf t ht)
    refine (ih hlift (fun t ht => mod_periodic hl (hp t ht)) (fun z hz => ?_)).congr ?_
    · simp only [fourierCoeffZ_modulate]
      exact ha _ (hz.sub hl)
    intro t ht
    dsimp only
    rw [fourierCoeffZ_apply, unitZ_update i (((lifts_freeze _).post
      (hlift t ht)).mono (Set.subset_univ _))]
    refine integralZ_congr fun u _ => ?_
    dsimp only [g]
    rw [← integralZ_csmul]
    refine integralZ_congr fun x _ => ?_
    have coord : Cart.coord (freeze s (Cart.update x i u)) i = u := by
      simp [freeze, hi]
    have e : freeze s (Cart.update x i u) = freeze (insert i s) x + u • Cart.unit i := by
      apply Cart.coord.injective
      funext j
      rw [map_add, map_smul, Cart.coord_unit, Pi.add_apply, Pi.smul_apply]
      by_cases h : j = i
      · rw [h, coord]; simp [freeze]
      · simp [freeze, h, Cart.coord_update_of_ne _ h]
    dsimp only [waveZ, l]
    rw [pairZ_smul_left, pairZ_unit_left, coord, e, pairZ_k]

theorem arc_iff_fourierCoeffZ {f : K → A → B}
    (hf : ∀ t ∈ delta, Lifts (f t)) (hp : ∀ t ∈ delta, PeriodicZ (f t)) :
    (∀ x, Arc (fun t => f t x)) ↔
      ∀ k, CartInt k → Arc (fun t => fourierCoeffZ (f t) k) := by
  constructor
  · intro ha k _
    simp only [fourierCoeffZ_apply]
    exact arc_integralZ_finite (fun x _ => .smul' (.const _) (ha x)) (fun t ht =>
      ((lifts_wave _).csmul (hf t ht)).mono (Set.subset_univ _))
  · intro ha y
    let := Fintype.ofFinite (Cart.Index A)
    have hz (x : A) : freeze Finset.univ x = 0 := by
      apply Cart.coord.injective
      funext i
      simp [freeze]
    refine (detect_s Finset.univ (f := fun t x => f t (x + y))
      (fun t ht => .post (.add .id (.const _)) (hf t ht))
      (fun t ht x z h => ?_) (fun k hk => ?_)).congr (fun t _ => ?_)
    · dsimp only
      rw [add_right_comm, hp t ht _ z h]
    · exact Arc.congr (.smul' (.const _) (ha k hk)) (fun t ht =>
        (fourierCoeffZ_translate (hf t ht) (hp t ht) y hk).symm)
    · simp only [hz, zero_add, unitZ_const]

/-- Uniqueness trick: switch between two profiles with the same spectrum. -/
theorem inj_switch {f g : A → B}
    (h : ∀ x, Arc (fun t => (if t = 0 then f else g) x)) : f = g := by
  funext x
  by_contra hn
  obtain ⟨p, hp⟩ := exists_exact (sub_ne_zero.mpr (Ne.symm hn))
  have he := (h x).high_sub_zero (p := p) (fun t _ => by
    rw [ite_eq_left rfl]
    split
    · rw [sub_self]; exact Price.zero
    · exact hp.price) ((Price.mon 1).high zero_lt_one)
  rw [ite_eq_right (mon_pos _).ne', ite_eq_left rfl] at he
  exact hp.low he

theorem fourierCoeffZ_inj {f g : A → B}
    (hf : Lifts f) (hp : PeriodicZ f) (hg : Lifts g) (hq : PeriodicZ g)
    (he : ∀ k, CartInt k → fourierCoeffZ f k = fourierCoeffZ g k) : f = g := by
  apply inj_switch
  apply (arc_iff_fourierCoeffZ (fun _ _ => by split; exact hf; exact hg)
    (fun _ _ => by split; exact hp; exact hq)).mpr
  intro k hk
  exact (Arc.const (fourierCoeffZ f k)).congr fun t _ => by
    dsimp only
    split
    · rfl
    · exact he k hk

theorem synthZ_fourierCoeffZ {f : A → B} (hf : Lifts f) (hp : PeriodicZ f)
    (hc : GridSupportZ (fourierCoeffZ f)) : synthZ (fourierCoeffZ f) = f :=
  let hl := (lifts_fourierCoeffZ hf).mono (Set.subset_univ gridZ.set)
  fourierCoeffZ_inj (lifts_synthZ hl hc) (periodicZ_synthZ _) hf hp
    (fun _ => fourierCoeffZ_synthZ hl hc)

/-! ## Exact bandwidth -/

theorem phase_iff (a : K) :
    Arc (fun t => KC.phase (t * a)) ↔ Price 0 a := by
  have e (t : K) : 0 + t • a = t * a := zero_add _
  simp_rw [← e]
  constructor
  · intro h
    have hv := price_difZ_of_arc h (fun _ _ => Price.phase _)
    rw [(hasDifZ_phase _ _).difZ, KC.phase_zero, one_mul] at hv
    simpa using hv.im
  · exact (hol_phase 0).line

theorem phase_arc_iff (a : K) (b : B) :
    Arc (fun t => KC.phase (t * a) • b) ↔ (b ≠ 0 → Price 0 a) := by
  by_cases hb : b = 0
  · simp only [hb, smul_zero]
    exact ⟨fun _ hn => (hn rfl).elim, fun _ => .const _⟩
  rw [← phase_iff]
  constructor
  · intro h _
    obtain ⟨L, hL⟩ := (LinearMap.toSpanSingleton KC B b).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.mpr fun _ hz => (smul_eq_zero.mp hz).resolve_right hb)
    exact (h.linear (L.restrictScalars K)).congr fun _ _ => LinearMap.congr_fun hL _
  · intro h
    exact (h hb).smul' (.const _)

theorem exact_two_pi : ExactPrice 0 (2 * K.pi) := by
  simpa only [map_mul, map_ofNat, K.pi] using
    (ExactPrice.real (mul_ne_zero two_ne_zero Real.pi_ne_zero))

theorem wave_arc_iff (k v : A) (b : B) :
    Arc (fun t => waveZ k (t • v) • b) ↔ (b ≠ 0 → Price 0 (pairZ k v)) := by
  simp only [waveZ, pairZ_smul_right, KC.wave]
  have e (t : K) := mul_left_comm (2 * K.pi) t (pairZ k v)
  simp_rw [e]
  rw [phase_arc_iff]
  constructor
  · intro h hb
    simpa only [neg_zero, add_zero, inv_mul_cancel_left₀ exact_two_pi.ne_zero] using
      exact_two_pi.inv.price.mul (h hb)
  · intro h hb
    simpa only [zero_add] using exact_two_pi.price.mul (h hb)

theorem arc_line_iff_fourierCoeffZ {f : A → B} (hf : Lifts f) (hp : PeriodicZ f) {v : A} :
    (∀ x, Arc (fun t => f (x + t • v))) ↔
      ∀ k, CartInt k → fourierCoeffZ f k ≠ 0 → Price 0 (pairZ k v) := by
  rw [arc_iff_fourierCoeffZ (f := fun t x => f (x + t • v)) (fun _ _ =>
    .post (.add .id (.const _)) hf) (fun _ _ x z h => by
      dsimp only
      rw [add_right_comm, hp _ _ h])]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  simp_rw [fourierCoeffZ_translate hf hp _ hk]
  exact wave_arc_iff ..

theorem hol_iff_of_lines {f : A → B} {P : A → Prop}
    (h : ∀ v : A, (∀ x, Arc (fun t => f (x + t • v))) ↔ ∀ k, P k → Price 0 (pairZ k v))
    (q : ℝ) :
    (∀ x, Hol f (disc q x)) ↔ ∀ k, P k → Price (-q) k := by
  constructor
  · intro hf k hk
    refine Cart.price_iff.mpr fun i => ?_
    have hv : Price q (mon q • Cart.unit i) := by
      simpa only [add_zero] using (Price.mon q).smul (Cart.price_unit i)
    have bound := (h _).mp (fun x => (hf x).line hv) k hk
    rw [pairZ_smul_right, pairZ_unit_right] at bound
    simpa only [inv_mul_cancel_left₀ (mon_pos q).ne', add_zero] using
      (ExactPrice.mon q).inv.price.mul bound
  · intro hp x
    exact hol_of_line fun y _ v hv => (h v).mpr
      (fun k hk => by simpa only [neg_add_cancel] using (hp k hk).pairZ hv) y

theorem hol_iff_fourierCoeffZ {f : A → B} (hf : Lifts f) (hp : PeriodicZ f) {q} :
    (∀ x, Hol f (disc q x)) ↔ ∀ k, CartInt k → fourierCoeffZ f k ≠ 0 → Price (-q) k := by
  have h := hol_iff_of_lines (f := f) (P := fun k => CartInt k ∧ fourierCoeffZ f k ≠ 0)
  simp only [and_imp] at h
  exact h (fun _ => arc_line_iff_fourierCoeffZ hf hp) q

/-! ## Calculus -/

/-- Like `HasDifZ.smul'` but without `PriceSMul`. -/
theorem dif_csmul {x v : A} {f : A → KC} {a : KC} {g : A → B} {b : B}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun x => f x • g x) x v (a • g x + f x • b) := by
  let L : KC →ₗ[K] B →ₗ[K] B :=
    LinearMap.mk₂ K (· • ·) add_smul smul_assoc smul_add (fun _ _ _ => (smul_comm _ _ _).symm)
  exact hf.bilinear hg L

include S in
/-- Differentiate a kernel integral when the kernel is regular with some width
uniform on the support. -/
theorem dif_kernel {μ : MeasureZ A} [μ.Local] [μ.Exhaust]
    {x v : A} {g : A → B} {e : A → A → KC} {d : A → KC} {q : ℝ}
    (hi : ∀ y, IntegrableZ (fun k => e k y • g k) μ)
    (hd : ∀ k, HasDifZ (e k) x v (e k x * d k))
    (hh : ∀ k ∈ μ.set, g k ≠ 0 → Hol (e k) (disc q x)) :
    HasDifZ (fun y => ∫ᶻ k, e k y • g k ∂μ) x v (∫ᶻ k, e k x • d k • g k ∂μ) := by
  have hh' k (hk : k ∈ μ.set) : Hol (fun y => e k y • g k) (disc q x) := by
    by_cases h : g k = 0
    · simp only [h, smul_zero]
      exact .const _
    · exact (hh k hk h).smul' (.const _)
  refine (hasDifZ_integralZ_hol (f := fun y k => e k y • g k) hh' (fun y _ => hi y)
    (.disc _ _) v).congr_value (integralZ_congr fun k _ => ?_)
  rw [(dif_csmul (hd k) (.const (g k))).difZ, mul_smul, smul_zero, add_zero]

theorem pair_maps {q : ℝ} {k : A} (hk : Price q k) (x : A) :
    Set.MapsTo (pairZ k) (disc (-q) x) (disc 0 (pairZ k x)) := by
  intro y hy
  change High 0 (pairZ k y - pairZ k x)
  simpa only [add_neg_cancel, pairZ_sub_right] using
    hk.pairZ_high (show High (-q) (y - x) from hy)

theorem wave_dif (k x v : A) : HasDifZ (waveZ k) x v
    (waveZ k x * (KC.I * KC.ofK (2 * K.pi * pairZ k v))) := by
  have hd : HasDifZ (pairZ k) x v (pairZ k v) := .linear .id (pairZLinear k)
  unfold waveZ
  simpa only [KC.ofK_mul, KC.ofK_ofNat, ← mul_assoc] using hd.wave

theorem hasDifZ_synthZ {g : A → B} (hg : LiftsOn g gridZ.set) (hc : GridSupportZ g)
    (x v : A) : HasDifZ (synthZ g) x v
      (synthZ (fun k => (KC.I * KC.ofK (2 * K.pi * pairZ k v)) • g k) x) := by
  obtain ⟨q, hq⟩ := hc
  rw [funext (synthZ_apply g), synthZ_apply]
  exact dif_kernel (e := waveZ) (d := fun k => KC.I * KC.ofK (2 * K.pi * pairZ k v))
    (synth_integrable hg ⟨q, hq⟩) (fun _ => wave_dif _ x v)
    (fun k hk hn => (hol_wave _).comp (.linear .id (pairZLinear k))
      (pair_maps (hq k hk hn) x))

theorem fourierCoeffZ_of_hasDifZ {f g : A → B} {v : A}
    (hf : Lifts f) (hp : PeriodicZ f) (hg : Lifts g)
    (hd : ∀ x, HasDifZ f x v (g x)) {k} (hk : CartInt k) :
    fourierCoeffZ g k =
      (KC.I * KC.ofK (2 * K.pi * pairZ k v)) • fourierCoeffZ f k := by
  let c := KC.I * KC.ofK (2 * K.pi * pairZ k v)
  have hw : Lifts (waveZ (-k)) := lifts_wave _
  have dw x : HasDifZ (waveZ (-k)) x v (-c * waveZ (-k) x) := by
    rw [mul_comm]
    simpa only [pairZ_neg_left, mul_neg, KC.ofK_neg] using wave_dif (-k) x v
  have h := unitZ_dif (mod_periodic hk.neg hp) (hw.csmul hf)
    (.add (.csmul (.mul (.const _) hw) hf) (hw.csmul hg))
    (fun x => dif_csmul (dw x) (hd x))
  simp only [integralZ_add, mul_smul, integralZ_csmul, neg_smul, integralZ_neg] at h
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply]
  exact (neg_add_eq_zero.mp h).symm

/-! ## The continuum Fourier transform -/

theorem liftsOn_fourierZ {D T : Type} [Reps D T] {s : Set D} {f : D → A → B} {ξ : D → A}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (hc : ∃ p, ∀ d ∈ s, ∀ x, f d x ≠ 0 → Price p x)
    (hl : LiftsOn ξ s) :
    LiftsOn (fun d => fourierZ (f d) (ξ d)) s := by
  obtain ⟨p, hp⟩ := hc
  simp only [fourierZ_apply]
  refine .smul (.const _) (.integralZ (.csmul (.phase (.neg (.pairZ
    (hl.comp (.fst .id) (fun _ h => h.1)) (.snd .id)))) hf) ?_)
  refine ⟨_, (boxZ (Cart.const (-mon (p - 1))) (Cart.const (mon (p - 1)))).compact_set,
    Set.subset_univ _, fun d hd x _ hn => ?_⟩
  have h := price_cube (hp d hd x (right_ne_zero_of_smul hn))
  exact fun i => Set.mem_uIcc_of_le (h.1 i) (h.2 i)

theorem lifts_fourierZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f) :
    Lifts (fourierZ f) :=
  liftsOn_fourierZ (f := fun _ => f) (.post (p := f) (.snd .id) hf)
    (hc.imp (fun _ h _ _ => h)) .id

theorem lifts_char (ξ : A) : Lifts (fun x => KC.phase (-pairZ ξ x)) :=
  .phase (.neg (.pairZ (.const _) .id))

theorem mod_integrable {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    {e : A → KC} (he : Lifts e) :
    IntegrableZ (fun x => e x • f x) volumeZ :=
  ⟨he.csmul hf, (hf.integrable_volumeZ hc).support.smul_left _⟩

theorem price_fourierZ [PriceSMul KC B] {f : A → B} {p q : ℝ}
    (hf : Lifts f) (hc : ∀ x, f x ≠ 0 → Price q x) (hp : ∀ x, Price p (f x)) (ξ : A) :
    Price (p + Nat.card (Cart.Index A) * q) (fourierZ f ξ) := by
  rw [fourierZ_apply]
  simpa only [zero_add] using (ExactPrice.fourierScale A).price.smul (price_volumeZ
    ((lifts_char ξ).csmul hf) (fun x => (Price.phase _).smul (hp x))
    (fun x hn => hc x (right_ne_zero_of_smul hn)))

theorem fourierZ_translate {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f) (y ξ : A) :
    fourierZ (fun x => f (x + y)) ξ = KC.phase (pairZ ξ y) • fourierZ f ξ := by
  rw [fourierZ_apply, fourierZ_apply,
    ← volumeZ_translate y (mod_integrable hf hc (lifts_char ξ))]
  rw [smul_comm (KC.phase _), ← integralZ_csmul]
  congr 1
  refine integralZ_congr fun x _ => ?_
  rw [pairZ_add_right, ← mul_smul, ← KC.phase_add, neg_add_rev, add_neg_cancel_left]

theorem fourierZ_dilate {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f) {c : K}
    (hne : c ≠ 0) (ξ : A) :
    fourierZ (fun x => f (c • x)) ξ =
      (|c| ^ Nat.card (Cart.Index A))⁻¹ • fourierZ f (c⁻¹ • ξ) := by
  rw [fourierZ_apply, fourierZ_apply,
    ← volumeZ_scale (mod_integrable hf hc (lifts_char (c⁻¹ • ξ))) hne,
    smul_comm _ (fourierScale A),
    inv_smul_smul₀ (pow_ne_zero _ (abs_ne_zero.mpr hne))]
  simp only [pairZ_smul_left, pairZ_smul_right, mul_inv_cancel_left₀ hne]

end

/-! ### Periodization -/

theorem support_translate {f : A → B} (hc : BoundSupportZ f) (y : A) :
    BoundSupportZ (fun x => f (x + y)) := by
  obtain ⟨p, hp⟩ := hc
  obtain ⟨q, hq⟩ := exists_price y
  refine ⟨min p q, fun x hn => ?_⟩
  simpa only [add_sub_cancel_right] using
    ((hp (x + y) hn).mono (min_le_left p q)).sub (hq.mono (min_le_right _ _))

theorem lifts_periodizeZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f) :
    Lifts (periodizeZ f) := by
  rw [funext (periodizeZ_apply f)]
  exact lifts_gridZ_periodize (hf.integrable_volumeZ hc)

theorem periodicZ_periodizeZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f) :
    PeriodicZ (periodizeZ f) := by
  intro x z hz
  rw [periodizeZ_apply, periodizeZ_apply]
  have hi : IntegrableZ (fun k => f (x + k)) gridZ := by
    simp_rw [add_comm x]
    exact integrableZ_gridZ.mpr ⟨.post (.add .id (.const _)) hf,
      (support_translate hc x).imp fun _ h k _ => h k⟩
  rw [← gridZ_translate hi hz]
  exact integralZ_congr fun k _ => by rw [add_assoc, add_comm z]

variable [Module KC B] [IsScalarTower K KC B]

theorem fourierCoeffZ_periodizeZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    {k} (hk : CartInt k) :
    fourierCoeffZ (periodizeZ f) k =
      (fourierScale A)⁻¹ • fourierZ f ((2 * K.pi) • k) := by
  rw [fourierCoeffZ_apply, fourierZ_apply, inv_smul_smul₀ (fourierScale_pos A).ne',
    volumeZ_tile (mod_integrable hf hc (lifts_char _))]
  refine integralZ_congr fun x _ => ?_
  rw [periodizeZ_apply, ← integralZ_csmul]
  refine integralZ_congr fun l hl => ?_
  rw [← periodicZ_waveZ hk.neg x l hl, pairZ_smul_left, waveZ, pairZ_neg_left, KC.wave, mul_neg]

/-! ### The Poisson trick

Pass between the continuum Fourier transform and Fourier series:
translate by x, modulate by -u, periodize, evaluate at zero. As a
function of u, this has average `f x`. Before evaluation at zero,
the Fourier coefficients are samples at `2π(u + k)`.
-/

def packet (f : A → B) (x u : A) : A → B :=
  periodizeZ (fun y => KC.phase (pairZ (-((2 * K.pi) • u)) y) • f (y + x))

def spectrum (f : A → B) (x ξ : A) : B :=
  (fourierScale A)⁻¹ • KC.phase (pairZ x ξ) • fourierZ f ξ

theorem packet_periodic {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    (x u : A) :
    Lifts (packet f x u) ∧ PeriodicZ (packet f x u) ∧
    ∀ k, CartInt k → fourierCoeffZ (packet f x u) k = spectrum f x ((2 * K.pi) • (u + k)) := by
  have hi := mod_integrable (.post (.add .id (.const x)) hf) (support_translate hc x)
    (.phase (.pairZ (.const (-((2 * K.pi) • u))) .id))
  obtain ⟨hl, hs⟩ := integrableZ_volumeZ.mp hi
  exact ⟨lifts_periodizeZ hl hs, periodicZ_periodizeZ hl hs, fun k hk => by
    rw [packet, fourierCoeffZ_periodizeZ hl hs hk,
      fourierZ_modulate (fun y => f (y + x)), fourierZ_translate hf hc,
      sub_neg_eq_add, ← smul_add, add_comm k, spectrum, pairZ_comm]⟩

theorem packet_mean {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    (x : A) : Lifts (fun u => packet f x u 0) ∧ ∫ᶻ u, packet f x u 0 ∂unitZ = f x := by
  let g (k) := f (k + x)
  have hl : LiftsOn g gridZ.set := .post (.add .id (.const _)) hf
  have hs : GridSupportZ g := (support_translate hc x).imp (fun _ h k _ => h k)
  have e (u) : packet f x u 0 = synthZ g (-u) := by
    rw [packet, periodizeZ_apply, synthZ_apply]
    refine integralZ_congr fun k _ => ?_
    rw [zero_add, waveZ_comm, waveZ, KC.wave, pairZ_neg_left, pairZ_neg_left,
      pairZ_smul_left, mul_neg]
  simp_rw [e]
  refine ⟨.post (.neg .id) (lifts_synthZ hl hs), ?_⟩
  rw [unitZ_neg (periodicZ_synthZ _) (lifts_synthZ hl hs),
    ← fourierCoeffZ_zero_index, fourierCoeffZ_synthZ hl hs .zero]
  exact congrArg f (zero_add _)

theorem arc_iff_fourierZ {f : K → A → B} (hf : ∀ t ∈ delta, Lifts (f t))
    (hc : ∀ t ∈ delta, BoundSupportZ (f t)) :
    (∀ x, Arc (fun t => f t x)) ↔ ∀ ξ, Arc (fun t => fourierZ (f t) ξ) := by
  constructor
  · intro h ξ
    simp only [fourierZ_apply]
    exact .smul (.const _) (arc_integralZ (fun x _ => .smul' (.const _) (h x))
      (fun t ht => mod_integrable (hf t ht) (hc t ht) (lifts_char _)))
  · intro h x
    have am t ht := packet_mean (hf t ht) (hc t ht) x
    refine Arc.congr (arc_integralZ_finite ?_ (fun t ht => (am t ht).1.mono
      (Set.subset_univ unitZ.set))) (fun t ht => (am t ht).2)
    intro u _
    have ap t ht := packet_periodic (hf t ht) (hc t ht) x u
    refine (arc_iff_fourierCoeffZ (fun t ht => (ap t ht).1) (fun t ht => (ap t ht).2.1)).mpr ?_ 0
    intro k hk
    refine Arc.congr ?_ (fun t ht => ((ap t ht).2.2 k hk).symm)
    exact .smul (.const _) (.smul' (.const _) (h _))

theorem fourierZ_inj {f g : A → B} (hf : Lifts f) (hp : BoundSupportZ f)
    (hg : Lifts g) (hq : BoundSupportZ g) (he : fourierZ f = fourierZ g) : f = g := by
  apply inj_switch
  apply (arc_iff_fourierZ (fun _ _ => by split; exact hf; exact hg)
    (fun _ _ => by split; exact hp; exact hq)).mpr
  intro ξ
  exact (Arc.const (fourierZ f ξ)).congr fun t _ => by
    dsimp only
    split
    · rfl
    · exact congrFun he ξ

theorem fourierInvZ_fourierZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    (hs : BoundSupportZ (fourierZ f)) : fourierInvZ (fourierZ f) = f := by
  funext x
  let c := 2 * K.pi
  let g := spectrum f x
  have hl : Lifts g := .smul (.const _)
    (.csmul (.phase (.pairZ (.const _) .id)) (lifts_fourierZ hf hc))
  have hg : BoundSupportZ g := hs.imp (fun _ h k hn =>
    h k (right_ne_zero_of_smul (right_ne_zero_of_smul hn)))
  have hg' : BoundSupportZ (fun k => g (c • k)) := by
    refine hg.imp (fun p h k hn => ?_)
    have hci : Price (-0) c⁻¹ := exact_two_pi.inv.price
    have hnz : c ≠ 0 := exact_two_pi.ne_zero
    simpa only [inv_smul_smul₀ hnz, neg_zero, zero_add] using hci.smul (h _ hn)
  calc
    _ = ∫ᶻ k, g (c • k) := by
      have hp : 0 < c := mul_pos zero_lt_two K.pi_pos
      rw [← inv_smul_smul₀ (pow_ne_zero (Nat.card (Cart.Index A))
        (abs_ne_zero.mpr hp.ne')) (∫ᶻ k, g (c • k)),
        volumeZ_scale (hl.integrable_volumeZ hg) hp.ne', abs_of_pos hp, ← inv_pow,
        ← fourierScale_sq, fourierInvZ_apply]
      unfold g spectrum
      rw [integralZ_smul, sq, mul_smul, smul_inv_smul₀ (fourierScale_pos A).ne']
    _ = f x := by
      rw [volumeZ_tile (integrableZ_volumeZ.mpr ⟨.post (.smul (.const _) .id) hl, hg'⟩)]
      refine Eq.trans (integralZ_congr fun u _ => ?_) (packet_mean hf hc x).2
      obtain ⟨pl, pp, pe⟩ := packet_periodic hf hc x u
      have pc : GridSupportZ (fourierCoeffZ (packet f x u)) :=
        (support_translate hg' u).imp (fun _ h k hk hn =>
          h k (by dsimp only; rw [add_comm k]; exact (pe k hk).symm.trans_ne hn))
      refine Eq.trans ?_ (congrFun (synthZ_fourierCoeffZ pl pp pc) 0)
      rw [synthZ_zero_index]
      exact integralZ_congr fun k hk => (pe k hk).symm

/-! ### Bandwidth, both ways -/

theorem arc_line_iff_fourierZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    {v : A} :
    (∀ x, Arc (fun t => f (x + t • v))) ↔
      ∀ ξ, fourierZ f ξ ≠ 0 → Price 0 (pairZ ξ v) := by
  rw [arc_iff_fourierZ (f := fun t x => f (x + t • v)) (fun _ _ =>
    .post (.add .id (.const _)) hf) (fun _ _ => support_translate hc _)]
  simp only [fourierZ_translate hf hc, pairZ_smul_right, phase_arc_iff]

theorem hol_iff_fourierZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f) {q} :
    (∀ x, Hol f (disc q x)) ↔ ∀ ξ, fourierZ f ξ ≠ 0 → Price (-q) ξ :=
  hol_iff_of_lines (fun _ => arc_line_iff_fourierZ hf hc) q

theorem arc_line_fourierZ_iff {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    {v : A} :
    (∀ ξ, Arc (fun t => fourierZ f (ξ + t • v))) ↔
      ∀ x, f x ≠ 0 → Price 0 (pairZ x v) := by
  have hi (t : K) := integrableZ_volumeZ.mp
    (mod_integrable hf hc (.phase (.pairZ (.const (-(t • v))) .id)))
  have h := (arc_iff_fourierZ (fun t _ => (hi t).1) (fun t _ => (hi t).2)).symm
  simp only [fourierZ_modulate, sub_neg_eq_add] at h
  simp only [pairZ_neg_left, pairZ_smul_left,
    ← mul_neg, phase_arc_iff, price_neg_iff] at h
  simpa only [pairZ_comm v] using h

theorem hol_fourierZ_iff {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f) {p} :
    (∀ ξ, Hol (fourierZ f) (disc p ξ)) ↔ ∀ x, f x ≠ 0 → Price (-p) x :=
  hol_iff_of_lines (fun _ => arc_line_fourierZ_iff hf hc) p

/-! ### Calculus -/

theorem char_dif (ξ x v : A) : HasDifZ (fun y => KC.phase (-pairZ ξ y)) x v
    (KC.phase (-pairZ ξ x) * (-(KC.I * KC.ofK (pairZ ξ v)))) := by
  have hd : HasDifZ (pairZ ξ) x v (pairZ ξ v) := .linear .id (pairZLinear ξ)
  simpa only [KC.ofK_neg, mul_assoc, mul_neg] using hd.neg.phase

theorem fourierZ_of_hasDifZ {f g : A → B} {v : A}
    (hf : Lifts f) (hc : BoundSupportZ f) (hg : Lifts g)
    (hd : ∀ x, HasDifZ f x v (g x)) (ξ : A) :
    fourierZ g ξ = (KC.I * KC.ofK (pairZ ξ v)) • fourierZ f ξ := by
  let c := KC.I * KC.ofK (pairZ ξ v)
  have dw x : HasDifZ (fun y => KC.phase (-pairZ ξ y)) x v (-c * KC.phase (-pairZ ξ x)) := by
    rw [mul_comm]
    exact char_dif ξ x v
  have hi := mod_integrable hf hc (lifts_char ξ)
  have hn x := dif_csmul (dw x) (hd x)
  have h := volumeZ_dif hi (integrableZ_volumeZ_dif hi
    (.add (.csmul (.mul (.const _) (lifts_char ξ)) hf) ((lifts_char ξ).csmul hg)) hn) hn
  simp only [integralZ_add, mul_smul, neg_smul, integralZ_neg, integralZ_csmul] at h
  rw [fourierZ_apply, fourierZ_apply, smul_comm _ (fourierScale A),
    ← neg_add_eq_zero.mp h]

theorem hasDifZ_fourierZ {f : A → B} (hf : Lifts f) (hc : BoundSupportZ f)
    (ξ v : A) : HasDifZ (fourierZ f) ξ v
      (fourierZ (fun x => (-(KC.I * KC.ofK (pairZ x v))) • f x) ξ) := by
  obtain ⟨q, hq⟩ := hc
  rw [funext (fourierZ_apply f), fourierZ_apply]
  refine (dif_kernel (q := -q) (e := fun x η => KC.phase (-pairZ η x))
    (d := fun x => -(KC.I * KC.ofK (pairZ x v)))
    (fun η => mod_integrable hf ⟨q, hq⟩ (lifts_char η)) (fun x => ?_)
    (fun x _ hn => ?_)).const_smul _
  · simpa only [pairZ_comm _ x] using char_dif x ξ v
  · simp_rw [pairZ_comm _ x, ← pairZ_neg_left]
    exact (hol_phase _).comp (.linear .id (pairZLinear (-x)))
      (pair_maps (hq x hn).neg ξ)

end

/-! ## Iterating over products -/

section

variable {D T : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D T] [AddCommGroup T] [Module ℝ T] [RepsCart D T]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B]

theorem fourierCoeffZ_prod {f : A × D → B} (hf : LiftsOn f unitZ.set) (z : A × D) :
    fourierCoeffZ f z =
      fourierCoeffZ (fun x => fourierCoeffZ (fun y => f (x, y)) z.2) z.1 := by
  simp only [fourierCoeffZ_apply]
  rw [unitZ_prod ((lifts_wave _).csmul hf)]
  simp only [waveZ_prod, Prod.fst_neg, Prod.snd_neg, mul_smul, integralZ_csmul]

theorem fourierCoeffZ_prod' {f : A × D → B} (hf : LiftsOn f unitZ.set) (z : A × D) :
    fourierCoeffZ f z =
      fourierCoeffZ (fun y => fourierCoeffZ (fun x => f (x, y)) z.1) z.2 := by
  have hl := (lifts_wave (-z)).csmul hf
  simp only [fourierCoeffZ_apply]
  rw [unitZ_prod hl, integralZ_swap_finite]
  · simp only [waveZ_prod, Prod.fst_neg, Prod.snd_neg, mul_comm _ (waveZ (-z.2) _),
      mul_smul, integralZ_csmul]
  · rw [← unitZ_set_prod]
    exact hl

theorem synthZ_prod {f : A × D → B} (hf : LiftsOn f gridZ.set) (hc : GridSupportZ f)
    (z : A × D) :
    synthZ f z = synthZ (fun x => synthZ (fun y => f (x, y)) z.2) z.1 := by
  simp only [synthZ_apply]
  rw [gridZ_prod (synth_integrable hf hc z)]
  simp only [waveZ_prod, mul_smul, integralZ_csmul]

theorem synthZ_prod' {f : A × D → B} (hf : LiftsOn f gridZ.set) (hc : GridSupportZ f)
    (z : A × D) :
    synthZ f z = synthZ (fun y => synthZ (fun x => f (x, y)) z.1) z.2 := by
  have hi := synth_integrable hf hc z
  simp only [synthZ_apply]
  rw [gridZ_prod hi, integralZ_swap]
  · simp only [waveZ_prod, mul_comm _ (waveZ _ z.2), mul_smul, integralZ_csmul]
  · rw [← gridZ_set_prod]
    exact hi.lifts
  · rw [← gridZ_set_prod]
    exact hi.support

theorem vol_set :
    (volumeZ : MeasureZ (A × D)).set = volumeZ.set ×ˢ volumeZ.set :=
  Set.univ_prod_univ.symm

theorem fourierZ_prod {f : A × D → B} (hf : Lifts f) (hc : BoundSupportZ f) (z : A × D) :
    fourierZ f z = fourierZ (fun x => fourierZ (fun y => f (x, y)) z.2) z.1 := by
  simp only [fourierZ_apply]
  rw [volumeZ_prod (mod_integrable hf hc (lifts_char z))]
  simp only [fourierScale_prod, pairZ_prod, neg_add, KC.phase_add, mul_smul, integralZ_csmul,
    smul_comm (KC.phase _) (fourierScale D), integralZ_smul]

theorem fourierZ_prod' {f : A × D → B} (hf : Lifts f) (hc : BoundSupportZ f) (z : A × D) :
    fourierZ f z = fourierZ (fun y => fourierZ (fun x => f (x, y)) z.1) z.2 := by
  have hi := mod_integrable hf hc (lifts_char z)
  simp only [fourierZ_apply]
  rw [volumeZ_prod hi, integralZ_swap]
  · rw [fourierScale_prod, mul_comm]
    simp only [pairZ_prod, neg_add_rev, KC.phase_add, mul_smul, integralZ_csmul,
      smul_comm (KC.phase _) (fourierScale A), integralZ_smul]
  · rw [← vol_set]
    exact hi.lifts
  · rw [← vol_set]
    exact hi.support

theorem partial_integrable {f : A × D → B} (hf : Lifts f) (hc : BoundSupportZ f)
    (k : D) :
    IntegrableZ (fun x => fourierZ (fun y => f (x, y)) k) volumeZ := by
  have hi := mod_integrable hf hc (.post (.snd .id) (lifts_char k))
  simp only [fourierZ_apply]
  refine IntegrableZ.const_smul (integrableZ_integralZ ?_ ?_) _
  · rw [← vol_set]
    exact hi.lifts
  · rw [← vol_set]
    exact hi.support

end

/-! ## Products

For `F (x,y) = L (f (x+y)) (g y)`, after transforming the `y` variable
at `k` the value at `x = 0` is the transform of the product. The transform
of `F` itself is `L (f̂ l) (ĝ (k-l))`. This yields the convolution formula
by inversion in `x`; in particular, we need not assume bounded spectrum
for either input.
-/

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B]
variable {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
  [Module KC C] [IsScalarTower K KC C]
variable {D U : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D U] [AddCommGroup U] [Module ℝ U] [RepsCart D U]
include U

section
variable [Module KC D] [IsScalarTower K KC D]

theorem fourierCoeffZ_bilin (L : B →ₗ[KC] C →ₗ[KC] D) {f : A → B} {g : A → C}
    (hf : Lifts f) (hp : PeriodicZ f) (hg : Lifts g) (_ : PeriodicZ g)
    {k : A} (_ : CartInt k)
    (hc : GridSupportZ (fun l => L (fourierCoeffZ f l) (fourierCoeffZ g (k - l)))) :
    fourierCoeffZ (fun x => L (f x) (g x)) k =
      ∫ᶻ l, L (fourierCoeffZ f l) (fourierCoeffZ g (k - l)) ∂gridZ := by
  let F (p : A × A) := L (f (p.1 + p.2)) (g p.2)
  let h (x) := fourierCoeffZ (fun y => F (x, y)) k
  have hF : Lifts F := .bilinear_c
    (.post (.add (.fst .id) (.snd .id)) hf) (.post (.snd .id) hg) L
  have hl : Lifts h :=
    liftsOn_fourierCoeffZ (hF.mono (Set.subset_univ _)) (.const _)
  have hq : PeriodicZ h := by
    intro x z hz
    dsimp only [h, F]
    simp_rw [add_right_comm x z, hp _ z hz]
  have e (l) (hi : CartInt l) :
      fourierCoeffZ h l = L (fourierCoeffZ f l) (fourierCoeffZ g (k - l)) := by
    have hFu := hF.mono (Set.subset_univ unitZ.set)
    refine (fourierCoeffZ_prod hFu (l, k)).symm.trans ((fourierCoeffZ_prod' hFu (l, k)).trans ?_)
    dsimp only
    rw [← fourierCoeffZ_modulate, map_fourierCoeffZ]
    congr 1
    funext y
    rw [map_smul]
    refine (map_fourierCoeffZ (L.flip (g y)) (fun x => f (x + y)) l).symm.trans ?_
    rw [fourierCoeffZ_translate hf hp y hi, map_smul]
    rfl
  have hs : GridSupportZ (fourierCoeffZ h) :=
    hc.imp fun _ h1 l hi hn => h1 l hi (by dsimp only; rwa [← e l hi])
  calc
    _ = h 0 := by simp only [h, F, zero_add]
    _ = ∫ᶻ l, fourierCoeffZ h l ∂gridZ :=
      (congrFun (synthZ_fourierCoeffZ hl hq hs) 0).symm.trans (synthZ_zero_index _)
    _ = _ := integralZ_congr' e

theorem fourierZ_bilin (L : B →ₗ[KC] C →ₗ[KC] D) {f : A → B} {g : A → C}
    (hf : Lifts f) (hp : BoundSupportZ f) (hg : Lifts g) (hq : BoundSupportZ g)
    (k : A) (hc : BoundSupportZ (fun l => L (fourierZ f l) (fourierZ g (k - l)))) :
    fourierZ (fun x => L (f x) (g x)) k =
      fourierScale A • ∫ᶻ l, L (fourierZ f l) (fourierZ g (k - l)) := by
  let F (p : A × A) := L (f (p.1 + p.2)) (g p.2)
  let h (x) := fourierZ (fun y => F (x, y)) k
  have hF : Lifts F := .bilinear_c
    (.post (.add (.fst .id) (.snd .id)) hf) (.post (.snd .id) hg) L
  have hs : BoundSupportZ F := by
    obtain ⟨p, hp'⟩ := hp
    obtain ⟨q, hq'⟩ := hq
    refine ⟨min p q, ?_⟩
    rintro ⟨x, y⟩ hn
    change L (f (x + y)) (g y) ≠ 0 at hn
    have hy := (hq' y (fun e => hn (by rw [e, map_zero]))).mono (min_le_right p q)
    have hxy := (hp' (x + y) (fun e => hn (by simp [e]))).mono (min_le_left p q)
    exact ⟨by simpa only [add_sub_cancel_right] using hxy.sub hy, hy⟩
  have ⟨hl, hb⟩ := integrableZ_volumeZ.mp (partial_integrable hF hs k)
  have e (l) :
      fourierZ h l = L (fourierZ f l) (fourierZ g (k - l)) := by
    refine (fourierZ_prod hF hs (l, k)).symm.trans ((fourierZ_prod' hF hs (l, k)).trans ?_)
    dsimp only
    rw [← fourierZ_modulate, map_fourierZ]
    congr 1
    funext y
    rw [map_smul]
    refine (map_fourierZ (L.flip (g y)) (fun x => f (x + y)) l).symm.trans ?_
    rw [fourierZ_translate hf hp y l, map_smul]
    rfl
  have hs' : BoundSupportZ (fourierZ h) := by
    rw [funext e]
    exact hc
  calc
    _ = h 0 := by simp only [h, F, zero_add]
    _ = fourierInvZ (fourierZ h) 0 := (congrFun (fourierInvZ_fourierZ hl hb hs') 0).symm
    _ = _ := by rw [fourierInvZ, neg_zero, fourierZ_zero_index, funext e]

end

/-! ## Parseval -/

theorem move_weight (L : B →ₗ[K] C →ₗ[K] D)
    (h : ∀ y z, L (KC.I • y) (KC.I • z) = L y z) (a : KC) (y : B) (z : C) :
    L (a • y) z = L y (conj a • z) := by
  have hi : L (KC.I • y) z = L y ((-KC.I) • z) := by
    rw [← h y, ← mul_smul, mul_neg, KC.I_mul_I, neg_neg, one_smul]
  have by' (r : K) (y : B) : KC.ofK r • y = r • y := algebraMap_smul KC _ _
  have bz (r : K) (z : C) : KC.ofK r • z = r • z := algebraMap_smul KC _ _
  rw [← KC.re_add_im a, map_add (conj : KC →+* KC), map_mul, KC.conj_ofK, KC.conj_ofK,
    KC.conj_I]
  simp only [add_smul, mul_smul, by', bz, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hi]

theorem duality {μ ν : MeasureZ A} [μ.Local] [ν.Local]
    (L : B →ₗ[K] C →ₗ[K] D)
    (h : ∀ y z, L (KC.I • y) (KC.I • z) = L y z)
    (α : K) (w : A → A → KC)
    (hw : Lifts (fun p : A × A => w p.2 p.1))
    {f F : A → B} {g G : A → C}
    (hF : IntegrableZ F ν) (hg : IntegrableZ g μ)
    (hf : ∀ x, f x = α • ∫ᶻ k, w k x • F k ∂ν)
    (hG : ∀ k, G k = α • ∫ᶻ x, conj (w k x) • g x ∂μ) :
    ∫ᶻ x, L (f x) (g x) ∂μ = ∫ᶻ k, L (F k) (G k) ∂ν := by
  calc
    _ = α • ∫ᶻ x, (∫ᶻ k, L (w k x • F k) (g x) ∂ν) ∂μ := by
      rw [← integralZ_smul]
      refine integralZ_congr fun x _ => ?_
      rw [hf]
      change L.flip (g x) _ = _
      rw [map_smul, map_integralZ]
      rfl
    _ = _ := by
      rw [integralZ_swap]
      · simp only [move_weight L h, hG, map_smul, map_integralZ, integralZ_smul]
      · exact .bilinear (.csmul (hw.mono (Set.subset_univ _))
          (hF.lifts.comp (.snd .id) (fun _ h => h.2)))
          (hg.lifts.comp (.fst .id) (fun _ h => h.1)) L
      · obtain ⟨_, hs, hs', h1⟩ := hg.support
        obtain ⟨_, ht, ht', h2⟩ := hF.support
        refine ⟨_, hs.prod ht, Set.prod_mono hs' ht', ?_⟩
        rintro ⟨x, k⟩ hx hn
        change L (w k x • F k) (g x) ≠ 0 at hn
        exact ⟨h1 x hx.1 (fun e => hn (by simp [e])), h2 k hx.2 (fun e => hn (by simp [e]))⟩

theorem parseval_fourierCoeffZ (L : B →ₗ[K] C →ₗ[K] D)
    (h : ∀ y z, L (KC.I • y) (KC.I • z) = L y z)
    {f : A → B} {g : A → C} (hf : Lifts f) (hp : PeriodicZ f)
    (hg : Lifts g) (_ : PeriodicZ g) (hc : GridSupportZ (fourierCoeffZ f)) :
    ∫ᶻ x, L (f x) (g x) ∂unitZ = ∫ᶻ k, L (fourierCoeffZ f k) (fourierCoeffZ g k) ∂gridZ := by
  refine duality L h 1 waveZ (.wave (.pairZ (.snd .id) (.fst .id)))
    (integrableZ_gridZ.mpr ⟨(lifts_fourierCoeffZ hf).mono (Set.subset_univ _), hc⟩)
    (hg.integrableZ _) (fun x => ?_) (fun k => ?_)
  · rw [one_smul, ← synthZ_apply, synthZ_fourierCoeffZ hf hp hc]
  · simp only [fourierCoeffZ_apply, conj_waveZ, one_smul]

theorem parseval_fourierZ (L : B →ₗ[K] C →ₗ[K] D)
    (h : ∀ y z, L (KC.I • y) (KC.I • z) = L y z)
    {f : A → B} {g : A → C} (hf : Lifts f) (hp : BoundSupportZ f)
    (hg : Lifts g) (hq : BoundSupportZ g) (hc : BoundSupportZ (fourierZ f)) :
    ∫ᶻ x, L (f x) (g x) = ∫ᶻ ξ, L (fourierZ f ξ) (fourierZ g ξ) := by
  refine duality L h (fourierScale A) (fun k x => KC.phase (pairZ x k))
    (.phase (.pairZ (.fst .id) (.snd .id)))
    ((lifts_fourierZ hf hp).integrable_volumeZ hc)
    (hg.integrable_volumeZ hq) (fun x => ?_) (fun k => ?_)
  · rw [← fourierInvZ_apply, fourierInvZ_fourierZ hf hp hc]
  · simp only [fourierZ_apply, KC.conj_phase, pairZ_comm k]

end FFTProof
end

public theorem makeFourierTheory [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] :
    FourierTheory where
  lifts_fourierCoeffZ := @FFTProof.lifts_fourierCoeffZ _ _ _ _
  liftsOn_fourierCoeffZ := @FFTProof.liftsOn_fourierCoeffZ _ _ _ _
  price_fourierCoeffZ := @FFTProof.price_fourierCoeffZ _ _ _ _
  fourierCoeffZ_translate := @FFTProof.fourierCoeffZ_translate _ _ _ _
  fourierCoeffZ_reflect := @FFTProof.fourierCoeffZ_reflect _ _ _ _
  unitZ_waveZ := @FFTProof.unitZ_waveZ _ _ _ _
  lifts_synthZ := @FFTProof.lifts_synthZ _ _ _ _
  liftsOn_synthZ := @FFTProof.liftsOn_synthZ _ _ _ _
  price_synthZ := @FFTProof.price_synthZ _ _ _ _
  synthZ_translate := @FFTProof.synthZ_translate _ _ _ _
  synthZ_reflect := @FFTProof.synthZ_reflect _ _ _ _
  fourierCoeffZ_synthZ := @FFTProof.fourierCoeffZ_synthZ _ _ _ _
  arc_iff_fourierCoeffZ := @FFTProof.arc_iff_fourierCoeffZ _ _ _ _
  fourierCoeffZ_inj := @FFTProof.fourierCoeffZ_inj _ _ _ _
  arc_line_iff_fourierCoeffZ := @FFTProof.arc_line_iff_fourierCoeffZ _ _ _ _
  synthZ_fourierCoeffZ := @FFTProof.synthZ_fourierCoeffZ _ _ _ _
  hol_iff_fourierCoeffZ := @FFTProof.hol_iff_fourierCoeffZ _ _ _ _
  fourierCoeffZ_of_hasDifZ := @FFTProof.fourierCoeffZ_of_hasDifZ _ _ _ _
  hasDifZ_synthZ := @FFTProof.hasDifZ_synthZ _ _ _ _
  lifts_fourierZ := @FFTProof.lifts_fourierZ _ _ _ _
  liftsOn_fourierZ := @FFTProof.liftsOn_fourierZ _ _ _ _
  price_fourierZ := @FFTProof.price_fourierZ _ _ _ _
  fourierZ_translate := @FFTProof.fourierZ_translate _ _ _ _
  fourierZ_dilate := @FFTProof.fourierZ_dilate _ _ _ _
  lifts_periodizeZ := @FFTProof.lifts_periodizeZ _ _ _ _
  periodicZ_periodizeZ := @FFTProof.periodicZ_periodizeZ _ _ _ _
  fourierCoeffZ_periodizeZ := @FFTProof.fourierCoeffZ_periodizeZ _ _ _ _
  arc_iff_fourierZ := @FFTProof.arc_iff_fourierZ _ _ _ _
  fourierZ_inj := @FFTProof.fourierZ_inj _ _ _ _
  fourierInvZ_fourierZ := @FFTProof.fourierInvZ_fourierZ _ _ _ _
  arc_line_iff_fourierZ := @FFTProof.arc_line_iff_fourierZ _ _ _ _
  hol_iff_fourierZ := @FFTProof.hol_iff_fourierZ _ _ _ _
  arc_line_fourierZ_iff := @FFTProof.arc_line_fourierZ_iff _ _ _ _
  hol_fourierZ_iff := @FFTProof.hol_fourierZ_iff _ _ _ _
  fourierZ_of_hasDifZ := @FFTProof.fourierZ_of_hasDifZ _ _ _ _
  hasDifZ_fourierZ := @FFTProof.hasDifZ_fourierZ _ _ _ _
  fourierCoeffZ_bilin := @FFTProof.fourierCoeffZ_bilin _ _ _ _
  fourierZ_bilin := @FFTProof.fourierZ_bilin _ _ _ _
  parseval_fourierCoeffZ := @FFTProof.parseval_fourierCoeffZ _ _ _ _
  parseval_fourierZ := @FFTProof.parseval_fourierZ _ _ _ _
  fourierCoeffZ_prod := @FFTProof.fourierCoeffZ_prod _ _ _ _
  fourierCoeffZ_prod' := @FFTProof.fourierCoeffZ_prod' _ _ _ _
  synthZ_prod := @FFTProof.synthZ_prod _ _ _ _
  synthZ_prod' := @FFTProof.synthZ_prod' _ _ _ _
  fourierZ_prod := @FFTProof.fourierZ_prod _ _ _ _
  fourierZ_prod' := @FFTProof.fourierZ_prod' _ _ _ _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.makeFourierTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
