module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MomentVec.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The moment target

Reflecting proof (ADS, angular synthesis).
We implement the targets by angular spectral multipliers. The symbols
invert the temporal averages of the through kernel at frequencies 0 and 2,
on the nonconstant even modes. A third multiplier, just half the Laplace
eigenvalue in absolute value, controls the impact potential.

* `steady`, `beat`, `curv`: the symbols; `prescription`: the
  target before dividing by the normalization.
* `short_unique`: testing in the temporal frequency window suffices.
* `C_steady`, `C_beat`: the two exceptional coefficients.
* `plan_sound`: provider for `MomentLaw`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Wish.Power

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc KS2 Set

/-! ## Symbols -/

section
variable [Zoom]

def Band (l : K) : Prop := IntK (l / 2) ∧ 0 < l

def n (l : K) := l * (l + 1)
def b (l : K) := (l - 1) * (l + 2)
def e (l : K) := legendre l 0 ^ 2

-- The maxima here only simplify liftability on unused frequencies.

def steady (l : K) : K :=
  n l * b l / max 1 (b l + 2 * e l)
def beat (l : K) : K :=
  (b l)^2 * (l+1)^2 / max 1 (4 * e l * (l+1)^2)
def curv (l : K) : K := n l / 2

/-- A polynomial bound suffices. -/
structure Symbol (a : K → K) : Prop where
  lifts : LiftsOn a labels
  price {l} : Price (-2) l → Price (-20) (a l)

variable {l : K}

theorem Band.labels (h : Band l) : l ∈ labels :=
  ⟨h.2.le, by simpa only [add_halves] using h.1.add h.1⟩

theorem Band.ge (h : Band l) : 2 ≤ l := by
  have g : (0 : K) + 1 ≤ l / 2 := IntK.zero.add_one_le h.1 (half_pos h.2)
  karith [g]

theorem Band.n_pos (h : Band l) : 0 < n l := mul_pos h.2 (add_pos h.2 zero_lt_one)

theorem Band.b_ge (h : Band l) : 1 ≤ b l :=
  one_le_mul_of_one_le_of_one_le (by karith [h.ge]) (by karith [h.ge])

theorem Band.b_pos (h : Band l) : 0 < b l := zero_lt_one.trans_le h.b_ge

theorem Band.steady_eq (h : Band l) : steady l * (b l + 2 * e l) = n l * b l := by
  have hp : 1 ≤ b l + 2 * e l :=
    h.b_ge.trans (le_add_of_nonneg_right (mul_nonneg zero_le_two (sq_nonneg _)))
  rw [steady, max_eq_right hp]
  exact div_mul_cancel₀ _ (zero_lt_one.trans_le hp).ne'

theorem Band.beat_eq [Peter] (h : Band l) : beat l * (4 * e l) = (b l)^2 := by
  have hl : 0 < l+1 := add_pos h.2 zero_lt_one
  have he : 1 ≤ e l * (l+1)^2 := by
    rw [e, ← sq_abs, ← mul_pow]
    exact one_le_pow₀ ((div_le_iff₀ hl).mp (Peter.legendre_lower h.labels h.1))
  have hp : 1 ≤ 4 * e l * (l+1)^2 := by
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) he
  apply mul_right_cancel₀ (pow_ne_zero 2 hl.ne')
  rw [beat, max_eq_right hp, mul_assoc]
  exact div_mul_cancel₀ _ (zero_lt_one.trans_le hp).ne'

private theorem price_up (h : Price (-2) l) : Price (-2) (l+1) := h.add (Price.one.mono (by norm_num))

private theorem price_n (h : Price (-2) l) : Price (-4) (n l) :=
  (h.mul (price_up h)).mono (by norm_num)

private theorem price_b (h : Price (-2) l) : Price (-4) (b l) :=
  ((h.sub (Price.one.mono (by norm_num))).mul
    (h.add ((Price.ofNat 2).mono (by norm_num)))).mono (by norm_num)

private theorem lifts_up : LiftsOn (fun l => l+1) labels := .add .id (.const _)
private theorem lifts_n : LiftsOn n labels := .mul .id lifts_up
private theorem lifts_b : LiftsOn b labels :=
  .mul (.sub .id (.const _)) (.add .id (.const _))

private theorem lifts_e [Peter] : LiftsOn e labels :=
  (Peter.liftsOn_legendre.comp (.pair .id (.const 0))
    (fun _ hx => ⟨hx.2, neg_nonpos.mpr zero_le_one, zero_le_one⟩)).pow _

private theorem low (x : K) : Low 0 (max 1 x) :=
  (ExactPrice.one (A := K)).low.of_abs_le (by
    rw [abs_one]
    exact (le_max_left _ x).trans (le_abs_self _))

theorem steady_ok [Peter] : Symbol steady where
  lifts := (lifts_n.mul lifts_b).div (.max (.const _) (lifts_b.add (.mul (.const _) lifts_e)))
    (fun _ _ => (low _).ne_zero)
  price h := (((price_n h).mul (price_b h)).div (low _)).mono (by norm_num)

theorem beat_ok [Peter] : Symbol beat where
  lifts := ((lifts_b.pow 2).mul (lifts_up.pow 2)).div
    (.max (.const _) (.mul (.mul (.const _) lifts_e) (lifts_up.pow 2)))
    (fun _ _ => (low _).ne_zero)
  price h := ((((price_b h).pow 2).mul ((price_up h).pow 2)).div (low _)).mono (by norm_num)

theorem curv_ok : Symbol curv where
  lifts := lifts_n.div (.const _) (fun _ _ => two_ne_zero)
  price h := ((price_n h).div (show Low 0 (2:K) from by
    simpa using low 2)).mono (by norm_num)

end

/-! ## Spectrum of even data -/

section
variable [Zoom] [Peter] {r : ℝ} {f : KS2 → K}

theorem project_const (x : K) (l : K) :
    project l (fun _ => x) = if l = 0 then fun _ : KS2 => x else 0 :=
  (Peter.forTarget K).project_of_deg ((Peter.forTarget K).deg_zero.mpr ⟨x,rfl⟩) l

theorem project_of_zero (l : K) : project l (0 : KS2 → K) = 0 := by
  rw [show (0 : KS2 → K) = fun _ => 0 from rfl, project_const]
  exact ite_self _

private theorem mean (hf : Lifts f) (h0 : project 0 f = 0) :
    integralZ kProb2 f = 0 := by
  simpa [project_const, h0] using Peter.adjoint (.const 1) hf 0

theorem project_integral [KAreaRender] [GenericTheory]
    {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] {g : A → KS2 → K}
    (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ univ))
    (l : K) (x : KS2) :
    project l (fun y => ∫ᶻ a, g a y ∂μ) x = ∫ᶻ a, project l (g a) x ∂μ := by
  simp only [project, smul_eq_mul, ← integralZ_const_mul]
  refine integralZ_swap_finite ?_
  exact (((Peter.kernel_deg l x).1).comp (.fst .id) (fun _ _ => trivial)).mul
    (hg.comp (.pair (.snd .id) (.fst .id)) (fun _ hx => ⟨hx.2,trivial⟩))

variable [Through] [ThroughTheory]

/-- We will frequently only need to test in Band. -/
theorem off_band (hf : EvenZ0 r f) {l} (h : ¬ Band l) : project l f = 0 := by
  have hs := hf.reg.smoothZ
  have hg : SmoothZ (Through.poisson f) univ :=
    (Through.smooth_poisson.good 0).smooth hs
  have e : lap (Through.poisson f) = f := by
    funext x; rw [Through.lap_poisson hf.toEvenZ, hf.mean_zero, sub_zero]
  have hl := (Peter.forTarget K).project_eigen hg l
  unfold Band at h
  rw [e, Through.poisson_project hs, Through.poissonSymbol, ite_eq_right h,
    zero_smul, smul_zero] at hl
  exact hl

theorem ext_band {g : KS2 → K} (hf : EvenZ0 r f) (hg : EvenZ0 r g)
    (he : ∀ l, Band l → project l f = project l g) : f = g := by
  refine sub_eq_zero.mp ((Peter.forTarget K).complete (hf.lifts.sub hg.lifts) (fun l _ => ?_))
  by_cases h : Band l
  · rw [(Peter.forTarget K).project_sub hf.lifts hg.lifts, he l h, sub_self]
  · exact off_band (hf.sub hg) h

private theorem even_project (hf : EvenZ0 r f) (l : K) (x : KS2) :
    project l f (-x) = project l f x := by
  by_cases h : Band l
  · rw [(Peter.forTarget K).parity ((Peter.forTarget K).project_deg hf.lifts l)]
    have e := K.cos_int_mul_two_pi h.1
    rw [show (l/2)*(2*K.pi) = K.pi*l by ring] at e
    rw [e, one_smul]
  · rw [off_band hf h]
    rfl

end

/-! ## Multipliers -/

section
variable [Zoom] [Peter] {r p : ℝ} {f : KS2 → K} {a : K → K}

theorem window (hr : 0 ≤ r) (hf : EvenZ0 r f) : Window r a f :=
  fun l hl h => Or.inr <| (((Peter.forTarget K).regular_iff hr).mp hf.reg).2 l hl h

theorem coeff (ha : Symbol a) (hr : 0 ≤ r) (hf : EvenZ0 r f) (l : K) :
    project l (multiplier a f) = a l • project l f :=
  (Peter.forTarget K).project_multiplier ha.lifts hf.lifts (window hr hf) l

theorem Symbol.regular [Through] [ThroughTheory]
    (ha : Symbol a) (hr : 0 ≤ r) (hf : EvenZ0 r f) :
    EvenZ0 r (multiplier a f) := by
  have hr' := (Peter.forTarget K).regular_multiplier hr ha.lifts hf.lifts (window hr hf)
  have he : EvenZ r (multiplier a f) :=
    ⟨fun x => integralZ_congr
      (fun l _ => congrArg (a l • ·) (even_project hf l x)), hr'⟩
  refine ⟨he, mean he.lifts ?_⟩
  rw [coeff ha hr hf, off_band hf (fun h => (lt_irrefl _ h.2)), smul_zero]

theorem axial (a : K → K) (hf : Lifts f) (h : KS2.Axial f) :
    KS2.Axial (multiplier a f) := by
  intro θ x
  refine integralZ_congr (fun l _ => congrArg (a l • ·) ?_)
  have hl := (Peter.forTarget K).project_rotate hf l (KS3.az θ)
  rw [show f ∘ rotate (KS3.az θ) = f from funext (h θ)] at hl
  exact congrFun hl.symm x

theorem Symbol.bound (ha : Symbol a) (hr : 0 ≤ r) (hu : r ≤ 2)
    (hf : EvenZ0 r f) (hp : Price p f) : Price (p - 24) (multiplier a f) :=
  ((Peter.forTarget K).price_multiplier hr ha.lifts hf.lifts (window hr hf)
    (fun _ _ hl => ha.price (hl.mono (neg_le_neg hu))) hp).mono (by karith [hu])

theorem Symbol.arc (ha : Symbol a) (hr : 0 ≤ r) {z : K → KS2 → K}
    (hz : ∀ t ∈ delta, EvenZ0 r (z t)) (hc : Arc z) :
    Arc (fun t => multiplier a (z t)) :=
  (Peter.forTarget K).arc_multiplier hc (fun _ _ => .const _)
    (fun _ _ => ha.lifts) (fun _ ht => (hz _ ht).lifts)
    (fun _ ht => window hr (hz _ ht))

end

open MomentVec MomentVec.Tests

/-! ## Placing the symbols -/

section
variable [Zoom]

def place (k : K) (x : KS2 → K) : MomentVec :=
  fun j => if j = k then x else 0

variable {k : K} {r p : ℝ} {x : KS2 → K}

theorem place_ok (hk : Allowed k) (hx : EvenZ0 r x) : OK r (place k x) where
  supp j hj := ite_eq_right (fun he : j = k => hj (he.symm ▸ hk))
  evenZ j := by
    unfold place
    split
    · exact hx
    · exact .zero
  lifts := by
    simp only [place, ite_apply, Pi.zero_apply]
    exact (LiftsOn.int_eq (.fst .id) (.const _) (fun _ hz => hz)
      (fun _ _ => hk.1)).if_then_else (.post (.snd .id) hx.lifts) (.const 0)

theorem place_price (k : K) (hx : Price p x) : Price p (place k x) := by
  intro j
  unfold place
  split
  · exact hx
  · exact Price.zero

theorem place_axial (k : K) (hx : KS2.Axial x) : Axial (place k x) := by
  intro j
  unfold place
  split
  · exact hx
  · exact KS2.Axial.zero

theorem place_arc (k : K) {z : K → KS2 → K} (hz : Arc z) :
    Arc (fun t => place k (z t)) := by
  intro j
  simp only [place]
  split
  · exact hz
  · exact Arc.const _

def prescription (W g h : KS2 → K) : MomentVec :=
  place 0 (multiplier steady W) + place (-1) (multiplier beat g) +
    place (cap+1) (multiplier curv h - (2:K) • g)

variable (W g h : KS2 → K)

theorem prescription_cos (hk : 0 ≤ k) (hc : k ≤ cap) :
    prescription W g h k = if k = 0 then multiplier steady W else 0 := by
  have h1 : k ≠ -1 := Ne.symm ((neg_lt_zero.mpr zero_lt_one).trans_le hk).ne
  simp only [prescription, Pi.add_apply, place, ite_eq_right (c_ne hc), ite_eq_right h1, add_zero]

theorem prescription_sin (hk : 0 < k) :
    prescription W g h (-k) = if k = 1 then multiplier beat g else 0 := by
  have hc : -k ≤ cap := (neg_nonpos.mpr hk.le).trans cap_pos.le
  simp only [prescription, Pi.add_apply, place, ite_eq_right (neg_ne_zero.mpr hk.ne'),
    neg_inj, ite_eq_right (c_ne hc), zero_add, add_zero]

theorem prescription_cot :
    prescription W g h (cap+1) = multiplier curv h - (2:K) • g := by
  have h1 : -1 ≤ cap := (neg_nonpos.mpr zero_le_one).trans cap_pos.le
  simp only [prescription, Pi.add_apply, place, ite_eq_right (c_ne h1).symm,
    ite_eq_right (c_ne cap_pos.le).symm, ite_true, zero_add]

end

private theorem tier_nonneg {r} (hr : Tier r) : 0 ≤ r := by karith [hr.1]

variable [Request] [Design] [Block] [Loom]

def targetMap (W g h : KS2 → K) : MomentVec :=
  Loom.N⁻¹ • prescription W g h

variable {r p : ℝ} {W g h : KS2 → K}

theorem unscale (k : K) :
    Loom.N • targetMap W g h k = prescription W g h k :=
  smul_inv_smul₀ Loom.N_pos.ne' _

variable [Peter]

theorem target_ok [Through] [ThroughTheory] (hr : Tier r) (hw : Input r p W g h) :
    OK r (targetMap W g h) :=
  let h0 := tier_nonneg hr
  OK.smul (.add (.add
    (place_ok allowed_zero (steady_ok.regular h0 hw.W_mem))
    (place_ok allowed_sine (beat_ok.regular h0 hw.g_mem)))
    (place_ok allowed_cot ((curv_ok.regular h0 hw.h_mem).sub (hw.g_mem.smul _)))) _

theorem target_price (hr : Tier r) (hw : Input r p W g h) :
    Price (p + Jj - c 10) (targetMap W g h) := by
  have h0 := tier_nonneg hr
  have hu : r ≤ 2 := by karith [hr.2]
  have hp : Price (p - 24) (prescription W g h) :=
    .add (.add
      (place_price _ (steady_ok.bound h0 hu hw.W_mem hw.price.1))
      (place_price _ (beat_ok.bound h0 hu hw.g_mem hw.price.2.1)))
      (place_price _ ((curv_ok.bound h0 hu hw.h_mem hw.price.2.2).sub
        (((Price.ofNat (A := K) 2).smul hw.price.2.1).mono (by karith))))
  exact (Loom.N_price.inv.price.smul hp).mono (by price [])

theorem target_axial (h0 : Input r p W g h) (hw : KS2.Axial W)
    (hg : KS2.Axial g) (hh : KS2.Axial h) : Axial (targetMap W g h) :=
  Axial.smul (.add (.add
    (place_axial _ (axial _ h0.W_mem.lifts hw))
    (place_axial _ (axial _ h0.g_mem.lifts hg)))
    (place_axial _ ((axial _ h0.h_mem.lifts hh).sub (hg.smul (2:K))))) _

theorem target_arc {W g h : K → KS2 → K}
    (hr : Tier r) (hx : ∀ t ∈ delta, Input r p (W t) (g t) (h t))
    (hw : Arc W) (hg : Arc g) (hh : Arc h) :
    Arc (fun t => targetMap (W t) (g t) (h t)) :=
  let h0 := tier_nonneg hr
  have ww := place_arc 0 (steady_ok.arc h0 (fun _ ht => (hx _ ht).W_mem) hw)
  have gg := place_arc (-1) (beat_ok.arc h0 (fun _ ht => (hx _ ht).g_mem) hg)
  have hh' := curv_ok.arc h0 (fun _ ht => (hx _ ht).h_mem) hh
  have last : Arc (fun t => multiplier curv (h t) - (2:K) • g t) :=
    fun x => (hh' x).sub (.smul (.const _) (hg x))
  fun k x => Arc.smul (.const _) (((ww k x).add (gg k x)).add
    (place_arc (cap+1) last k x))

end

section
open ZoomCalc KS2 Set MomentVec MomentVec.Tests

/-! ## Temporal analysis

We test period-π fields with sine and cosine of even frequency.
We keep 2π averages, convenient for Legendre calculations too.
-/

section
variable [Zoom]

def C (k : K) (f : K → K) : K :=
  ∫ᶻ t, K.cos (2*k*t) * f t ∂circleZ

def S (k : K) (f : K → K) : K :=
  ∫ᶻ t, K.sin (2*k*t) * f t ∂circleZ

def repeats (f : K → K) : Prop :=
  ∀ t, ∀ n : K, IntK n → f (t+n*K.pi) = f t

structure Short (f : K → K) : Prop where
  reg : RegularZ 2 f univ
  rep : repeats f

private def half (f : K → K) (t : K) : KC := f (K.pi*t)

variable {f g : K → K}

private theorem lifts_full (h : RegularZ 2 f univ) : Lifts f :=
  h.lifts.mono (subset_kThick ..)

private theorem half_lifts (h : Short f) : Lifts (half f) :=
  ((LiftsOn.mul (.const _) .id).post (lifts_full h.reg)).ofK

private theorem half_periodic (h : Short f) : PeriodicZ (half f) := by
  intro x z hz
  rw [half, half, mul_add, mul_comm K.pi z, h.rep _ _ (cartInt_k.mp hz)]

private theorem half_tail [FourierTheory] (h : Short f) {k} (hk : CartInt k) (ha : cap < |k|) :
    fourierCoeffZ (half f) k = 0 := by
  by_contra he
  have r (x) : Hol (half f) (disc 2 x) := by
    intro z a b
    apply Arc.ofK
    refine h.reg.hol (K.pi*x) trivial (.mul (.const _) a) (fun t ht => ?_)
    change High 2 (K.pi * z t - K.pi * x)
    simpa only [mul_sub, zero_add] using Price.pi_const.mul_high (show High 2 (z t - x) from b ht)
  have p := (hol_iff_fourierCoeffZ (half_lifts h) (half_periodic h)).mp r k hk he
  have v := (p.high (by norm_num : (-3:ℝ) < -2)).abs_lt cap_price.low
  rw [abs_of_pos cap_pos] at v
  exact ha.not_ge v.le

variable [IntegrationTheory]

private theorem half_circle {w : K → KC}
    (h : Lifts w) (p : ∀ x, w (x+K.pi) = w x) :
    integralZ circleZ w = ∫ᶻ t, w (K.pi*t) ∂unitZ := by
  have d := boxZ_translate (a := 0) (b := K.pi) (t := K.pi) (h.restrict _)
  simp only [p, zero_add, ← two_mul] at d
  rw [circleZ_eq_boxZ, ← boxZ_add_k (b := K.pi) (h.restrict _), ← d,
    boxZ_eq_unitZ (h.restrict _), Cart.content_k, sub_zero, ← add_smul, ← two_mul,
    inv_smul_smul₀ (mul_ne_zero two_ne_zero K.pi_ne_zero)]
  refine integralZ_congr (fun t _ => congrArg w ?_)
  have e : Cart.boxMap 0 K.pi t = 0 + (K.pi - 0)*t :=
    Cart.coord_boxMap 0 K.pi t ()
  rw [e, zero_add, sub_zero]

private theorem half_coeff (h : Short f) {k} (hk : IntK k) :
    (fourierCoeffZ (half f) k).re = C k f ∧
      (fourierCoeffZ (half f) k).im = -S k f := by
  let w := fun t => KC.phase (-(2*k*t)) * KC.ofK (f t)
  have hw : Lifts w := ((LiftsOn.mul (.const _) .id).neg.phase).mul (lifts_full h.reg).ofK
  have p (x) : w (x+K.pi) = w x := by
    dsimp only [w]
    rw [show f (x+K.pi) = f x by simpa using h.rep x 1 .one,
      show -(2*k*(x+K.pi)) = -(2*k*x) + -k*(2*K.pi) by ring, KC.phase_add,
      KC.phase_int_mul_two_pi hk.neg, mul_one]
  have e : fourierCoeffZ (half f) k = integralZ circleZ w := by
    rw [half_circle hw p, fourierCoeffZ_apply]
    refine integralZ_congr (fun x _ => ?_)
    simp only [waveZ, KC.wave, pairZ_k, smul_eq_mul, half, w]
    rw [show 2*K.pi*(-k*x) = -(2*k*(K.pi*x)) by ring]
  rw [e]
  constructor
  · rw [← KC.reₗ_apply, map_integralZ]
    simp [w, C, KC.mul_re, KC.phase_re]
  · rw [← KC.imₗ_apply, map_integralZ]
    simp [w, S, KC.mul_im, KC.phase_im, integralZ_neg]

/-- Uniqueness from sine/cosine tests. -/
theorem short_unique [FourierTheory] (hf : Short f) (hg : Short g)
    (hc : ∀ k, IntK k → 0 ≤ k → k ≤ cap → C k f = C k g)
    (hs : ∀ k, IntK k → 0 < k → k ≤ cap → S k f = S k g) : f = g := by
  suffices e : half f = half g by
    funext x
    apply KC.ofK_injective
    simpa only [half, mul_div_cancel₀ _ K.pi_ne_zero] using congrFun e (x / K.pi)
  refine fourierCoeffZ_inj (half_lifts hf) (half_periodic hf)
    (half_lifts hg) (half_periodic hg) (fun k hk => ?_)
  rcases lt_or_ge cap |k| with ha | ha
  · rw [half_tail hf hk ha, half_tail hg hk ha]
  have ik := cartInt_k.mp hk
  apply KC.ext
  · rw [(half_coeff hf ik).1, (half_coeff hg ik).1]
    rcases le_total 0 k with h|h
    · exact hc k ik h ((le_abs_self k).trans ha)
    simpa [C] using hc (-k) ik.neg (neg_nonneg.mpr h) ((neg_le_abs k).trans ha)
  · rw [(half_coeff hf ik).2, (half_coeff hg ik).2, neg_inj]
    rcases lt_trichotomy 0 k with h|h|h
    · exact hs k ik h ((le_abs_self k).trans ha)
    · subst k; simp [S]
    · simpa [S, integralZ_neg] using hs (-k) ik.neg (neg_pos.mpr h) ((neg_le_abs k).trans ha)

end

section
variable [Zoom] {k : K}

private theorem twice (hk : IntK k) : IntK (2*k) := two_mul k ▸ hk.add hk

variable [IntegrationTheory] {f : K → K}

private theorem odd_avg (hp : PeriodicAngle f) (hf : Lifts f)
    (ho : ∀ t, f (-t) = -f t) : integralZ circleZ f = 0 := by
  have h := circleZ_neg hp hf
  simp only [ho, integralZ_neg] at h
  exact eq_zero_of_neg_eq h

private theorem cosine (hk : IntK k) :
    (∫ᶻ t, K.cos (2*k*t) ∂circleZ) = if k = 0 then 1 else 0 := by
  split
  · subst k; simp [circleZ_const]
  · rename_i h
    have e := circleZ_translate (K.pi / (2*k)) (PeriodicAngle.cos.comp_mul (twice hk))
      ((LiftsOn.mul (.const _) .id).cos)
    simp only [mul_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h),
      K.cos_add_pi, integralZ_neg] at e
    exact eq_zero_of_neg_eq e

private theorem sine (hk : IntK k) :
    (∫ᶻ t, K.sin (2*k*t) ∂circleZ) = 0 :=
  odd_avg (PeriodicAngle.sin.comp_mul (twice hk))
    ((LiftsOn.mul (.const _) .id).sin) (by simp)

private theorem S_even (hp : PeriodicAngle f) (hf : Lifts f)
    (he : ∀ t, f (-t) = f t) (hk : IntK k) : S k f = 0 :=
  odd_avg ((PeriodicAngle.sin.comp_mul (twice hk)).mul hp)
    ((LiftsOn.mul (.const _) .id).sin.mul hf) (by simp [he])

/-- Fourier shift formula for even kernels. -/
theorem shift_even (hp : PeriodicAngle f) (hf : Lifts f)
    (he : ∀ t, f (-t) = f t) (hk : IntK k) (q : K) :
    C k (fun t => f (t-q)) = C k f * K.cos (2*k*q) ∧
    S k (fun t => f (t-q)) = C k f * K.sin (2*k*q) := by
  have h := S_even hp hf he hk
  have a : PeriodicAngle (fun t => f (t-q)) := by
    simpa only [sub_eq_add_neg] using hp.translate (-q)
  have b : Lifts (fun t => f (t-q)) := (LiftsOn.id.sub (.const _)).post hf
  unfold S at h
  constructor
  · unfold C
    rw [← circleZ_translate q ((PeriodicAngle.cos.comp_mul (twice hk)).mul a)
        ((LiftsOn.mul (.const _) .id).cos.mul b)]
    have e (t : K) :
        K.cos (2*k*(t+q)) * f (t+q-q) =
          K.cos (2*k*t)*f t*K.cos (2*k*q) - K.sin (2*k*t)*f t*K.sin (2*k*q) := by
      rw [add_sub_cancel_right, mul_add, K.cos_add]
      ring
    simp only [e, integralZ_sub, integralZ_mul_const, h, zero_mul, sub_zero]
  · unfold S C
    rw [← circleZ_translate q ((PeriodicAngle.sin.comp_mul (twice hk)).mul a)
        ((LiftsOn.mul (.const _) .id).sin.mul b)]
    have e (t : K) :
        K.sin (2*k*(t+q)) * f (t+q-q) =
          K.cos (2*k*t)*f t*K.sin (2*k*q) + K.sin (2*k*t)*f t*K.cos (2*k*q) := by
      rw [add_sub_cancel_right, mul_add, K.sin_add]
      ring
    simp only [e, integralZ_add, integralZ_mul_const, h, zero_mul, add_zero]

theorem C_command (hk : IntK k) (x y : K) :
    C k (fun t => x + K.sin (2*t)*y) = if k = 0 then x else 0 := by
  have h := S_even (PeriodicAngle.cos.comp_mul (twice hk))
    ((LiftsOn.mul (.const _) .id).cos) (by simp) IntK.one
  unfold S at h
  simp only [mul_one] at h
  unfold C
  have e (t : K) :
      K.cos (2*k*t) * (x + K.sin (2*t)*y) =
      K.cos (2*k*t)*x + K.sin (2*t)*K.cos (2*k*t)*y := by ring
  simp only [e, integralZ_add, integralZ_mul_const, cosine hk, h]
  split <;> simp

theorem S_command (hk : IntK k) (hs : 0 < k) (x y : K) :
    S k (fun t => x + K.sin (2*t)*y) = if k = 1 then y / 2 else 0 := by
  have e (t : K) :
      K.sin (2*k*t) * (x + K.sin (2*t)*y) =
        K.sin (2*k*t)*x +
        (K.cos (2*(k-1)*t) - K.cos (2*(k+1)*t)) * (y/2) := by
    rw [show 2*(k-1)*t = 2*k*t - 2*t by ring,
      show 2*(k+1)*t = 2*k*t + 2*t by ring,
      K.cos_add, K.cos_sub]
    ring
  simp only [S, e, integralZ_add, integralZ_mul_const, integralZ_sub, sine hk,
    cosine (hk.sub .one), cosine (hk.add .one), sub_eq_zero,
    ite_eq_right (add_pos hs zero_lt_one).ne']
  split <;> simp

end

/-! ## Two coefficients of the through kernel

The mean of P(cos t) is P(0)^2, by equatorial averaging.
For the second cosine test use two applications of the three-term
recurrence. We only need these coefficients of the kernel, not the
general series.
-/

section
variable [Zoom] [Peter] {l : K}

private theorem meanP (l : K) :
    (∫ᶻ t, legendre l t.cos ∂circleZ) = e l := by
  rw [circleZ_eq_boxZ, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact Peter.legendre_circle _

private def moment (l : K) := ∫ᶻ t, t.cos * legendre l t.cos ∂circleZ

private theorem moment_rec (h : l ∈ labels) :
    (2*l+1)*moment l = (l+1)*e (l+1) + l*e (l-1) := by
  rw [moment, ← meanP, ← meanP, ← integralZ_const_mul, ← integralZ_const_mul,
    ← integralZ_const_mul, ← integralZ_add]
  refine integralZ_congr (fun t _ => ?_)
  rw [Peter.legendre_rec h (K.abs_cos_le_one _), sub_add_cancel]

private theorem origin_rec (h : l ∈ labels) :
    (l+1)^2 * e (l+1) = l^2 * e (l-1) := by
  rw [e,e, ← mul_pow, ← mul_pow,
    Peter.legendre_rec h (by rw [abs_zero]; exact zero_le_one),
    zero_mul, mul_zero, zero_sub, neg_sq]

private theorem moment_hi (h : Band l) :
    (l+2)*moment (l+1) = (l+1)*e l := by
  have hs : l+1 ∈ labels := ⟨(add_pos h.2 zero_lt_one).le, h.labels.2.add .one⟩
  have a := moment_rec hs
  have b := origin_rec hs
  rw [add_sub_cancel_right] at a b
  apply mul_left_cancel₀ (show 2*l+3 ≠ 0 by karith [h.ge])
  linear_combination (l+2)*a + b

private theorem moment_lo (h : Band l) :
    (l-1)*moment (l-1) = l*e l := by
  have hs : l-1 ∈ labels := ⟨by karith [h.ge], h.labels.2.sub .one⟩
  have a := moment_rec hs
  have b := origin_rec hs
  rw [sub_add_cancel] at a b
  apply mul_left_cancel₀ (show 2*l-1 ≠ 0 by karith [h.ge])
  linear_combination (l-1)*a - b

private theorem second (h : Band l) :
    b l * (∫ᶻ t, K.cos (2*t) * legendre l t.cos ∂circleZ) = n l * e l := by
  have a :
      (2*l+1) * ((∫ᶻ t, K.cos (2*t) * legendre l t.cos ∂circleZ) + e l) =
        2*(l+1)*moment (l+1) + 2*l*moment (l-1) := by
    unfold moment
    rw [← meanP, ← integralZ_add, ← integralZ_const_mul, ← integralZ_const_mul,
      ← integralZ_const_mul, ← integralZ_add]
    refine integralZ_congr (fun t _ => ?_)
    have c : K.cos (2*t) = 2*t.cos^2 - 1 := by
      rw [K.cos_two_mul, ← K.sin_sq_add_cos_sq t]; ring
    rw [c]
    linear_combination -2 * K.cos t * Peter.legendre_rec h.labels (K.abs_cos_le_one t)
  apply mul_left_cancel₀ (show 2*l+1 ≠ 0 by karith [h.ge])
  unfold b n
  linear_combination
    (l-1)*(l+2)*a + 2*(l+1)*(l-1)*moment_hi h + 2*l*(l+2)*moment_lo h

end

section
variable [Zoom] {l : K}

def ker (l t : K) := Through.valSymbol t l

theorem ker_formula (h : Band l) (t : K) :
    ker l t = 1 / n l + 2 * legendre l t.cos / (n l * b l) := by
  unfold Band at h
  rw [ker, Through.valSymbol, ite_eq_left h, n, b,
    show (l-1)*l*(l+1)*(l+2) = l*(l+1)*((l-1)*(l+2)) by ring]

private theorem ker_mul (h : Band l) (t : K) :
    (n l * b l) * ker l t = b l + 2 * legendre l t.cos := by
  rw [ker_formula h, mul_add, mul_div_cancel₀ _ (mul_pos h.n_pos h.b_pos).ne',
    mul_comm (n l), mul_assoc, mul_div_cancel₀ _ h.n_pos.ne', mul_one]

variable [Peter]

theorem C_steady (h : Band l) :
    C 0 (ker l) * steady l = 1 := by
  have a : (n l * b l) * C 0 (ker l) = b l + 2 * e l := by
    simp only [C, mul_zero, zero_mul, K.cos_zero, one_mul]
    rw [← integralZ_const_mul]
    simp only [ker_mul h, integralZ_add, integralZ_const_mul, circleZ_const, meanP]
  apply mul_left_cancel₀ (mul_pos h.n_pos h.b_pos).ne'
  rw [← mul_assoc, a, mul_comm _ (steady l), h.steady_eq, mul_one]

theorem C_beat [IntegrationTheory] (h : Band l) :
    C 1 (ker l) * beat l = 1 / 2 := by
  have d : (n l * b l) * C 1 (ker l) =
      2 * (∫ᶻ t, K.cos (2*t) * legendre l t.cos ∂circleZ) := by
    rw [C, ← integralZ_const_mul]
    have a (t : K) :
        (n l * b l) * (K.cos (2*1*t) * ker l t) =
        K.cos (2*1*t) * b l + 2 * (K.cos (2*t) * legendre l t.cos) := by
      rw [mul_left_comm, ker_mul h, mul_one, mul_add, mul_left_comm _ 2]
    simp only [a, integralZ_add, integralZ_mul_const, integralZ_const_mul,
      cosine IntK.one, ite_eq_right one_ne_zero, zero_mul, zero_add]
  have g : (b l)^2 * C 1 (ker l) = 2 * e l := by
    apply mul_left_cancel₀ h.n_pos.ne'
    linear_combination (b l)*d + 2*second h
  apply mul_left_cancel₀ (pow_ne_zero 2 h.b_pos.ne')
  linear_combination (beat l)*g + h.beat_eq/2

end

end

open ZoomCalc KS2 Set MomentVec MomentVec.Tests

/-! ## Synthesis, on one angular degree -/

section
variable [Zoom]

private theorem command_short [ElemTheory] (x y : K) :
    Short (fun t => x + K.sin (2*t)*y) where
  reg := by
    simp only [K.sin_two_mul]
    apply RegularZ.weaken (r := 0) _ (by norm_num)
    exact .add (.const _) (.mul (.mul (.mul (.const _) regularZ_sin) regularZ_cos) (.const _))
  rep := by
    intro t m hm
    dsimp only
    rw [show 2*(t+m*K.pi) = 2*t+m*(2*K.pi) by ring, K.sin_add_int_mul_two_pi _ hm]

variable {l : K}

private theorem ker_short [Peter] (h : Band l) (hl : Price (-2) l) : Short (ker l) where
  reg := by
    rw [funext (ker_formula h)]
    simp only [div_eq_mul_inv]
    exact .add (.const _) (.mul (.mul (.const _) (Peter.regular_cos (by norm_num) hl))
      (.const _))
  rep := by
    intro t m hm
    rw [ker_formula h, ker_formula h, K.cos_add, K.sin_int_mul_pi hm,
      mul_zero, sub_zero]
    rcases abs_eq (zero_le_one' K) |>.mp
        (K.abs_cos_of_sin_zero (K.sin_int_mul_pi hm)) with a | a
    · rw [a, mul_one]
    · have b := K.cos_int_mul_two_pi h.1
      rw [show (l/2)*(2*K.pi) = K.pi*l by ring] at b
      rw [a, mul_neg_one, Peter.legendre_neg _ _ (K.abs_cos_le_one _), b, one_mul]

private theorem ker_even (h : Band l) (t : K) : ker l (-t) = ker l t := by
  rw [ker_formula h, ker_formula h, K.cos_neg]

private theorem periodic {f : K → K} (h : Short f) : PeriodicAngle f := by
  intro t m hm
  rw [show 2*K.pi*m = (2*m)*K.pi by ring]
  exact h.rep t _ (twice hm)

private theorem translate {f : K → K} {r : ℝ} (hf : RegularZ r f univ) (s : K) :
    RegularZ r (fun t => f (t-s)) univ := by
  refine hf.comp (.sub .id' (.const s)) (fun _ _ => trivial)
    (fun t _ t' ht => ?_)
  change High r (t' - s - (t - s))
  rw [sub_sub_sub_cancel_right]
  exact ht

variable {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite]
  [IntegrationTheory] [GenericTheory] {q z : A → K} {f : K → K}

private def send (μ : MeasureZ A) (q z : A → K) (f : K → K) (t : K) :=
  ∫ᶻ i, f (t - q i) * z i ∂μ

private theorem send_short (hf : Short f) (hq : Lifts q) (hz : Lifts z) :
    Short (send μ q z f) where
  reg :=
    regularZ_integralZ_finite
      (.mul (.post (.sub (.fst .id) (.post (.snd .id) hq)) (lifts_full hf.reg)) (.post (.snd .id) hz))
      (fun t _ i _ => ((translate hf.reg (q i)).mul (.const (z i))).hol t trivial)
  rep := by
    intro t m hm
    refine integralZ_congr (fun i _ => ?_)
    rw [add_sub_right_comm, hf.rep _ _ hm]

private theorem test_send (hf : Short f) (hq : Lifts q) (hz : Lifts z)
    {w : K → K} (hw : Lifts w) {c : K}
    (he : ∀ x, (∫ᶻ t, w t * f (t-x) ∂circleZ) = c * w x) :
    (∫ᶻ t, w t * send μ q z f t ∂circleZ) =
      c * (∫ᶻ i, w (q i) * z i ∂μ) := by
  unfold send
  simp only [← integralZ_const_mul]
  rw [integralZ_swap_finite]
  · refine integralZ_congr (fun i _ => ?_)
    simp only [← mul_assoc]
    rw [integralZ_mul_const, he]
  · exact .mul (.post (.fst .id) hw)
      (.mul (.post (.sub (.fst .id) (.post (.snd .id) hq)) (lifts_full hf.reg))
        (.post (.snd .id) hz))

variable [Peter]

private theorem scalar [FourierTheory] [ElemTheory] (hq : Lifts q) (hz : Lifts z)
    (h : Band l) (hl : Price (-2) l)
    (x y : K)
    (hc : ∀ k, IntK k → 0 ≤ k → k ≤ cap →
      (∫ᶻ i, K.cos (2*k*q i) * z i ∂μ) = if k = 0 then steady l * x else 0)
    (hs : ∀ k, IntK k → 0 < k → k ≤ cap →
      (∫ᶻ i, K.sin (2*k*q i) * z i ∂μ) = if k = 1 then beat l * y else 0)
    (t : K) :
    (∫ᶻ i, ker l (t - q i) * z i ∂μ) = x + K.sin (2*t)*y := by
  have hf := ker_short h hl
  refine congrFun (short_unique (send_short (μ := μ) hf hq hz) (command_short x y) ?_ ?_) t
  · intro k hk hk0 hk1
    have d := shift_even (periodic hf) (lifts_full hf.reg) (ker_even h) hk
    rw [C_command hk]
    refine (test_send hf hq hz (w := fun t => K.cos (2*k*t))
      ((LiftsOn.mul (.const _) .id).cos) (fun x => (d x).1)).trans ?_
    rw [hc k hk hk0 hk1]
    split
    · subst k; rw [← mul_assoc, C_steady h, one_mul]
    · rw [mul_zero]
  · intro k hk hk0 hk1
    have d := shift_even (periodic hf) (lifts_full hf.reg) (ker_even h) hk
    rw [S_command hk hk0]
    refine (test_send hf hq hz (w := fun t => K.sin (2*k*t))
      ((LiftsOn.mul (.const _) .id).sin) (fun x => (d x).2)).trans ?_
    rw [hs k hk hk0 hk1]
    split
    · subst k; rw [← mul_assoc, C_beat h, one_div_mul_eq_div]
    · rw [mul_zero]

end

/-! ## Identification of the through field -/

variable [Request] [Design] [Block] [Loom]

omit [Request] [Design] [Block] [Loom] in
private theorem tier_two {r} (hr : Tier r) : r ≤ 2 := by karith [hr.2]

section
variable [Peter] {r p p' : ℝ} {q : Site → K} {ρ : Site → KS2 → K}
  {W g h : KS2 → K} {l : K}

private theorem ray_proj (hr : Rays r p ρ) (hl : Band l) (i : Site) :
    project l (ray ρ i) = project l (ρ i) := by
  have a := (Peter.forTarget K).project_sub (hr.evenZ i).lifts
    (.const (integralZ kProb2 (ρ i))) l
  rw [project_const, ite_eq_right hl.2.ne', sub_zero] at a
  exact a

private theorem proj_lifts (hr : Rays r p ρ) (hl : Band l) (x : KS2) :
    Lifts (fun i => project l (ρ i) x) := by
  have a := (Peter.forTarget K).liftsOn_project_param (s := univ) (f := ρ) (hr.lifts.restrict _)
  have b := a.comp (U := univ) (.pair .id (.const (l,x))) (fun _ _ => ⟨trivial, hl.labels.2, trivial⟩)
  exact b

omit [Loom] in
private theorem proj_high {y : KS2 → K} (ht : Tier r) (hy : EvenZ r y) (hl : Band l)
    (hh : ¬ Price (-2) l) : project l y = 0 :=
  (((Peter.forTarget K).regular_iff (tier_nonneg ht)).mp hy.reg).2 l hl.labels
    (fun hp => hh (hp.mono (neg_le_neg (tier_two ht))))

variable [SiteTheory] [GenericTheory] [KAreaRender]

private theorem test_proj (hr : Rays r p ρ) (hq : Dial q) (hl : Band l)
    (k : K) (hk : sample q ρ k = targetMap W g h k)
    (x : KS2) :
    (∫ᶻ i, weight k (q i) * project l (ρ i) x ∂siteZ) =
      project l (prescription W g h k) x := by
  have he := from_sample q ρ k
  rw [hk, unscale] at he
  have a : Lifts (fun z : Site × KS2 => weight k (q z.1) * ray ρ z.1 z.2) :=
    .mul ((lifts_weight hq k).comp (.fst .id) fun _ _ => trivial) (ray_lifts hr)
  rw [← he, project_integral (a.restrict _) l x]
  refine integralZ_congr (fun i _ => ?_)
  have b := (Peter.forTarget K).project_smul (ray_even hr i).lifts l (weight k (q i))
  rw [ray_proj hr hl] at b
  exact congrFun b.symm x

omit [Loom] [Peter] [SiteTheory] [GenericTheory] [KAreaRender] in
private theorem of_trig {m n : MomentVec} (hm : trig m = trig n)
    {k} (hk : k ≤ cap) : m k = n k := by
  simpa only [trig, ite_eq_right (c_ne hk)] using congrFun hm k

variable [IntegrationTheory] [FourierTheory] [ElemTheory]

private theorem scalar_field (ht : Tier r) (hr : Rays r p ρ) (hq : Dial q)
    (hw : Input r p' W g h) (hm : trig (sample q ρ) = trig (targetMap W g h))
    (hl : Band l) (t : K) (x : KS2) :
    (∫ᶻ i, ker l (t - q i) * project l (ρ i) x ∂siteZ) =
      project l W x + K.sin (2*t) * project l g x := by
  by_cases hh : Price (-2) l
  · refine scalar hq.lifts (proj_lifts hr hl x) hl hh _ _ ?_ ?_ t
    · intro k hk hk0 hk1
      have a := test_proj hr hq hl k (of_trig hm hk1) x
      rw [prescription_cos W g h hk0 hk1] at a
      simp only [weight_cos hk hk0 hk1] at a
      rw [a]
      split
      · rw [coeff steady_ok (tier_nonneg ht) hw.W_mem]; rfl
      · rw [project_of_zero]; rfl
    · intro k hk hk0 hk1
      have a := test_proj hr hq hl (-k)
        (of_trig hm ((neg_nonpos.mpr hk0.le).trans cap_pos.le)) x
      rw [prescription_sin W g h hk0] at a
      simp only [weight_sin hk hk0 hk1] at a
      rw [a]
      split
      · rw [coeff beat_ok (tier_nonneg ht) hw.g_mem]; rfl
      · rw [project_of_zero]; rfl
  · simp only [fun i => proj_high ht (hr.evenZ i) hl hh,
      proj_high ht hw.W_mem.toEvenZ hl hh, proj_high ht hw.g_mem.toEvenZ hl hh,
      Pi.zero_apply, mul_zero, integralZ_zero, add_zero]

omit [Peter] [SiteTheory] [GenericTheory] [KAreaRender]
  [IntegrationTheory] [FourierTheory] [ElemTheory] in
private theorem joint {M} (hm : Through.SmoothOp M)
    {A R : Type} [Reps A R] {τ : A → K} {i : A → Site} {x : A → KS2}
    (hr : Rays r p ρ) (hs : Lifts τ) (hi : Lifts i) (hx : Lifts x) :
    Lifts (fun z => M (τ z) (ρ (i z)) (x z)) := by
  have a := hm.lifts (ρ := fun z => ρ (i z)) hs (fun _ _ => (hr.evenZ _).reg)
    (hr.lifts.comp (.pair (.post (.fst .id) hi) (.snd .id)) fun _ _ => trivial)
  exact a.comp (.pair .id hx) fun _ _ => ⟨trivial,trivial⟩

variable [Through] [ThroughTheory]

private theorem value (ht : Tier r) (hr : Rays r p ρ) (hq : Dial q)
    (hw : Input r p' W g h) (hm : trig (sample q ρ) = trig (targetMap W g h))
    (t : K) :
    (fun x => ∫ᶻ i, Through.val (t - q i) (ρ i) x ∂siteZ) = W + K.sin (2*t) • g := by
  have hl : Lifts (fun z : Site × KS2 => Through.val (t - q z.1) (ρ z.1) z.2) :=
    joint Through.smooth_val hr (.sub (.const _) (.post (.fst .id) hq.lifts))
      (.fst .id) (.snd .id)
  refine ext_band
    (int_even0 (fun i _ => Through.smooth_val.evenZ0 (tier_nonneg ht) _ (hr.evenZ i).reg)
      (hl.restrict _))
    (hw.W_mem.add (hw.g_mem.smul _)) (fun l hb => ?_)
  rw [(Peter.forTarget K).project_add hw.W_mem.lifts (hw.g_mem.smul _).lifts,
    (Peter.forTarget K).project_smul hw.g_mem.lifts]
  funext x
  rw [project_integral (hl.restrict _)]
  refine Eq.trans ?_ (scalar_field ht hr hq hw hm hb t x)
  exact integralZ_congr (fun i _ =>
    congrFun (Through.val_project _ (hr.evenZ i).reg.smoothZ l) x)

private theorem time (ht : Tier r) (hr : Rays r p ρ) (hq : Dial q)
    (hw : Input r p' W g h) (hm : trig (sample q ρ) = trig (targetMap W g h))
    (t : K) (x : KS2) :
    (∫ᶻ i, Through.time (t - q i) (ρ i) x ∂siteZ) = 2 * K.cos (2*t) * g x := by
  have hl : Lifts (fun z : K × Site => z.1 - q z.2) :=
    .sub (.fst .id) (.post (.snd .id) hq.lifts)
  have a :
      HasDifZ (fun t => ∫ᶻ i, Through.val (t - q i) (ρ i) x ∂siteZ) t 1
        (∫ᶻ i, Through.time (t - q i) (ρ i) x ∂siteZ) := by
    refine hasDifZ_integralZ (μ := siteZ)
      (f := fun t i => Through.val (t-q i) (ρ i) x)
      (g := fun t i => Through.time (t-q i) (ρ i) x) .univ
      ((joint Through.smooth_val hr hl (.snd .id) (.const x)).restrict _)
      ((joint Through.smooth_time hr hl (.snd .id) (.const x)).restrict _) ?_
    intro y _ i _
    simpa only [HasDifZ, add_sub_right_comm y _ (q i)] using
      Through.val_hasDifZ (y - q i) (hr.evenZ i).reg.smoothZ x
  have e : (fun t => ∫ᶻ i, Through.val (t - q i) (ρ i) x ∂siteZ) =
      fun t => W x + K.sin (2*t)*g x :=
    funext fun t => congrFun (value ht hr hq hw hm t) x
  rw [e] at a
  apply a.uniq
  have z : HasDifZ (fun t => 2*t) t 1 2 := by
    simpa only [zero_mul, mul_one, zero_add] using
      ((HasDifZ.const (2:K)).mul (HasDifZ.id (x := t) (v := 1)))
  rw [mul_comm 2 (K.cos _)]
  simpa only [mul_zero, add_zero, zero_add] using
    (HasDifZ.const (x := t) (v := 1) (W x)).add (z.sin.mul (.const (g x)))

/-! ## Impact

Use the Poisson representation of both terms. The regular term then
requires the time derivative just computed; the pole term requires
the cotangent test.
-/

private theorem impact (ht : Tier r) (hr : Rays r p ρ) (hq : Dial q)
    (hw : Input r p' W g h) (hm : sample q ρ = targetMap W g h)
    (x : KS2) :
    (∫ᶻ i, (if i = 0 then 0 else Through.impact (-q i) (ρ i) x) ∂siteZ) = h x := by
  have h0 := tier_nonneg ht
  let T (i) := Through.time (-q i) (ρ i)
  have t_good (i) : EvenZ0 r (T i) :=
    Through.smooth_time.evenZ0 h0 _ (hr.evenZ i).reg
  have t_lifts : Lifts (Function.uncurry T) :=
    joint Through.smooth_time hr (.neg (.post (.fst .id) hq.lifts)) (.fst .id) (.snd .id)
  let d (i) := weight (cap+1) (q i)
  let f (i) := d i • ray ρ i + T i
  have hf (i) : EvenZ0 r (f i) := ((ray_even hr i).smul _).add (t_good i)
  have hl : Lifts (Function.uncurry f) :=
    .add (.mul ((lifts_weight hq _).comp (.fst .id) fun _ _ => trivial) (ray_lifts hr)) t_lifts
  have sum : (fun y => ∫ᶻ i, f i y ∂siteZ) = multiplier curv h := by
    funext y
    have a := congrFun (from_sample q ρ (cap+1)) y
    rw [hm, unscale, prescription_cot] at a
    have b := time ht hr hq hw (congrArg trig hm) 0 y
    simp only [zero_sub, mul_zero, K.cos_zero, mul_one] at b
    simp only [f, d, T, Pi.add_apply, Pi.smul_apply, smul_eq_mul, integralZ_add]
    rw [a, b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel]
  have P := Through.smooth_poisson.good 0
  have p_good {v} (hv : EvenZ r v) : EvenZ0 r (Through.poisson v) :=
    Through.smooth_poisson.evenZ0 h0 0 hv.reg
  have p_ray (i) : Through.poisson (ray ρ i) = Through.poisson (ρ i) := by
    refine ext_band (p_good (ray_even hr i).toEvenZ) (p_good (hr.evenZ i)) (fun l hb => ?_)
    rw [Through.poisson_project (ray_even hr i).reg.smoothZ,
      Through.poisson_project (hr.evenZ i).reg.smoothZ, ray_proj hr hb]
  have done : (-2:K) • Through.poisson (multiplier curv h) = h := by
    have hh := curv_ok.regular h0 hw.h_mem
    have g := p_good hh.toEvenZ
    refine ext_band (g.smul _) hw.h_mem (fun l hb => ?_)
    have e : Through.poissonSymbol l = -(n l)⁻¹ := ite_eq_left hb
    rw [(Peter.forTarget K).project_smul g.lifts,
      Through.poisson_project hh.reg.smoothZ, coeff curv_ok h0 hw.h_mem, e, curv,
      ← mul_smul, ← mul_smul]
    have a : 2 * (n l / 2) = n l := mul_div_cancel₀ _ two_ne_zero
    rw [neg_mul_neg, mul_comm 2, mul_assoc, a, inv_mul_cancel₀ hb.n_pos.ne', one_smul]
  rw [← sum] at done
  refine Eq.trans ?_ (congrFun done x)
  rw [Pi.smul_apply, P.integral siteZ (fun i _ => (hf i).reg) (hl.restrict _),
    smul_eq_mul, ← integralZ_const_mul]
  refine integralZ_congr (fun i _ => ?_)
  have e : (if i = 0 then 0 else Through.impact (-q i) (ρ i) x) =
      Through.impact (-q i) (ρ i) x := by
    split
    · subst i
      have a := congrFun (Through.reg_neg 0 (hr.evenZ 0).reg.smoothZ) x
      rw [neg_zero, Pi.neg_apply] at a
      rw [Through.impact, hq.zero, neg_zero, K.sin_zero, div_zero, mul_zero, zero_smul, zero_add]
      exact (eq_zero_of_neg_eq a.symm).symm
    · rfl
  rw [e, Through.impact, Through.reg_eq _ (hr.evenZ i).reg.smoothZ]
  dsimp only [f]
  rw [P.add ((ray_even hr i).smul _).reg.smoothZ (t_good i).reg.smoothZ,
    P.smul (ray_even hr i).reg.smoothZ, p_ray]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T, d, weight_cot, mul_add, mul_assoc]

end

/-! ## Assembly -/

@[instance_reducible]
def plan : Wish := ⟨targetMap⟩

attribute [local instance] plan

theorem plan_sound [Through] [ThroughTheory] [SiteTheory] [Peter] [KBridgeTheory]
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] :
    @MomentLaw _ _ _ _ _ plan where
  samples _ h q := ⟨sample_ok h q, sample_price h q⟩
  samples_arc _ := sample_arc
  samples_lip _ h q q' := sample_lip h q q'
  targets t w := ⟨target_ok t w, target_price t w⟩
  targets_axial _ := target_axial
  targets_arc := target_arc
  field t r q w e s x := ⟨congrFun (value t r q w e s) x, time t r q w e s x⟩
  impact := impact

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Wish.Power.plan
  SmoothBranching.ADS.Wave.Wish.Power.plan_sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Wish.Power
