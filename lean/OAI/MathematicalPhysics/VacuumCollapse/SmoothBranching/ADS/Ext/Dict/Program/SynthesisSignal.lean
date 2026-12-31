module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.SynthesisProgram
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerKeyPrice

/-!
# Signals for synthesis

* slot-aperture averaging
* allowed slope recipes

## Slot-aperture averaging

One slope lane. To wash against the badge cutoff (raised to power `n`),
charge:

* the fourth power of the one-fleck mean, for the four fast scales;
* exact integral against the envelope;
* a tiny price, for shifting slope by a slot fraction.

The proof uses the synthesis tile theorem, in particular its shift
parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Program

set_option autoImplicit false

noncomputable section
section

open Pen Solo ZoomCalc SlotAperture

variable [Zoom]

private theorem box_set : (boxZ (-3 : K) 3).set = bank := by
  rw [boxZ_set_k, Set.uIcc_of_le (by norm_num : (-3 : K) ≤ 3)]
  rfl

section
variable [IntegrationTheory] [GenericTheory]
  {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {f : K → A} {p : ℝ}

/-- Receipt error estimate from a uniform price estimate on the bank. -/
public theorem wash_price (hf : LiftsOn f bank) (h : ∀ x ∈ bank, Price p (f x)) :
    Price p (wash f) := by
  rw [← box_set] at hf h
  simpa only [wash, zero_add] using price_integralZ_finite (p := 0)
    (by rw [boxZ_mass_k]; penprice []) hf h

omit [GenericTheory] in
private theorem wash_eq (hf : Lifts f) (hs : ∀ v, f v ≠ 0 → v ∈ bank) :
    wash f = ∫ᶻ v, f v := by
  rw [← box_set] at hs
  exact (volumeZ_eq_boxZ hf (fun _ => by change (-3 : K) ≤ 3; norm_num) hs).symm

end

/-! ## Fleck and envelope -/

theorem fleck_periodic : PeriodicZ fleck := by
  intro x z hz
  have hi : IntK (x + z - x) := by simpa using hz
  rw [fleck, trust_int hi, trim_int hi]
  rfl

theorem price_fleck (x : K) : Price 0 (fleck x) := by
  simpa [fleck] using (price_trust x).mul (price_cap 0.10 0.20 (trim x))

public theorem envelope_one {x} (hx : |x| ≤ 1) : envelope x = 1 :=
  cap_eq_one (by norm_num) (hx.trans (by norm_num))

private theorem tiny {x : K} (hx : |x| ≤ 0.10) : trim x = x ∧ trust x = 1 := by
  have hc : (0.10 : K) < 1 / 2 := by norm_num
  have e : cfrac x = x := cfrac_eq
    ⟨(neg_le_neg hc.le).trans (abs_le.mp hx).1, (abs_le.mp hx).2.trans_lt hc⟩ (by simp)
  rw [trim_eq (by rw [e]; exact hx.trans (by norm_num)), e]
  exact ⟨rfl, trust_eq_one (by rw [e]; exact hx.trans (by norm_num))⟩

theorem fleck_one {x} (hx : |x| ≤ 0.10) : fleck x = 1 := by
  rw [fleck, (tiny hx).1, (tiny hx).2, one_mul]
  exact cap_eq_one (by norm_num) hx

public theorem envelope_support {x} (hx : envelope x ≠ 0) : |x| ≤ 2 :=
  ((lt_of_cap hx (by norm_num)).le).trans (by norm_num)

theorem envelope_wide [ElemTheory] : UniformZ 0 envelope :=
  uniform_cap (by norm_num; penprice [])

variable [ElemTheory] [ArcTheory]

theorem fleck_wide : UniformZ 0 fleck := by
  have hc : UniformZ 0 (cap 0.10 0.20) := uniform_cap (by norm_num; penprice [])
  exact ⟨uniform_trust.lifts.mul (hc.lifts.comp uniform_trim.lifts (Set.mapsTo_univ ..)),
    fun x => (uniform_trust.hol x).mul ((hc.hol (trim x)).comp (uniform_trim.hol x)
      ((uniform_trim.hol x).mapsTo_disc fun _ _ => price_trim _))⟩

section Unit
variable [IntegrationTheory] [GenericTheory]

omit [ElemTheory] [ArcTheory] in
private theorem unit {f : K → K} (hf : Lifts f)
    (one : ∀ x, |x| ≤ 0.10 → f x = 1) (nonneg : ∀ x, 0 ≤ f x)
    (price : ∀ x, Price 0 (f x))
    {a b : K} (ha : a ≤ 0) (hb : 0.10 ≤ b) (length : Price 0 (b - a)) :
    0 < integralZ (boxZ a b) f ∧ ExactPrice 0 (integralZ (boxZ a b) f) := by
  have add (s t v : K) :
      integralZ (boxZ s t) f + integralZ (boxZ t v) f = integralZ (boxZ s v) f :=
    boxZ_add_k (hf.restrict _)
  have nn {s t} (h : s ≤ t) : 0 ≤ integralZ (boxZ s t) f := by
    simpa only [integralZ_const, smul_zero] using
      integralZ_mono_finite (μ := boxZ s t) (by rw [boxZ_mass_k]; exact sub_nonneg.mpr h)
        (.const 0) (hf.restrict _) (fun x _ => nonneg x)
  have e : integralZ (boxZ (0 : K) 0.10) f = 0.10 := by
    rw [integralZ_congr (g := fun _ => 1), integralZ_const, boxZ_mass_k, sub_zero,
      smul_eq_mul, mul_one]
    intro x hx
    rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hx
    exact one x ((abs_of_nonneg hx.1).trans_le hx.2)
  have low : 0.10 ≤ integralZ (boxZ a b) f := by
    rw [← add a 0 b, ← add 0 0.10 b, e]
    exact le_add_of_nonneg_of_le (nn ha) (le_add_of_nonneg_right (nn hb))
  refine ⟨lt_of_lt_of_le (by norm_num) low, ?_, ?_⟩
  · simpa only [zero_add] using price_integralZ_finite (μ := boxZ a b)
      (p := 0) (by rwa [boxZ_mass_k]) (hf.restrict _) (fun x _ => price x)
  · exact Low.of_abs_le (a := 0.10) (by penprice [])
      (((abs_of_nonneg (by norm_num)).trans_le low).trans (le_abs_self _))

public theorem mass_unit (n : ℕ) : 0 < fleckMass n ∧ ExactPrice 0 (fleckMass n) := by
  obtain ⟨h, e⟩ := unit (fleck_wide.lifts.pow n)
    (fun x hx => by rw [fleck_one hx, one_pow])
    (fun x => pow_nonneg (mul_nonneg (trust_mem _).1 (cap_mem ..).1) _)
    (fun x => by simpa using (price_fleck x).pow n)
    (le_refl _) (by norm_num : (0.10 : K) ≤ 1) (by rw [sub_zero]; exact Price.one)
  exact ⟨pow_pos h _, by simpa only [mul_zero] using! e.pow 4⟩

public theorem beacon_unit : 0 < beacon ∧ ExactPrice 0 beacon := by
  rw [beacon, ← wash_eq (envelope_wide.lifts.pow 2)]
  · obtain ⟨h, e⟩ := unit (envelope_wide.lifts.pow 2)
      (fun x hx => by rw [envelope_one (hx.trans (by norm_num)), one_pow])
      (fun x => sq_nonneg _)
      (fun x => by simpa [envelope] using (price_cap 1.5 1.9 x).pow 2)
      (by norm_num : (-3 : K) ≤ 0) (by norm_num : (0.10 : K) ≤ 3) (by penprice [])
    exact ⟨mul_pos (mass_unit 2).1 h, by simpa only [zero_add, wash] using (mass_unit 2).2.mul e⟩
  · intro x hx
    exact abs_le.mp ((envelope_support (fun e => hx (by rw [e]; simp))).trans (by norm_num))

end Unit

/-! ## Averaging layer by layer

Start with the slowest layer and accumulate factors.
-/

section Wrap

variable (n : ℕ)

private def cloud (x : K) : KC := ↑(fleck x ^ n)

private def wrap (ω c : K) (h : K → KC) (v : K) : KC :=
  cloud n (c + ω * v) * h v

private theorem cloud_wide : UniformZ 0 (cloud n) :=
  ⟨(fleck_wide.lifts.pow n).ofK,
    fun x => ((fleck_wide.hol x).pow n).linear (Algebra.linearMap K KC)⟩

omit [ElemTheory] [ArcTheory] in
private theorem cloud_periodic : PeriodicZ (cloud n) := by
  intro x z hz
  unfold cloud
  rw [fleck_periodic x z hz]

private def avg : KC := ∫ᶻ x, cloud n x ∂unitZ

omit [ElemTheory] [ArcTheory] in
private theorem avg_four : avg n ^ 4 = ↑(fleckMass n) := by
  have e : ((∫ᶻ x, fleck x ^ n ∂unitZ : K) : KC) = avg n :=
    map_integralZ _ _ (Algebra.linearMap K KC)
  rw [← e, fleckMass]
  exact (map_pow (algebraMap K KC) _ _).symm

private theorem layer [IntegrationTheory] [SynthTheory]
    {w w' : ℝ} {h : K → KC} (band : PhaseBand 0 w h)
    (hlt : w < w') {ω} (fee : ExactPrice (-w') ω) (c : K) :
    PhaseBand 0 w' (wrap n ω c h) ∧
      integralZ volumeZ (wrap n ω c h) = avg n * integralZ volumeZ h := by
  constructor
  · refine ⟨((cloud_wide n).lifts.comp ((LiftsOn.const c).add ((LiftsOn.const ω).mul .id))
      (Set.mapsTo_univ ..)).mul band.lifts,
      fun v hv => band.support v (right_ne_zero_of_mul hv),
      fun v => (((cloud_wide n).hol (c + ω * v)).comp ((Hol.const c).add ((Hol.const ω).mul .id)) ?_)
        |>.mul ((band.mono le_rfl hlt.le).hol v)⟩
    intro t ht
    change High 0 (c + ω * t - (c + ω * v))
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    simpa only [neg_add_cancel] using fee.price.mul_high ht
  · have per : PeriodicZ (fun v => cloud n (c + v)) :=
      fun x z hz => by dsimp only; rw [← add_assoc]; exact cloud_periodic n _ _ hz
    have e := SynthTheory.tile (show ¬ Price (-w) ω by penprice [fee, hlt])
      ((cloud_wide n).lifts.comp ((LiftsOn.const c).add .id) (Set.mapsTo_univ ..)) per
      (.const 0) (fun _ _ _ => rfl) band
    have u : (∫ᶻ x, cloud n (c + x) ∂unitZ) = avg n := by
      simp_rw [add_comm c]
      exact unitZ_translate c (cloud_periodic n) (cloud_wide n).lifts
    simpa only [u, add_zero] using! e

/-- Slot sampling of a slow signal. -/
private def offset (Ω : K) (x : K) : K := -(trim x / Ω)

private def sample (Ω : K) (h : K → KC) (v : K) : KC :=
  cloud n (Ω * v) * h (v + offset Ω (Ω * v))

omit [ArcTheory] in
private theorem lift_offset (Ω) : Lifts (offset Ω) :=
  by
    unfold offset
    simp_rw [div_eq_mul_inv]
    exact (uniform_trim.lifts.mul (.const _)).neg

private theorem lift_sample (Ω) {h} (hh : Lifts h) : Lifts (sample n Ω h) :=
  let a : Lifts (fun v : K => Ω * v) := (LiftsOn.const Ω).mul .id
  ((cloud_wide n).lifts.comp a (Set.mapsTo_univ ..)).mul
    (hh.comp (LiftsOn.id.add ((lift_offset Ω).comp a (Set.mapsTo_univ ..)))
      (Set.mapsTo_univ ..))

private theorem sample_eq [SynthTheory] {w} {Ω} (fee : ¬ Price (-w) Ω) {h : K → KC}
    (band : PhaseBand 0 w h) :
    integralZ volumeZ (sample n Ω h) = avg n * integralZ volumeZ h := by
  refine SynthTheory.tile fee (cloud_wide n).lifts (cloud_periodic n)
    (lift_offset Ω) ?_ band
  intro x z hz
  have hi : IntK (x + z - x) := by simpa using hz
  rw [offset, trim_int hi]; rfl

variable (Ω : K) (ω c : Fin 3 → K)

/-- Captured charge integrand. -/
private def capture (h : K → KC) :=
  sample n Ω (wrap n (ω 0) (c 0) (wrap n (ω 1) (c 1) (wrap n (ω 2) (c 2) h)))

/-- Fast product weight. -/
private def fast (v : K) : K :=
  fleck (Ω * v) * ∏ j, fleck (c j + ω j * (v + offset Ω (Ω * v)))

omit [ElemTheory] [ArcTheory] in
private theorem capture_eq (h : K → KC) (v) :
    capture n Ω ω c h v = ↑(fast Ω ω c v ^ n) * h (v + offset Ω (Ω * v)) := by
  simp only [capture, sample, wrap, cloud, fast, Fin.prod_univ_three, mul_pow,
    KC.ofK_mul, mul_assoc]

omit [ElemTheory] [ArcTheory] in
private theorem price_fast (v) : Price 0 (fast Ω ω c v) := by
  unfold fast
  simpa only [Finset.sum_const_zero, add_zero] using
    (price_fleck (Ω * v)).mul (Price.prod (s := Finset.univ)
      (fun j _ => price_fleck (c j + ω j * (v + offset Ω (Ω * v)))))

private theorem lift_fast : Lifts (fast Ω ω c) := by
  have a : Lifts (fun v : K => Ω * v) := (LiftsOn.const Ω).mul .id
  have b := LiftsOn.id.add ((lift_offset Ω).comp a (Set.mapsTo_univ ..))
  have g (j) := fleck_wide.lifts.comp
    ((LiftsOn.const (c j)).add ((LiftsOn.const (ω j)).mul b)) (Set.mapsTo_univ ..)
  unfold fast
  simp_rw [Fin.prod_univ_three]
  exact (fleck_wide.lifts.comp a (Set.mapsTo_univ ..)).mul (((g 0).mul (g 1)).mul (g 2))

omit [ElemTheory] [ArcTheory] in
private theorem price_offset {w} (e : ExactPrice (-w) Ω) (x) : Price w (offset Ω x) := by
  simpa only [offset, sub_neg_eq_add, zero_add] using ((price_trim x).div e.low).neg

private theorem exact_capture [IntegrationTheory] [SynthTheory]
    {k : Key} (slot : ExactPrice (-k.w 100000) Ω)
    (off : ∀ j, ExactPrice (-k.w (80000 - j.val * 10000)) (ω j))
    {h : K → KC} (band : PhaseBand 0 (k.w 2000) h)
    (hs : ∀ x, h x ≠ 0 → |x| ≤ 2) :
    Lifts (capture n Ω ω c h) ∧
    wash (capture n Ω ω c h) = ↑(fleckMass n) * integralZ volumeZ h := by
  obtain ⟨b2, e2⟩ := layer n band (by penfee [] : k.w 2000 < k.w 60000) (off 2) (c 2)
  obtain ⟨b1, e1⟩ := layer n b2 (by penfee [] : k.w 60000 < k.w 70000) (off 1) (c 1)
  obtain ⟨b0, e0⟩ := layer n b1 (by penfee [] : k.w 70000 < k.w 80000) (off 0) (c 0)
  have lifts : Lifts (capture n Ω ω c h) := lift_sample n Ω b0.lifts
  refine ⟨lifts, ?_⟩
  rw [wash_eq lifts]
  · rw [capture, sample_eq n (by penprice [slot]) b0, e0, e1, e2, ← avg_four]
    ring
  · intro v hv
    rw [capture_eq] at hv
    have h₁ := hs _ (right_ne_zero_of_mul hv)
    have h₂ : |offset Ω (Ω * v)| ≤ 1 := by
      simpa only [abs_one] using
        (((price_offset Ω slot (Ω * v)).high (k.pos _)).abs_lt ExactPrice.one.low).le
    refine abs_le.mp ?_
    have := abs_sub (v + offset Ω (Ω * v)) (offset Ω (Ω * v))
    rw [add_sub_cancel_right] at this
    exact this.trans ((add_le_add h₁ h₂).trans (by norm_num))

private theorem averaged [IntegrationTheory] [GenericTheory] [SynthTheory]
    {k : Key} (slot : ExactPrice (-k.w 100000) Ω)
    (off : ∀ j, ExactPrice (-k.w (80000 - j.val * 10000)) (ω j))
    {h : K → KC} (band : PhaseBand 0 (k.w 2000) h)
    (price : ∀ v, Price (-k.w 2000) (h v))
    (hs : ∀ x, h x ≠ 0 → |x| ≤ 2) :
    Price (k.w 99990)
      (wash (fun v => ↑(fast Ω ω c v ^ n) * h v)
       - ↑(fleckMass n) * integralZ volumeZ h) := by
  obtain ⟨l, e⟩ := exact_capture n Ω ω c slot off band hs
  rw [← e, wash, wash, ← integralZ_sub]
  refine wash_price (((((lift_fast Ω ω c).pow n).ofK.mul band.lifts).sub l).restrict _) ?_
  intro v _
  have hp : Price 0 (↑(fast Ω ω c v ^ n) : KC) := by
    simpa only [mul_zero] using ((price_fast Ω ω c v).pow n).ofK
  have ht : Price (k.w 100000) ((v + offset Ω (Ω * v)) - v) := by
    rw [add_sub_cancel_left]; exact price_offset Ω slot _
  have hb := (band.hol v).price_sub_disc (fun v _ => price v)
    (ht.high (by penfee [])) (by simp) ht
  rw [capture_eq, ← mul_sub]
  exact (hp.mul hb.sub_symm).mono (by penfee [])

end Wrap

/-! ## Reading the slot -/

section Plot
omit [ElemTheory] [ArcTheory]

private theorem lane {n : ℕ} (i : Fin n) {v} (hv : v ∈ bank) :
    trim (bell i v - Badge.center i) / Badge.step n = v ∧
    trust (bell i v - Badge.center i) = 1 := by
  have hn : 1 ≤ (n : K) + 1 := le_add_of_nonneg_left (by positivity)
  have hp : 0 < Badge.step n := by unfold Badge.step; positivity
  rw [bell, add_sub_cancel_left]
  have bound : |Badge.step n * v| ≤ 0.10 := by
    have step : Badge.step n ≤ 1 / 32 := one_div_le_one_div_of_le
      (by norm_num) (le_mul_of_one_le_right (by norm_num) hn)
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul step (abs_le.mpr hv) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [(tiny bound).1, mul_div_cancel_left₀ _ hp.ne']
  exact ⟨rfl, (tiny bound).2⟩

private theorem read_glow {n : ℕ} (i : Fin n) (Ω ω ωψ δ) (w : Wing K) (z l) {v}
    (hv : v ∈ bank) :
    (Badge.read i Ω ω ωψ δ w z l (bell i v)).glow =
      fast Ω ω (w.knit l) v * envelope v := by
  simp only [Badge.glow, Badge.read, (lane i hv).1, (lane i hv).2,
    one_mul, Fin.prod_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, fast, envelope,
    fleck, offset, ← sub_eq_add_neg, Finset.prod_mul_distrib]
  ac_rfl

variable {s : Staff} (p : Snap s K) (e : Bool) (i : s.Lane) (z : K) (a : DSL.Coord K)

/-- The plot reading before fine sampling. -/
public theorem plot_slope {v} (hv : v ∈ bank) :
    (p.badge e i (plot i z a v)).v = v :=
  (lane i hv).1

end Plot

variable [IntegrationTheory] [GenericTheory] [SynthTheory]

/-- Mask wash formula. `h` is the ideal receipt; `h'` includes the envelope factor. -/
public theorem pulse {s : Staff} {p : Snap s K} {k : Key} {r : Stave.Gear}
    (good : p.mill.Badged k r)
    (e : Bool) (i : s.Lane) (z : K) (a : DSL.Coord K) {n : ℕ} (hn : n ≠ 0)
    {h h' : K → KC}
    (band : PhaseBand 0 (k.w 2000) h') (price : ∀ v, Price (-k.w 2000) (h' v))
    (env : ∀ v, h' v = ↑(envelope v ^ n) * h v) :
    Price (k.w 99990)
      (wash (fun v => (↑(p.badge e i (plot i z a v)).glow : KC) ^ n * h v) -
        ↑(fleckMass n) * integralZ volumeZ h') := by
  have hs : ∀ x, h' x ≠ 0 → |x| ≤ 2 := by
    intro x hx
    exact envelope_support (fun e => hx (by simp [env, e, zero_pow hn]))
  have t := averaged n p.mill.slot p.mill.off ((p.wing e).knit a.1)
    good.slot good.off band price hs
  unfold wash at *
  rw [integralZ_congr]
  · exact t
  · intro v hv
    rw [box_set] at hv
    have eq : (p.badge e i (plot i z a v)).glow =
        fast p.mill.slot p.mill.off ((p.wing e).knit a.1) v * envelope v :=
      read_glow _ _ _ _ _ _ _ _ hv
    dsimp only
    rw [eq, KC.ofK_mul, mul_pow, env, mul_assoc, KC.ofK_pow, KC.ofK_pow]

/-- Mask wash formula for a solo wave. -/
public theorem pulse_beacon {s : Staff} {p : Snap s K} {k : Key} {r : Stave.Gear}
    (good : p.mill.Badged k r) (e i z a) :
    Price (k.w 99990)
      (wash (fun v => (p.badge e i (plot i z a v)).glow ^ 2) - beacon) := by
  have band : PhaseBand 0 0 (fun v => (↑(envelope v ^ 2) : KC)) := by
    refine ⟨(envelope_wide.lifts.pow 2).ofK, ?_,
      fun x => ((envelope_wide.hol x).pow 2).linear (Algebra.linearMap K KC)⟩
    intro v hv
    have hs : |v| ≤ 2 := envelope_support (fun e => hv (by simp [e]))
    rw [neg_zero]
    exact Price.of_abs_le (show Price 0 (2 : K) by penprice [])
      (hs.trans (le_abs_self _))
  have price (v) : Price (-k.w 2000) (↑(envelope v ^ 2) : KC) :=
    ((price_cap ..).pow 2).ofK.mono (by penfee [])
  have t := pulse good e i z a (n := 2) (h := fun _ => 1) (by decide)
    (band.mono le_rfl (k.pos _).le) price (fun _ => (mul_one _).symm)
  have map (μ) (f : K → K) : (↑(integralZ μ f) : KC) = ∫ᶻ x, (↑(f x) : KC) ∂μ :=
    map_integralZ μ f (Algebra.linearMap K KC)
  rw [← price_ofK_iff, KC.ofK_sub, wash, beacon, KC.ofK_mul, map, map]
  simpa only [wash, KC.ofK_pow, mul_one] using t

end

/-! ## Allowed recipes

We work with signals whose `dim` extension through all of a ray
is wide and lifted. We guard a little more than `Guarded` asks
for, supporting the signal on a clopen part (in disc geometry).

The scalar recipe in slope coordinates becomes a recipe on pose
signals; thus its output is supported, a predicate member, and
through the working area is readable by any ink hiring it.
-/

section
open Pen Solo Mint ZoomCalc SlotAperture

@[expose] public section

variable [Zoom] {s : Staff} {ι : Type} (u : Sleeve s ι)

def Island (r : Ray ι) (t : K) : Prop :=
  u.shade r ∧ ShadeLE 0.24 (u.canvas r t)

/-- Signal, zeroed off a slightly narrower working area. -/
structure Signal (P : View ι → Prop) (f : View ι) : Prop where
  mem : P f
  zero {r t} : ¬ Island u r t → f r t = 0

/-! ## Slope coordinates -/

def aff (r : Ray ι) (v : K) : K :=
  (u.wing r.i).warp.aff (r.l, v)

def slope (r : Ray ι) (t : K) : K :=
  (u.wing r.i).warp.slope (r.l, t)

def leg (r : Ray ι) (v : K) : K :=
  (u.wing r.i).leg (r.l, v)

def drift (r : Ray ι) (v : K) : K :=
  (u.wing r.i).warp.g (r.l, v)

def jac (r : Ray ι) (v : K) : K :=
  (u.wing r.i).warp.gSlope (r.l, v)

/-- Transform a view function to slope coordinates. -/
def send (f : View ι) (r : Ray ι) (v : K) : KC :=
  f r (aff u r v)

variable {u} {r : Ray ι} {t : K}

theorem Island.V (h : Island u r t) : u.V r t :=
  ⟨h.1, (.of_le (by norm_num) : ShadeLE (0.17 : K) 0.24).trans h.2⟩

variable {k : Key}

theorem slope_aff (hu : u.Licensed k) (r v) : slope u r (aff u r v) = v :=
  (hu.legal _).warp.slope_aff _ _

theorem aff_slope (hu : u.Licensed k) (r t) : aff u r (slope u r t) = t :=
  (hu.legal _).warp.aff_slope _ _

theorem small_of_V (hu : u.Licensed k) (ht : u.V r t) : |slope u r t| ≤ 1 :=
  abs_le.mpr ((hu.legal _).aperture.slope (hu.lit ht))

namespace Signal

variable {P : View ι → Prop} {f : View ι} (hf : Signal u P f)
include hf

theorem island (h : f r t ≠ 0) : Island u r t :=
  of_not_not fun hn => h (hf.zero hn)

theorem guard : u.Guarded f := by
  intro r t _ hc
  exact hf.zero fun hi => (hi.2.gt (.milli (by norm_num))).not_ge hc.le

theorem dim : u.dim f = f := by
  funext r t
  by_cases ht : u.V r t
  · exact ht.dim f
  · exact (Sleeve.dim_zero ht f).trans (hf.zero fun hi => ht hi.V).symm

theorem price {p} (hp : u.Paid p f) (r t) : Price p (f r t) :=
  hf.dim ▸ hp.dim r t

theorem send_support (hu : u.Licensed k) {v} (h : send u f r v ≠ 0) : |v| ≤ 1 :=
  (slope_aff hu r v) ▸ small_of_V hu (hf.island h).V

theorem mul {g} (hg : Acts P g) : Signal u P (g * f) where
  mem := hg hf.mem
  zero h := mul_eq_zero_of_right _ (hf.zero h)

variable [ArcTheory] [Stave.Theory] {d} (hu : u.Licensed k) (hw : Weaver k u P d)
include hu hw

theorem line (r) : UniformZ (k.w 2) (f r) :=
  hf.dim ▸ hu.dim_line (hw.wide hf.mem) hf.guard r

theorem dot_signal : Signal u P (dot f) where
  mem := hw.dot hf.mem
  zero {r t} h := by
    unfold dot
    rw [difZ_congr (g := fun _ => 0), difZ_const]
    filter_upwards [disc_mem_nhdsZ (k.w 2)] with x hx
    have e : High 0 (u.canvas r t - u.canvas r x) :=
      (hu.canvas_small (a := (r.l, t)) (by rw [disc_prod]; exact ⟨by simp, hx⟩)).sub_symm
    exact hf.zero (fun hi => h ⟨hi.1, hi.2.of_high_right e⟩)

end Signal

private theorem along {p q} {f : DSL.Coord K → K}
    (hf : UniformZ p f) (l : DSL.Launch K) (le : p ≤ q) :
    UniformZ q (fun v => f (l, v)) :=
  ⟨hf.lifts.comp (.pair (.const l) .id) (Set.mapsTo_univ ..),
    fun v => (hf.hol (l, v)).comp (.pair (.const l) .id) (by
      intro x hx
      rw [disc_prod]
      exact ⟨by simp, High.mono hx le⟩)⟩

variable [ArcTheory]

private theorem along_dif {p} {f : DSL.Coord K → K}
    (hf : UniformZ p f) (l : DSL.Launch K) (v : K) :
    difZ (fun x => f (l, x)) v 1 = difZ f (l, v) (0, 1) := by
  have h : HolAt f (l, v) := (hf.hol (l, v)).at_disc (by simp)
  rw [h.difZ_comp (.pair (.const l) .id), (HolAt.const l).difZ_pair .id,
    difZ_const, difZ_id]

variable [DSL.ChartTheory] [Stave.Theory] (hu : u.Licensed k)
include hu

theorem air (r) : Synth.Air (k.w 2) (leg u r) (drift u r) (jac u r) := by
  have l := hu.rich r.i
  have s := hu.shaped r.i
  have b := hu.b_le r.i
  have hL := along l.smooth.leg r.l b
  have hg := along l.smooth.warp_g r.l b
  have hj := along s.gSlope r.l b
  refine ⟨hL.lifts, hg.lifts, hj.lifts, hL.hol, hg.hol, hj.hol, fun v => ?_, fun v => ?_,
    fun v => s.richWarp.gSlope_pos _, fun v => ?_, fun v => ?_⟩
  · exact (along_dif l.smooth.leg r.l v).trans (l.dif_leg _)
  · exact along_dif l.smooth.warp_g r.l v
  · exact (s.richWarp.price_gSlope _).mono (by penfee [])
  · exact (s.richWarp.low_gSlope _).inv.mono
      (neg_le_neg ((hu.built r.i).valid.cost_le.trans b))

namespace Signal

variable {P : View ι → Prop} {d} (hw : Weaver k u P d)
include hw

theorem band {f} (hf : Signal u P f) (r) : PhaseBand 0 (k.w 3) (send u f r) := by
  have z := hf.line hu hw r
  have b := hu.b_le r.i
  have af : UniformZ (k.w 3) (aff u r) :=
    along (hu.rich r.i).smooth.warp_aff r.l (by penfee [b])
  refine ⟨z.lifts.comp af.lifts (Set.mapsTo_univ ..), ?_,
    fun v => (z.hol (aff u r v)).comp (af.hol v) ?_⟩
  · intro v hv
    rw [neg_zero]
    exact Price.one.of_abs_le ((hf.send_support hu hv).trans (le_abs_self _))
  · intro x hx
    have h : (r.l, x) ∈ disc (k.w 2 + (u.gear r.i).b) (r.l, v) := by
      rw [disc_prod]; exact ⟨by simp, High.mono hx (by penfee [b])⟩
    have m := (hu.shaped _).maps_unbend (k.pos _).le _ h
    rw [disc_prod] at m
    exact m.2

omit [DSL.ChartTheory] in
private theorem dif_send {f} (hf : Signal u P f) (r v) :
    difZ (send u f r) v 1 =
      (u.stretch r (aff u r v) : KC) * dot f r (aff u r v) := by
  have g := (hu.rich r.i).smooth.warp_aff
  have ha : HolAt (aff u r) v := ((along g r.l le_rfl).hol v).at_disc (by simp)
  have hf' : HolAt (f r) (aff u r v) :=
    ((hf.line hu hw r).hol _).at_disc mem_disc_self
  have e : difZ (aff u r) v 1 = u.stretch r (aff u r v) := by
    simp only [Sleeve.stretch, DSL.Warp.bend, aff]
    rw [(hu.legal _).warp.slope_aff]
    exact along_dif g _ _
  unfold send
  rw [hf'.difZ_comp ha, e]
  simpa only [smul_eq_mul, mul_one, KC.smul_def, dot]
    using hf'.difZ_dir_smul (u.stretch r (aff u r v)) 1

omit [DSL.ChartTheory] in
private theorem recipe {f} (hf : Signal u P f) (a : Synth.Recipe) :
    ∃ g, Signal u P g ∧
      ∀ r, a.run (jac u r) (send u f r) = send u g r := by
  have bend (r v) : u.g' r (aff u r v) = jac u r v := by
    simp only [Sleeve.g', DSL.Warp.bend, aff, (hu.legal _).warp.slope_aff]
    rfl
  induction a with
  | input => exact ⟨f, hf, fun _ => rfl⟩
  | add a b ia ib =>
    obtain ⟨g, hg, eg⟩ := ia
    obtain ⟨h, hh, eh⟩ := ib
    refine ⟨g + h, ⟨hw.add hg.mem hh.mem, ?_⟩, ?_⟩
    · intro r t ht
      rw [Pi.add_apply, Pi.add_apply, hg.zero ht, hh.zero ht, add_zero]
    · intro r
      simp only [Synth.Recipe.run, eg, eh]
      rfl
  | scale c a ia =>
    obtain ⟨g, hg, eg⟩ := ia
    refine ⟨c • g, ⟨hw.smul _ hg.mem, ?_⟩, ?_⟩
    · intro r t ht
      rw [Pi.smul_apply, Pi.smul_apply, hg.zero ht, smul_zero]
    · intro r
      simp only [Synth.Recipe.run, eg]
      rfl
  | slope a ia =>
    obtain ⟨g, hg, eg⟩ := ia
    refine ⟨_, hg.mul hw.g', ?_⟩
    intro r
    funext v
    simp only [Synth.Recipe.run, eg, ← bend r v]; rfl
  | root a ia =>
    obtain ⟨g, hg, eg⟩ := ia
    refine ⟨_, hg.mul hw.inv_sqrt, ?_⟩
    intro r
    funext v
    simp only [Synth.Recipe.run, eg, ← bend r v]; rfl
  | dif a ia =>
    obtain ⟨g, hg, eg⟩ := ia
    refine ⟨_, (hg.dot_signal hu hw).mul hw.stretch, ?_⟩
    intro r
    funext v
    simp only [Synth.Recipe.run, eg, hg.dif_send hu hw]; rfl

/-- The inverse signal in slope coordinates, with ample accuracy. -/
theorem invert [SynthTheory] {B} (hB : Setting (-k.w 1000) B)
    {f} (hf : Signal u P f) (fee : u.Paid (-k.w 300) f) :
    ∃ g, Signal u P g ∧ u.Paid (-k.w 1700) g ∧
      ∀ r t, Price (k.w 19000)
        (Synth.transform B (leg u r) (drift u r) (send u g r) (slope u r t) - f r t) := by
  obtain ⟨a, ha⟩ := SynthTheory.invert (k.pos 1000) hB.pos hB.toExactPrice (k.w 19001)
  obtain ⟨g, hg, eg⟩ := recipe hu hw hf a
  have cert (r) := ha (p := -k.w 300) (k.pos 2).le
    (by penfee []) (by penfee []) (by penfee [])
    (air hu r) (band hu hw hf r) (fun _ => hf.price fee _ _)
  simp only [eg] at cert
  refine ⟨g, hg, ?_, ?_⟩
  · intro r t _
    have h := (cert r).price (slope u r t)
    rw [send, aff_slope hu] at h
    exact h.mono (by penfee [])
  · intro r t
    have h := (cert r).price_error (slope u r t)
    rw [send, aff_slope hu] at h
    exact h.mono (by penfee [])

end Signal

end
end

open Pen Solo Mint ZoomCalc SlotAperture

@[expose] public section

variable [Zoom] {s : Staff} {ι : Type} {k : Key} {u : Sleeve s ι}
  {P : View ι → Prop} {d : K}

namespace Weaver

variable (hw : Weaver k u P d)
include hw

/-! ## Polynomial operations -/

/-- Real multiplier. -/
def Mult (P : View ι → Prop) (x : View ι K) : Prop :=
  Acts P (fun r t => x r t)

variable {x y : View ι K}

theorem const (z : K) : Mult P (fun _ _ => z) := fun _ => hw.smul z

theorem plus (hx : Mult P x) (hy : Mult P y) : Mult P (fun r t => x r t + y r t) :=
  fun f h => hw.congr (hw.add (hx h) (hy h)) (by intros; simp [add_mul])

theorem times (hx : Mult P x) (hy : Mult P y) : Mult P (fun r t => x r t * y r t) :=
  fun f h => hw.congr (hx (hy h)) (by intros; simp [mul_assoc])

theorem minus (hx : Mult P x) : Mult P (fun r t => -x r t) := by
  simpa only [neg_one_mul] using hw.times (hw.const (-1)) hx

theorem power (hx : Mult P x) (n : ℕ) : Mult P (fun r t => x r t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using hw.const 1
  | succ n ih => simpa only [pow_succ] using hw.times ih hx

theorem sum {α : Type} [Fintype α] {z : α → View ι K}
    (hz : ∀ i, Mult P (z i)) : Mult P (fun r t => ∑ i, z i r t) := by
  classical
  generalize (Finset.univ : Finset α) = S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hw.const 0
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using hw.plus (hz i) ih

theorem prod {α : Type} [Fintype α] {z : α → View ι K}
    (hz : ∀ i, Mult P (z i)) : Mult P (fun r t => ∏ i, z i r t) := by
  classical
  generalize (Finset.univ : Finset α) = S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hw.const 1
  | @insert i S hi ih => simpa only [Finset.prod_insert hi] using hw.times (hz i) ih

end Weaver

end

/-! ## Compensation -/

variable [Zoom] {s : Staff} {ι : Type} {k : Key} {u : Sleeve s ι}
  {P : View ι → Prop} {d : K}

private theorem fade_eq (x : K) : fade x = ramp 0.27 0.31 x := by
  have h : K.real 0.27 = 0.27 := by norm_num; rw [map_ofNat, map_ofNat]
  have h' : K.real 0.31 = 0.31 := by norm_num; rw [map_ofNat, map_ofNat]
  rw [fade, h, h']

private theorem thin (hw : Weaver k u P d)
    {f : View ι} {p} (hf : P f) (hp : u.Paid p f) :
    ∃ F, Signal u P F ∧ u.Paid p F ∧
      ∀ ⦃r t⦄, u.V r t → 0.4 ≤ u.canvas r t → F r t = f r t := by
  let g : View ι := fun r t => fade (u.canvas r t) * f r t
  refine ⟨u.dim g, ⟨hw.congr (hw.canvas hf) (fun _ _ ht => (ht.dim g).symm), ?_⟩, ?_, ?_⟩
  · intro r t hn
    by_cases ht : u.V r t
    · have h : u.canvas r t ≤ 0.27 :=
        le_of_not_gt fun h => hn ⟨ht.1, .of_le ((le_of_lt h).trans' (by norm_num))⟩
      rw [ht.dim]
      unfold g
      rw [fade_eq, ramp_eq_zero (by norm_num) h]
      simp
    exact Sleeve.dim_zero ht _
  · intro r t ht
    rw [ht.dim]
    simpa only [zero_add, g, fade_eq] using
      ((price_ramp 0.27 0.31 (u.canvas r t)).ofK.mul (hp ht))
  · intro r t ht hd
    rw [ht.dim]
    unfold g
    rw [fade_eq, ramp_eq_one (by norm_num) (hd.trans' (by norm_num))]
    simp

private def approx (n : ℕ) (x : K) : KC :=
  ∑ i ∈ Finset.range n, (-x) ^ i • coeffZ KC.phase i

private theorem approx_mult (hw : Weaver k u P d) {x} (hx : Weaver.Mult P x) (n) :
    Acts P (fun r t => approx n (x r t)) := by
  induction n with
  | zero =>
    intro f _
    exact hw.congr hw.zero (fun _ _ _ => by simp [approx])
  | succ n ih =>
    intro f h
    refine hw.congr (hw.add (ih h)
      (hw.power (hw.minus hx) n (hw.smul (coeffZ KC.phase n) h))) ?_
    intro r t _
    simp only [approx, Finset.sum_range_succ, Pi.mul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, KC.smul_def, mul_assoc]

variable [ElemTheory] [ArcTheory]

private theorem compensation (hw : Weaver k u P d) {x}
    (hx : Weaver.Mult P x) (fee : u.Paid (k.w 149) x) :
    ∃ X, Acts P X ∧ u.Paid 0 X ∧
      ∀ ⦃r t⦄, u.V r t →
        Price (k.w 19000) (KC.phase (x r t) * X r t - 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (k.w 19000 / k.w 149)
  have arc : Arc KC.phase :=
    Arc.phase Arc.id (by intro t ht; simpa using (High.price ht))
  have hp {r t} (ht : u.V r t) :
      Price (k.w 19000) (approx n (x r t) - KC.phase (-x r t)) :=
    ((arc.price_sub_sum_range (fun _ _ => .phase _) (k.pos _) (fee ht).neg n).mono
      (by rw [zero_add]; exact ((div_lt_iff₀ (k.pos _)).mp hn).le)).sub_symm
  refine ⟨_, approx_mult hw hx n, ?_, ?_⟩
  · intro r t ht
    simpa only [sub_add_cancel] using ((hp ht).mono (k.pos _).le).add (.phase (-x r t))
  · intro r t ht
    simpa only [zero_add, mul_sub, ← KC.phase_add, add_neg_cancel, KC.phase_zero]
      using (Price.phase (x r t)).mul (hp ht)

/-- Program a lane to pay against its ideal phase.

Here `x` will be the posed small offset payment phase. We compensate for
it in the prescribed target (multiplication by the Taylor polynomial);
the ruling recipe then generates a slope signal. -/
public theorem signal [IntegrationTheory] [GenericTheory] [SynthTheory]
    [DSL.ChartTheory] [Stave.Theory]
    (hu : u.Licensed k) (hw : Weaver k u P d)
    {x} (hx : Weaver.Mult P x) (fee : u.Paid (k.w 149) x)
    {B} (hB : Setting (-k.w 1000) B)
    {f} (hf : P f) (hp : u.Paid (-k.w 300) f) :
    ∃ g, Signal u P g ∧ Stitch u k P g ∧
      ∀ ⦃r t⦄, u.V r t → 0.4 ≤ u.canvas r t →
        Price (k.w 18000)
          (↑(fleckMass 24) *
            (KC.phase (x r t) * Synth.transform B (leg u r) (drift u r)
              (send u g r) (slope u r t)) - f r t) := by
  let m : KC := fleckMass 24
  have me : ExactPrice 0 m := (mass_unit 24).2.ofK
  obtain ⟨X, hm, pX, cert⟩ := compensation hw hx fee
  let target := m⁻¹ • (X * f)
  have pay : u.Paid (-k.w 300) target :=
    fun _ _ ht => (me.inv.price.mul ((pX ht).mul (hp ht))).mono (by simp)
  obtain ⟨F, hF, pF, e⟩ := thin hw (hw.smul _ (hm hf)) pay
  obtain ⟨g, hg, pg, eg⟩ := Signal.invert hu hw hB hF pF
  refine ⟨g, hg, ⟨hg.mem, pg, hg.guard⟩, ?_⟩
  intro r t ht hc
  have h₁ := (me.price.mul ((Price.phase (x r t)).mul (eg r t))).mono
    (show k.w 18000 ≤ _ by penfee [])
  rw [mul_sub, mul_sub, e ht hc] at h₁
  refine h₁.sub_trans ?_
  change Price _ (m * (KC.phase (x r t) * (m⁻¹ * (X r t * f r t))) - _)
  rw [mul_left_comm (KC.phase _), mul_inv_cancel_left₀ me.low.ne_zero,
    ← mul_assoc]
  simpa only [sub_mul, one_mul] using ((cert ht).mul (hp ht)).mono
    (show k.w 18000 ≤ _ by penfee [])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Program
