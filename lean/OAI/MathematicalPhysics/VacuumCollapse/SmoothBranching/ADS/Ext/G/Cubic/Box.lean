module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CatalystTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit

/-!
# Real Fourier synthesis with the bandlet box

Towards the cubic synthesis.
Here we implement:

* Encoding a real signal in monochromatic coefficients. The first
  coordinate is phase (the W coordinate of outgoing rays), other
  coordinates are launch parameters. Extending off an angular chart,
  we use five instead of four Fourier coordinates, for a unified box
  choice. The first index needs to be nonnegative; negative indices
  can be handled via conjugation. `Box.strike` is a mode
  (with its constant-in-phase offset subtracted), and `Box.slope` the
  corresponding phase derivative. The two integrate over the
  fixed box to recover the signal (minus its value at zero phase)
  and its derivative, **exactly**: `Soft.strikes`, `Soft.slopes`.
* Preparing such signals by re-expression in the W coordinate
  (`Wipe`); notably the joint regularity in the launch parameters.
* Clock harmonic weights. Triples of harmonics are restricted to
  zero total frequency. The weights sum to exactly the cubic mask
  integral (`Clock.grid_chime`).

We use exact Fourier inversion on K; `gridBoxZ` handles the sums.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc AxK Set
open scoped Matrix

namespace Box

open scoped ComplexConjugate ZoomCalc.Fast
variable [Zoom]

/-! ## Stretching one period to the large box -/

abbrev X := Bandlet K

-- Local shortcuts through the nested product instances.

@[reducible] local instance (priority := 1200) : AddCommGroup X := by infer_instance
@[reducible] local instance (priority := 1200) : AddCommMonoid X := by infer_instance
@[reducible] local instance (priority := 1200) : Module K X := by infer_instance
@[reducible] local instance (priority := 1200) : Cart X := by infer_instance
@[reducible] local instance (priority := 1200) : Reps X (Bandlet ℝ) := by infer_instance
local instance (priority := 1200) : RepsCart X (Bandlet ℝ) := by infer_instance

def τ (i : ℕ) : ℝ :=
  pitchRate i - 3 * σG

/-- The large box period. -/
abbrev period (i : ℕ) : K := boxTime 1 i

theorem period_pos (i : ℕ) : 0 < period i := mon_pos _

theorem period_price (i : ℕ) : ExactPrice (τ i) (period i) := by
  unfold period boxTime
  rw [one_mul]
  exact .mon _

omit [Zoom] in
theorem τ_neg {i : ℕ} (hi : i < nAct) : τ i < 0 := by
  unfold τ
  rarith [(pitchRate_bounds hi).2]

def curl (x : X) : X :=
  (fold x.1, fold x.2.1, fun i => fold (x.2.2 i))

def stretch (i : ℕ) (x : X) : X :=
  (period i / dummy) • curl ((dummy : K) • x)

theorem wrap_curl [ElemTheory] [ArcTheory] :
    Wrap 0 (dummy,dummy, fun _ => dummy) curl :=
  wrap_fold.pair (wrap_fold.pair (Wrap.pi fun _ => wrap_fold))

theorem curl_small {x : X} (hx : High 0 x) : curl x = x := by
  have ok {z : K} (hz : High 0 z) : fold z = z :=
    fold_small ((hz.abs_lt ExactPrice.one.low).le.trans (by norm_num))
  exact Prod.ext (ok hx.fst) (Prod.ext (ok hx.snd.fst)
    (funext fun i => ok (hx.snd.snd.apply i)))

private theorem dmy : ExactPrice 0 (dummy : K) := by
  unfold dummy
  exact ⟨.ofNat _, ExactPrice.one.low.of_abs_le (by norm_num)⟩

theorem stretch_small {i : ℕ} (hi : i < nAct) {x : X} (hx : Price 0 x) :
    stretch i ((period i)⁻¹ • x) = x := by
  unfold stretch
  rw [curl_small, smul_smul, div_mul_cancel₀ _ dmy.ne_zero,
    smul_inv_smul₀ (period_pos i).ne']
  exact (dmy.price.smul ((period_price i).inv.price.smul hx)).high
    (by simpa using τ_neg hi)

section
variable [ElemTheory] [ArcTheory]

theorem lift_stretch (i : ℕ) : Lifts (stretch i) :=
  .smul (.const _) (wrap_curl.lift.comp (.smul (.const _) .id) (mapsTo_univ ..))

theorem periodic_stretch (i : ℕ) : PeriodicZ (stretch i) := by
  intro x z hz
  unfold stretch
  rw [smul_add]
  have key {y : K} (h : CartInt y) : Slides dummy (dummy * y) :=
    ⟨y, cartInt_k.mp h, mul_comm ..⟩
  obtain ⟨h1,h2⟩ := cartInt_prod.mp hz
  obtain ⟨h3,h4⟩ := cartInt_prod.mp h2
  rw [sub_eq_zero.mp ((wrap_curl.slide (t := (dummy : K) • z)
    ⟨key h1,key h3,fun j => key (cartInt_pi.mp h4 j)⟩ _).eq_zero)]

omit [ElemTheory] [ArcTheory] in
private theorem dmy_maps (p : ℝ) (x : X) :
    MapsTo (fun y => (dummy : K) • y) (disc p x) (disc p ((dummy : K) • x)) := by
  intro y hy
  change High p (y - x) at hy
  change High p _
  rw [← smul_sub]
  simpa only [zero_add] using dmy.price.smul_high hy

theorem hol_stretch (i : ℕ) {p : ℝ} (hp : 0 ≤ p) (x : X) :
    Hol (stretch i) (disc p x) :=
  .smul (.const _) ((wrap_curl.hol' hp _).comp (.smul (.const _) .id) (dmy_maps p x))

theorem stretch_maps (i : ℕ) {r : ℝ} (h : 0 ≤ r - τ i) (x : X) :
    MapsTo (stretch i) (disc (r - τ i) x) (disc r (stretch i x)) := by
  intro y hy
  change High r (stretch i y - stretch i x)
  unfold stretch
  rw [← smul_sub]
  exact (((period_price i).price.div dmy.low).smul_high
    (wrap_curl.mapsTo h _ (dmy_maps _ x hy))).mono (by rarith)

end

/-! ## Folding to nonnegative wave number -/

def keys (c : Catalyst K) : MeasureZ X :=
  gridBoxZ (-c.hiBandlet) c.hiBandlet

def front (b : X) : X :=
  if 0 ≤ b.1 then b else -b

instance [IntegrationTheory] (c : Catalyst K) : (keys c).Finite := by
  unfold keys
  infer_instance

theorem lift_int_sign {A R B S : Type} [Reps A R] [Reps B S]
    {U : Set A} {e : A → K} (le : LiftsOn e U) (i : ∀ x ∈ U, IntK (e x))
    {f g : A → B} (lf : LiftsOn f U) (lg : LiftsOn g U) :
    LiftsOn (fun x => if 0 ≤ e x then f x else g x) U := by
  refine .glue₂ (.lt (.const (-1)) le) (.lt le (.const 0))
    (fun _ _ => or_iff_not_imp_right.mpr fun h => (neg_neg_of_pos one_pos).trans_le (not_lt.mp h)) ?_ ?_
  · refine (lf.mono (fun _ h => h.1)).congr fun x h => (ite_eq_left ?_).symm
    simpa using (IntK.one.neg.add_one_le (i x h.1) h.2)
  · exact (lg.mono (fun _ h => h.1)).congr fun _ h => (ite_eq_right h.2.not_ge).symm

variable {c : Catalyst K}

private theorem ci {b : X} (h : b ∈ (keys c).set) : IntK b.1 :=
  cartInt_k.mp (cartInt_prod.mp h.1).1

theorem lift_front : LiftsOn front (keys c).set :=
  lift_int_sign (.fst .id) (fun _ h => ci h) .id (.neg .id)

private theorem coord_neg (x : X) (j : Cart.Index X) :
    Cart.coord (-x) j = -Cart.coord x j := by
  rcases j with _ | (_ | _) <;> rfl

theorem neg_keys {b : X} (h : b ∈ (keys c).set) : -b ∈ (keys c).set := by
  refine ⟨h.1.neg, fun i => ?_, fun i => ?_⟩
  · simpa only [coord_neg] using neg_le_neg (h.2.2 i)
  · simpa only [coord_neg, neg_neg] using neg_le_neg (h.2.1 i)

theorem front_mem {b : X} (h : b ∈ (keys c).set) :
    front b ∈ c.bandlets.set := by
  have help {x : X} (hx : x ∈ (keys c).set) (hx' : 0 ≤ x.1) :
      x ∈ c.bandlets.set :=
    ⟨hx.1, Cart.le_prod.mpr ⟨fun _ => hx', (Cart.le_prod.mp hx.2.1).2⟩, hx.2.2⟩
  unfold front
  split
  · exact help h ‹_›
  · exact help (neg_keys h) (neg_nonneg.mpr (lt_of_not_ge ‹_›).le)

private theorem coord_cap (c : Catalyst K) (j : Cart.Index X) :
    Cart.coord c.hiBandlet j = c.cap := by
  rcases j with _ | (_ | _)
  all_goals rfl

theorem keys_of_small (hc : c.Good 1) {b : X} (hi : CartInt b)
    (h : High (-(3 * σG)) b) : b ∈ (keys c).set := by
  have low : Low (-(3 * σG)) c.cap := by simpa only [one_mul] using hc.cap_size.low
  have le (j : Cart.Index X) : |Cart.coord b j| ≤ c.cap := by
    rw [← abs_of_pos hc.cap_pos]
    exact ((Cart.high_coord.mpr h).apply j).abs_lt low |>.le
  refine ⟨hi, fun j => ?_, fun j => ?_⟩
  · rw [coord_neg, coord_cap]
    exact (abs_le.mp (le j)).1
  · rw [coord_cap]
    exact (abs_le.mp (le j)).2

theorem keys_mass [IntegrationTheory] (hc : c.Good 1) :
    Price (-(15 * σG)) (keys c).mass := by
  let := Fintype.ofFinite (Cart.Index X)
  have card : Fintype.card (Cart.Index X) = 5 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Unit ⊕ Unit ⊕ (Σ _ : Fin 3, Unit)) = 5
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sigma]; simp
  have hc' := hc.cap_pos
  have fl : c.cap.floor = c.cap :=
    le_antisymm (K.floor_le _) (hc.cap_int.le_floor_iff.mpr le_rfl)
  unfold keys
  rw [gridBoxZ_mass]
  simp only [coord_cap, coord_neg, neg_neg, fl,
    Finset.prod_const, Finset.card_univ, card]
  rw [max_eq_right (by positivity)]
  have hp := hc.cap_size.price
  exact (((hp.add hp).add (.mono .one (by rarith))).pow 5).mono (by push_cast; rarith)

/-! ## Real responses -/

section
variable (i : ℕ)

def freq (b : X) : K := b.1 / period i

def shift (b : X) (u : K) (Y : KV 3) : KC :=
  KC.wave ((b.2.1 * u + b.2.2 ⬝ᵥ Y) / period i)

def tone (b x : X) : KC := waveZ b ((period i)⁻¹ • x)

def dir : X := (1, 0, 0)

def dh (b : X) : KC := KC.I * KC.ofK (2 * K.pi * freq i b)

theorem tone_eq (b : X) (w u : K) (Y : KV 3) :
    tone i b (w,u,Y) = shift i b u Y * KC.wave (freq i b * w) := by
  unfold tone waveZ shift freq
  rw [pairZ_smul_right, ← KC.wave_add]
  congr 1
  simp only [pairZ_prod, pairZ_pi, pairZ_k, dotProduct]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_add]
  ac_rfl

theorem freq_dir (b : X) : freq i b = pairZ b ((period i)⁻¹ • dir) := by
  simp only [pairZ_smul_right, dir, pairZ_prod, pairZ_k, pairZ_zero_right,
    mul_one, add_zero]
  exact div_eq_inv_mul ..

theorem tone_conj (b x : X) :
    conj (tone i b x) = tone i (-b) x := by
  unfold tone waveZ
  rw [KC.conj_wave, pairZ_neg_left]

theorem dh_conj (b : X) :
    conj (dh i b) = dh i (-b) := by
  unfold dh freq
  rw [map_mul, KC.conj_I, KC.conj_ofK, Prod.fst_neg,
    neg_div, mul_neg, KC.ofK_neg, mul_neg, neg_mul]

def strike (b : X) (a : KC) (w u : K) (Y : KV 3) : K :=
  (tone i b (w,u,Y) * a).re - (tone i b (0,u,Y) * a).re

def slope (b : X) (a : KC) (w u : K) (Y : KV 3) : K :=
  (tone i b (w,u,Y) * (dh i b * a)).re

theorem strike_eq (b : X) (a : KC) (w u : K) (Y : KV 3) :
    strike i b a w u Y =
    ((a * shift i b u Y) * (KC.wave (freq i b * w) - 1)).re := by
  rw [strike, tone_eq, tone_eq, ← KC.sub_re, mul_zero, KC.wave_zero, mul_one,
    mul_sub, mul_one, mul_comm _ a, mul_comm _ a, mul_assoc]

theorem slope_eq (b : X) (a : KC) (w u : K) (Y : KV 3) :
    slope i b a w u Y =
    ((a * shift i b u Y) * (dh i b * KC.wave (freq i b * w))).re := by
  rw [slope, tone_eq]
  ac_rfl

variable {A R : Type} [Reps A R] {S : Set A} {b x : A → X}

theorem tone_lift (lb : LiftsOn b S) (lx : LiftsOn x S) :
    LiftsOn (fun z => tone i (b z) (x z)) S :=
  (lb.pairZ (.smul (.const _) lx)).wave

theorem dh_lift (lb : LiftsOn b S) :
    LiftsOn (fun z => dh i (b z)) S := by
  simp only [dh, freq, div_eq_mul_inv]
  exact .mul (.const _) (.ofK (.mul (.const _) (lb.fst.mul (.const _))))

variable {a : A → KC} {w u : A → K} {Y : A → KV 3}

theorem strike_lift (lb : LiftsOn b S) (la : LiftsOn a S)
    (lw : LiftsOn w S) (lu : LiftsOn u S) (ly : LiftsOn Y S) :
    LiftsOn (fun z => strike i (b z) (a z) (w z) (u z) (Y z)) S :=
  ((tone_lift i lb (.pair lw (.pair lu ly))).mul la).re.sub
    ((tone_lift i lb (.pair (.const _) (.pair lu ly))).mul la).re

theorem slope_lift (lb : LiftsOn b S) (la : LiftsOn a S)
    (lw : LiftsOn w S) (lu : LiftsOn u S) (ly : LiftsOn Y S) :
    LiftsOn (fun z => slope i (b z) (a z) (w z) (u z) (Y z)) S :=
  ((tone_lift i lb (.pair lw (.pair lu ly))).mul ((dh_lift i lb).mul la)).re

end

/-! ## Fourier inversion -/

structure Soft (i : ℕ) (f : X → K) : Prop where
  lt : i < nAct
  lift : Lifts f
  hol : ∃ r, 0 ≤ r ∧ r < pitchRate i ∧ ∀ x, Hol f (disc r x)

def expand (i : ℕ) (f : X → K) (x : X) : KC :=
  KC.ofK (f (stretch i x))

abbrev raw (i : ℕ) (f : X → K) : X → KC :=
  fourierCoeffZ (expand i f)

def amplitude (i : ℕ) (f : X → K) (b : X) : KC :=
  if 0 ≤ b.1 then raw i f b else conj (raw i f b)

theorem half (i : ℕ) (f : X → K) (b x : X) :
    (tone i (front b) x * amplitude i f b).re =
    (tone i b x * raw i f b).re := by
  unfold front amplitude
  split
  · rfl
  · rw [← tone_conj, ← map_mul, KC.conj_re]

theorem half' (i : ℕ) (f : X → K) (b x : X) :
    (tone i (front b) x * (dh i (front b) * amplitude i f b)).re =
    (tone i b x * (dh i b * raw i f b)).re := by
  unfold front amplitude
  split
  · rfl
  · rw [← tone_conj, ← dh_conj, ← map_mul, ← map_mul, KC.conj_re]

theorem play_synth [IntegrationTheory] (i : ℕ) (x : X) {g : X → KC} (hg : Lifts g)
    (box : ∀ b, CartInt b → g b ≠ 0 → b ∈ (keys c).set) :
    (∫ᶻ b, (tone i b x * g b).re ∂keys c) =
    (synthZ g ((period i)⁻¹ • x)).re := by
  rw [synthZ_apply]
  change _ = (∫ᶻ b, tone i b x * g b ∂gridZ).re
  rw [gridZ_eq_gridBoxZ ((tone_lift i .id (.const x)).mul (hg.restrict _))
      (fun b hb nz => box b hb (right_ne_zero_of_mul nz))]
  exact (map_integralZ (keys c) _ KC.reₗ).symm

variable [ElemTheory] [ArcTheory]

theorem periodic_expand (i : ℕ) (f : X → K) : PeriodicZ (expand i f) := by
  intro x z hz
  rw [expand, periodic_stretch i _ z hz]
  rfl

namespace Soft

variable {i : ℕ} {f : X → K} (h : Soft i f)
include h

theorem lift_expand : Lifts (expand i f) :=
  (h.lift.comp (lift_stretch _) (mapsTo_univ ..)).ofK

variable [FourierTheory]

theorem lift_raw : Lifts (raw i f) := lifts_fourierCoeffZ h.lift_expand

theorem small (b : X) (bi : CartInt b) (bn : raw i f b ≠ 0) :
    High (-(3 * σG)) b := by
  obtain ⟨r,r0,r1,hr⟩ := h.hol
  have d : 0 ≤ r - τ i := sub_nonneg.mpr ((τ_neg h.lt).le.trans r0)
  have e (x : X) : Hol (expand i f) (disc (r - τ i) x) :=
    ((hr _).comp (hol_stretch i d _) (stretch_maps i d x)).linear (Algebra.linearMap K KC)
  have hp := (hol_iff_fourierCoeffZ h.lift_expand (periodic_expand i f)).mp e b bi bn
  exact hp.high (by unfold τ; rarith [r1])

theorem support : GridSupportZ (raw i f) :=
  ⟨_, fun b bi bn => (h.small b bi bn).price⟩

theorem box (hc : c.Good 1) (b : X) (bi : CartInt b) (bn : raw i f b ≠ 0) :
    b ∈ (keys c).set :=
  keys_of_small hc bi (h.small b bi bn)

theorem hits {x : X} (hx : Price 0 x) :
    (synthZ (raw i f) ((period i)⁻¹ • x)).re = f x := by
  have hit : synthZ (raw i f) = expand i f :=
    synthZ_fourierCoeffZ h.lift_expand (periodic_expand i f) h.support
  rw [hit, expand, stretch_small h.lt hx, KC.ofK_re]

theorem amplitude_price {p : ℝ} (hp : ∀ x, Price p (f x)) (b : X) :
    Price p (amplitude i f b) := by
  have hg : Price p (raw i f b) :=
    price_fourierCoeffZ (h.lift_expand.restrict _) (fun _ _ => (hp _).ofK) _
  unfold amplitude
  split
  · exact hg
  · exact hg.conj

variable [IntegrationTheory] (hc : c.Good 1)
include hc

theorem strike_full {x : X} (hx : Price 0 x) :
    (∫ᶻ b, (tone i (front b) x * amplitude i f b).re ∂keys c) = f x := by
  simp only [half]
  exact (play_synth i x h.lift_raw (h.box hc)).trans (h.hits hx)

variable {w u : K} {Y : KV 3} (hx : Price 0 ((w,u,Y) : X))
include hx

theorem strikes :
    (∫ᶻ b, strike i (front b) (amplitude i f b) w u Y ∂keys c) =
    f (w,u,Y) - f (0,u,Y) := by
  unfold strike
  rw [integralZ_sub, h.strike_full hc hx]
  exact congrArg (_ - ·) (h.strike_full hc (.pair .zero hx.snd))

theorem slopes :
    HasDifZ (fun w => f (w,u,Y)) w 1
      (∫ᶻ b, slope i (front b) (amplitude i f b) w u Y ∂keys c) := by
  let t := (period i)⁻¹
  let x : X := (w,u,Y)
  let g (b : X) := dh i b * raw i f b
  have dg : HasDifZ (synthZ (raw i f)) (t • x) (t • dir) (synthZ g (t • x)) := by
    have d := hasDifZ_synthZ (h.lift_raw.restrict _) h.support (t • x) (t • dir)
    simp only [t, ← freq_dir] at d
    exact d
  have e := play_synth (g := g) i x ((dh_lift i .id).mul h.lift_raw)
    (fun b bi bn => h.box hc b bi (right_ne_zero_of_mul bn))
  simp only [slope, half']
  change HasDifZ _ _ _ (∫ᶻ b, (tone i b x * g b).re ∂keys c)
  rw [e]
  refine (dg.linear KC.reₗ).congr_line ?_
  refine (eventually_high_nhdsZ 0).mono fun a ha => ?_
  rw [sub_zero] at ha
  rw [smul_comm a, ← smul_add, smul_eq_mul, mul_one]
  have xx : x + a • dir = (w+a,u,Y) := by
    simp [x, dir]
  rw [xx]
  exact h.hits (.pair (hx.fst.add ha.price) hx.snd)

end Soft

theorem amplitude_lift [FourierTheory] (i : ℕ) {A R : Type} [Reps A R] {S : Set A}
    {f : A → X → K} (hf : LiftsOn (Function.uncurry f) (S ×ˢ univ)) :
    LiftsOn (fun z : A × X => amplitude i (f z.1) z.2) (S ×ˢ (keys c).set) := by
  have g : LiftsOn (fun z : A × X => raw i (f z.1) z.2) (S ×ˢ (keys c).set) := by
    refine liftsOn_fourierCoeffZ (f := fun z => expand i (f z.1)) ?_ (.snd .id)
    exact (hf.comp (.pair (.fst (.fst .id))
      ((lift_stretch i).comp (.snd .id) (mapsTo_univ ..)))
      (fun _ h => ⟨h.1.1, trivial⟩)).ofK
  exact lift_int_sign (.fst (.snd .id)) (fun _ h => ci h.2) g g.conj

end Box

/-! ## Expressing signals in a phase coordinate

For an appropriate taper of a signal in the radial variable z, we
solve for a function of the phase coordinate w which gives back
the signal on outgoing rays (`w = W z ≤ 0`) and vanishes for
`w ≥ 0` (as used for incoming rays). Regularity is required also
as the ray varies.

Here `unwind` is the inverse of the outgoing phase coordinate
along a ray; it extends to the whole line by clamping.
-/

namespace Wipe

open scoped ZoomCalc.Fast
variable [Zoom]

structure Glide (Z : K) (W : K → K) : Prop where
  pos : 0 < Z
  zero : W 0 = 0
  lift : LiftsOn W (Icc 0 Z)
  sec {x y : K} : x ∈ Icc 0 Z → y ∈ Icc 0 Z → x < y →
    ∃ c : K, c < 0 ∧ ExactPrice 0 c ∧ W y - W x = c * (y - x)

def cap (Z : K) (W : K → K) (a : K) : K :=
  max (W Z) (min 0 a)

def unwind (Z : K) (W : K → K) (a : K) : K :=
  Classical.epsilon fun x => x ∈ Icc 0 Z ∧ W x = cap Z W a

namespace Glide

variable {Z : K} {W : K → K} {p : ℝ} {a x y : K}

theorem of_deriv [IntegrationTheory]
    (pos : 0 < Z) (zero : W 0 = 0) (lift : LiftsOn W (Icc 0 Z))
    (d : ∀ z ∈ Ioo 0 Z, ∃ c, c < 0 ∧ ExactPrice 0 c ∧ HasDifZ W z 1 c) :
    Glide Z W := by
  refine ⟨pos, zero, lift, fun {x y} hx hy hxy => ?_⟩
  choose! g hg using d
  have s : Ioo x y ⊆ Ioo 0 Z := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨z,hz,e⟩ := mean_valueZ hxy (lift.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz => (hg z (s hz)).2.2)
  exact ⟨_,(hg z (s hz)).1,(hg z (s hz)).2.1,e⟩

variable (g : Glide Z W)
include g

theorem descending : StrictAntiOn W (Icc 0 Z) := by
  intro x hx y hy hxy
  obtain ⟨c,hc,_,e⟩ := g.sec hx hy hxy
  refine sub_neg.mp ?_
  rw [e]
  exact mul_neg_of_neg_of_pos hc (sub_pos.mpr hxy)

theorem price_iff (hx : x ∈ Icc 0 Z) (hy : y ∈ Icc 0 Z) :
    Price p (W x - W y) ↔ Price p (x - y) := by
  obtain ⟨c,hc,e⟩ : ∃ c, ExactPrice 0 c ∧ W x - W y = c * (x - y) := by
    rcases lt_trichotomy y x with h | rfl | h
    · obtain ⟨_,_,hc,e⟩ := g.sec hy hx h; exact ⟨_,hc,e⟩
    · exact ⟨1, .one, by simp⟩
    · obtain ⟨_,_,hc,e⟩ := g.sec hx hy h
      exact ⟨_,hc, by rw [← neg_sub, e, ← mul_neg, neg_sub]⟩
  rw [e]
  exact ⟨fun h => by
    simpa only [neg_zero, zero_add, inv_mul_cancel_left₀ hc.ne_zero]
      using hc.inv.price.mul h, fun h => by
    simpa only [zero_add] using hc.price.mul h⟩

theorem high_iff (hx : x ∈ Icc 0 Z) (hy : y ∈ Icc 0 Z) :
    High p (W x - W y) ↔ High p (x - y) := by
  simp only [High, g.price_iff hx hy]

theorem left : (0 : K) ∈ Icc 0 Z := left_mem_Icc.mpr g.pos.le

theorem right : Z ∈ Icc 0 Z := right_mem_Icc.mpr g.pos.le

theorem image (hx : x ∈ Icc 0 Z) : W x ∈ Icc (W Z) 0 :=
  ⟨g.descending.antitoneOn hx g.right hx.2,
    (g.descending.antitoneOn g.left hx hx.1).trans_eq g.zero⟩

variable [IntegrationTheory]

theorem spec (a : K) :
    unwind Z W a ∈ Icc 0 Z ∧ W (unwind Z W a) = cap Z W a := by
  apply Classical.epsilon_spec (p := fun x => x ∈ Icc 0 Z ∧ W x = cap Z W a)
  have h := (g.image g.right).2
  rw [← uIcc_of_le g.pos.le]
  exact intermediate_valueZ (by rw [uIcc_of_le g.pos.le]; exact g.lift)
    (by rw [g.zero, uIcc_of_ge h]; exact ⟨le_max_left .., max_le h (min_le_left ..)⟩)

theorem unique (hx : x ∈ Icc 0 Z) (e : W x = cap Z W a) :
    unwind Z W a = x :=
  g.descending.injOn (g.spec a).1 hx ((g.spec a).2.trans e.symm)

theorem recover (hx : x ∈ Icc 0 Z) : unwind Z W (W x) = x :=
  g.unique hx (by
    obtain ⟨l,r⟩ := g.image hx
    rw [cap, min_eq_right r, max_eq_right l])

theorem back (ha : 0 ≤ a) : unwind Z W a = 0 :=
  g.unique g.left (by rw [g.zero, cap, min_eq_left ha, max_eq_right (g.image g.right).2])

theorem honest (h : unwind Z W a ∈ Ioo 0 Z) : W (unwind Z W a) = a := by
  rw [(g.spec a).2]
  unfold cap
  have m : a ≤ 0 := le_of_not_gt fun h' => h.1.ne' (g.back h'.le)
  rw [min_eq_right m]
  exact max_eq_right (le_of_not_gt fun h' => h.2.ne
    (g.unique g.right (by rw [cap, min_eq_right m, max_eq_left h'.le])))

end Glide

theorem lift_unwind [IntegrationTheory] {A R : Type} [Reps A R] {S : Set A} {Z : K}
    (pos : 0 < Z) {W : A → K → K} (h : ∀ x ∈ S, Glide Z (W x))
    (lw : LiftsOn (Function.uncurry W) (S ×ˢ Icc 0 Z))
    {a : A → K} (la : LiftsOn a S) :
    LiftsOn (fun x => unwind Z (W x) (a x)) S := by
  have compact : CompactZ (Icc 0 Z) := by
    rw [← uIcc_of_le pos.le, ← boxZ_set_k]
    exact (boxZ 0 Z).compact_set
  have lc : LiftsOn (fun x => cap Z (W x) (a x)) S :=
    .max (lw.comp (.pair .id (.const Z)) (fun _ hx => ⟨hx,pos.le,le_rfl⟩))
      (.min (.const 0) la)
  refine .of_compact_closed (P := fun p => W p.1 p.2 = cap Z (W p.1) (a p.1)) compact
    (.ne lw (lc.comp (.fst .id) (fun _ hp => hp.1)))
    (fun x hx => ⟨_,(h x hx).spec (a x)⟩) ?_
  exact LiftsOn.congr (.snd .id) (fun p hp => ((h _ hp.1.1).unique hp.1.2 hp.2).symm)

variable {r : ℝ} {Z : K}

private theorem high_of_max {x y z : K} (hx : High r x) (hy : High r y)
    (h : |z| ≤ max |x| |y|) : High r z :=
  (le_max_iff.mp h).elim hx.of_abs_le hy.of_abs_le

theorem high_unwind [IntegrationTheory] {W W' : K → K}
    (g : Glide Z W) (g' : Glide Z W') {a a' : K}
    (hw : ∀ z ∈ Icc 0 Z, High r (W z - W' z)) (ha : High r (a - a')) :
    High r (unwind Z W a - unwind Z W' a') := by
  have e : High r (W (unwind Z W a) - W' (unwind Z W' a')) := by
    rw [(g.spec a).2, (g'.spec a').2]
    unfold cap
    have z : High r (0 - 0 : K) := by rw [sub_zero]; exact .zero
    exact high_of_max (hw Z g.right) (high_of_max z ha (abs_min_sub_min_le_max ..))
      (abs_max_sub_max_le_max ..)
  apply (g.high_iff (g.spec a).1 (g'.spec a').1).mp
  simpa only [sub_sub_sub_cancel_right] using e.sub (hw _ (g'.spec a').1)

/-- Vanishing at the ends through an analytic margin. -/
def Taper (Z : K) (r : ℝ) (f : K → K) : Prop :=
  ∀ z ∈ Icc 0 Z, High r z ∨ High r (z - Z) → f z = 0

theorem room {x : K} (hx : x ∈ Icc 0 Z)
    (l : Low r x) (h : Low r (x - Z)) : disc r x ⊆ Ioo 0 Z := by
  intro y hy
  have l' := (mem_disc.mp hy).abs_lt l
  have h' := (mem_disc.mp hy).abs_lt h
  rw [abs_of_nonneg hx.1, abs_lt] at l'
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_lt, neg_sub] at h'
  exact ⟨by simpa using lt_sub_iff_add_lt.mp l'.1, by simpa using h'.2⟩

/-- Joint test along a plot in parameters and the radial variable,
for the latter inside any disc covered by the interval. -/
def Test (Z : K) (r : ℝ) (W : K → K → K) : Prop :=
  ∀ z, disc r z ⊆ Ioo 0 Z → ∀ v, Arc v → MapsTo v delta (disc r z) →
    Arc (fun t => W t (v t))

/-- Analyticity of re-expression in the phase coordinate along a
varying family. `r` governs the disc size both in phase and in radius. -/
theorem arc_reply [IntegrationTheory] [ArcTheory] {W f : K → K → K} {a : K → K}
    (g : ∀ t ∈ delta, Glide Z (W t))
    (high : ∀ t ∈ delta, ∀ z ∈ Icc 0 Z, High r (W t z - W 0 z))
    (aw : Test Z r W)
    (taper : ∀ t ∈ delta, Taper Z r (f t))
    (af : Test Z r f)
    (ha : Arc a) (sa : MapsTo a delta (disc r (a 0))) :
    Arc (fun t => f t (unwind Z (W t) (a t))) := by
  let x t := unwind Z (W t) (a t)
  change Arc (fun t => f t (x t))
  have hx (t) (ht : t ∈ delta) : x t ∈ Icc 0 Z := ((g t ht).spec (a t)).1
  have near : MapsTo x delta (disc r (x 0)) := fun _ ht =>
    high_unwind (g _ ht) (g _ zero_mem_delta) (high _ ht) (sa ht)
  by_cases l : High r (x 0)
  · refine (Arc.const 0).congr fun t ht => (taper _ ht _ (hx t ht) (.inl ?_)).symm
    simpa using (mem_disc.mp (near ht)).add l
  by_cases u : High r (x 0 - Z)
  · refine (Arc.const 0).congr fun t ht => (taper _ ht _ (hx t ht) (.inr ?_)).symm
    simpa only [sub_add_sub_cancel] using (mem_disc.mp (near ht)).add u
  have d := room (hx _ zero_mem_delta) l u
  have inD : disc r (x 0) ⊆ Icc 0 Z := d.trans Ioo_subset_Icc_self
  have e (t) (ht : t ∈ delta) : W t (x t) = a t :=
    (g t ht).honest (d (near ht))
  refine af _ d x ?_ near
  refine arc_implicit r r (fun t z => a t - W t z)
    (.const (x 0)) (near zero_mem_delta)
    (fun t ht => sub_eq_zero.mpr (e t ht).symm)
    (fun y ay hy => ha.sub (aw _ d y ay hy)) ?_ ?_
  · intro t ht z hz
    rw [← e t ht, (g t ht).price_iff (hx t ht) (inD hz)]
    apply High.price
    change x t ∈ disc r z
    rw [disc_eq hz]
    exact near ht
  · intro t ht z hz q _
    rw [← e t ht]
    exact ((g t ht).price_iff (hx t ht) (inD hz)).mp

theorem back_reply [IntegrationTheory] {W f : K → K}
    (g : Glide Z W) (tf : Taper Z r f) {b : K} (hb : 0 ≤ b) {a : K}
    (ha : a ∈ disc r b) :
    f (unwind Z W a) = 0 := by
  have h := high_unwind g g (fun _ _ => by rw [sub_self]; exact High.zero) (mem_disc.mp ha)
  rw [g.back hb, sub_zero] at h
  exact tf _ (g.spec a).1 (.inl h)

end Wipe

/-! ## Clock weights -/

open scoped ZoomCalc.Fast
variable [Zoom]

theorem integral_KC_mul {α : Type} (μ : MeasureZ α) (z : KC) (f : α → KC) :
    ∫ᶻ x, z * f x ∂μ = z * ∫ᶻ x, f x ∂μ :=
  (map_integralZ μ f (LinearMap.mul K KC z)).symm

theorem integral_KC_mul_right {α : Type} (μ : MeasureZ α) (f : α → KC) (z : KC) :
    ∫ᶻ x, f x * z ∂μ = (∫ᶻ x, f x ∂μ) * z := by
  simp only [mul_comm _ z, integral_KC_mul]

namespace Clock

abbrev J := K × K × K

def chord (j : J) : K := j.1 + j.2.1 + j.2.2

def suite (j : J) : KC := maskHat 1 j.1 * maskHat 1 j.2.1 * maskHat 1 j.2.2

def chime (j : J) : KC := if chord j = 0 then suite j else 0

def top (c : Catalyst K) : J := (c.band, c.band, c.band)

def grid (c : Catalyst K) : MeasureZ J :=
  gridBoxZ (-(top c)) (top c)

instance [IntegrationTheory] (c : Catalyst K) : (grid c).Finite := by
  unfold grid
  infer_instance

variable {c : Catalyst K} {j : J}

theorem grid_set :
    (grid c).set = c.harmonics.set ×ˢ c.harmonics.set ×ˢ c.harmonics.set := by
  rw [grid, gridBoxZ_set_prod, gridBoxZ_set_prod]
  rfl

theorem int_chord (hj : j ∈ (grid c).set) : IntK (chord j) := by
  rw [grid_set] at hj
  have h {x} (hx : x ∈ c.harmonics.set) := (mem_gridBoxZ_set_k.mp hx).1
  exact ((h hj.1).add (h hj.2.1)).add (h hj.2.2)

theorem lift_chord : Lifts chord :=
  .add (.add (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))

theorem lift_cases {A R : Type} [Reps A R] {f g : J → A}
    (hf : LiftsOn f (grid c).set) (hg : LiftsOn g (grid c).set) :
    LiftsOn (fun j => if chord j = 0 then f j else g j) (grid c).set := by
  have h := lift_chord.restrict (grid c).set
  refine (Box.lift_int_sign h (fun _ => int_chord)
    (Box.lift_int_sign h.neg (fun _ hj => (int_chord hj).neg) hf hg) hg).congr ?_
  intro j _
  simp only [neg_nonneg]
  split
  · rename_i e
    exact if_congr ⟨fun l => le_antisymm l e, le_of_eq⟩ rfl rfl
  · exact (ite_eq_right (lt_of_not_ge ‹_›).ne).symm

theorem lift_suite (m : Catalyst.MaskRules 1) : Lifts suite :=
  .mul (.mul (m.hat_lifts.comp (.fst .id) (mapsTo_univ ..))
    (m.hat_lifts.comp (.fst (.snd .id)) (mapsTo_univ ..)))
    (m.hat_lifts.comp (.snd (.snd .id)) (mapsTo_univ ..))

theorem lift_chime (m : Catalyst.MaskRules 1) :
    LiftsOn chime (grid c).set :=
  lift_cases ((lift_suite m).restrict _) (.const _)

theorem price_chime (m : Catalyst.MaskRules 1) (j : J) : Price 0 (chime j) := by
  unfold chime
  split
  · unfold suite
    simpa only [zero_add] using ((m.hat_price j.1).mul (m.hat_price j.2.1)).mul
      (m.hat_price j.2.2)
  · exact .zero

section
variable [IntegrationTheory]

private theorem grid_mul (c : Catalyst K) {f : K → KC} (hf : Lifts f) :
    ∫ᶻ j, f j.1 * f j.2.1 * f j.2.2 ∂grid c = (∫ᶻ x, f x ∂c.harmonics)^3 := by
  let F (j : J) := f j.1 * f j.2.1 * f j.2.2
  have h : Lifts F :=
    .mul (.mul (hf.comp (.fst .id) (mapsTo_univ ..))
      (hf.comp (.fst (.snd .id)) (mapsTo_univ ..)))
      (hf.comp (.snd (.snd .id)) (mapsTo_univ ..))
  change integralZ (grid c) F = _
  rw [grid, gridBoxZ_prod (h.restrict _)]
  simp only [gridBoxZ_prod (h.comp (.pair (.const _) .id) (mapsTo_univ ..))]
  simp only [F, integral_KC_mul, integral_KC_mul_right]
  rw [pow_succ, sq]
  rfl

variable {beats : K} (kit : c.Kit beats 1)
include kit

private theorem grid_suite (t : K) :
    ∫ᶻ j, KC.wave (chord j * t) * suite j ∂grid c =
    KC.ofK ((mask 1 t)^3) := by
  let f x := KC.wave (x * t) * maskHat 1 x
  have l : Lifts f := .mul (.wave (.mul .id (.const _))) kit.mask.hat_lifts
  rw [KC.ofK_pow, ← kit.mask_repr t, ← grid_mul c l]
  apply integralZ_congr'
  intro j _
  unfold chord suite f
  rw [add_mul, add_mul, KC.wave_add, KC.wave_add]
  ac_rfl

theorem grid_chime [FourierTheory] [GenericAPI.FubiniTheory] :
    integralZ (grid c) chime = KC.ofK (maskCube 1) := by
  calc
    _ = ∫ᶻ j, (∫ᶻ t, KC.wave (chord j * t) * suite j ∂unitZ) ∂grid c := by
      apply integralZ_congr'
      intro j hj
      rw [integral_KC_mul_right]
      have h := unitZ_waveZ (cartInt_k.mpr (int_chord hj))
      simp only [waveZ,pairZ_k] at h
      rw [h, chime]
      split
      · rw [one_mul]
      · rw [zero_mul]
    _ = ∫ᶻ t, (∫ᶻ j, KC.wave (chord j * t) * suite j ∂grid c) ∂unitZ :=
      integralZ_swap_finite (.mul
        (.wave (.mul (lift_chord.comp (.fst .id) (mapsTo_univ ..)) (.snd .id)))
        ((lift_suite kit.mask).comp (.fst .id) (mapsTo_univ ..)))
    _ = _ := by
      simp only [grid_suite kit]
      exact (map_integralZ unitZ _ (Algebra.linearMap K KC)).symm

end
end Clock

/-! ## Chords and grid masses -/

namespace Note

/-- Index set for the even chords; actual chord number is twice the index. -/
def grid (beats : K) : MeasureZ K := gridBoxZ 0 ((beats - 1) / 2)

instance [IntegrationTheory] (beats : K) : (grid beats).Finite := by
  unfold grid
  infer_instance

theorem twice {beats x : K} :
    x ∈ (grid beats).set ↔
    2 * x ∈ (Catalyst.chords beats).set ∧ color (2 * x) = false := by
  have t : (0:K) < 2 := zero_lt_two
  simp only [grid, Catalyst.chords, mem_gridBoxZ_set_k, color, decide_eq_false_iff_not,
    mul_div_cancel_left₀ _ t.ne', not_not, mul_nonneg_iff_of_pos_left t,
    le_div_iff₀' t]
  exact ⟨fun h => ⟨⟨by rw [two_mul]; exact h.1.add h.1, h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩

theorem half {beats j : K} (hj : j ∈ (Catalyst.chords beats).set) (he : color j = false) :
    j / 2 ∈ (grid beats).set := by
  rw [twice, mul_div_cancel₀ _ two_ne_zero]
  exact ⟨hj,he⟩

end Note

section
variable [IntegrationTheory]

theorem price_grid_mass {p : ℝ} {a b : K} (hp : p ≤ 0) (ha : Price p a) (hb : Price p b) :
    Price p (gridBoxZ a b).mass := by
  rw [gridBoxZ_mass_k]
  apply ((hb.add ha.neg).add (.mono .one hp)).of_abs_le
  rw [abs_of_nonneg (le_max_left ..)]
  exact max_le (abs_nonneg _) ((add_le_add (add_le_add (K.floor_le _) (K.floor_le _))
    le_rfl).trans (le_abs_self _))

theorem Clock.grid_mass {c : Catalyst K} (hc : c.Good 1) :
    Price (-(3 / 1000)) (Clock.grid c).mass := by
  have hp := hc.band_size.price
  have q : Price (-(1 / 1000)) c.harmonics.mass :=
    price_grid_mass (by rarith) hp.neg hp
  have e := Clock.grid_mul c (.const 1)
  simp only [integralZ_const, KC.smul_def, mul_one, ← KC.ofK_pow, KC.ofK_inj] at e
  rw [e]
  exact (q.pow 3).mono (by push_cast; rarith)

theorem Note.grid_mass {beats : K} (h : Price (-σG) beats) :
    Price (-σG) (Note.grid beats).mass := by
  have t : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  have p : (-σG : ℝ) ≤ 0 := by rarith
  exact price_grid_mass p .zero (((h.sub (.mono .one p)).div t).mono (by rarith))

theorem dilations_mass {c : Catalyst K} (hc : c.Good 1) :
    Price (-τG) c.dilations.mass := by
  have p : (-τG : ℝ) ≤ 0 := by rarith
  have q := hc.count_price
  rw [one_mul] at q
  exact price_grid_mass p .zero (q.sub (.mono .one p))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
