module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs.Shop

/-!
# Warp of a coil

ADS dann for the chirp. Use zero-fee winding (in normalized
variables) to get the warp. Here we pass from the
normalized construction to the actual variables.

* A zero-fee profile tame also in the tails.
* Restoration of slope, inverse, `g` and Legendre data. Careful with
  cheap variable widths, e.g., sharp `g` distortion through changes
  in the launch labels.
* Guards, warp legality and regularity.

The aperture fields themselves, particularly the cheap width of the
light in slope coordinates, require further geometric facts and are
treated later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL
variable [Zoom]

variable {p q : ℝ}

section
variable {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T]

omit [Zoom] in
lemma lift_comp {f : A → B} {g : B → C} (k : Lifts g) (h : Lifts f) :
    Lifts (fun a => g (f a)) :=
  k.comp h (Set.mapsTo_univ _ _)

variable [Arcs A] [Prices A] [Sub A] [Arcs B] [Prices B] [Arcs C]
  {f : A → C}

lemma hol_u (h : UniformZ p f) (a) : HolAt f a := ⟨_, h.hol a⟩

lemma arc_u (h : UniformZ p f) {v} (hv : Visit p v) : Arc (fun t => f (v t)) :=
  h.hol _ hv.arc (fun _ => hv.high)

lemma mono_u (h : UniformZ p f) (hp : p ≤ q) : UniformZ q f :=
  ⟨h.lifts, fun a => (h.hol a).mono (disc_anti hp)⟩

lemma const_u (x : C) : UniformZ p (fun _ : A => x) := ⟨.const _, fun _ => .const _⟩

lemma add_view [Sub B] (h : UniformZ p f) : UniformZ p (fun a : B × A => f a.2) :=
  ⟨lift_comp h.lifts (.snd .id), fun a _ v d => h.hol a.2 v.snd
    (fun _ ht => (mem_disc.mp (d ht)).snd)⟩

lemma drop_view [AddCommGroup B] [Module K B] [Cart B] {g : B × A → C} (h : UniformZ p g) (b : B) :
    UniformZ p (fun a => g (b, a)) :=
  ⟨lift_comp h.lifts (.pair (.const b) .id), fun a _ v d =>
    h.hol (b, a) (.pair (.const b) v) (fun _ ht =>
      (show High p (b - b) by rw [sub_self]; exact .zero).pair (mem_disc.mp (d ht)))⟩

end

variable {a b : Coord K}

/-- Tame scalar warp in normalized variables. -/
structure Trim (f : Coord K → K) : Prop where
  smooth : UniformZ 0 f
  lag (z) : Price 0 (f z - z.2)

namespace Trim

variable [ArcTheory] {f : Coord K → K} (h : Trim f)
include h

lemma dif (a) {v} (hv : Price p v) : Price p (difZ f a v) := by
  have d := ((h.smooth.hol a).sub Hol.id.snd).price_difZ_disc
    (fun _ _ => h.lag _) mem_disc_self hv
  rw [(hol_u h.smooth _).difZ_sub HolAt.id.snd, HolAt.id.difZ_snd, difZ_id,
    zero_add, sub_zero] at d
  simpa only [sub_add_cancel] using d.add hv.snd

lemma near (hp : 0 ≤ p) (d : High p (a - b)) : High p (f a - f b) := by
  simpa only [zero_add] using (h.smooth.hol b).high_sub_of_difZ
    (fun _ _ _ => h.dif _) (d.mono hp) mem_disc_self d

lemma sec (hp : 0 ≤ p) (d : High p (a - b)) {v} (hv : Price 0 v) :
    High p (difZ f a v - difZ f b v) := by
  simpa only [zero_add, sub_zero] using
    ((h.smooth.hol b).hol_difZ_const (.disc _ _) v).high_sub_disc
      (fun _ _ => h.dif _ hv) (d.mono hp) mem_disc_self d

lemma visit (hp : 0 ≤ p) {z} (v : Visit p z) : Visit p (fun t => f (z t)) :=
  ⟨arc_u h.smooth (v.mono hp), fun ht => h.near hp (v.high ht)⟩

end Trim

/-! ## Scaling maps -/

def splitBy (c : K) : K →ₗ[K] K where
  toFun x := x / c
  map_add' _ _ := add_div ..
  map_smul' _ _ := mul_div_assoc ..

def times (c : K) : K →ₗ[K] K where
  toFun x := x * c
  map_add' _ _ := add_mul ..
  map_smul' _ _ := mul_assoc ..

namespace Shop

variable (s : Shop K)

def Key : Launch K →ₗ[K] Launch K where
  toFun := s.key
  map_add' _ _ := by
    ext i; fin_cases i
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · exact add_div ..
  map_smul' _ _ := by
    ext i; fin_cases i
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · exact mul_div_assoc ..

def Af : Coord K →ₗ[K] Coord K :=
  s.Key.prodMap (splitBy s.S)
def Sl : Coord K →ₗ[K] Coord K :=
  s.Key.prodMap (times s.d.χ)

lemma af_dir : s.Af (0, 1) = (1 / s.S) • (0, 1) :=
  Prod.ext ((map_zero s.Key).trans (smul_zero _).symm) (mul_one _).symm

lemma sl_dir : s.Sl (0, 1) = s.d.χ • (0, 1) :=
  Prod.ext ((map_zero s.Key).trans (smul_zero _).symm) (mul_comm ..)

variable {s : Shop K}

namespace Order
variable (h : s.Order)
include h

lemma key_price {l} (d : Price p l) : Price (p - s.launchFee) (s.Key l) := by
  intro i; fin_cases i
  · exact .zero
  · exact .zero
  · exact (d.apply 2).div h.cam.price.low

lemma key_high {l} (d : High (2 * s.fee + p) l) : High (s.buffer + p) (s.Key l) := by
  obtain ⟨t, ht, k⟩ := d
  exact (h.key_price k).high (by price [ht])

lemma af_price (d : Price 0 a) : Price (-s.launchFee) (s.Af a) :=
  ⟨(h.key_price d.fst).mono (by price []), (d.snd.div h.price_S.low).mono (by price [h.start])⟩

lemma sl_price (d : Price 0 a) : Price (-s.launchFee) (s.Sl a) :=
  ⟨(h.key_price d.fst).mono (by price []), (d.snd.mul h.price_χ.price).mono (by price [h.fees])⟩

lemma af_high (d : High (2 * s.fee + p) (a.1 - b.1)) (e : High (s.fee + p) (a.2 - b.2)) :
    High (s.buffer + p) (s.Af a - s.Af b) := by
  rw [← map_sub]
  refine (h.key_high d).pair (show High _ ((a.2 - b.2) / s.S) by zprice [e, h.price_S])

lemma sl_high (d : High (2 * s.fee + p) (a.1 - b.1)) (e : High p (a.2 - b.2)) :
    High (s.buffer + p) (s.Sl a - s.Sl b) := by
  rw [← map_sub]
  exact (h.key_high d).pair (show High _ ((a.2 - b.2) * s.d.χ) by zprice [e, h.price_χ])

lemma visit_sl {z : K → Coord K}
    (d : Visit (2 * s.fee + p) (fun t => (z t).1))
    (e : Visit p (fun t => (z t).2)) :
    Visit (s.buffer + p) (fun t => s.Sl (z t)) :=
  ⟨(d.arc.pair e.arc).linear _, fun ht => h.sl_high (d.high ht) (e.high ht)⟩

lemma sl_disc {a b} (e : a ∈ disc (2 * s.fee) b) : High 0 (s.Sl a - s.Sl b) := by
  have d := mem_disc.mp e
  exact (h.sl_high (p := 0) (d.fst.mono (by price []))
    (d.snd.mono (by price [h.fees]))).mono (by price [h.fees])

lemma af_disc {a b} (e : a ∈ disc (2 * s.fee) b) : High 0 (s.Af a - s.Af b) := by
  have d := mem_disc.mp e
  exact (h.af_high (p := 0) (d.fst.mono (by price []))
    (d.snd.mono (by price [h.fees]))).mono (by price [h.fees])

end Order

section
variable {f : Coord K → K} (h : UniformZ 0 f)
include h

lemma restore (A : Coord K →ₗ[K] Coord K) (T : K →ₗ[K] K)
    (d : ∀ {a b}, a ∈ disc p b → High 0 (A a - A b)) :
    UniformZ p (fun a => T (f (A a))) :=
  ⟨(lift_comp h.lifts (.linear .id A)).linear _,
    fun _ _ v e => (h.hol _ (v.linear _) (fun _ ht => d (e ht))).linear _⟩

variable [ArcTheory]

lemma dif_restore (A : Coord K →ₗ[K] Coord K) (T : K →ₗ[K] K) (a v) :
    difZ (fun a => T (f (A a))) a v = T (difZ f (A a) (A v)) := by
  have k : HolAt (fun a => A a) a := HolAt.id.linear _
  have g := hol_u h (A a)
  rw [(g.comp k).difZ_linear, g.difZ_comp k, HolAt.id.difZ_linear, difZ_id]

lemma dif_restore_axis (A : Coord K →ₗ[K] Coord K) (T : K →ₗ[K] K) {c : K}
    (e : A (0, 1) = c • (0, 1)) (a) :
    difZ (fun a => T (f (A a))) a (0, 1) = T (c * difZ f (A a) (0, 1)) := by
  rw [dif_restore h, e, (hol_u h _).difZ_dir_smul, smul_eq_mul]

end

/-! ## Restoring the warp -/

def dark : Chart K := ⟨0, 0, 0, 0, 0⟩

lemma never {a b} (d : dark.Same a b) : False := (lt_irrefl (0 : K)) d.left

lemma dark_deck (f : Fiddle K) : f.Deck dark := by
  constructor <;> exact fun d => (never d).elim

/-- The normalized results, plus lag prices (`f-id`) in this normalization. -/
structure Current (s : Shop K) : Prop where
  ord : s.Order
  good : Fiddle.Good 0 0 (fun _ : Unit → K => s.fiddle)
  lag_slope (a : Coord K) : Price 0 (s.fiddle.warp.slope a - a.2)
  lag_aff (a : Coord K) : Price 0 (s.fiddle.warp.aff a - a.2)
  lag_g (a : Coord K) : Price 0 (s.fiddle.warp.g a - a.2)
  lifts_sw : Lifts s.sw

namespace Current
variable (h : s.Current)
include h

lemma base : Warp.Quality 0 0 (fun _ : Unit → K => dark) (fun _ => s.fiddle.warp) :=
  h.good.warp (fun _ => dark_deck _)

lemma rich : s.fiddle.Rich 0 := h.good.rich 0

lemma lawful : s.fiddle.warp.Legal dark := h.base.legal 0

lemma slope : Trim s.fiddle.warp.slope := ⟨drop_view h.base.slope 0, h.lag_slope⟩

lemma aff : Trim s.fiddle.warp.aff := ⟨drop_view h.base.aff 0, h.lag_aff⟩

lemma g : Trim s.fiddle.warp.g := ⟨drop_view h.base.g 0, h.lag_g⟩

lemma leg : UniformZ 0 s.fiddle.leg := drop_view h.good.leg 0

lemma u_slope : UniformZ (2 * s.fee) s.warp.slope :=
  restore h.slope.smooth s.Af (splitBy s.d.χ) h.ord.af_disc

lemma u_aff : UniformZ (2 * s.fee) s.warp.aff :=
  restore h.aff.smooth s.Sl (times s.S) h.ord.sl_disc

lemma u_g : UniformZ (2 * s.fee) s.warp.g :=
  restore h.g.smooth s.Sl (splitBy s.d.χ) h.ord.sl_disc

lemma u_leg : UniformZ (2 * s.fee) s.leg :=
  restore h.leg s.Sl (splitBy (s.d.χ ^ 2)) h.ord.sl_disc

lemma price_y {y : K} (hy : Price 0 y) : Price 0 (y * s.d.χ) :=
  (hy.mul h.ord.price_χ.price).mono (by price [h.ord.fees])

lemma price_g (l) {y : K} (hy : Price 0 y) : Price (-s.slack) (s.warp.g (l, y)) :=
  ((h.rich.g_price (s.key l) (h.price_y hy)).div h.ord.price_χ.low).mono (by price [h.ord.fees])

lemma price_leg (l) {y : K} (hy : Price 0 y) : Price (-s.slack) (s.leg (l, y)) :=
  ((h.rich.leg_price (s.key l) (h.price_y hy)).div (h.ord.price_χ.pow 2).low).mono
    (by price [h.ord.fees])

lemma secant (l y z) :
    Price 0 ((s.warp.g (l, y) - s.warp.g (l, z)) / (y - z)) ∧
    Price 0 ((y - z) / (s.warp.g (l, y) - s.warp.g (l, z))) := by
  let g t := s.fiddle.warp.g (s.key l, t * s.d.χ)
  change Price _ ((g y / _ - g z / _) / _) ∧ Price _ (_ / (g y / _ - g z / _))
  rw [← sub_div, div_div, mul_comm s.d.χ, div_div_eq_mul_div, sub_mul]
  exact ⟨h.base.sec_g 0 _ _ _, (h.base.sec_g_inv 0 _ _ _).mono (by rw[neg_zero])⟩

lemma a_g {z : K → Coord K} (hp : 0 ≤ p)
    (d : Visit (2 * s.fee + p) (fun t => (z t).1))
    (e : Visit p (fun t => (z t).2)) :
    Arc (fun t => s.warp.g (z t)) :=
  (arc_u h.g.smooth ((h.ord.visit_sl d e).mono (by price [h.ord.fees, hp]))).linear (splitBy s.d.χ)

section
variable [ArcTheory]

lemma v_aff {z : K → Coord K} (hp : 0 ≤ p)
    (d : Visit (2 * s.fee + p) (fun t => (z t).1))
    (e : Visit p (fun t => (z t).2)) :
    Visit (s.fee + p) (fun t => s.warp.aff (z t)) :=
  ((h.aff.visit (by price [h.ord.fees, hp]) (h.ord.visit_sl d e)).mul_c h.ord.price_S.price).mono
    (by price [])

lemma dif_slope (a) {v} (hv : Price 0 v) :
    Price (-(2 * s.fee)) (difZ s.warp.slope a v) := by
  change Price _ (difZ (fun z => splitBy s.d.χ (s.fiddle.warp.slope (s.Af z))) a v)
  rw [dif_restore h.slope.smooth]
  exact ((h.slope.dif _ (h.ord.af_price hv)).div h.ord.price_χ.low).mono (by price [])

lemma dif_aff (a) {v} (hv : Price 0 v) :
    Price (-(2 * s.fee)) (difZ s.warp.aff a v) := by
  change Price _ (difZ (fun z => times s.S (s.fiddle.warp.aff (s.Sl z))) a v)
  rw [dif_restore h.aff.smooth]
  exact ((h.aff.dif _ (h.ord.sl_price hv)).mul h.ord.price_S.price).mono (by price [h.ord.fees])

lemma slope_der (a) : difZ s.warp.slope a (0, 1) =
    difZ s.fiddle.warp.slope (s.Af a) (0, 1) / s.L :=
  (dif_restore_axis h.slope.smooth s.Af (splitBy s.d.χ) s.af_dir _).trans (by
    change (1 / s.S * _) / _ = _
    rw [one_div, ← div_eq_inv_mul, div_div, S, div_mul_cancel₀ _ h.ord.pos_χ.ne'])

lemma g_der (a) : difZ s.warp.g a (0, 1) = difZ s.fiddle.warp.g (s.Sl a) (0, 1) :=
  (dif_restore_axis h.g.smooth s.Sl (splitBy s.d.χ) s.sl_dir _).trans
    (mul_div_cancel_left₀ _ h.ord.pos_χ.ne')

lemma leg_der (a) : difZ s.leg a (0, 1) = s.warp.g a :=
  (dif_restore_axis h.leg s.Sl (splitBy (s.d.χ ^ 2)) s.sl_dir _).trans (by
    change (_ * _) / _ = s.fiddle.warp.g (s.Sl a) / _
    rw [h.rich.dif_leg, sq, ← div_div, mul_div_cancel_left₀ _ h.ord.pos_χ.ne'])

lemma fine_slope (a) : ExactPrice (-s.fee) (difZ s.warp.slope a (0, 1)) := by
  rw [h.slope_der, h.rich.dif_slope]
  have v := h.ord.speeds (s.Af a)
  zprice [v.dr_price, v.dr_low, h.ord.price_L]

lemma slope_sec (hp : 0 ≤ p) (d : High (2 * s.fee + p) (a.1 - b.1))
    (e : High (s.fee + p) (a.2 - b.2)) :
    High p (s.warp.slope a - s.warp.slope b) ∧
    High (-s.fee + p) (difZ s.warp.slope a (0, 1) - difZ s.warp.slope b (0, 1)) := by
  have w := h.ord.af_high d e
  have hp' : 0 ≤ s.buffer + p := by price [h.ord.fees, hp]
  constructor
  · change High _ (s.fiddle.warp.slope (s.Af a) / _ - s.fiddle.warp.slope (s.Af b) / _)
    rw [← sub_div]
    zprice [h.slope.near hp' w, h.ord.price_χ]
  · rw [h.slope_der, h.slope_der, ← sub_div]
    zprice [h.slope.sec hp' w (v := (0, 1)) (.pair .zero .one), h.ord.price_L, h.ord.fees]

lemma g_sec (hp : 0 ≤ p) (d : High (2 * s.fee + p) (a.1 - b.1)) (e : High p (a.2 - b.2)) :
    High p (s.warp.g a - s.warp.g b) ∧
    High p (difZ s.warp.g a (0, 1) - difZ s.warp.g b (0, 1)) := by
  have w := h.ord.sl_high d e
  have hp' : 0 ≤ s.buffer + p := by price [h.ord.fees, hp]
  constructor
  · change High _ (s.fiddle.warp.g (s.Sl a) / _ - s.fiddle.warp.g (s.Sl b) / _)
    rw [← sub_div]
    zprice [h.g.near hp' w, h.ord.price_χ]
  · rw [h.g_der, h.g_der]
    exact (h.g.sec hp' w (.pair .zero .one)).mono (by price [h.ord.fees])

end

lemma slope_aff (l y) : s.warp.slope (l, s.warp.aff (l, y)) = y := by
  change s.fiddle.warp.slope (s.key l, s.fiddle.warp.aff (s.key l, y * _) * s.S / s.S) / _ = _
  rw [mul_div_cancel_right₀ _ h.ord.pos_S.ne', h.lawful.slope_aff,
    mul_div_cancel_right₀ _ h.ord.pos_χ.ne']

lemma aff_slope (l y) : s.warp.aff (l, s.warp.slope (l, y)) = y := by
  change s.fiddle.warp.aff (s.key l, s.fiddle.warp.slope (s.key l, y / _) / s.d.χ * s.d.χ) * _ = _
  rw [div_mul_cancel₀ _ h.ord.pos_χ.ne', h.lawful.aff_slope, div_mul_cancel₀ _ h.ord.pos_S.ne']

lemma delay_bend (a : Coord K) : s.delay s.fiddle.warp (s.warp.bend a) = a.2 - s.sw a.1 :=
  congrArg (· - s.sw a.1) (h.aff_slope a.1 a.2)

lemma mono_slope (l) : StrictMono fun y => s.warp.slope (l, y) :=
  fun _ _ d => (div_lt_div_iff_of_pos_right h.ord.pos_χ).mpr
    (h.lawful.strictMono_slope _ ((div_lt_div_iff_of_pos_right h.ord.pos_S).mpr d))

lemma mono_g (l) : StrictMono fun y => s.warp.g (l, y) :=
  fun _ _ d => (div_lt_div_iff_of_pos_right h.ord.pos_χ).mpr
    (h.lawful.strictMono_g _ (mul_lt_mul_of_pos_right d h.ord.pos_χ))

lemma mono_aff (l) : StrictMono fun y => s.warp.aff (l, y) := by
  intro y z d
  apply (h.mono_slope l).lt_iff_lt.mp
  rwa [h.slope_aff, h.slope_aff]

end Current

/-! ## Ruling invariance -/

structure Moved (a b : Coord K) : Prop where
  key : a.1 2 = b.1 2
  time : a.2 = b.2

namespace Moved
variable (m : Moved a b) (s : Shop K)
include m

lemma af : s.af a = s.af b := by rw [Shop.af, Shop.af, Shop.key, Shop.key, m.key, m.time]
lemma sl : s.sl a = s.sl b := by rw [Shop.sl, Shop.sl, Shop.key, Shop.key, m.key, m.time]

lemma slope : s.warp.slope a = s.warp.slope b :=
  congrArg (fun z => s.fiddle.warp.slope z / s.d.χ) (m.af s)
lemma g : s.warp.g a = s.warp.g b :=
  congrArg (fun z => s.fiddle.warp.g z / s.d.χ) (m.sl s)
lemma aff : s.warp.aff a = s.warp.aff b :=
  congrArg (fun z => s.fiddle.warp.aff z * s.S) (m.sl s)
lemma leg : s.leg a = s.leg b :=
  congrArg (fun z => s.fiddle.leg z / s.d.χ ^ 2) (m.sl s)

lemma delay : s.delay s.fiddle.warp a = s.delay s.fiddle.warp b := by
  simp only [Shop.delay, m.sl, sw, highMark, Chord.crest, m.key]

lemma plus : s.warp.plus a = s.warp.plus b :=
  congrArg (dn _) (m.delay s)
lemma minus : s.warp.minus a = s.warp.minus b :=
  congrArg (up _) (m.delay s)

lemma bend : Moved (s.warp.bend a) (s.warp.bend b) := ⟨m.key, m.slope s⟩

end Moved

lemma slide_moved (c : Chord K) (t z : K) (a) : Moved (c.slide t z a) a :=
  ⟨slide_two .., rfl⟩

/-! ## Guards and final width -/

section
open ZoomCalc.K.smoothTransition

lemma up_range (e : Rim K) (x : K) : up e x ∈ Set.Icc 0 1 := ⟨nonneg _, le_one _⟩

lemma dn_range (e : Rim K) (x : K) : dn e x ∈ Set.Icc 0 1 :=
  ⟨sub_nonneg.mpr (up_range _ _).2, sub_le_self _ (up_range _ _).1⟩

lemma up_mono {e : Rim K} (h : e.1 < e.2) : Monotone (up e) :=
  fun _ _ d => K.smoothTransition.monotone
    ((div_le_div_iff_of_pos_right (sub_pos.mpr h)).mpr (sub_le_sub_right d _))

lemma dn_anti {e : Rim K} (h : e.1 < e.2) : Antitone (dn e) :=
  fun _ _ d => sub_le_sub_left (up_mono h d) _

lemma lifts_up (e : Rim K) : Lifts (up e) := by
  unfold up; simp only [div_eq_mul_inv]
  exact ((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition

end

def SoundDeck (c : Chart K) := ∀ {a b}, c.Same a b → Moved a b

namespace Current
variable (h : s.Current) {c : Chart K}
include h

lemma mono_delay (l) : Monotone fun y => s.delay s.fiddle.warp (l, y) :=
  fun _ _ d => sub_le_sub_right ((h.mono_aff l).monotone d) _

lemma legal (d : SoundDeck c) : s.warp.Legal c where
  slope_aff := h.slope_aff
  aff_slope := h.aff_slope
  strictMono_slope := h.mono_slope
  strictMono_g := h.mono_g
  plus _ := dn_range ..
  minus _ := up_range ..
  antitone_plus l _ _ e :=
    dn_anti (show s.H < 2 * s.H by linarith only [h.ord.pos_H]) (h.mono_delay l e)
  monotone_minus l _ _ e :=
    up_mono (show -(2 * s.H) < -s.H by linarith only [h.ord.pos_H]) (h.mono_delay l e)
  deck_slope same := (d same).slope _
  deck_g same := ((d same).bend s).g _
  deck_plus same := ((d same).bend s).plus _
  deck_minus same := ((d same).bend s).minus _

lemma lifts_delay : Lifts (s.delay s.fiddle.warp) :=
  h.u_aff.lifts.sub (lift_comp h.lifts_sw (.fst .id))

lemma lifts_minus : Lifts s.warp.minus :=
  lift_comp (f := s.delay s.fiddle.warp) (lifts_up _) h.lifts_delay
lemma lifts_plus : Lifts s.warp.plus :=
  (LiftsOn.const _).sub (lift_comp (lifts_up _) h.lifts_delay)

variable [ArcTheory] [ElemTheory]

lemma guards_arc {z : K → Coord K}
    (d : Visit (2 * s.fee + s.buffer) (fun t => (z t).1))
    (e : Visit s.buffer (fun t => (z t).2)) :
    Arc (fun t => s.warp.plus (z t)) ∧ Arc (fun t => s.warp.minus (z t)) := by
  have w : Visit (s.buffer + s.fee) (fun t => s.delay s.fiddle.warp (z t)) :=
    ((h.v_aff (by price [h.ord.fees]) d e).mono (by price [])).sub (h.ord.visit_sw d)
  exact ⟨w.dn h.ord.gap_plus, w.up h.ord.gap_minus⟩

lemma guards_whole :
    UniformZ (2 * s.fee + s.buffer) s.warp.plus ∧ UniformZ (2 * s.fee + s.buffer) s.warp.minus := by
  have g {z} (v : Visit (2 * s.fee + s.buffer) z) :=
    h.guards_arc v.fst (v.snd.mono (by price [h.ord.fees]))
  exact ⟨⟨h.lifts_plus, fun _ _ v d => (g (.of_disc v d)).1⟩,
    ⟨h.lifts_minus, fun _ _ v d => (g (.of_disc v d)).2⟩⟩

omit h [ArcTheory] [ElemTheory] in
lemma cheap {f : Coord K → K} (l : Launch K) (lift : Lifts f)
    (arc : ∀ {y}, Visit p y → Arc (fun t => f (l, y t))) :
    UniformZ p (fun y => f (l, y)) :=
  ⟨lift_comp lift (.pair (.const l) .id), fun _ _ v d => arc (.of_disc v d)⟩

lemma fine_plus (l) : UniformZ s.slack (fun y => s.warp.plus (l, y)) :=
  cheap l h.lifts_plus (fun {y} d =>
    (h.guards_arc (z := fun t => (l, y t)) (.const _) (d.mono (by price [h.ord.fees]))).1)

lemma fine_minus (l) : UniformZ s.slack (fun y => s.warp.minus (l, y)) :=
  cheap l h.lifts_minus (fun {y} d =>
    (h.guards_arc (z := fun t => (l, y t)) (.const _) (d.mono (by price [h.ord.fees]))).2)

omit [ArcTheory] [ElemTheory] in
lemma fine_g (l) : UniformZ s.slack (fun y => s.warp.g (l, y)) :=
  cheap l h.u_g.lifts (fun {y} d => h.a_g (z := fun t => (l, y t))
    (by price [h.ord.fees]) (.const _) d)

omit h [ElemTheory] in
lemma viewed {A B C : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {f : B → C} {z : A × B} (hf : HolAt f z.2) (v : A × B) :
    difZ (fun x => f x.2) z v = difZ f z.2 v.2 := by
  rw [hf.difZ_comp (f := fun x : A × B => x.2) HolAt.id.snd v, HolAt.id.difZ_snd, difZ_id]

lemma quality {ρ : Type} [Finite ρ] (d : SoundDeck c)
    (hp : 2 * s.fee + s.buffer ≤ p) (hq : 0 ≤ q) :
    Warp.Quality p q (fun _ : ρ → K => c) (fun _ => s.warp) := by
  have e : 2 * s.fee ≤ p := by price [hp, h.ord.fees]
  refine {
    legal _ := h.legal d
    slope := add_view (mono_u h.u_slope e)
    aff := add_view (mono_u h.u_aff e)
    g := add_view (mono_u h.u_g e)
    plus := add_view (mono_u h.guards_whole.1 hp)
    minus := add_view (mono_u h.guards_whole.2 hp)
    dif_slope := ?_
    dif_aff := ?_
    sec_g _ l y z := (h.secant l y z).1
    sec_g_inv _ l y z := (h.secant l y z).2.mono (by price [hq]) }
  · intro z v hv
    rw [viewed (hol_u h.u_slope z.2)]
    exact (h.dif_slope _ hv.snd).mono (neg_le_neg e)
  · intro z v hv
    rw [viewed (hol_u h.u_aff z.2)]
    exact (h.dif_aff _ hv.snd).mono (neg_le_neg e)

end Current
end Shop

/-! ## Preparing assembly

Most of the coil structure and laws that don't yet involve
the aperture geometry. Work with a placeholder also for the chart
inversion: inputs to the chart are just the shop's light and positions.
-/

namespace Shop
open Stave
open scoped Matrix

structure Case where
  t : Taper K
  e : Bool
  base : Chart K

variable (s : Shop K) (j : Case)

def chart := { j.base with pos := s.pos j.e, light := s.light j.t }

def wng := s.wing j.t (s.chart j)

def coil : Coil :=
  ⟨s.pat, s.toThread, j.t, j.e, s.spindle (s.wng j), s.chord⟩

/-- Settings before chart inversion and deck checks. -/
structure Prep : Prop where
  current : s.Current
  taper : j.t.Good s.pat
  raw : ∃ (r : Hy (Shop ℝ)) (ρ : K → Hy ℝ) (tr : Hy (Taper ℝ)), s.Sound r ρ ∧ j.t.Renders tr

lemma partners (j' : Case) : (s.coil j).Partners (s.coil j') :=
  ⟨Eq.refl s.chord, Eq.refl s.warp, Eq.refl s.leg, Eq.refl s.fine, Eq.refl s.knit⟩

lemma plain : (s.wng j).Plain :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma periods : (s.wng j).Periods := by
  constructor <;> exact fun _ _ _ => rfl

lemma send (z a) : (s.wng j).send z a = z := add_zero _
lemma recv (z a) : (s.wng j).recv z a = z := add_zero _
lemma enter (z a) : (s.wng j).enter z a = a := add_zero _
lemma leave (z a) : (s.wng j).leave z a = a := add_zero _

private lemma sec_id {q} (hq : 0 ≤ q) (z v : K) :
    Price (-q) ((z - v) / (z - v)) := by
  by_cases h : z - v = 0
  · rw [h, zero_div]; exact .zero
  · rw [div_self h]; exact Price.one.mono (neg_nonpos.mpr hq)

variable {s : Shop K} {j : Case} {r : Gear}

lemma diagram (hr : (s.coil j).Fits r) : (s.wng j).Diagram r where
  enter_zero := s.enter j _
  leave_enter _ _ := by rw [leave, enter]
  enter_leave _ _ := by rw [enter, leave]
  skew _ _ := .zero
  unskew _ _ := .zero
  drift _ _ := (sub_self (0 : K)).symm
  send_zero := s.send j _
  recv_send _ _ := by rw [recv, send]
  send_recv _ _ := by rw [send, recv]
  mono _ := by simp only [send]; exact fun _ _ h => h
  send_sec _ _ _ := by rw [send, send]; exact sec_id hr.offset ..
  recv_sec _ _ _ := by rw [recv, recv]; exact sec_id hr.offset ..
  send_port _ := by rw [send]; exact hr.port.trans (by norm_num)

namespace Prep
variable (h : s.Prep j) {y : K} {l : Launch K}
include h

lemma ord : s.Order := h.current.ord

lemma labels (hy : s.Center y) (hl : s.Pure y l) : (s.coil j).Labels y l :=
  ⟨h.ord.center_eq hy hl, h.ord.crest_eq hy hl, h.ord.azim_eq hy hl, h.ord.tilt_eq hy hl⟩

lemma crest (hy : s.Center y) (hl : s.Pure y l) :
    (s.coil j).crest l = s.highMark y l :=
  congrArg (· / s.dia) (h.ord.crest_eq hy hl)

lemma depth (hy : s.Center y) (ha : s.Wavy y a) :
    (s.coil j).depth a = (s.chord y).pos a 2 :=
  congrFun (h.ord.play_eq hy ha) 2

lemma switch (hl : (s.coil j).Pure l) : (s.coil j).switch l = s.sw l := by
  obtain ⟨y, hy, d⟩ := hl
  rw [Coil.switch, (h.labels hy d).center, h.crest hy d, h.ord.sw_eq hy d]
  rfl

lemma place [ArcTheory] (hy : s.Center y) (ha : s.Wavy y a) :
    (s.coil j).Placement y a where
  play := h.ord.play_eq hy ha
  pos := by
    change s.pos j.e a = land s.b j.e (s.play a)
    rw [h.ord.play_eq hy ha, h.ord.pos_eq _ hy ha]
  w _ := h.ord.w_eq hy ha
  pol _ := h.ord.pol_eq hy ha
  slope := (h.ord.calibration h.current.rich hy ha).1

lemma signature [ArcTheory] (ha : (s.coil j).Wavy a) : (s.coil j).Signature a := by
  obtain ⟨y, hy, d⟩ := ha
  have e := (h.ord.calibration h.current.rich hy d).2
  exact ⟨e.1, e.2⟩

lemma coherent (hy : s.Center y) : (s.coil j).Coherent y where
  knit := ⟨s.loom y, fun _ => h.ord.knit_eq hy⟩
  fine := ⟨s.hem y, fun _ => h.ord.fine_eq hy⟩
  knit_period {l t z} hl per i := by
    change IntK (s.knit (l + (s.chord y).shift t z) i - s.knit l i)
    rw [h.ord.knit_eq hy (pure_shift hl (s.chord y) t z), h.ord.knit_eq hy hl,
      Matrix.mulVec_add, Pi.add_apply, add_sub_cancel_left]
    exact (h.ord.period hy).knit per i
  mask_period {l t z} hl per _ := by
    let m := (s.chord y).shift t z
    change IntK (s.ratio * s.u (l + m) + s.fine (l + m) - (s.ratio * s.u l + s.fine l))
    have u : s.u (l + m) = s.u l + s.u m := mul_add ..
    rw [u, mul_add, h.ord.fine_eq hy hl, h.ord.fine_eq hy (pure_shift hl (s.chord y) t z),
      dotProduct_add, add_add_add_comm, add_sub_cancel_left]
    exact (h.ord.period hy).mask per
  slope {a} _ t z := (slide_moved (s.chord y) t z a).slope s
  g {a} _ t z := (slide_moved (s.chord y) t z a).g s
  leg {a} _ t z := (slide_moved (s.chord y) t z a).leg s

lemma overhead (d : s.Clear j.t p) : 2 * s.fee + s.buffer ≤ p := by
  price [Clear.fee d, h.ord.fees]

lemma twice (d : s.Clear j.t p) : 2 * s.fee ≤ p := by price [h.overhead d, h.ord.fees]

lemma cheaper (d : s.Clear j.t p) : s.launchFee ≤ p := h.ord.t2.le.trans (h.twice d)

end Prep

section
variable [ArcTheory] {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma dif_lin {f : A → B} (L : A →ₗ[K] B) {x} (e : Set.EqOn f L (disc p x)) (v) :
    difZ f x v = L v := by
  have eq := difZ_congr (f := f) (g := fun z => L z) (x := x)
    (Filter.mem_of_superset (disc_mem_nhdsZ p) e) v
  rwa [HolAt.id.difZ_linear, difZ_id] at eq

variable (s) in
lemma dif_phase (k : A →ₗ[K] K) (x v) :
    difZ (fun z => s.scale ^ 2 * k z) x v = s.scale ^ 2 * k v :=
  dif_lin ((s.scale ^ 2) • k) (p := 0) (fun _ _ => rfl) v

end

namespace Prep
variable (h : s.Prep j) {y : K} {l : Launch K} [ArcTheory]
include h

lemma mesh_eq (hy : s.Center y) (hl : s.Pure y l) : (s.wng j).mesh l = s.loom y := by
  ext i k
  have eq : difZ s.knit l (Pi.single k 1) = s.loom y *ᵥ Pi.single k 1 :=
    dif_lin (s.loom y).mulVecLin (fun _ d => h.ord.knit_eq hy (pure_disc hl d)) _
  rw [Matrix.mulVec_single_one] at eq
  exact congrFun eq i

lemma mesh (hr : (s.coil j).Fits r) (hl : (s.coil j).Pure l) : (s.wng j).Mesh r l := by
  obtain ⟨y, hy, hl⟩ := hl
  have m := (h.ord.period hy).prices hr.stitch
  have d := h.twice hr.fee
  have b : 0 ≤ r.b := by price [d, h.ord.fees]
  constructor
  · rw [h.mesh_eq hy hl]; exact m.loom.mono (by price [d])
  · rw [h.mesh_eq hy hl]; exact m.det.mono (by price [b])
  · rw [h.mesh_eq hy hl]; exact m.inv.mono (by price [b])
  · intro v hv
    rw [h.mesh_eq hy hl]
    change s.knit (l + v) = s.knit l + _
    have p : s.Pure y (l + v) :=
      pure_disc hl (mem_disc.mpr (by rw [add_sub_cancel_left]; exact hv.mono d))
    rw [h.ord.knit_eq hy p, h.ord.knit_eq hy hl, Matrix.mulVec_add]

variable {ρ : Type} [Finite ρ]
local notation "V" => (ρ → K)

lemma rates (hr : (s.coil j).Fits r) (hl : (s.coil j).Pure l) (z : V) :
    Wing.Rates r (fun _ => s.wng j) z l := by
  obtain ⟨y, hy, hl⟩ := hl
  have m := (h.ord.period hy).prices hr.stitch
  have d := h.twice hr.fee
  let k := LinearMap.snd K V (Launch K)
  have near {w} (hw : w ∈ disc (2 * s.fee) (z, l)) : s.Pure y w.2 :=
    pure_disc hl (mem_disc.mp hw).snd
  constructor
  · intro v _
    change Price _ (difZ (fun _ => (0 : K)) (z, l) v)
    rw [difZ_const]; exact .zero
  · intro v hv
    change Price _ (difZ (fun x => s.knit (k x)) (z, l) v)
    rw [dif_lin ((s.loom y).mulVecLin.comp k) (fun _ d => h.ord.knit_eq hy (near d))]
    change Price _ (s.loom y *ᵥ v.2)
    zprice [m.loom, hv.snd, d]
  · intro v hv
    change Price _ (difZ (fun x => s.fine (k x)) (z, l) v)
    rw [dif_lin ((dotProductBilin K K (s.hem y)).comp k) (fun _ d => h.ord.fine_eq hy (near d))]
    change Price _ (s.hem y ⬝ᵥ v.2)
    zprice [m.hem, hv.snd, d]
  · intro t v hv
    let f := (LinearMap.proj 0).comp (k.comp (LinearMap.snd K K _))
    change Price _ (difZ (fun w => s.scale ^ 2 * f w) (t, z, l) v)
    rw [dif_phase]
    zprice [h.ord.price_scale.val, (show Price 0 (f v) from hv.snd.snd.apply 0), d, h.ord.fees]

end Prep

lemma strip {A B X Y : Type} [Reps A X] [Reps B Y] [Arcs A] [Arcs B] [Prices A] [Sub A]
    {f : A → B} (hf : UniformZ r.b f) :
    Wing.Strip r (fun x : K × A => f x.2) :=
  ⟨lift_comp hf.lifts (.snd .id), fun _ x _ g d => hf.hol x g.snd (fun _ ht => (d ht).2)⟩

lemma ease_chart {ρ : Type} {c : (ρ → K) → Chart K} {e}
    (h : Chart.Quality p e c) (d : e ≤ q) : Chart.Quality p q c where
  dif_pos lt _ hv := (h.dif_pos lt hv).mono (neg_le_neg d)
  dif_back lt m _ hv := (h.dif_back lt m hv).mono (neg_le_neg d)
  __ := h

lemma bright_pos {x : K} (h : Bright x) : 0 < x := by
  obtain ⟨t, ht, d⟩ := h
  exact lt_of_lt_of_le (by simpa only [map_zero] using K.real_strictMono ht) d

namespace Prep
variable [ArcTheory] [ElemTheory] (h : s.Prep j)
include h

lemma displays (d : (s.coil j).Clear p) : (s.coil j).Displays p := by
  obtain ⟨_, _, _, g, _⟩ := h.raw
  have w := h.cheaper d
  exact ⟨mono_u g.play_form.uni w, mono_u g.center_form.uni w, mono_u g.crest_form.uni w,
    mono_u g.azim_form.uni w, mono_u g.tilt_form.uni w⟩

lemma pos : UniformZ s.launchFee (s.pos j.e) := by
  obtain ⟨_, _, _, g, _⟩ := h.raw
  exact (g.pos_form _).uni

lemma light (d : s.Clear j.t p) : UniformZ (p - s.slack) (s.light j.t) := by
  obtain ⟨_, _, _, g, t⟩ := h.raw
  exact (g.light_form d t).uni

lemma quality (lit : (s.coil j).Lit) (deck : SoundDeck (s.chart j))
    (hr : (s.coil j).Fits r) {ρ : Type} [Finite ρ]
    (chart : Chart.Quality r.b (1000 * s.cost) (fun _ : ρ → K => s.chart j)) :
    Wing.Quality r (fun _ : ρ → K => s.wng j) := by
  obtain ⟨_, _, _, g, t⟩ := h.raw
  have o := h.overhead hr.fee
  have e := h.twice hr.fee
  have l := h.cheaper hr.fee
  refine {
    chart := ease_chart chart (by price [e, h.ord.fees])
    warp := h.current.quality deck o hr.warp
    rates := ?_
    leg := add_view (mono_u h.current.u_leg e)
    theta := const_u 0
    shine := mono_u g.shine_form.snap e
    canvas := mono_u (g.canvas_form hr.fee t).snap
      (show r.b - s.slack ≤ r.b by price [h.ord.fees])
    hinge := mono_u g.hinge_form.snap o
    knit := mono_u g.knit_form.snap l
    fine := mono_u g.fine_form.snap l
    q := const_u s.Q
    p := const_u s.P
    skew := strip (const_u 0)
    unskew := strip (const_u 0)
    drift := strip (const_u 0)
    undrift := strip (const_u 0)
    u := strip (g.u_form _).snap
    w := strip (mono_u g.w_form.snap l)
    pol := strip (mono_u g.pol_form.snap l) }
  intro v a ha
  obtain ⟨y, hy, d⟩ := lit.wavy (bright_pos ha)
  exact h.rates hr ⟨y, hy, d.1⟩ v

end Prep
end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs
