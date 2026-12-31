module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Vault
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawGhostCodec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Wick and service for the warm solve

**Part 1. Edge background as a lamp**

For the spectral constraint correction in the warm solve:
the beacon is a nonstationary background, but
it has slow coefficients (also their derivatives), after undoing
the scale. Thus we can call on the "lantern" part of the load
theory to expand the coefficients themselves in spectral form.

* `Drive.Warm.alive`, `still_water` for the beacon, and scale properties
  of its jet data.
* `Fire.Shines`: width, price, mirror, exact synthesis.
* The encoded head is genuine, `Fire.lamp_sample`: dialing the spectrum
  translates *all* the head data by a fixed time. This uses the fast-only
  support from the expansion.
* With positive-degree data for a lamp we have a good sheet, usable
  for density recipes, and we propagate width.
* `Flame.Fuel` is the toolkit: in particular `meter` (properties
  `Gauze` of each decoded barometer coefficient) and `lamp_price`
  (sensitivity of lamp inputs).

**Part 2. Warm raw solve: operating the load and wick**

The service needed for the warm solver in `Vault`. We spend the
capabilities granted by loading and quiet solving. We also
connect the hypothesis lists for harvest and economics.

* `Drive.Warm.amber`, `amber_prior`: quality of the quiet and active
  spectral tables sent to loading at each iteration of the solve.
  Use an improved `gap` when calling at a wet degree, to pass the
  intermediate `Pier` shortness test.
* `Drive.WickIn`: hypotheses on a call of the quiet edge solve,
  based on the width properties of `gaugeMeter` and suited
  to our use during the iteration. We show that we have all
  these hypotheses (`Drive.Warm.lit`).
* `Drive.Warm.service`: key to the induction for the loaded solver.
* `Drive.Warm.cache`, `wax`: obtain the toolkit of economics.
  Includes `bulb`, the pricing rule on the settle call.
* `Drive.Warm.story`: for recovery; the settling maintains the
  surface equation throughout the half interval in use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-! ## Part 1. Edge background as a lamp -/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

set_option synthInstance.maxSize 1000

variable {s : Stage} {b : Book} {c : Chamber} {w : ℝ} {R : Drive s b}

theorem wickAlpha (s : Stage) : s.α ≠ 0 := (mon_pos _).ne'

namespace Drive.Warm

variable (W : R.Warm c w)
include W

theorem hush : Room.Whisper s R.G c.b c.shh := by
  obtain ⟨_, _, t⟩ := W.ticket
  exact t.whisper

theorem hon (X) : High 0 (c.b X - R.G.g X) :=
  (W.hush.beacon.close.apply X).high (by xpay s.weight_pos [])

theorem fund_b (X) : Price 0 (c.b X) := by
  rw [← sub_add_cancel (c.b X) (R.G.g X)]
  exact (W.hon X).price.add (W.pilot.timber.g_price.apply X)

variable [ArcTheory]

theorem lit_det (X) : (c.b X).det < 0 ∧ ExactPrice 0 (c.b X).det := by
  let M := R.G.g X
  have dp : ExactPrice 0 M.det := W.pilot.timber.valid.det X
  have dg : High 0 ((c.b X).det - M.det) := by
    have t := (Hol.id.detZ (U := disc 0 M)).high_sub_disc (p := 0) (fun z hz => by
      have z0 : Price 0 z := sub_add_cancel z M ▸ (mem_disc.mp hz).price.add
        (W.pilot.timber.g_price.apply X)
      simpa only [mul_zero] using z0.detZ)
      (mem_disc.mpr (W.hon X)) mem_disc_self (W.hon X)
    simpa using t
  constructor
  · have n : M.det < 0 := W.pilot.timber.valid.neg X
    have := (abs_lt.mp (dg.abs_lt dp.low)).2
    rw [abs_of_neg n] at this
    linarith
  · simpa using dp.add dg

theorem awake : (Soft.replace R.G c.b).Live where
  sym := W.hush.beacon.sym
  reg := .of_uniform W.hush.uniform
  neg X := (W.lit_det X).1
  det X := (W.lit_det X).2

variable [ProfileTheory]

theorem alive : (R.beacon c).Live :=
  W.awake.fieldLive.pen (wickAlpha s)

theorem still_water {X : K4} (h : X 2 = drip s) :
    (R.beacon c).Vacuum X := by
  apply (W.awake.fieldLive.pen_vacuum (wickAlpha s) _).2
  apply W.hush.beacon.vacuum
  change High _ (s.α * X 2)
  rw [h, drip, mul_div_cancel₀ _ (wickAlpha s)]
  exact (Price.mon _).high (by xpay s.weight_pos [])

end Drive.Warm

namespace Fire

abbrev width (s : Stage) := s.fy (0.7 * s.b')
abbrev loss (s : Stage) := -(Palette.thickLoss s)

structure Ember (s : Stage) (p : ℝ) (f : K4 → KC) : Prop where
  uniform : UniformZ (width s) f
  price : Price p f
  real (X) : conj (f X) = f X
  lattice (y a b k) : IntK k → IntK (s.fast * (s.ct * a / (2 * K.pi) + s.τ * k)) →
    f (y + shift4 a b k) = f y

abbrev Slow (s : Stage) (p : ℝ) (f : K4 → KC) :=
  Ember s p (f ∘ dil s.α⁻¹)

variable {p : ℝ} {f : K4 → KC}

theorem Ember.mono (h : Ember s p f) {q} (hq : q ≤ p) :
    Ember s q f :=
  { h with price := h.price.mono hq }

theorem price_dil (s : Stage) (j) :
    Price 0 (dilWeight s.α j) := by
  have ha : Price 0 s.α := (Price.mon _).mono (by xpay s.weight_pos [])
  fin_cases j
  · exact ha
  · change Price 0 (s.α ^ 2)
    simpa using ha.pow 2
  · exact ha
  · exact Price.one

theorem dil_back (s : Stage) (X) : dil s.α (dil s.α⁻¹ X) = X := by
  rw [← dil_mul, mul_inv_cancel₀ (wickAlpha s), dil_one]

theorem back_dil (s : Stage) (X) : dil s.α⁻¹ (dil s.α X) = X := by
  rw [← dil_mul, inv_mul_cancel₀ (wickAlpha s), dil_one]

section
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Ember.dif (h : Ember s p f) {v : K4} (hv : Price 0 v) :
    Ember s (p - width s) (fun X => difZ f X v) where
  uniform := h.uniform.difZ_dir v
  price := by simpa only [add_zero] using h.uniform.price_difZ h.price hv
  real X := by
    let L : KC →ₗ[K] KC :=
      { toFun := conj
        map_add' := map_add _
        map_smul' := by intros; simp [Algebra.smul_def] }
    have r : (fun Y => L (f Y)) = f := funext h.real
    change L _ = _
    simpa only [r] using ((h.uniform.holAt X).difZ_linear L v).symm
  lattice y a b k hk ha := by
    have q : HasDifZ (fun x => x + shift4 a b k) y v v := by
      simpa using HasDifZ.id.add (HasDifZ.const (x := y) (v := v) (shift4 a b k))
    have r : (fun x => f (x + shift4 a b k)) = f :=
      funext fun x => h.lattice x _ _ _ hk ha
    simpa only [r] using (q.comp (h.uniform.holAt _)).difZ.symm

theorem Slow.D (h : Slow s p f) (j) :
    Slow s (p - width s) (Cal.D j f) := by
  let F := f ∘ dil s.α⁻¹
  let v : K4 := Pi.single j 1
  let L : K4 →ₗ[K] K4 :=
    { toFun := dil s.α
      map_add' := by intros; ext i; exact mul_add ..
      map_smul' := by intros; ext i; exact mul_left_comm .. }
  have hp : Price 0 (dil s.α v) := by
    refine price_pi_iff.mpr fun i => ?_
    by_cases r : i = j
    · subst i; simpa [dil, v] using price_dil s j
    · simp [dil, v, r, Price.zero]
  have e : (Cal.D j f) ∘ dil s.α⁻¹ = (fun X => difZ F X (dil s.α v)) := by
    funext X
    let x := dil s.α⁻¹ X
    have l : HasDifZ (dil s.α) x v (dil s.α v) := HasDifZ.id.linear L
    have t := (l.comp (g := F) (h.uniform.holAt _)).difZ
    have r : (fun y => F (dil s.α y)) = f := by funext; simp only [F, Function.comp_apply, back_dil]
    rw [r, dil_back s X] at t
    exact t
  unfold Slow
  rw [e]
  exact h.dif hp
end

section
variable (W : R.Warm c w)

abbrev blue (s : Stage) := -(s.fy 3)

private theorem gas_eq (i j) :
    (fun X => (R.beacon c).g (dil s.α⁻¹ X) i j) =
    (fun X => (dilWeight s.α i * dilWeight s.α j / s.α ^ 2) * c.b X i j) := by
  funext X
  change (_ : K) * c.b (dil s.α _) i j = _
  rw [dil_back]

include W

theorem coherent : UniformZ (width s) ((R.beacon c).g ∘ dil s.α⁻¹) := by
  have u := W.hush.uniform.mono' (show _ ≤ width s from by xpay s.weight_pos [])
  refine .matrix (fun i j => ?_)
  simp only [Function.comp_apply]
  rw [gas_eq]
  exact (UniformZ.const _).mul' (u.entry i j)

theorem echoes (y a b k) (hk : IntK k)
    (ha : IntK (s.fast * (s.ct * a / (2 * K.pi) + s.τ * k))) :
    (R.beacon c).g (dil s.α⁻¹ (y + shift4 a b k)) = (R.beacon c).g (dil s.α⁻¹ y) := by
  ext i j
  rw [congrFun (gas_eq i j) _, congrFun (gas_eq i j) y,
    W.hush.beacon.lattice _ _ _ _ hk ha]

theorem scaled (i j) :
    Slow s (blue s) (fun X => (R.beacon c).gc X i j) where
  uniform := ((coherent W).entry i j).ofK
  price := price_pi_iff.mpr fun X => by
    have a := (ExactPrice.mon (s.fy ((1 - s.β) / 2)))
    have z : Price (blue s) ((R.beacon c).g (dil s.α⁻¹ X) i j) := by
      rw [congrFun (gas_eq i j) X, div_eq_mul_inv]
      refine ((((price_dil s i).mul (price_dil s j)).mul (a.pow 2).inv.price).mul
        ((W.fund_b X).entry i j)).mono ?_
      xpay s.weight_pos []
    exact z.ofK
  real X := KC.conj_ofK _
  lattice y a b k hk ha := by
    simp only [Function.comp_apply, Rest.gc, echoes W _ _ _ _ hk ha]

theorem fire_free :
    Slow s (loss s) (fun _ => ((R.beacon c).lam : KC)) where
  uniform := .const _
  price := price_pi_iff.mpr fun _ => by
    have a := Price.mon (s.fy ((1 - s.β) / 2))
    have z := (a.pow 2).mul W.pilot.timber.lam_price
    exact z.ofK.mono (by xpay s.weight_pos [])
  real _ := KC.conj_ofK _
  lattice _ _ _ _ _ _ := rfl

variable [ProfileTheory] [ArcTheory]

theorem glass_di :
    Slow s (loss s) (fun X => ((R.beacon c).gc X).det⁻¹) where
  uniform := by
    have u : UniformZ (width s) ((R.beacon c).gc ∘ dil s.α⁻¹) :=
      .matrix fun i j => ((coherent W).entry i j).ofK
    exact u.det.inv (fun _ => W.alive.fieldCost.det _)
  price := price_pi_iff.mpr fun _ =>
    (W.alive.fieldCost.det _).inv.price.mono (by xpay s.weight_pos [])
  real X := by
    have r (Y) : ((R.beacon c).gc Y).det = ↑((R.beacon c).g Y).det :=
      ((algebraMap K KC).map_det _).symm
    rw [Function.comp_apply, map_inv₀, r, KC.conj_ofK]
  lattice y a b k hk ha := by
    simp only [Function.comp_apply, Rest.gc, echoes W _ _ _ _ hk ha]

variable [ElemTheory]

theorem glass_base :
    Slow s (loss s) (R.beacon c).mu where
  uniform := by
    have e : (R.beacon c).mu = (fun X => ↑(K.sqrt (-((R.beacon c).g X).det))) := by
      funext X
      change ((K.sqrt |((R.beacon c).g X).det| : K) : KC) = _
      rw [abs_of_neg (W.alive.neg X)]
    rw [e]
    exact ((coherent W).det.neg'.sqrt (fun _ => (W.alive.det _).neg)).ofK
  price := price_pi_iff.mpr fun _ =>
    (W.alive.fieldCost.mu _).price.mono (by xpay s.weight_pos [])
  real _ := KC.conj_ofK _
  lattice y a b k hk ha := by
    simp only [Function.comp_apply, Rest.mu, EE.Spot.vol, echoes W _ _ _ _ hk ha]

end

inductive Glance : (Sheet KC → KC) → Prop
  | g (i j) : Glance (fun q => q.g i j)
  | dg (r i j) : Glance (fun q => q.dg r i j)
  | ddg (r t i j) : Glance (fun q => q.ddg r t i j)
  | di : Glance (·.di)
  | base : Glance (·.base)
  | lam : Glance (·.lam)

variable {read : Sheet KC → KC}

theorem Glance.ignites [ProfileTheory] [ArcTheory] [ElemTheory]
    [TransferTheory] [FilterTheory] (h : Glance read) (W : R.Warm c w) :
    Slow s (loss s) (fun X => read (spotBase (R.beacon c) X)) := by
  cases h with
  | g i j => exact (scaled W i j).mono (by xpay s.weight_pos [])
  | dg r i j => exact ((scaled W i j).D r).mono (by xpay s.weight_pos [])
  | ddg r t i j => exact (((scaled W i j).D t).D r).mono (by xpay s.weight_pos [])
  | di => exact glass_di W
  | base => exact glass_base W
  | lam => exact fire_free W

omit [Request] [Design] [Forecast] in
theorem Glance.all {V : Type} {P : V → Prop} {f : (Sheet KC → KC) → V}
    (h : ∀ r, Glance r → P (f r)) :
    (Sheet.build f).Every P :=
  ⟨⟨fun i j => h _ (.g i j), fun r i j => h _ (.dg r i j),
    fun r t i j => h _ (.ddg r t i j)⟩, h _ .di, h _ .base, h _ .lam⟩

/-! ### Expansion at the beacon -/

def avg (f : Bin) : Bin :=
  fun i X => EE.half * (f i X + conj (f (-i) X))

omit [Request] [Design] [Forecast] in
theorem avg_conj (f : Bin) (i X) :
    avg f (-i) X = conj (avg f i X) := by
  simp [avg, EE.half, add_comm, ← one_add_one_eq_two]

section
variable {g : Bin} (B : b.Bark s) {F : K4 → KC} (L : Chamber.Lantern s b F g)

omit [Request] [Design] [Forecast] in
theorem avg_price (hg : Price p g) : Price p (avg g) := by
  have h : Price 0 (EE.half : KC) := by
    simpa [EE.half, ← one_add_one_eq_two] using Price.complex (2⁻¹)
  refine price_pi_iff.mpr fun i => price_pi_iff.mpr fun X => ?_
  have hx := h.mul (((hg.apply i).apply X).add ((hg.apply (-i)).apply X).conj)
  rwa [zero_add] at hx

omit [Request] [Design] [Forecast] in
theorem avg_lifts (hg : Lifts (Function.uncurry g)) :
    Lifts (Function.uncurry (avg g)) :=
  (LiftsOn.const _).mul (hg.add ((hg.comp (.pair (.neg (.fst .id)) (.snd .id))
    (fun _ _ => trivial)).conj))

include B L
theorem avg_cane (i) :
    b.Cane s 0 (s.sound i) (avg g i) :=
  B.smul _ (B.add (L.cane i)
    (by simpa [Stage.sound_neg] using B.star (L.cane (-i))))

theorem avg_lantern [GenericTheory] (real : ∀ X, conj (F X) = F X) :
    Chamber.Lantern s b F (avg g) where
  cane := avg_cane B L
  lifts := avg_lifts L.lifts
  uniform i :=
    (UniformZ.const _).mul' ((L.uniform i).add' (L.uniform (-i)).conjKC)
  price hp := avg_price (L.price hp)
  allowed i hi := by
    by_cases h : g i = 0
    · have a : g (-i) ≠ 0 := by
        intro e
        exact hi (by funext X; simp [avg, h, e])
      obtain ⟨b, c⟩ := L.allowed _ a
      exact ⟨by simpa using b.neg, neg_eq_zero.mp c⟩
    · exact L.allowed _ h
  exact u := by
    have t : (∫ᶻ i, g (-i) u ∂s.beats) = ∫ᶻ i, g i u ∂s.beats :=
      Stage.beats_neg (f := fun i => g i u)
        (L.lifts.comp (.pair .id (.const _)) (fun _ _ => trivial))
    change _ = ∫ᶻ i, (EE.half : KC) • (g i u + conj (g (-i) u)) ∂s.beats
    rw [integralZ_csmul, integralZ_add, ← conj_integralZ, t, ← L.exact, real,
      smul_eq_mul, EE.half, map_inv₀, map_ofNat]
    ring

end

structure Shines (s : Stage) (b : Book) (p : ℝ) (f : K4 → KC) (g : Bin) : Prop
    extends Chamber.Lantern s b (f ∘ dil s.α⁻¹) g where
  fund : Price p g
  bar (i X) : g (-i) X = conj (g i X)

theorem Slow.shines [LoaderTheory] [GenericTheory] [BarkTheory] (h : Slow s p f)
    (W : R.Warm c w) :
    Shines s b p f (Drive.light s b f) := by
  obtain ⟨_, _, t⟩ := W.ticket
  obtain ⟨g, hg⟩ := (LoaderTheory.seedling t W.loader).lantern _ h.uniform h.lattice
  have lan := Classical.epsilon_spec (Exists.intro g (hg b W.book))
  have l := avg_lantern W.valid.bark lan h.real
  exact ⟨l, l.price h.price, avg_conj _⟩

def forward (s : Stage) (α : K × K) : K4 :=
  shift4 (α.1 / (s.α * s.ct * s.fast)) 0 0

section
variable {g : Bin} (h : Shines s b p f g)

include h
theorem Shines.prism (X) : f X = ∫ᶻ i, g i X ∂s.beats := by
  simpa only [Function.comp_apply, back_dil] using h.exact X

theorem Shines.rotate (v : s.Valid) (α i X) :
    g i (X + forward s α) = trill i α * g i X := by
  by_cases hz : g i = 0
  · simp [hz]
  have hi : i.pair.2 = 0 := by simp [Beat.pair, (h.allowed i hz).2]
  have freq : b.strand 0 (s.sound i) = (i.pair.1 * s.fast, 0) := by
    simp [Book.strand, Stage.sound, Clk.tone, (h.allowed i hz).2, Book.charge]
  rw [forward, (h.cane i).flo _ _ _ _ IntK.zero, smul_eq_mul]
  unfold ph trill Book.tine
  rw [freq, hi, zero_mul, mul_zero, mul_zero, mul_zero]
  simp only [add_zero, Frame.lab, Label.b, mul_zero]
  congr 2
  have a := wickAlpha s
  have b : s.ct ≠ 0 := v.frame.drift.ct_ne
  have c := v.clk.fast_pos.ne'
  change s.α * (s.ct * _) * _ = _
  field_simp

theorem Shines.sample [GenericTheory] (v : s.Valid) (F : Cellar b) (eq : F 0 = g)
    (root : ∀ m, m ≠ 0 → F m = 0) (α X) :
    spool s b F α X = f (X + forward s α.2) := by
  rw [spool, Ghost.synth_single (m := 0)]
  · rw [eq, h.prism]
    simp [h.rotate v]
  · simp
  · intro n _ hn
    simp [root n hn]

end

omit [Request] [Design] [Forecast] in
theorem Glance.pairs {V W : Type} {P : V → W → Prop} {u : (Sheet KC → KC) → V}
    {v : (Sheet KC → KC) → W}
    (h : ∀ r, Glance r → P (u r) (v r)) :
    Sheet.Pairs P (.build u) (.build v) :=
  ⟨⟨fun i j => h _ (.g i j), fun r i j => h _ (.dg r i j),
    fun r t i j => h _ (.ddg r t i j)⟩, h _ .di, h _ .base, h _ .lam⟩

omit [Request] [Design] [Forecast] in
theorem Glance.map {V : Type} {u : (Sheet KC → KC) → V} (z : Sheet KC) (F : V → KC)
    (h : ∀ r, Glance r → F (u r) = r z) :
    (Sheet.build u).map F = z := by
  have e := h _ .base
  have f := h _ .lam
  have g := h _ .di
  have a i j := h _ (.g i j)
  have b r i j := h _ (.dg r i j)
  have c r t i j := h _ (.ddg r t i j)
  simp only [Sheet.build, Sheet.map, MJ.map, Matrix.map, Matrix.of_apply,
    e, f, g, a, b, c]
  rfl

open Classical

def bulb (R : Drive s b) (c : Chamber) (r : Sheet KC → KC) (X : K4) :=
  r (spotBase (R.beacon c) X)

def ray (R : Drive s b) (c : Chamber) (f : Data c b) (r : Sheet KC → KC) :
    Wick (Stamp c) b :=
  fun d m =>
    if d = 0 then
      if m = 0 then Drive.light s b (bulb R c r)
      else 0
    else if d.Dry then 0
    else fun i X => r (.insert (spotJet (f 1 d m i) X))

theorem lamp_eq (R : Drive s b) (c : Chamber) (f) :
    R.lamp c f = Sheet.build (ray R c f) :=
  rfl

theorem forward_zero (s : Stage) : forward s 0 = 0 := by
  simp [forward, shift4]

variable [ProfileTheory] [ArcTheory] (W : R.Warm c w)
include W

theorem burns (X) : (spotBase (R.beacon c) X).Start where
  metric := ⟨W.alive.fieldLive.sym_gc X, (W.alive.fieldLive.metricAt_c X).det_ne.isUnit⟩
  inverse := inv_mul_cancel₀ (W.alive.fieldLive.metricAt_c X).det_ne
  volume := (W.alive.fieldLive.mu_ne_zero X).isUnit

variable [ElemTheory] [TransferTheory] [FilterTheory]
  [LoaderTheory] [GenericTheory] [BarkTheory]

theorem Glance.shines (h : Glance read) :
    Shines s b (loss s) (bulb R c read) (Drive.light s b (bulb R c read)) :=
  (h.ignites W).shines W

theorem lamp_sample (f X α) :
    ((R.lamp c f).encode s).map (fun x => x 0 α X) =
      spotBase (R.beacon c) (X + forward s α.2) :=
  Glance.map (u := ray R c f) _ (fun F => send s F 0 α X) fun r hr =>
    (hr.shines W).sample W.stage (ray R c f r 0) (by simp [ray])
      (fun m hm => by simp [ray, hm]) α X

theorem lamp_good (f) :
    ((R.lamp c f).encode s).Good := by
  apply Sheet.good_of_samples
  intro X α
  rw [lamp_sample W]
  exact (burns W _).inverse

end Fire

open Classical Fire

namespace Flame

structure Tagging (s : Stage) (b : Book) (w : ℝ)
    (d : Degree (Stamp c)) (m : Ink b.Wave) (i : Beat) : Prop where
  count : Count b d m
  band : s.Allows w i
  wet : d.Dry → d = 0

def weave (s : Stage) (b : Book) (w : ℝ) :
    Stencil (Stamp c) b where
  mask := Tagging s b w
  zero := ⟨.zero, .zero, fun _ => rfl⟩
  add h g := ⟨h.count.add g.count, h.band.add g.band, fun hd => by
    obtain ⟨a, b⟩ := Degree.dry_add_iff.mp hd
    rw [h.wet a, g.wet b, add_zero]⟩

structure Gauze (s : Stage) (w : ℝ) (d : Degree (Stamp c)) (F : Cellar b) : Prop
    extends Stocked s b d.size F where
  bit (m i) : StrandBit s b m i (Tagging s b w d m i) (F m i)

variable {d : Degree (Stamp c)} {r : Row b} {F : Cellar b}

theorem Gauze.canvas (hw : Width s w) (hd : d.Dry → d = 0)
    (h : Canvas s r w 1 d F) : Gauze s w d F :=
  ⟨h.stocked hw.full, fun m i => (h.thread m i).mono fun t =>
    ⟨t.count, t.allows, hd⟩⟩

theorem Gauze.zero (B : b.Bark s) : Gauze s w d (0 : Cellar b) :=
  ⟨.zero, fun _ _ => .zero B⟩

section
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem darken (B : b.Bark s) (h : Canvas s r w 1 d F) (j) :
    Canvas s r w 1 d (fun m i => Cal.D j (F m i)) :=
  .of_thread (LiftsOn.difZ_family (f := fun z : Ink b.Wave × Beat × K4 => F z.1 z.2.1)
    ((LiftsOn.post (LiftsOn.id.fst.fst.pair
      (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd)) h.lifts : _))
    (fun _ _ => (h.uniform _ _).hol _) LiftsOn.id.snd.snd (LiftsOn.const _))
    (fun m i => (h.thread m i).diff B j)

theorem bleed (B : b.Bark s) {T} (h : Plate s r w 1 d T)
    {read} (hr : Glance read) :
    Canvas s r w 1 d
      (fun m i X => read (.insert (spotJet (T m i) X))) := by
  cases hr with
  | g i j => exact h.entry B i j
  | dg k i j => exact darken B (h.entry B i j) k
  | ddg l k i j => exact darken B (darken B (h.entry B i j) k) l
  | _ => exact .zero B

end

theorem tint_zero (B : b.Bark s) (hw : Width s w) {p f g} (h : Shines s b p f g) :
    Gauze s w (0 : Degree (Stamp c)) (b := b) (fun m => if m = 0 then g else 0) := by
  have band : s.firstBand ≤ w := le_trans (by xpay s.weight_pos []) hw.1
  refine { lifts := ?_, width := ?_, card := ?_, bit := ?_ }
  · refine (LiftsOn.if_then_else (LiftsOn.id.fst.eq (.const 0))
      (LiftsOn.id.snd.post h.lifts) (.const 0)).congr ?_
    intro z _
    by_cases hz : z.1 = 0 <;> simp [hz, Function.uncurry]
  · intro m i
    by_cases hz : m = 0 <;> simp only [hz, ↓reduceIte]
    · exact fun hi => ((h.allowed i hi).1.mono band).mono hw.full
    exact fun hi => (hi rfl).elim
  · intro m
    by_cases hz : m = 0 <;> simp only [hz, ↓reduceIte]
    · subst m; simp
    exact fun hm => (hm rfl).elim
  · intro m i
    by_cases hz : m = 0 <;> simp only [hz, ↓reduceIte]
    · subst m
      exact ⟨⟨h.cane i, (h.uniform i).mono' (by xpay s.weight_pos [])⟩, fun hi =>
        ⟨.zero, (h.allowed i hi).1.mono band, fun _ => rfl⟩⟩
    exact .zero B

/-- Input conditions for legality of a spectral reading. -/
structure Fuel (R : Drive s b) (w : ℝ) (c : Chamber) (f p : Data c b) : Prop
    extends warm : R.Warm c w where
  first (d : Degree (Stamp c)) : Plate s R.row w 1 d (f 1 d)
  second (d : Degree (Stamp c)) : d.size ≤ cap c → Plate s R.row w 1 d (p 1 d)
  dry (d : Degree (Stamp c)) : d.size ≤ cap c → d.Dry → p 1 d = 0

namespace Fuel

variable {f p : Data c b} (h : Fuel R w c f p)
include h

variable [BarkTheory]

theorem gas (i j d) :
    Gauze s w d (Drive.gas c p i j d) := by
  unfold Drive.gas cord
  simp only [Matrix.of_apply]
  have B := h.valid.bark
  by_cases hd : d.size ≤ cap c
  · rw [ite_eq_left hd]
    by_cases e : d.Dry
    · rw [h.dry _ hd e]
      exact Gauze.zero B
    exact Gauze.canvas h.row.width (fun hdry => (e hdry).elim)
      ((h.second d hd).entry B i j)
  rw [ite_eq_right hd]
  exact Gauze.zero B

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [ProfileTheory] [GenericTheory] [LoaderTheory]

theorem tint_ray {r} (hr : Glance r) (d) :
    Gauze s w d (ray R c f r d) := by
  have B := h.valid.bark
  unfold ray
  by_cases hz : d = 0
  · subst d
    simpa only [↓reduceIte] using tint_zero (c := c) B h.row.width (hr.shines h.warm)
  by_cases hd : d.Dry
  · simp only [hz, hd, ↓reduceIte]
    exact Gauze.zero B
  simp only [hz, hd, ↓reduceIte]
  exact Gauze.canvas h.row.width (fun hy => (hd hy).elim) (bleed B (h.first d) hr)

theorem flare : R.Flare c f p where
  lamp :=
    { good := lamp_good h.warm _
      toEvery := Glance.all (f := ray R c f) (fun _ hr d _ => (h.tint_ray hr d).toStocked) }
  gas i j d _ := (h.gas i j d).toStocked

theorem colored : (R.lamp c f).Every ((weave s b w).Colored s) :=
  Glance.all (f := ray R c f) (fun _ hr d _ => (h.tint_ray hr d).bit)

variable [IntegrationTheory] [RecipeTheory]

theorem ship_color (j) :
    Shipped s b (R.reading c f p j) ∧ (weave s b w).Colored s (R.gaugeMeter c f p j) :=
  let r := (weave (c := c) s b w).route h.valid.bark h.stage
  have a := r.reading h.flare h.flare r.zero
    ((weave s b w).page h.valid.bark h.stage h.colored)
    (fun i k d _ => (h.gas i k d).bit) j
  ⟨fun d hd => (a d hd).1, r.read a⟩

theorem meter (hd : d.size ≤ s.shelves) (j) :
    Gauze s w d (R.gaugeMeter c f p j d) :=
  ⟨(h.ship_color j).1.ready d hd, (h.ship_color j).2 d hd⟩

end Fuel

variable [ArcTheory] {z p : ℝ}

omit [Request] [Design] [Forecast] in
private theorem twin_diff {u} {f g : K4 → KC} (hf : UniformZ u f) (hg : UniformZ u g)
    (h : Twin z p f g) (i) : Twin z (p - u) (Cal.D i f) (Cal.D i g) := by
  have a : Price 0 (Pi.single i 1 : K4) :=
    price_pi_iff.mpr fun j => by
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero
  have b := hf.price_difZ h.left a
  have c := hg.price_difZ h.right a
  have d := (hf.sub' hg).price_difZ h.gap a
  rw [add_zero] at b c d
  refine ⟨b, c, price_pi_iff.mpr fun X => ?_⟩
  rw [Pi.sub_apply, Cal.D_zoom, Cal.D_zoom,
    ← (hf.holAt X).difZ_sub (hg.holAt X), sub_add_eq_add_sub]
  exact d.apply X

variable [TransferTheory] [FilterTheory]

private theorem spark_price {f g : MF} {r : Sheet KC → KC} (hr : Glance r)
    (hf : UniformZ (era s) f) (hg : UniformZ (era s) g) (h : Twin z p f g) :
    Twin z (p - Palette.thickLoss s)
      (fun X => r (.insert (spotJet f X))) (fun X => r (.insert (spotJet g X))) := by
  have a (i j) : Twin z p (fun X => f X i j) (fun X => g X i j) :=
    Twin.pi_iff.mpr fun X => (h.apply X).entry i j
  have b (k i j) := twin_diff (hf.entry i j) (hg.entry i j) (a i j) k
  have pos : 0 ≤ era s := by xpay s.weight_pos []
  have cost : 2 * era s ≤ Palette.thickLoss s := by xpay s.weight_pos []
  cases hr with
  | g i j => exact (a i j).mono (by linarith only [pos, cost])
  | dg k i j => exact (b k i j).mono (by linarith only [pos, cost])
  | ddg l k i j =>
    exact (twin_diff ((hf.entry i j).difZ_dir _) ((hg.entry i j).difZ_dir _) (b k i j) l).mono
      (by linarith only [pos, cost])
  | _ => exact Twin.zero

variable [BarkTheory] [ElemTheory] [ProfileTheory] [GenericTheory] [LoaderTheory]

theorem Fuel.lamp_price {R' : Drive s b} {f f' g g' : Data c b}
    (h : Fuel R w c f g) (h' : Fuel R' w c f' g')
    (e : R.G = R'.G) {m : Ink b.Wave} (cost : d = 0 → m = 0 → p ≤ 0)
    (t : ¬ d.Dry → Twin z p (f 1 d m) (f' 1 d m)) :
    Sheet.Pairs (fun x y => Twin z (p - Palette.thickLoss s) (x d m) (y d m))
      (R.lamp c f) (R'.lamp c f') := by
  rw [lamp_eq, lamp_eq]
  apply Glance.pairs
  intro r hr
  unfold ray
  split
  · split
    · have eq : bulb R c r = bulb R' c r := by unfold bulb Drive.beacon; rw [e]
      rw [← eq]
      exact .refl ((hr.shines h.warm).fund.mono (sub_le_iff_le_add.mpr (by
        simpa only [loss, neg_add_cancel] using cost ‹_› ‹_›)))
    · exact Twin.zero
  split
  · exact Twin.zero
  · exact Twin.pi_iff.mpr fun i =>
      spark_price hr ((h.first _).uniform _ _) ((h'.first _).uniform _ _) ((t ‹_›).apply i)

end Flame

end

/-! ## Part 2. Warm raw solve: operating the load and wick -/

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open Classical Flame
set_option synthInstance.maxSize 1000

variable {s : Stage} {b : Book} {c : Chamber} {w : ℝ} {R : Drive s b}

abbrev wickBase (s : Stage) := 0.355 * s.w

theorem Width.first_wick (h : Width s w) : s.firstBand ≤ w :=
  le_trans (by xpay s.weight_pos []) h.1

theorem Width.last_wick (h : Width s w) : w ≤ s.lastBand :=
  h.2.trans (by xpay s.weight_pos [])

theorem Width.base_wick (h : Width s w) : s.Tier 0 (wickBase s) w :=
  ⟨Nat.zero_le _, by xpay [], by xpay [], h.first_wick, h.last_wick⟩

theorem Drive.Warm.fit [LoaderTheory] (W : R.Warm c w) : cap c ≤ s.shelves := by
  obtain ⟨_, _, t⟩ := W.ticket
  apply (LoaderTheory.harvest t W.loader W.book W.speed W.row.width.base_wick).cap_silent.trans
  rw [← Nat.cast_le (α := ℝ)]
  xpay []

variable {m : Ink b.Wave} {i : Beat} {d : Degree (Stamp c)}

theorem mist_band (B : b.Bark s) (v : s.Valid) {f : K4 → KC} {r}
    (hr : 0.1 * s.w ≤ r) (hf : b.Cane s m (s.sound i) f) (hz : s.Misted r f)
    (hl : f ≠ 0 → Live s b m i) :
    UniformZ (era s) f := by
  by_cases h : f = 0
  · rw [h]
    exact .const _
  have a := hl h
  have u := B.uniform hf (Strand.seed v (a.tick.mono (by xpay s.weight_pos []))) a.ink (hz.mono hr)
  exact u.mono' (by xpay s.weight_pos [])

theorem mist_tine (B : b.Bark s) (v : s.Valid) (hw : Width s w) {r}
    {f : Beat → MF} (hr : 0.1 * s.w ≤ r) (h : b.Spray s r w m f)
    (hc : f ≠ 0 → m.card ≤ s.shelves) (sym : SymF (f i)) :
    Tine s b m i (f i) := by
  have a (ne : f i ≠ 0) : Live s b m i :=
    ⟨hc (fun e => ne (congrFun e i)), (h.cane i).sector ne, hw.tick (h.allowed i ne)⟩
  refine ⟨h.cane i, sym, .matrix fun j k =>
    mist_band B v hr (B.matrix.mp (h.cane i) j k) ?_ ?_, a⟩
  · exact fun X hn => h.stored i X (fun e => hn (by rw [e]; rfl))
  · exact fun hn => a (fun e => hn (by rw [e]; rfl))

theorem thru_pledge [BarkTheory] {G j f} (v : s.Valid) (g : b.Valid s)
    (t : c.Through s G j b f) : Warm.Thru s b f where
  lifts e := (t.spray e).lifts
  thru hw e i ne := ((t.spray e).allowed i ne).mono hw.first_wick
  tine e i := mist_tine (g.bark v) v
    ⟨by xpay s.weight_pos [], by xpay s.weight_pos []⟩ (by xpay [])
    (t.spray e) (fun _ => by simp) (t.sym e i)

namespace Drive

abbrev coalOf (R : Drive s b) {c : Chamber} (g : Data c b) :=
  g - R.through

abbrev oilOf (R : Drive s b) {c : Chamber} (g : Data c b) :=
  R.spill c (R.coalOf g)

namespace Warm

section
variable {g : Data c b}
  [PrismTheory] [BarkTheory] (W : R.Warm c w) (h : (R.stove c).Cut w g)
include W h

theorem coal_plate (e k) :
    Plate s R.row w e k (R.coalOf g e k) :=
  (h.fine e k).sub W.valid.bark (W.valid.through_plate e k)

theorem coal_legal {r} (gap : ∀ e k m i, Function.support (R.coalOf g e k m i) ⊆ Soft.gap s r) :
    Amber.Bundle s c r w (R.coalOf g) where
  lifts e k _ := (W.coal_plate h e k).lifts
  count e k m _ hn := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ((W.coal_plate h e k).stock m i hi).count
  sym e k m i _ := (W.coal_plate h e k).sym m i
  spray e k m _ :=
    let a := W.coal_plate h e k
    ⟨((LiftsOn.const m).pair .id).post a.lifts,
      fun i hi => (a.stock m i hi).allows, a.cane m, fun i _ hx => gap e k m i hx⟩
  zero e := sub_eq_zero.mpr ((h.base e).trans (R.through_zero e).symm)

theorem bundle :
    Amber.Bundle s c (wickBase s) w (R.coalOf g) :=
  W.coal_legal h (fun e k m i => (h.short e k m i).gap.trans
    (gap_nesting (radius_bounds s _ _).1))

variable [AmberTheory]

theorem amber : Amber.Clear R c (wickBase s) w (R.coalOf g) :=
  AmberTheory.clear W W.row.width.base_wick (W.bundle h)

theorem spill_plate [LoaderTheory] (e) (hd : d.size ≤ cap c) :
    Plate s R.row w e d (R.oilOf g e d) := by
  have A := W.amber h
  let f := R.oilOf g
  have p := A.spill
  have tine (m i) : Tine s b m i (f e d m i) :=
    mist_tine W.valid.bark W.stage W.row.width (by xpay []) (p.spray e d m hd)
      (fun ne => (p.count _ _ _ hd ne).card_le.trans (hd.trans W.fit)) (p.sym _ _ _ _ hd)
  exact {
    lifts := p.lifts e d hd
    sym := fun m i => (tine m i).sym
    cane := fun m i => (tine m i).toCane
    uniform := fun m i => (tine m i).uniform
    stock := fun _ _ => p.inventory A.stored hd _ _ _ _ }

theorem fuel [LoaderTheory] : Fuel R w c (R.coalOf g) (R.oilOf g) where
  warm := W
  first := W.coal_plate h 1
  second _ := W.spill_plate h 1
  dry := (W.amber h).stored.dry 1

end

section
variable [PrismTheory] [BarkTheory] [AmberTheory]
variable (W : R.Warm c w) (h : (R.stove c).Cut w ((R.stove c).prior d))
include W h

theorem amber_prior (wet : ¬ d.Dry) :
    Amber.Clear R c (lens s d).inner w (R.coalOf ((R.stove c).prior d)) := by
  have tier : s.Tier 0 (lens s d).inner w :=
    ⟨Nat.zero_le _, le_trans (by xpay []) (radius_wet s wet _).1,
      (radius_wet s wet _).2.trans (by xpay []),
      W.row.width.first_wick, W.row.width.last_wick⟩
  exact AmberTheory.clear W tier
    (W.coal_legal h (fun e k => h.prior_gap W.valid e k (.inr wet)))

theorem prior_short (hd : d.size ≤ cap c) (e m i) :
    ShortAt s b (lens s d) (lens s d).inner m
      ((R.stove c).load ((R.stove c).prior d) e d m i) := by
  by_cases dry : d.Dry
  · have eq : (R.stove c).load ((R.stove c).prior d) e d = 0 :=
      (W.amber h).stored.dry _ d hd dry
    rw [eq]; exact .zero
  exact ⟨fun X hu => ((W.amber_prior h dry).spill.spray e d m hd).stored i X hu,
    fun t => (dry t.1).elim⟩

end

end Warm
end Drive

structure Quiver (s : Stage) (b : Book) : Prop where
  split {m : Ink b.Wave} {u} {f : K4 → Fin 4 → KC} :
    b.Cane s m u f → ∀ j, b.Cane s m u (fun X => f X j)
  fuse : Vectored s b

namespace Drive.Warm

section
variable [PrismTheory] [BarkTheory] [AmberTheory] [LoaderTheory]
variable (W : R.Warm c w) (Q : Quiver s b)
include W Q

theorem rotor_plate {g} (h : (R.stove c).Cut w g)
    {l} (hl : Rot s b l) (hd : d.size ≤ cap c) (e j) :
    Canvas s R.row w e d (fun m i X => (R.stove c).ward g l e d m i X j) := by
  obtain ⟨p, stor⟩ := (W.amber h).rotor l hl
  refine { lifts := (p.lifts e d hd).apply j
           stock := fun m i ne => p.inventory stor hd _ _ _ _ (fun z => ne (by
             change (R.stove c).ward g l e d m i = _ at z
             rw [z]; rfl))
           cane := fun m i => Q.split ((p.spray e d m hd).cane i) j
           uniform := ?_ }
  intro m i
  let t := p.spray e d m hd
  change UniformZ _ (fun X => R.rotor c (R.coalOf g) l e d m i X j)
  refine mist_band W.valid.bark W.stage (r := wickBase s) (by xpay [])
    (Q.split (t.cane i) j)
    (fun X hn => t.stored i X (fun he => hn (congrFun he j))) ?_
  intro ne
  have hn : R.rotor c (R.coalOf g) l e d m i ≠ 0 := fun z => ne (by rw [z]; rfl)
  exact ⟨(p.count e d m hd (fun z => hn (congrFun z i))).card_le.trans (hd.trans W.fit),
    (t.cane i).sector hn, W.row.width.tick (t.allowed i hn)⟩

theorem dock (hd : d.size ≤ cap c)
    (h : (R.stove c).Cut w ((R.stove c).run (cap c))) :
    (R.stove c).Dock w (cap c) d where
  causal e := R.spill_causal (f := R.coalOf _) (g := R.coalOf _) (fun k hk e' =>
    congrArg (· - R.through e' k) ((R.stove c).final_vs_prior hd e' k hk)) e
  ward _ e hl := W.rotor_plate Q h hl hd e
  dry l e dry hl := ((W.amber h).rotor l hl).2.dry e d hd dry
  lifts l e hl rot := (W.amber h).lifts l hl rot e d hd

end

end Drive.Warm

/-! ### Edge settlement -/

theorem drip_exact (s : Stage) :
    ExactPrice (s.fy (1.1 * s.w)) (s.α * drip s) := by
  rw [drip, mul_div_cancel₀ _ (wickAlpha s)]
  exact .mon _

theorem drip_garth (s : Stage) : drip s ∈ s.garth :=
  (drip_exact s).price.mono (by xpay s.weight_pos [])

theorem drip_far {X : K4} (e : X 2 = drip s) : X ∉ Soft.gap s (2.5 * s.w) := by
  intro hp
  change Price _ (s.α * X 2) at hp
  rw [e] at hp
  exact (lt_irrefl _) ((hp.high (by xpay s.weight_pos [])).lt (drip_exact s).low)

theorem drip_pitch (s : Stage) : ¬ Price (-s.pitchR) (drip s) := by
  intro hp
  let x := section4 (drip s) 0
  exact drip_far (X := x) rfl
    (((Price.mon _).mul hp).mono (by xpay s.weight_pos []))

theorem drip_core (M : Prism.MapLaw s b) {X : K4} (e : X 2 = drip s) : X ∉ Soft.core s :=
  fun h => drip_far e (M.core_gap (by xpay []) h)

namespace Drive

omit [Request] [Design] [Forecast] in
theorem chord_tone {t : Ink b.Wave → Beat → MF} :
    chord t m (tone b m i) = if SoftInk b m then t m i else 0 := by
  by_cases h : SoftInk b m <;> simp [chord, h, tone]

theorem wish_tone (R : Drive s b) (c : Chamber) (f p d m i : _) :
    R.wish c f p d m (tone b m i) =
      (fun u j => -R.gaugeMeter c f p j d m i (section4 (drip s) u)) := by
  funext u j
  simp [wish, tone]

omit [Request] [Design] [Forecast] in
theorem tone_rep (b : Book) (m : Ink b.Wave) (l : Beat) :
    ∃ i, tone b m i = l :=
  ⟨_, sub_add_cancel _ _⟩

structure WickIn (R : Drive s b) (w : ℝ) (c : Chamber) (f p : Data c b) (d : Degree (Stamp c))
    (t : Ink b.Wave → Beat → MF) : Prop extends warm : R.Warm c w where
  wet : ¬ (d : Degree (Stamp c)).Dry
  cap : d.size ≤ s.shelves
  ferry : (R.stove c).Ferry w 1 d t
  meter (j) : Gauze s w d (R.gaugeMeter c f p j d)

namespace WickIn

variable {f p : Data c b} {t : Ink b.Wave → Beat → MF} (h : WickIn R w c f p d t)
include h

theorem tine : Tine s b m i (t m i) :=
  h.ferry.tine h.row.width h.cap m i

theorem spec : Soft.SettleSpec s R.G c.eta (drip s) c.b (lens s d).inner (lens s d).rim
    (Soft.settle s R.G c.eta (drip s) c.b (lens s d).inner (lens s d).rim) := by
  obtain ⟨_, _, tick⟩ := h.ticket
  refine tick.lamp.shines (lens_valid s d).toEase ((drip_exact s).price.mono ?_)
  exact mul_le_mul_of_nonneg_left
    ((radius_wet s h.wet _).2.trans (by xpay [])) s.weight_pos.le

theorem meter_live {j} (hz : R.gaugeMeter c f p j d m i ≠ 0) : Live s b m i :=
  let a := (h.meter j).bit m i
  let k := a.support hz
  ⟨k.count.card_le.trans h.cap, a.cane.sector hz, h.row.width.tick k.band⟩

variable [PrismTheory]

theorem here {m i} (ne : chord t m (tone b m i) ≠ 0 ∨
    R.wish c f p d m (tone b m i) ≠ 0) :
    Live s b m i ∧ SoftInk b m ∧ Count b d m ∧ s.Allows w i := by
  rw [chord_tone, wish_tone] at ne
  rcases ne with ne | ne
  · split at ne
    · have k := h.ferry.stock m i ne
      exact ⟨h.tine.live ne, ‹_›, k.count, k.allows⟩
    · exact (ne rfl).elim
  · obtain ⟨u, hu⟩ := Function.ne_iff.mp ne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have hj' : R.gaugeMeter c f p j d m i (section4 (drip s) u) ≠ 0 :=
      neg_ne_zero.mp hj
    have nz : R.gaugeMeter c f p j d m i ≠ 0 := fun z => hj' (congrFun z _)
    have k := ((h.meter j).bit m i).support nz
    have l := h.meter_live nz
    refine ⟨l, ?_, k.count, k.band⟩
    by_contra hard
    have M := h.valid.laws.toMapLaw
    exact drip_core M rfl (M.hard_support l hard ((h.meter j).bit m i).cane hj').1

theorem pitched (l) :
    Soft.Sleeve s (0.02 * s.w) l (chord t m l) ∧ SymF (chord t m l) ∧
    Soft.Hums s (drip s) (chord t m l) := by
  obtain ⟨i, rfl⟩ := tone_rep b m l
  by_cases z : chord t m (tone b m i) = 0
  · rw [z]
    exact ⟨.zero, .zero, fun _ => .const _⟩
  obtain ⟨live, soft, _⟩ := h.here (.inl z)
  rw [chord_tone, ite_eq_left soft]
  have M := h.valid.laws
  have L := lens_valid s d
  exact ⟨(M.to_sleeve live soft ((show _ ≤ _ from by xpay []).trans L.width)
    h.tine.toCane (h.ferry.short m i).gap).mono L.outer, h.tine.sym,
    M.hums live soft (drip_garth _) (drip_pitch _) h.tine.toCane⟩

theorem edge (m l) :
    UniformZ s.bandN (R.wish c f p d m l) ∧
    ∀ u k, IntK k → R.wish c f p d m l (u + 2 * K.pi * k) =
      KC.wave ((Soft.lab s l).ell * k) • R.wish c f p d m l u := by
  by_cases z : R.wish c f p d m l = 0
  · rw [z]
    exact ⟨.const _, by simp⟩
  obtain ⟨i, rfl⟩ := tone_rep b m l
  obtain ⟨live, soft, _⟩ := h.here (.inr z)
  have eq j := h.valid.laws.edge live soft (drip_garth _) (drip_pitch _) ((h.meter j).bit m i).cane
  rw [wish_tone]
  refine ⟨.pi fun j => (eq j).1.neg', fun u k hk => ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, mul_neg, ← (eq j).2 u k hk]

omit [PrismTheory] in
theorem blocks_wish : Soft.Blocks (R.wish c f p d) Set.univ :=
  LiftsOn.pi fun j => (((LiftsOn.id.fst.pair
    ((LiftsOn.id.snd.fst.sub (LiftsOn.id.fst.post (h.book.lifts_cue h.stage))).pair
      (liftsOn_section (.const _) (.snd (.snd .id))))).post (h.meter j).lifts).neg)

theorem blocks_chord : Soft.Blocks (chord t) Set.univ := by
  refine (LiftsOn.if_then_else (LiftsOn.id.fst.post h.valid.laws.lifts_soft)
    ((LiftsOn.id.fst.pair
      ((LiftsOn.id.snd.fst.sub (LiftsOn.id.fst.post (h.book.lifts_cue h.stage))).pair
        (LiftsOn.id.snd.snd))).post h.ferry.lifts) (.const 0)).congr ?_
  intro z _
  by_cases soft : SoftInk b z.1 <;> simp [Function.uncurry, chord, soft]

omit h [Zoom] [Request] [Design] [Forecast] [PrismTheory] in
private theorem part {A B C D R S T V : Type}
    [Reps A R] [Reps B S] [Reps C T] [Reps D V] {f : A → B → C → D}
    (g : Soft.Blocks f Set.univ) (a : A) :
    Lifts (Function.uncurry (f a)) :=
  LiftsOn.comp (f := fun x => (a, x)) g (.pair (.const a) .id) (fun _ _ => ⟨trivial, trivial⟩)

theorem input (m) : Soft.SettleIn s (drip s) (chord t m) (R.wish c f p d m) where
  lifts_h := part h.blocks_chord m
  lifts_f := part h.blocks_wish m
  tick_h l ne := by
    obtain ⟨i, rfl⟩ := tone_rep b m l
    exact h.valid.laws.tick_tone (h.here (.inl ne)).1
  tick_f l ne := by
    obtain ⟨i, rfl⟩ := tone_rep b m l
    exact h.valid.laws.tick_tone (h.here (.inr ne)).1
  chord l := (h.pitched l).1
  sym l := (h.pitched l).2.1
  hums l := (h.pitched l).2.2
  uniform l := (h.edge m l).1
  twist l := (h.edge m l).2

theorem lights (m) :
    Soft.Settled s R.G (drip s) c.b (lens s d).inner (lens s d).rim
      (chord t m) (R.wish c f p d m) (R.lit c f p d t m) :=
  h.spec.solves (h.input m)

theorem there (nz : R.lit c f p d t m (tone b m i) ≠ 0) :
    Live s b m i ∧ SoftInk b m ∧ Inventory s R.row w 1 d m i := by
  obtain ⟨l, ne, hk, hp⟩ := (h.lights m).spread _ nz
  obtain ⟨k, rfl⟩ := tone_rep b m l
  obtain ⟨lk, soft, count, ak⟩ := h.here ne
  have band : s.Allows w i := by
    suffices t : s.Allows w (tone b m k - tone b m i) by
      have z := ak.sub t
      rwa [tone, tone, add_sub_add_right_eq_sub, sub_sub_cancel] at z
    refine ⟨fun _ => by simp [hk], ?_⟩
    rw [Beat.pair_sub]
    have hp' : Price (-w) ((tone b m k).1.val - (tone b m i).1.val) :=
      hp.mono (neg_le_neg (le_trans (by xpay s.weight_pos []) h.row.width.1))
    exact price_prod_iff.mpr ⟨hp', by simp [Beat.pair, hk, Price.zero]⟩
  exact ⟨⟨lk.ink, lk.sector, h.row.width.tick band⟩, soft,
    ⟨⟨count, band, fun dry => (h.wet dry).elim, fun dry => (h.wet dry).elim,
      fun dry => (h.wet dry).elim⟩, fun dry => (h.wet dry).elim⟩⟩

theorem blocks_lit :
    Lifts (fun z : Ink b.Wave × Beat × K4 => R.lit c f p d t z.1 z.2.1 z.2.2) := by
  have l : Soft.Blocks (R.lit c f p d t) Set.univ :=
    h.spec.blocks h.blocks_chord h.blocks_wish fun m _ => h.input m
  exact l.mono fun _ _ => ⟨trivial, trivial⟩

theorem result [BarkTheory] :
    (R.stove c).Ferry w 1 d (R.wick c f p d t) := by
  unfold wick
  simp only [ite_eq_right h.wet]
  have tine (m i) : Tine s b m i (R.lit c f p d t m (tone b m i)) := by
    by_cases nz : R.lit c f p d t m (tone b m i) = 0
    · rw [nz]
      exact .zero h.valid.bark
    obtain ⟨live, soft, _⟩ := h.there nz
    exact h.valid.laws.of_sleeve live soft
      (le_trans (by xpay []) (lens_valid s d).width)
      ((h.lights m).chord _) ((h.lights m).filmy _) ((h.lights m).normal _).sym
  exact {
    lifts := (LiftsOn.id.fst.pair
      (((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).post h.valid.laws.lifts_tone).pair
        LiftsOn.id.snd.snd)).post h.blocks_lit
    stock := fun _ _ ne => (h.there ne).2.2
    cane := fun m i => (tine m i).toCane
    uniform := fun m i => (tine m i).uniform
    sym := fun m i => (tine m i).sym
    short := fun m _ => ⟨((h.lights m).chord _).support, fun a => (h.wet a.1).elim⟩
    normal := fun m _ _ => (h.lights m).normal _ }

omit h [PrismTheory] in
private theorem settle_sub {x h h' f f'}
    (a : Soft.SettleIn s x h f) (b : Soft.SettleIn s x h' f') :
    Soft.SettleIn s x (h - h') (f - f') where
  lifts_h := a.lifts_h.sub b.lifts_h
  lifts_f := a.lifts_f.sub b.lifts_f
  tick_h i ne := by
    by_cases z : h i = 0
    · exact b.tick_h i fun y => ne (by rw [Pi.sub_apply, z, y, sub_zero])
    exact a.tick_h i z
  tick_f i ne := by
    by_cases z : f i = 0
    · exact b.tick_f i fun y => ne (by rw [Pi.sub_apply, z, y, sub_zero])
    exact a.tick_f i z
  chord i := (a.chord i).sub (b.chord i)
  sym i := (a.sym i).sub (b.sym i)
  hums i u := (a.hums i u).sub (b.hums i u)
  uniform i := (a.uniform i).sub' (b.uniform i)
  twist i u k hk := by simp only [Pi.sub_apply, smul_sub, a.twist _ _ _ hk, b.twist _ _ _ hk]

omit h [PrismTheory] in
private theorem settle_price {G η x b d e op h h' f f' z p} (L : Soft.SettleSpec s G η x b d e op)
    (a : Soft.SettleIn s x h f) (u : Soft.SettleIn s x h' f')
    (hh : Twin z p h h') (hf : Twin z (p + η) f f') :
    Twin z (p - Soft.toll s) (op h f) (op h' f') := by
  refine ⟨L.price a hh.left hf.left, L.price u hh.right hf.right, ?_⟩
  have v := settle_sub a u
  have eq := L.add v u
  rw [sub_add_cancel, sub_add_cancel] at eq
  rw [eq, add_sub_cancel_right, sub_add_eq_add_sub]
  exact L.price v hh.gap (by rw [add_right_comm]; exact hf.gap)

theorem salary {R' : Drive s b} {f' p' t' z q} (h' : WickIn R' w c f' p' d t') (e : R.G = R'.G)
    (a : Twin z q (t m) (t' m)) (g : ∀ j, Twin z (q + c.eta)
      (R.gaugeMeter c f p j d m) (R'.gaugeMeter c f' p' j d m)) :
    Twin z (q - Soft.toll s) (R.wick c f p d t m) (R'.wick c f' p' d t' m) := by
  have t : Twin z q (chord t m) (chord t' m) := by
    unfold chord
    split
    · exact Twin.pi_iff.mpr fun i => a.apply _
    · exact Twin.zero
  have g : Twin z (q + c.eta) (R.wish c f p d m) (R'.wish c f' p' d m) :=
    Twin.pi_iff.mpr fun _ => Twin.pi_iff.mpr fun _ =>
      Twin.pi_iff.mpr fun j => (((g j).apply _).apply _).neg
  unfold wick lit
  rw [ite_eq_right h.wet, ite_eq_right h.wet, ← e]
  exact Twin.pi_iff.mpr fun _ => (settle_price h.spec (h.input m) (h'.input m) t g).apply _

end WickIn

abbrev soFar (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) :=
  R.coalOf ((R.stove c).prior d)

theorem Warm.quiet_gap [LoaderTheory] (W : R.Warm c w) (wet : ¬ d.Dry) {X}
    (hx : X ∈ Recovery.half s c 1) :
    X ∈ Soft.gap s (lens s d).inner := by
  obtain ⟨_, _, t⟩ := W.ticket
  have pos : 0 ≤ 0.70 * s.front :=
    mul_nonneg (by norm_num) (mon_pos _).le
  have p := (LoaderTheory.seedling t W.loader).quiet hx.1.1 hx.2 (hx.1.2.2.nonneg pos)
  exact p.mono (mul_le_mul_of_nonneg_left
    ((radius_wet s wet _).2.trans (by xpay [])) s.weight_pos.le)

theorem wet_surface (R : Drive s b) (wet : ¬ d.Dry) (soft : SoftInk b m) (i f) :
    keepOff 2 (R.Ld (lens s d) m i f) = Soft.surface s R.G f := by
  have e : R.damp (lens s d) m i = 0 := by
    rw [Prism.damp, ite_eq_left soft, Lens.change, ite_eq_right (show ¬(lens s d).dry from wet), sub_self]
  rw [Prism.Ld, Prism.undress, Prism.dress, e, neg_zero, Frame.zero_modulate, Frame.zero_modulate]
  rfl

abbrev poured (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) :=
  R.oilOf ((R.stove c).prior d)

abbrev offer (R : Drive s b) (c : Chamber) (d : Degree (Stamp c)) :=
  R.lit c (R.soFar c d) (R.poured c d) d ((R.stove c).tide d)

theorem use_offer (R : Drive s b) (wet : ¬ d.Dry) (m i) :
    (R.stove c).tideCorrection d m i = R.offer c d m (tone b m i) := by
  change R.wick c _ _ d _ m i = _
  rw [wick, ite_eq_right wet]

namespace Warm
variable [BarkTheory] [PrismTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [ProfileTheory] [GenericTheory] [LoaderTheory]
  [RecipeTheory] [IntegrationTheory] [AmberTheory]
  (W : R.Warm c w)
include W

theorem call (h : (R.stove c).Cut w ((R.stove c).prior d))
    (hd : d.size ≤ cap c) (wet : ¬ d.Dry)
    (a : (R.stove c).Ferry w 1 d ((R.stove c).tide d)) :
    R.WickIn w c (R.soFar c d) (R.poured c d) d ((R.stove c).tide d) :=
  let size := hd.trans W.fit
  ⟨W, wet, size, a, (W.fuel h).meter size⟩

theorem pier (hd : d.size ≤ cap c)
    (h : (R.stove c).Cut w ((R.stove c).prior d)) : (R.stove c).Pier w d := by
  have z (dry : d.Dry) : (R.stove c).tideCorrection d = 0 := by
    funext m
    change R.wick c _ _ d _ m = 0
    rw [wick, ite_eq_left dry]
  refine ⟨fun e => W.spill_plate h e hd, W.prior_short h hd,
    fun e dry => (W.amber h).stored.dry e d hd dry,
    fun a => ?_, z⟩
  by_cases dry : d.Dry
  · rw [z dry]
    exact .zero W.valid.bark
  exact (W.call h hd dry a).result

variable (Q : Quiver s b)
include Q

theorem service : (R.stove c).Service w (cap c) :=
  ⟨W.valid, R.stove_fitted c, W.fit, fun _ => W.pier,
   fun _ hd _ => W.dock Q hd⟩

variable [CargoTheory] [BookTheory]

theorem lit (hd : d.size ≤ cap c) (wet : ¬ d.Dry) :
    R.WickIn w c (R.soFar c d) (R.poured c d) d ((R.stove c).tide d) :=
  W.call ((W.service Q).prior_cut hd) hd wet (((W.service Q).ready hd).ferry 1)

theorem cache : Palette.WarmCache R c w where
  toCache := (W.service Q).cache Q.fuse
  bundle k hk := W.bundle ((W.service Q).cut k hk)
  flare k hk := (W.fuel ((W.service Q).cut k hk)).flare
  amber k hk := W.amber ((W.service Q).cut k hk)

theorem bulb {R' : Drive s b} (W' : R'.Warm c w) (e : R.G = R'.G) :
    Palette.Bulb R c R' where
  lamp hk _ _ :=
    (W.fuel ((W.service Q).cut _ hk)).lamp_price
      (W'.fuel ((W'.service Q).cut _ hk)) e
  mop hd wet := (W.lit Q hd wet).salary (W'.lit Q hd wet) e

theorem wax : Palette.Wax s b c where
  shelves := W.fit
  panel := panel ..
  cache H := H.cache Q
  bulb H H' eq := H.bulb Q H' (congrArg Prism.G eq)

theorem absent (hd : d.size ≤ cap c) (no : ¬ SoftInk b m) (i) :
    (R.stove c).tideCorrection d m i = 0 := by
  by_cases dry : d.Dry
  · rw [((W.service Q).ready hd).pier.mop_dry dry]
    rfl
  rw [R.use_offer dry]
  by_contra nz
  exact no ((W.lit Q hd dry).there nz).2.1

theorem even (hd : d.size ≤ cap c) (soft : SoftInk b m) (i) :
    let read := fun f => keepOff 2 (R.Ld (lens s d) m i f)
    let t := (R.stove c).tide d m i
    Set.EqOn (read (t + (R.stove c).tideCorrection d m i)) (read t)
      (Recovery.half s c 1) := by
  dsimp only
  have a := (W.service Q).ready hd
  by_cases dry : d.Dry
  · rw [a.pier.mop_dry dry, Pi.zero_apply, Pi.zero_apply, add_zero]
    exact Set.eqOn_refl ..
  rw [R.wet_surface dry soft, R.wet_surface dry soft]
  have K := ((a.ferry 1).cane m i).reg
  have L := (a.correction.cane m i).reg
  change Set.EqOn (keepOff 2 (R.pen.L (_ + _))) _ _
  intro X hx
  rw [W.valid.laws.valid_pen.field.L_add K L, keepOff_add, Pi.add_apply,
    R.use_offer dry]
  have z : keepOff 2 (R.pen.L (R.offer c d m (tone b m i))) X = 0 :=
    ((W.lit Q hd dry).lights m).surface _ _ (W.quiet_gap dry hx)
  rw [z, add_zero]
  rfl

theorem brace (pin : R.Unpinned) : (R.stove c).Braced (cap c) (Recovery.half s c) where
  half _ _ hx := hx.2
  reset := pin
  needle hn e i := by
    rw [(W.service Q).needle (by simpa [Degree.ofToken]) rfl]
    rfl
  hard e d m i hd no := by
    rw [Engine.draft]
    split
    · subst e
      change _ + (R.stove c).tideCorrection d m i = _
      rw [W.absent Q hd no, add_zero]
      rfl
    · rfl
  soft e d m i hd soft := by
    rw [Engine.draft]
    split
    · subst e
      exact W.even Q hd soft i
    · exact fun _ _ => rfl

theorem story [Soft.Edge] (pin : R.Unpinned) :
    Recovery.Story s R.G c R.row (cap c) (R.tree c) (R.defect c) :=
  (W.brace Q pin).story W.valid ((W.service Q).vault Q.fuse)

end Warm
end Drive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
