module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Sizes and eligibility of the transition phases

We use the design of `Roll` with subprice tiering among the hard colors.
A second subprice scale controls the moving cap on nonstandard hard digits.
`Register`: the chosen scales, for a working roll.

Eligibility: algebra, pinning by the mask predicate (`Satellite.plays`),
rough bounds on digits, and entropy of eligible spectra. These are pointwise spectral conditions,
not spatial estate conditions; cf. ADS `dann`, F.C2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

open Ultra ZoomCalc
open scoped Matrix

variable [Request] [Design] [Forecast] {m : Menu}

/-- Tier number. -/
def level (h : Hue m) : ℕ :=
  (Finset.univ.filter fun k => k < h).card

theorem level_strict : StrictMono (level (m := m)) := by
  intro a b h
  apply Finset.card_lt_card
  refine ⟨fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans h⟩, fun he => ?_⟩
  exact lt_irrefl a (Finset.mem_filter.mp
    (he (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))).2

/-- Coefficient for this color's pitch. -/
def tune (h : Hue m) : ℝ :=
  4.7505 - 0.0001 / ((Spice.samples m + 1 : ℝ) * (level h + 1))

theorem tune_band (h : Hue m) :
    0 < 4.7505 - tune h ∧ (4.7505 - tune h) * (Spice.samples m + 1 : ℝ) ≤ 0.0001 := by
  rw [tune, sub_sub_cancel]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))) (by norm_num)

theorem tune_bounds (h : Hue m) : 4.75 < tune h ∧ tune h < 4.76 := by
  obtain ⟨a, b⟩ := tune_band h
  have n := mul_nonneg a.le (Nat.cast_nonneg (Spice.samples m))
  constructor <;> linarith only [a, b, n]

theorem tune_strict : StrictMono (tune (m := m)) := by
  intro a b h
  unfold tune
  gcongr
  exact level_strict h

abbrev pitchFee (m : Menu) : ℝ := Spice.start m / 10

variable [Zoom]

namespace Roll
open scoped ZoomCalc.KGrow

abbrev halo (b : Roll m K) := ksubpow (b.tau⁻¹)

/-- Scales of a roll. -/
structure Register (b : Roll m K) (f : ℝ) : Prop where
  pos : 0 < f
  dur (h) : b.dur h = mon (f * h.band.scale)
  turn : b.turn = 2 * K.pi
  pitch : b.pitch = mon (f * pitchFee m)
  angle (h) : b.angle h = K.real (tune h)
  alpha : b.alpha = mon (f * Spice.dilation m)
  root_pos : 0 < b.root
  root : b.root ^ 2 = b.q
  soft (h) : b.soft h = mon (-(f * h.mask))
  n : b.n = mon (-(f * Spice.hard m))
  tier (h) : b.tier h = b.tau ^ level h
  chirp (h) : b.chirp h = mon (-(f * h.band.chirp))
  mesh (h) : b.mesh h = mon (-(f * h.band.grid))
  yaw : b.yaw = mon (f * (db m * c 7))
  offset : b.offset = mon (f * (db m * c 8))
  tau_pos : 0 < b.tau
  tau_small : b.tau ≺ₖ 1
  tau : ExactPrice 0 b.tau
  limit_pos : 0 < b.limit
  growing : 1 ≺ₖ b.limit
  limit : b.limit ≲ₖ[b.halo] 1
  pool (p) : b.pool p ≲ₖ 1
  space (p q) (i j : K) : p ≠ q → IntK i → i ≠ 0 → |i| ≤ b.limit ^ 2 → IntK j →
    1 ≲ₖ[b.halo] i * (b.pool p - b.pool q) - j

variable {b : Roll m K} {f : ℝ} {h : Hue m} {d e : Hard m K}

namespace Register
variable (r : b.Register f)
include r

theorem grid_pos (h : Hue m) : 0 < f * h.band.grid :=
  mul_pos r.pos (mul_pos (by norm_num) (Band.gap_pos _))

theorem mesh_pos (h) : 0 < b.mesh h := r.mesh h ▸ mon_pos _

theorem mesh_price (h) : ExactPrice (-(f * h.band.grid)) (b.mesh h) :=
  r.mesh h ▸ ExactPrice.mon _

theorem tau_halo : b.tau ≺ₖ[b.halo] 1 := by
  have : KHuge (b.tau⁻¹) := by kgrow [r.tau_small, r.tau_pos]
  kgrow [this.strict_subpow, r.tau_pos]

omit r in
theorem halo_le (b : Roll m K) : b.halo ≤ thin := ksubpow_le_thin _

theorem limit_price : Price 0 b.limit := by
  kgrow [r.limit.mono (halo_le b)]

theorem step_pos (h) : 0 < b.tau * b.mesh h * b.limit :=
  mul_pos (mul_pos r.tau_pos (r.mesh_pos h)) r.limit_pos

end Register

variable {x y z : K}

/-! ## Range rules -/

section
omit [Request] [Design] [Forecast]

theorem small_iff : Small x y ↔ 0 ≤ y ∧ x ≺ₖ₀ y := by
  rw [klittle_base_iff]
  constructor
  · intro h
    have := h 1 one_pos
    rw [map_one, one_mul] at this
    have hy := (abs_nonneg x).trans this
    rw [abs_of_nonneg hy]
    exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩
    rwa [abs_of_nonneg hy] at h

theorem small_pos_iff (hy : 0 < y) : Small x y ↔ x ≺ₖ y := by
  rw [small_iff, and_iff_right hy.le]
  exact ⟨fun h => h.strict hy.ne', KStrict.little⟩

theorem Small.bound (h : Small x y) : x ≲ₖ y := (small_iff.mp h).2.bound

theorem Small.zero (hy : 0 ≤ y) : Small 0 y := small_iff.mpr ⟨hy, .zero⟩

theorem Small.add (h : Small x z) (g : Small y z) : Small (x+y) z := by
  rw [small_iff] at *
  exact ⟨h.1, h.2.add g.2⟩

theorem Small.neg (h : Small x y) : Small (-x) y := by
  rw [small_iff] at *
  exact ⟨h.1, h.2.neg⟩

end

theorem Harmonic.zero : Harmonic f h 0 := ⟨.zero, .zero⟩

theorem Harmonic.add (a : Harmonic f h x) (c : Harmonic f h y) : Harmonic f h (x+y) :=
  ⟨a.1.add c.1, a.2.add c.2⟩

theorem Harmonic.neg (a : Harmonic f h x) : Harmonic f h (-x) := ⟨a.1.neg, a.2.neg⟩

theorem Tight.zero (r : b.Register f) : b.Tight h 0 :=
  ⟨fun _ _ => .zero, fun _ _ => .zero,
   fun _ _ => .zero r.limit_pos.le, fun _ _ => .zero (r.step_pos h).le, Hard.teeth_zero⟩

theorem Tight.add (u : b.Tight h d) (v : b.Tight h e) : b.Tight h (d+e) where
  int_knot p i := (u.int_knot p i).add (v.int_knot p i)
  int_tick p i := (u.int_tick p i).add (v.int_tick p i)
  knot p i := (u.knot p i).add (v.knot p i)
  tick p i := (u.tick p i).add (v.tick p i)
  teeth := u.teeth.add v.teeth

theorem Tight.neg (u : b.Tight h d) : b.Tight h (-d) where
  int_knot p i := (u.int_knot p i).neg
  int_tick p i := (u.int_tick p i).neg
  knot p i := (u.knot p i).neg
  tick p i := (u.tick p i).neg
  teeth := u.teeth.neg

theorem Plays.zero (r : b.Register f) : b.Plays h 0 := ⟨.zero r, Hard.unison_zero⟩

theorem Plays.neg (u : b.Plays h d) : b.Plays h (-d) := ⟨u.1.neg, u.2.neg⟩

theorem Range.zero (r : b.Register f) : b.Range f 0 :=
  ⟨fun _ => .zero r, fun _ => .zero⟩

theorem Range.neg {s} (u : b.Range f s) : b.Range f (-s) :=
  ⟨fun h => (u.hard h).neg, fun h => (u.mask h).neg⟩

namespace Tight

theorem knot_halo (r : b.Register f) (u : b.Tight h d) (p i) :
    d.knot p i ≲ₖ[b.halo] 1 :=
  (u.knot p i).bound.up.trans r.limit

theorem knot_price (r : b.Register f) (u : b.Tight h d) (p i) : Price 0 (d.knot p i) := by
  kgrow [(u.knot p i).bound, r.limit_price]

theorem plot_tick (u : b.Tight h d) (p i) :
    b.plot h (d.tick p i) ≲ₖ b.limit := by
  unfold plot
  kgrow [(u.tick p i).bound]

theorem tick_halo (r : b.Register f) (u : b.Tight h d) (p i) :
    d.tick p i / b.mesh h ≺ₖ[b.halo] 1 := by
  kgrow [r.tau_halo, r.limit, (u.tick p i).bound]

theorem tick_price (r : b.Register f) (u : b.Tight h d) (p i) :
    Price (-(f * h.band.grid)) (d.tick p i) := by
  kgrow [(u.tick p i).bound, r.limit_price, r.tau, r.mesh_price h]

end Tight

section
omit [Request] [Design] [Forecast]

theorem one_int (i : IntK x) (h : x ≠ 0) : 1 ≤ |x| := by
  cases lt_or_gt_of_ne h with
  | inl h =>
    rw [abs_of_neg h]
    linarith only [i.add_one_le .zero h]
  | inr h =>
    rw [abs_of_pos h, ← zero_add (1 : K)]
    exact IntK.zero.add_one_le i h

theorem low_int (i : IntK x) (h : x ≠ 0) : Low 0 x := by
  kgrow [one_int i h]

theorem int_tiny (i : IntK x) (h : x ≺ₖ 1) : x = 0 := by
  by_contra hx
  exact (one_int i hx).not_gt (by simpa using h.lt)

end

theorem Tight.slot_plot (u : b.Tight h d) :
    b.plot h d.slot ≲ₖ b.limit := by
  unfold Hard.slot plot
  split
  · rename_i v
    rw [div_right_comm]
    kgrow [show d.tick d.pool d.pin / (b.tau * b.mesh h) ≲ₖ b.limit from u.plot_tick _ _,
      one_int (u.int_knot d.pool d.pin) (Hard.pin_unit v)]
  · kgrow []

theorem Tight.slot_price (r : b.Register f) (u : b.Tight h d) :
    Price (-(f * h.band.grid)) d.slot := by
  unfold Hard.slot
  split
  · rename_i v
    simpa only [sub_zero] using
      (u.tick_price r d.pool d.pin).div (low_int (u.int_knot d.pool d.pin) (Hard.pin_unit v))
  · exact .zero

/-! ## Satellites -/

variable {j : ℝ}

section
omit [Request] [Design] [Forecast]

/-- Near the integers, measured in turns. -/
def NearTurn (j : ℝ) (x : K) : Prop := ∃ z, IntK z ∧ Price j (x-z)

namespace NearTurn

theorem of_price (h : Price j x) : NearTurn j x := ⟨0, .zero, by rwa [sub_zero]⟩

theorem int (h : IntK x) : NearTurn j x := ⟨x, h, by rw [sub_self]; exact .zero⟩

theorem add (h : NearTurn j x) (g : NearTurn j y) : NearTurn j (x+y) :=
  let ⟨u, h, k⟩ := h; let ⟨v, g, l⟩ := g
  ⟨u+v, h.add g, by rw [add_sub_add_comm]; exact k.add l⟩

theorem neg (h : NearTurn j x) : NearTurn j (-x) :=
  let ⟨u, h, k⟩ := h
  ⟨-u, h.neg, by rw [show -x - -u = -(x-u) by abel]; exact k.neg⟩

theorem sub (h : NearTurn j x) (g : NearTurn j y) : NearTurn j (x-y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

theorem mul_int (h : NearTurn j x) (i : IntK y) (p : Price 0 y) : NearTurn j (y*x) :=
  let ⟨u, h, k⟩ := h
  ⟨_, i.mul h, by simpa only [zero_add, mul_sub] using p.mul k⟩

theorem unwrap (h : NearTurn j x) (hj : 0 < j) (hx : x ≺ₖ 1) : Price j x := by
  obtain ⟨u, i, p⟩ := h
  have hk : x-u ≺ₖ 1 := by kgrow [hj, p]
  have := int_tiny i (by simpa using hx.sub hk)
  rwa [this, sub_zero] at p

theorem wave_iff : Price j (KC.wave x - 1) ↔ NearTurn j x := by
  constructor
  · intro h
    obtain ⟨u, i, p⟩ := IntK.exists_nearest x
    have le := KC.wave_lower p
    rw [KC.wave_sub_int _ i] at le
    exact ⟨u, i, (price_norm_iff.mpr h).of_abs_le (le.trans (le_abs_self _))⟩
  · rintro ⟨u, i, p⟩
    rw [← i.wave_eq_one]
    exact p.wave_sub

theorem wave (h : NearTurn j x) : Price j (KC.wave x - 1) := wave_iff.mpr h

end NearTurn
end

namespace Satellite

variable {ψ : K}

theorem tick (s : b.Satellite j h d ψ) (p i) :
    NearTurn j (d.knot p i * (ψ - b.pool p) - d.tick p i / b.mesh h) :=
  NearTurn.wave_iff.mp (s.2 p i)

theorem mono {j' : ℝ} (s : b.Satellite j h d ψ) (a : j' ≤ j) :
    b.Satellite j' h d ψ := ⟨s.1, fun p i => (s.2 p i).mono a⟩

theorem zero (r : b.Register f) : b.Satellite j h 0 ψ := by
  refine ⟨.zero r, fun p i => ?_⟩
  change Price _ (KC.wave (0 * _ - 0 / _) - 1)
  rw [zero_mul, zero_div, sub_zero, KC.wave_zero, sub_self]
  exact .zero

theorem add (s : b.Satellite j h d ψ) (t : b.Satellite j h e ψ) :
    b.Satellite j h (d+e) ψ := by
  refine ⟨s.1.add t.1, fun p i => NearTurn.wave ?_⟩
  change NearTurn _ ((_ + _) * _ - (_ + _) / _)
  rw [add_mul, add_div, add_sub_add_comm]
  exact (s.tick p i).add (t.tick p i)

theorem neg (s : b.Satellite j h d ψ) : b.Satellite j h (-d) ψ := by
  refine ⟨s.1.neg, fun p i => NearTurn.wave ?_⟩
  convert (s.tick p i).neg using 1
  rw [Hard.knot_neg, Hard.tick_neg]
  simp only [Pi.neg_apply]
  ring

theorem shift (r : b.Register f) (s : b.Satellite j h d ψ) {ψ'}
    (l : NearTurn j (ψ' - ψ)) : b.Satellite j h d ψ' := by
  refine ⟨s.1, fun p i => NearTurn.wave ?_⟩
  convert (s.tick p i).add (l.mul_int (s.1.int_knot p i) (s.1.knot_price r p i)) using 1
  ring

/-!
### The slot test

The mask predicate enforces the same pool and slot. To force the same pool,
compare two knot entries and cross out the mask phase: the pool difference
times an integer lands very near an integer, which is excluded by
`Register.space`. To force equality of the slot ratios (and to exclude
nonzero tick with zero knot), we also use j strictly above grid price.
-/

section

variable (r : b.Register f) (clear : f * h.band.grid < j)
include r clear

private theorem kill {x : K} (i : IntK x) (a : x / b.mesh h ≺ₖ 1)
    (s : NearTurn j (x / b.mesh h)) : x = 0 := by
  have u := s.unwrap ((r.grid_pos h).trans clear) a
  apply int_tiny i
  kgrow [u, clear, r.mesh_price h]

theorem mute (s : b.Satellite j h d ψ) {p i}
    (a : d.knot p i = 0) : d.tick p i = 0 :=
  kill r clear (s.1.int_tick p i) (s.1.tick_halo r p i).down
    (by simpa [a] using (s.tick p i).neg)

/-- Compare two active entries in satellites at the same mask phase. -/
theorem compare (s : b.Satellite j h d ψ) (t : b.Satellite j h e ψ) {p q i k}
    (a : d.knot p i ≠ 0) (u : e.knot q k ≠ 0) :
    p = q ∧ d.knot p i * e.tick q k = e.knot q k * d.tick p i := by
  have sc := (s.tick p i).mul_int (t.1.int_knot q k) (t.1.knot_price r q k)
  have tc := (t.tick q k).mul_int (s.1.int_knot p i) (s.1.knot_price r p i)
  let n := d.knot p i * e.knot q k
  let x := d.knot p i * e.tick q k - e.knot q k * d.tick p i
  have con : NearTurn j (n * (b.pool p - b.pool q) - x / b.mesh h) := by
    convert tc.sub sc using 1
    dsimp [n, x]
    ring
  have l : x / b.mesh h ≺ₖ[b.halo] 1 := by
    dsimp [x]
    rw [sub_div, mul_div_assoc, mul_div_assoc]
    exact (show _ ≺ₖ[b.halo] 1 by kgrow [s.1.knot_halo r p i, t.1.tick_halo r q k]).sub
      (by kgrow [t.1.knot_halo r q k, s.1.tick_halo r p i])
  have eq : p = q := by
    by_contra ne
    obtain ⟨z, iz, w⟩ := con
    have g : n * (b.pool p - b.pool q) - x / b.mesh h - z ≺ₖ[thin] 1 := by
      kgrow [w, (r.grid_pos h).trans clear]
    rw [sub_right_comm] at g
    have ge := (g.mono (Register.halo_le b)).add l
    rw [sub_add_cancel] at ge
    apply ge (r.space p q n z ne ((s.1.int_knot p i).mul (t.1.int_knot q k))
      (mul_ne_zero a u) ?_ iz)
    dsimp [n]
    kgrow [(small_pos_iff r.limit_pos).mp (s.1.knot p i),
      (small_pos_iff r.limit_pos).mp (t.1.knot q k)]
  refine ⟨eq, sub_eq_zero.mp (kill r clear ?_ l.down ?_)⟩
  · exact ((s.1.int_knot p i).mul (t.1.int_tick q k)).sub
      ((t.1.int_knot q k).mul (s.1.int_tick p i))
  · rw [eq, sub_self, mul_zero, zero_sub] at con
    simpa only [neg_neg] using con.neg

theorem plays (s : b.Satellite j h d ψ) : b.Plays h d := by
  have play {p i} (a : d.knot p i ≠ 0) : d.play :=
    Hard.play_of_knot_ne (fun h => a (congrFun h i))
  refine ⟨s.1, ?_, ?_, s.1.teeth⟩
  · intro p hp
    funext i; change _ = 0
    by_contra a
    exact hp (s.compare r clear s a (Hard.pin_unit (play a))).1
  · intro p i
    by_cases a : d.knot p i = 0
    · rw [a, mul_zero]
      exact s.mute r clear a
    have t := Hard.pin_unit (play a)
    rw [Hard.slot, ite_eq_left (play a), div_mul_eq_mul_div, eq_div_iff t,
      mul_comm, mul_comm (d.tick _ _)]
    exact (s.compare r clear s t a).2

theorem match_slot (s : b.Satellite j h d ψ) (t : b.Satellite j h e ψ)
    (a : d.play) (c : e.play) :
    d.pool = e.pool ∧ d.slot = e.slot := by
  have pn := Hard.pin_unit a
  have qn := Hard.pin_unit c
  obtain ⟨eq, eqn⟩ := s.compare r clear t pn qn
  refine ⟨eq, ?_⟩
  rw [Hard.slot, Hard.slot, ite_eq_left a, ite_eq_left c, div_eq_div_iff pn qn, mul_comm]
  exact eqn.symm.trans (mul_comm _ _)

end

end Satellite

/-! ### Saturated slots -/

variable {p : Pool m} {k : Label K} {σ ψ : K}

theorem Plays.satellite (u : b.Plays h d) (j : ℝ) :
    b.Satellite j h d (b.address h d.pool d.slot) := by
  refine ⟨u.1, fun q i => NearTurn.wave (NearTurn.of_price ?_)⟩
  rw [u.2.tick]
  by_cases eq : q = d.pool
  · subst q
    rw [address, add_sub_cancel_left, ← mul_div_assoc, mul_comm, sub_self]
    exact .zero
  · rw [u.2.single _ eq, Pi.zero_apply, zero_mul, mul_zero, zero_div, sub_zero]
    exact .zero

theorem strike_satellite_iff :
    b.Satellite j h (Hard.strike p k σ) ψ ↔
      b.Tight h (Hard.strike p k σ) ∧
        ∀ i, NearTurn j (k i * (ψ - b.address h p σ)) := by
  have e (i) : k i * (ψ - b.address h p σ) =
      (Hard.strike p k σ).knot p i * (ψ - b.pool p) - (Hard.strike p k σ).tick p i / b.mesh h := by
    simp only [address, Hard.tick_strike, Hard.knot_strike, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [e]
  constructor
  · intro s; exact ⟨s.1, s.tick p⟩
  · rintro ⟨u, g⟩
    refine ⟨u, fun q i => NearTurn.wave ?_⟩
    by_cases eq : q = p
    · subst q; exact g i
    apply NearTurn.of_price
    simp [Hard.tick_strike, Hard.knot_strike' _ _ _ eq]

theorem Plays.strike (r : b.Register f) (fit : Hard.Fits p k)
    (ik : ∀ i, IntK (k i)) (tiny : ∀ i, k i ≺ₖ b.limit)
    (is : IntK σ) (pay : b.plot h σ ≲ₖ 1) :
    b.Plays h (Hard.strike p k σ) := by
  have m := Hard.unison_strike fit σ
  have aux (q i) :
      IntK ((Hard.strike p k σ).knot q i) ∧ (Hard.strike p k σ).knot q i ≺ₖ b.limit := by
    by_cases v : q = p
    · rw [v, Hard.knot_strike]
      exact ⟨ik _, tiny _⟩
    · rw [Hard.knot_strike' _ _ _ v, Pi.zero_apply]
      exact ⟨.zero, kstrict_zero_iff.mpr r.limit_pos.ne'⟩
  refine ⟨⟨fun q i => (aux q i).1, fun q i => is.mul (aux q i).1,
    fun q i => (small_pos_iff r.limit_pos).mpr (aux q i).2, fun q i => ?_, m.teeth⟩, m⟩
  rw [small_pos_iff (r.step_pos h), Hard.tick_strike, Pi.smul_apply, smul_eq_mul]
  unfold plot at pay
  kgrow [pay, (aux q i).2, r.tau_pos, r.mesh_pos h]

theorem Satellite.strike (r : b.Register f) (u : b.Plays h (Hard.strike p k σ))
    (pulse : NearTurn j (ψ - b.address h p σ)) :
    b.Satellite j h (Hard.strike p k σ) ψ := by
  refine strike_satellite_iff.mpr ⟨u.1, fun i => ?_⟩
  simpa only [Hard.knot_strike] using
    pulse.mul_int (u.1.int_knot p i) (u.1.knot_price r p i)

theorem Plays.strum (r : b.Register f) {i} (hi : i ∈ vertexSet p)
    (is : IntK σ) (pay : b.plot h σ ≲ₖ 1) :
    b.Plays h (Hard.strum p i 1 σ) := by
  have vals (a : Fin 24) : IntK (if i = a then 1 else 0) ∧
      (if i = a then (1 : K) else 0) ≺ₖ b.limit := by
    split
    · exact ⟨.one, r.growing⟩
    · exact ⟨.zero, kstrict_zero_iff.mpr r.limit_pos.ne'⟩
  exact strike r (Hard.single_fits hi _) (fun _ => (vals _).1.sub (vals _).1)
    (fun _ => (vals _).2.sub (vals _).2) is pay

theorem Satellite.strum (r : b.Register f) {i} (hi : i ∈ vertexSet p)
    (is : IntK σ) (pay : b.plot h σ ≲ₖ 1)
    (pulse : NearTurn j (ψ - b.address h p σ)) :
    b.Satellite j h (Hard.strum p i 1 σ) ψ :=
  strike r (Plays.strum r hi is pay) pulse

theorem Satellite.match_paid (r : b.Register f) (clear : f * h.band.grid < j)
    (s : b.Satellite j h d ψ) (a : d.play)
    (is : IntK σ) (pay : b.plot h σ ≲ₖ 1)
    (pulse : NearTurn j (ψ - b.address h p σ)) :
    d.pool = p ∧ d.slot = σ := by
  have hi : 0 ∈ vertexSet p := by unfold vertexSet; split <;> simp
  obtain ⟨pool, slot, sec, _⟩ := Hard.strum_spec p 0 one_ne_zero σ
  have m := s.match_slot r clear (.strum r hi is pay pulse) a (Hard.play_of_sec sec)
  exact ⟨m.1.trans pool, m.2.trans slot⟩

theorem paid_unique (r : b.Register f) (clear : f * h.band.grid < j)
    {q : Pool m} {t : K}
    (is : IntK σ) (pay : b.plot h σ ≲ₖ 1) (pulse : NearTurn j (ψ - b.address h p σ))
    (it : IntK t) (pay' : b.plot h t ≲ₖ 1) (pulse' : NearTurn j (ψ - b.address h q t)) :
    p = q ∧ σ = t := by
  have hi : 0 ∈ vertexSet p := by unfold vertexSet; split <;> simp
  obtain ⟨pool, slot, sec, _⟩ := Hard.strum_spec p 0 one_ne_zero σ
  have m := (Satellite.strum r hi is pay pulse).match_paid r clear
    (Hard.play_of_sec sec) it pay' pulse'
  exact ⟨pool.symm.trans m.1, slot.symm.trans m.2⟩

/-! ## Spectral cost

A useful way to show a clock weight bound: a fixed schedule of
nonnegative vouchers, with an assignment to coordinates (can depend
on the mode). Only finitely many assignments. For scores in range,
on each hue the growing coordinates are confined to the mask and
the ticks of one pool. The sum of their costs is estimated via the
sum of gaps in `Bands`.
-/

variable {I T : Type}

omit [Request] [Design] [Forecast] in
theorem vouchers_weight [ClockTheory] [Finite I] [Fintype T] (v : T → ℝ)
    (nn : ∀ t, 0 ≤ v t) {S : Set (Clock I)}
    (pay : ∀ k ∈ S, ∃ a : T → I, ∀ i, Price 0 (k i) ∨
      ∃ t, a t = i ∧ Price (-v t) (k i)) :
    Clock.Weight S (∑ t, v t) := by
  let := Fintype.ofFinite I
  let u (a : T → I) (i : I) := ∑ t, if i = a t then v t else 0
  have term (a : T → I) (i : I) (t) : 0 ≤ if i = a t then v t else 0 := by
    split
    · exact nn t
    · exact le_rfl
  have pos (a i) : 0 ≤ u a i := Finset.sum_nonneg (fun t _ => term a i t)
  have total (a) : ∑ i, max (u a i) 0 = ∑ t, v t := by
    simp only [max_eq_left (pos _ _)]
    unfold u
    rw [Finset.sum_comm]
    simp
  have bound (a) := (Clock.weight_box 0 (u a)).mono (total a).le
  apply (Clock.weight_iUnion bound).of_subset

  intro k hk
  obtain ⟨a, g⟩ := pay k hk
  refine Set.mem_iUnion.mpr ⟨a, fun i => ?_⟩
  rw [Pi.zero_apply, sub_zero]
  rcases g i with h | ⟨t, rfl, h⟩
  · exact h.mono (neg_nonpos.mpr (pos a i))
  · have le := Finset.single_le_sum (fun t' _ => term a (a t) t') (Finset.mem_univ t)
    rw [ite_eq_left rfl] at le
    exact h.mono (neg_le_neg le)

/-- One voucher for the mask, 23 for ticks. -/
abbrev Voucher (m : Menu) := Hue m × Option (Fin 23)

def wage (f : ℝ) (v : Voucher m) : ℝ := f * v.1.band.cap

def assign (s : Score m K) : Voucher m → Key m
  | ⟨h, none⟩ => (h, .mask)
  | ⟨h, some i⟩ => (h, .tick (s.hard h).pool i)

omit [Zoom] in
theorem wage_nn (pos : 0 < f) (v : Voucher m) : 0 ≤ wage f v :=
  mul_nonneg pos.le (mul_nonneg (by norm_num) (Band.gap_pos _).le)

omit [Zoom] in
theorem wage_total (pos : 0 < f) :
    ∑ v : Voucher m, wage f v ≤ f * (db m * c 5) := by
  rw [Fintype.sum_prod_type]
  simp only [wage, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul, Band.cap, ← Finset.mul_sum, Hue.sum_gap]
  eprice [pos]

theorem Range.pays (r : b.Register f) {s} (u : b.Range f s) (q : Key m) :
    Price 0 (s.write q) ∨ ∃ v, assign s v = q ∧ Price (-wage f v) (s.write q) := by
  rcases q with ⟨h, _ | ⟨p, i⟩ | ⟨p, i⟩⟩
  · exact .inr ⟨(h, none), rfl, (u.mask h).2⟩
  · exact .inl ((u.hard h).1.knot_price r p i)
  · by_cases a : p = (s.hard h).pool
    · subst p
      refine .inr ⟨(h, some i), rfl, ((u.hard h).1.tick_price r _ _).mono (neg_le_neg ?_)⟩
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num) h.band.gap_pos.le) r.pos.le
    · left
      change Price 0 ((s.hard h).tick p i)
      rw [(u.hard h).2.tick, (u.hard h).2.single p a, Pi.zero_apply, mul_zero]
      exact .zero

variable [ClockTheory] [Finite I]

theorem weight_range [Fintype T] (r : b.Register f)
    (κ : Key m → I) (v : T → ℝ) (nn : ∀ t, 0 ≤ v t)
    {S : Set (Clock I)}
    (range : ∀ k ∈ S, b.Range f (Score.read (k ∘ κ)))
    (rest : ∀ k ∈ S, ∃ a : T → I, ∀ i ∉ Set.range κ,
      Price 0 (k i) ∨ ∃ t, a t = i ∧ Price (-v t) (k i)) :
    Clock.Weight S (f * (db m * c 5) + ∑ t, v t) := by
  let w : Voucher m ⊕ T → ℝ := Sum.elim (wage f) v
  have le : ∑ p, w p ≤ f * (db m * c 5) + ∑ t, v t := by
    rw [Fintype.sum_sum_type]
    exact add_le_add (wage_total r.pos) le_rfl
  have pw (p) : 0 ≤ w p :=
    match p with
    | .inl _ => wage_nn r.pos _
    | .inr _ => nn _
  apply Clock.Weight.mono _ le
  apply vouchers_weight w pw
  intro k hk
  obtain ⟨a, g⟩ := rest k hk
  refine ⟨Sum.elim (κ ∘ assign (Score.read (k ∘ κ))) a, fun i => ?_⟩
  by_cases h : i ∈ Set.range κ
  · obtain ⟨q, rfl⟩ := h
    have o := (range k hk).pays r q
    rw [Score.write_read] at o
    exact o.imp_right (fun ⟨v, e, l⟩ => ⟨.inl v, congrArg κ e, l⟩)
  · exact (g i h).imp_right (fun ⟨t, e, l⟩ => ⟨.inr t, e, l⟩)

theorem weight_extras (r : b.Register f)
    (κ : Key m → I) [Fintype ↥(Set.range κ)ᶜ] (u : I → ℝ) :
    Clock.Weight
      {k | b.Range f (Score.read (k ∘ κ)) ∧ ∀ i ∉ Set.range κ, Price (-u i) (k i)}
      (f * (db m * c 5) + ∑ i : ↥(Set.range κ)ᶜ, max (u i) 0) :=
  weight_range r κ _ (fun _ => le_max_right ..) (fun _ h => h.1)
    (fun _ h => ⟨Subtype.val, fun i hi =>
      .inr ⟨⟨i, hi⟩, rfl, (h.2 i hi).mono (neg_le_neg (le_max_left ..))⟩⟩)

/-- Play on the G wires, with only the extra wire requiring a growing frequency bound. -/
theorem weight_dial [E.Size] (r : b.Register f) :
    Clock.Weight
      {k | b.Range f (Score.readDial k) ∧
        Price (-(f * db m)) (k (dial m (.inr none))) ∧
        ∀ i, Price 0 (k (dial m (.inr (some i))))}
      (f * (db m * c 6)) := by
  let κ (q) := dial m (.inl q)
  have le : f * (db m * c 5) + ∑ _ : Unit, f * db m ≤ f * (db m * c 6) := by
    simp
    eprice [r.pos]
  apply Clock.Weight.mono _ le
  apply weight_range r κ _ (fun _ => mul_nonneg r.pos.le (db_pos m).le) (fun _ h => h.1)
  intro k hk
  refine ⟨fun _ => dial m (.inr none), fun i hi => ?_⟩
  obtain ⟨q, rfl⟩ := (dial m).surjective i
  match q with
  | .inl q => exact (hi ⟨q, rfl⟩).elim
  | .inr none => exact .inr ⟨(), rfl, hk.2.1⟩
  | .inr (some j) => exact .inl (hk.2.2 j)

end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
