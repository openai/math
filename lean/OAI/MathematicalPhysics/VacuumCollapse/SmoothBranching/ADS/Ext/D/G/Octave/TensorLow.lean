module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.TensorStop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Roll

/-!
# Transition kernels: building blocks

For the argument on effective kernels of the transition waves.
Compare ADS, dann (the pocket transition, geometry of mixed
interactions, paying through edge operators on kernels),
bchirp (integration along rulings); F.C12 (pencil interactions).

The transition engine uses a tensor-like argument for the colors
of chords within the packet. We use it for both

* many colors with the one long length scale,
* many colors with many different length scales, and an extra
  axial-reduction clock.

Some conditions to organize the proof:

1. `Coat`: a raw condition sufficient for analyzing action of
   **earlier** waves' edge operators on active grammar fields.
2. `Blue`: more stability conditions on grammar slices; includes
   how to handle action of the transition waves' own ruling
   operators (also see the cipher method).
3. `Bulb`: for singling out the hardest, one-color case of the
   argument before assembling many colors. The part of our
   kernel calculus involving widths through a slot or aperture
   of a particular color is needed only to attain *this* step.
   Once there is an adequate grammar just for activating the one
   color at a time, we can do the calculation with all of them!

Here the earlier packets are in general *faster* than transition.
But the ruling motion in question is that of an effective edge
on the slower grammar (so it can pass through our width aperture).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc Head Lyre

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {m : Menu} {σ α β ρ : Type} {ι : α → Type}

abbrev FieldSpace (β : Type) (ι : α → Type) (ρ : Type) :=
  Sheet β ι ρ → Prop

/-! ## Operator setting -/

/-- A setup for the transition effectivity argument.
In addition to the skin we have an algebra of ground fields,
and a bandwidth for operations at mask-only colors. -/
structure Console (m : Menu) (β ρ : Type) where
  skin : Skin m
  air : Ground β ρ → Prop
  band : ℝ

namespace Console

variable (c : Console m β ρ)

abbrev kit := c.skin.kit
abbrev b := c.skin.b
abbrev f := c.skin.f
abbrev plan := c.skin.plan

abbrev Has (k) := c.plan.Has k
abbrev patches (k) := c.skin.patches (score k) (whistle k)
abbrev face (k) := c.plan.face k
abbrev atCoord := c.kit.atCoord

/-- Crude width to recover after removing all tones. -/
abbrev cost := c.f * (db m * 1e8)

/-- Total carrier, using the additive convention; does not include
an extra-clock phase. -/
def tone (k : Tone m) (x : K4) :=
  c.b.additive (score k) x * c.b.tone (score k) false x

/-- We allow a fixed frequency on an extra clock throughout some of
the effective kernel analysis. Isolate its key. -/
def whistleKey (m : Menu) := dial m (.inr none)

/-- Whistle-only mode (silent in all colors). -/
def rest (m : Menu) (η : K) : Tone m := Pi.single (whistleKey m) η

variable [LinearOrder α] (u : Stop m ι)

/-- Raw properties we need on a scalar field at fixed whistle,
including:
* bounded spectrum and mode eligibility (other than the silent mode);
* occupancy of eligible modes;
* mode coefficients, stripped, have at least the crude width.
  We use this alone, not any aperture marking individual hues.

We only use Fourier coefficients on integer frequencies.
-/
structure Coat (η : K) (y : Sheet β ι ρ) : Prop where
  loop : u.Loop y
  modes : u.Modes y (fun k => whistle k = η ∧ (k = rest m η ∨ c.Has k))
  face (k) : c.Has k → ∀ b z, u.coeff y k b z ≠ 0 → z.2.2 ∈ c.face k
  width (k) : c.Has k → ∀ x ∈ c.face k, ∀ b θ v,
    Hol (fun q => star (c.tone k q) * u.coeff y k b (θ, v, q)) (disc c.cost x)

/-- No silent mode. -/
abbrev Active (y : Sheet β ι ρ) : Prop := u.Modes y c.Has

/-- Spectrum lies in one sector: fixed knots, and who's playing.
We compare only scores; for fields as above the whistle frequency
will additionally be fixed. -/
abbrev Sector (k : Tone m) (y : Sheet β ι ρ) : Prop :=
  u.Modes y (fun r => Cipher.Alike (score r) (score k))

/-- Pure key (single secular color and no whistle). -/
abbrev Pure (k : Tone m) : Prop := Kit.pure (score k) (whistle k)

/-- Scalar ruling transport formula on all present opportunities
in a sector. -/
def Carries (k₀ : Tone m) (o : Axis.Use) (y w : Sheet β ι ρ) : Prop :=
  ∀ k, c.Has k → whistle k = whistle k₀ → Cipher.Alike (score k) (score k₀) →
    ∀ a ∈ c.patches k, ∀ b θ v,
      u.coeff w k b (θ, v, c.atCoord k a) = c.kit.carry (score k) o
        (fun d => u.coeff y k b (θ, v, c.atCoord k d)) a

/-- Closure for scalar ruling transport within pure sectors of a color. -/
def Stream (η : K) (h : Hue m) (V : FieldSpace β ι ρ) : Prop :=
  ∀ k, c.Has k → whistle k = η → Pure k → (score k).anchor = h →
    ∀ y, V y → Sector u k y →
      ∀ o, ∃ w, V w ∧ Sector u k w ∧ c.Carries u k o y w

/-- Criteria on a space of fields. -/
structure Pale (η : K) (V : FieldSpace β ι ρ) : Prop where
  crew : Crew c.air V
  coat {y} : V y → c.Coat u η y
  panel (h) : u.Panel c.band h V

/-- Stronger, with the pure ruling transport. -/
structure Blue (η : K) (V : FieldSpace β ι ρ) : Prop extends c.Pale u η V where
  stream (h) : c.Stream u η h V

/-! ### Credentials -/

/-- An opportunity-wise expression agrees with a ground field. -/
def Coupon (k : Tone m) (g : Coord K → K) : Prop :=
  ∃ y : Ground β ρ, c.air y ∧ ∀ a ∈ c.patches k,
    ∀ b v, y b (v, c.atCoord k a) = g a

/-- Ingredients needed as coupons (see also Cipher). -/
structure Paid (k : Tone m) : Prop where
  cut : c.Coupon k (fun a => c.kit.cut (c.atCoord k a))
  jac (i j) : c.Coupon k (fun a => c.b.jac (score k).anchor a i j)
  inv (i j) : c.Coupon k (fun a => (c.b.jac (score k).anchor a)⁻¹ i j)
  det : c.Coupon k (fun a => |(c.b.jac (score k).anchor a).det|)
  frame (i j) : c.Coupon k (fun a => c.kit.frame (score k) a i j)
  lower (i j) : c.Coupon k (fun a => c.kit.lower (score k) a i j)
  quarter : c.Coupon k (c.kit.quarter (score k))
  quarterInv : c.Coupon k (fun a => (c.kit.quarter (score k) a)⁻¹)
  ping (i) : c.Coupon k (fun a => c.b.pingHz (score k).anchor (c.atCoord k a) i)
  torque : (score k).sec → whistle k ≠ 0 → (score k).driver = none →
    c.Coupon k (fun a => (c.kit.torque (score k).anchor a)⁻¹)

/-- Credentials for action of the operator. -/
structure Framed : Prop where
  issued : c.skin.Issued
  basis : BasisSet c.air
  paid (k) : c.Has k → c.Paid k
  pos : 0 < c.f
  on (h) (x) : x ∈ c.skin.footprint h → c.b.On h x
  radio : c.b.Radio c.f

/-- Union of opportunities. -/
def area := {x | ∃ k, c.Has k ∧ x ∈ c.face k}

abbrev eye (x : K4) (r : K) : Set K4 := {v | c.b.Incoming c.f x r v}

/-- Credentials on a palette from an earlier packet. -/
structure Mate (e : Palette β ρ) : Prop where
  quality : ∃ q l g, e.Quality q l g ∧ q ≤ c.cost ∧ l ≤ c.cost
  installed : ∃ W, e.band ≤ W ∧ e.Installed W c.air
  le_band : e.band ≤ c.band
  low_band : e.band ≤ c.f * (m.v 242 : ℝ)⁻¹
  portrait : Portrait.On c.cost c.area c.eye e c.air

end Console

/-! ## Tensor setup -/

/-- Usage parameters. The two prices are width costs. `breeze`
is an arbitrary ambient algebra (fields with additional
admissibility conditions); we'll keep the grammars within it. -/
structure Sleeve (β : Type) (ι : α → Type) (ρ : Type) where
  pre : Set α
  fee : ℝ
  bulk : ℝ
  breeze : FieldSpace β ι ρ

namespace Console

variable [LinearOrder α]
variable (c : Console m β ρ) (u : Stop m ι) (l : Sleeve β ι ρ)
  (D : Set (MI σ))

/-- Ambient algebra ready. -/
structure Calm : Prop where
  coeffs : Coeffs l.breeze
  coat {y} : l.breeze y → c.Coat u 0 y

/-- Raw requirements on each field. -/
structure Mild (y : Sheet β ι ρ) : Prop where
  breeze : l.breeze y
  wide (b z) : z.2.2 ∈ c.skin.shutter → Hol (y b) (disc l.fee z)
  uniform (b) : UniformZ l.bulk (y b)

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

/-- Initial grammar (not yet using the clock for this packet). -/
structure Cold (T : Grammar σ β ι ρ) : Prop where
  sound : Sound D l.pre T
  base : ∀ p, c.air p → T.base p
  mild {d y} : d ∈ D → T d y → c.Mild l y
  still {d y} : d ∈ D → T d y → u.Still y

/-- A good grammar for activating a set of colors, compatible
with the initial grammar. Panel/stream criteria are required only
for the designated colors. -/
structure Warm (s : Set (Hue m)) (T J : Grammar σ β ι ρ) : Prop where
  sound : Sound D l.pre J
  mild {d y} : d ∈ D → J d y → c.Mild l y
  uses {d y} : d ∈ D → J d y → u.Uses s y
  inc {d y} : d ∈ D → T d y → J d y
  mean {d y} : d ∈ D → J d y → T d (u.mean y)
  panel {d} : d ∈ D → ∀ h ∈ s, u.Panel c.band h (J d)
  stream {d} : d ∈ D → ∀ h ∈ s, c.Stream u 0 h (J d)

/-- The crucial case: activate just one color. -/
abbrev Bulb (h : Hue m) (T J : Grammar σ β ι ρ) : Prop :=
  c.Warm u l D {h} T J

end Console

/-! ## Playing colors and pure sectors -/

namespace Console

variable {k k' : Tone m} {h : Hue m} {c : Console m β ρ}

abbrev Like (k k' : Tone m) := Cipher.Alike (score k) (score k')

namespace Like

theorem refl (k : Tone m) : Like k k := ⟨fun _ => rfl, fun _ => rfl⟩

theorem symm (h : Like k k') : Like k' k :=
  ⟨fun _ => (h.knots _).symm, fun _ => (h.play _).symm⟩

theorem trans (h : Like k k') {k''} (h' : Like k' k'') : Like k k'' :=
  ⟨fun _ => (h.knots _).trans (h'.knots _), fun _ => (h.play _).trans (h'.play _)⟩

theorem pure (h : Like k k') (w : whistle k = whistle k') (p : Pure k) :
    Pure k' := by
  have sec := Skin.pure_sec p
  unfold Pure Kit.pure at *
  rw [← h.sec, ← h.driver sec, ← w]
  exact p

end Like

theorem play_iff : (score k).play ↔ ∃ h, (score k h).play := by
  refine ⟨fun hk => ⟨_, Cipher.anchor_play hk⟩, ?_⟩
  rintro ⟨h, a⟩
  simp only [Row.play, Bool.or_eq_true, decide_eq_true_eq] at a
  simp only [Score.play, decide_eq_true_eq]
  exact a.imp (fun l => ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩⟩)
    (fun r => ⟨h, by simpa [Score.masks] using r⟩)

theorem pin_knot (p i) : k (pin h (.knot p i)) = ((score k).hard h).knot p i := rfl
theorem pin_tick (p i) : k (pin h (.tick p i)) = ((score k).hard h).tick p i := rfl
theorem pin_mask : k (pin h .mask) = (score k).mask h := rfl

theorem row_eq_zero : score k h = 0 ↔ ∀ p, k (pin h p) = 0 := by
  constructor
  · intro hz p
    rcases p with ⟨p, i⟩ | ⟨p, i⟩ | _
    all_goals simp only [pin_knot, pin_tick, pin_mask, Score.mask, Score.hard, hz]
    all_goals rfl
  · intro z
    exact Prod.ext (Prod.ext (funext fun p => funext fun i => z (.knot p i))
      (funext fun p => funext fun i => z (.tick p i))) (z .mask)

omit [E.Size] in
theorem play_zero : (0 : Row m K).play = false := by
  simp [Row.play, Row.hard, Hard.play, Row.mask, Hard.knot]

theorem peg_mem : h ∈ (score k).pegs ↔ ((score k).hard h).knot ≠ 0 := by
  simp [Score.pegs, Hard.play]

theorem row_play : (score k h).play ↔ h ∈ (score k).pegs ∨ (score k).mask h ≠ 0 := by
  simp [Row.play, Score.pegs, Score.hard, Score.mask]

theorem row_iff (hn : h ∉ (score k).pegs) :
    (score k h).play ↔ (score k).mask h ≠ 0 := by rw [row_play, or_iff_right hn]

theorem mask_mem : h ∈ (score k).masks ↔ (score k).mask h ≠ 0 := by simp [Score.masks]

@[simp] theorem whistle_rest (η : K) :
    whistle (rest m η) = η :=
  Pi.single_eq_same _ _

@[simp] theorem rest_pin (η : K) (h : Hue m) (p) :
    rest m η (pin h p) = 0 :=
  Pi.single_eq_of_ne (by simp [pin, whistleKey]) _

theorem score_rest (η : K) : score (rest m η) = 0 :=
  funext fun _ => row_eq_zero.mpr (rest_pin η _)

@[simp] theorem rest_zero : rest m 0 = 0 := Pi.single_zero _

theorem play_rest (η : K) : ¬(score (rest m η)).play := by
  rw [play_iff]
  simp [score_rest, play_zero]

theorem Like.played (l : Like k k') (a : (score k).play) : (score k').play :=
  play_iff.mpr ⟨_, (l.play _).symm.trans (Cipher.anchor_play a)⟩

namespace Has

theorem legal (a : c.Has k) : c.skin.Legal k := a.mem

theorem range (a : c.Has k) : c.b.Range c.f (score k) := a.legal.range

theorem play (a : c.Has k) : (score k).play := a.legal.play

theorem anchor (a : c.Has k) : (score k (score k).anchor).play :=
  Cipher.anchor_play a.play

theorem ne_rest (a : c.Has k) (η) : k ≠ rest m η := fun e => play_rest η (e ▸ a.play)

theorem ne_zero (a : c.Has k) : k ≠ 0 := rest_zero ▸ a.ne_rest 0

theorem muted (a : c.Has k) (e : ¬(score k h).play) : score k h = 0 := by
  simp [Row.play] at e
  exact Prod.ext ((a.range.hard h).2.mute e.1) e.2

theorem cover (a : c.Has k) {x} (hx : x ∈ c.face k) :
    ∃ d ∈ c.patches k, c.atCoord k d = x := by
  obtain ⟨d, hd, rfl⟩ := hx.2.2 _ a.anchor
  exact ⟨d, ⟨hd, hx⟩, rfl⟩

end Has

namespace Pure

theorem sec (a : Pure k) : (score k).sec := Skin.pure_sec a

theorem whistle_zero (a : Pure k) : whistle k = 0 := by
  simp only [Pure, Kit.pure, Bool.and_eq_true, decide_eq_true_eq] at a
  exact a.2

theorem pegs (a : Pure k) : (score k).pegs = {(score k).anchor} :=
  Cipher.sec_pegs a.sec

theorem plays (a : Pure k) : (score k).play := by
  refine play_iff.mpr ⟨(score k).anchor, row_play.mpr (.inl ?_)⟩
  rw [a.pegs]
  exact Finset.mem_singleton_self _

theorem solo (a : Pure k) (n : h ≠ (score k).anchor) : ¬(score k h).play := by
  intro b
  have mask := mask_mem.mpr ((row_iff (by rwa [a.pegs, Finset.mem_singleton])).mp b)
  have d : ((score k).masks.filter (· ≠ (score k).anchor)).Nonempty :=
    ⟨h, Finset.mem_filter.mpr ⟨mask, n⟩⟩
  simp [Pure, Kit.pure, Score.driver, d] at a

end Pure

/-- A pure key has no frequencies outside its color. -/
theorem Pure.only (hp : Pure k) (hk : c.Has k) {j} (hj : j ∉ rows {(score k).anchor}) :
    k j = 0 := by
  obtain ⟨q, rfl⟩ := (dial m).surjective j
  rcases q with ⟨⟨h, p⟩⟩ | (_ | r)
  · have : h ≠ (score k).anchor := fun e => hj ⟨h, e, p, rfl⟩
    exact row_eq_zero.mp (hk.muted (hp.solo this)) _
  · exact hp.whistle_zero
  · exact hk.legal.other _

variable [LinearOrder α] {u : Stop m ι} {η : K} {y : Sheet β ι ρ}
  {V : FieldSpace β ι ρ}

theorem Sector.like (s : Sector u k y) (i : CartInt k') (h : u.coeff y k' ≠ 0) :
    Like k' k := s k' i h

theorem Coat.active (g : c.Coat u η y) (s : Sector u k y) (e : (score k).play) :
    c.Active u y := by
  intro i hi v
  rcases (g.modes i hi v).2 with rfl|h
  · exact (play_rest _ ((s.like hi v).symm.played e)).elim
  · exact h

theorem Coat.active_iff (g : c.Coat u 0 y) : c.Active u y ↔ u.mean y = 0 := by
  constructor
  · intro h
    by_contra n
    exact (h 0 CartInt.zero n).ne_zero rfl
  · intro h i hi v
    rcases (g.modes i hi v).2 with rfl|a
    · rw [rest_zero] at v
      exact (v h).elim
    · exact a

theorem Coat.signal [ClockTheory] (g : c.Coat u η y) (hy : Hull.Good y)
    (a : c.skin.Issued) : u.Signal y := by
  obtain ⟨p, hp⟩ := ClockTheory.weight_bounded a.entropy
  obtain ⟨q, hq⟩ := exists_price (rest m η)
  refine ⟨hy, g.loop, min p q, ?_⟩
  intro i hi v
  rcases (g.modes i hi v).2 with rfl|h
  · exact hq.mono (min_le_right ..)
  · exact (hp i h.mem hi).mono (min_le_left ..)

theorem Coat.uses [FourierTheory] (g : c.Coat u η y) (hy : Hull.Good y)
    (s : Sector u k y) (p : Pure k) (w : whistle k = η) :
    u.Uses {(score k).anchor} y := by
  refine (u.skip_iff hy g.loop _).mpr ?_
  intro i hi v
  have l := (s.like hi v).symm
  rw [l.anchor]
  have qi := l.pure (w.trans (g.modes i hi v).1.symm) p
  exact (strip_eq_zero _).mpr (fun _ hj => qi.only (g.active s p.plays i hi v) hj)

theorem Sector.blank_iff [FourierTheory] (s : Sector u k y)
    (hy : Hull.Good y) (ly : u.Loop y) (ne : y ≠ 0) :
    u.Blank h y ↔ h ∉ (score k).pegs := by
  rw [Stop.blank_iff hy ly]
  constructor
  · intro p
    obtain ⟨i, hi, v⟩ := Stop.exists_coeff hy ly ne
    rw [← (s.like hi v).pegs]
    exact p i hi v
  · intro n i hi v
    rw [← (s.like hi v).pegs] at n
    exact n

theorem Sector.blank [FourierTheory] (s : Sector u k y)
    (hy : Hull.Good y) (ly : u.Loop y) (n : h ∉ (score k).pegs) :
    u.Blank h y := by
  by_cases hy' : y = 0
  · subst y; exact fun _ => rfl
  exact (s.blank_iff hy ly hy').mpr n

theorem carry_congr [Axis.RingTheory] (r : c.skin.Issued) (hk : c.Has k) (p : Pure k)
    {f g} (e : Set.EqOn f g (c.patches k)) (o) {a} (ha : a ∈ c.patches k) :
    c.kit.carry (score k) o f a = c.kit.carry (score k) o g a := by
  obtain ⟨chan, travel⟩ := (r.responds _ hk).channel p a ha
  unfold Kit.carry
  dsimp only
  congr 2
  apply Axis.RingTheory.ring_congr chan
  intro t ht
  rw [e (travel _ ht)]

theorem Carries.zero (o) : c.Carries u k o 0 0 := by
  intro i _ _ _ a _ b θ v
  unfold Kit.carry
  simp only [Stop.coeff_zero, Pi.zero_apply, mul_zero]
  rw [show (fun _ => (0 : KC)) = (0 : K → KC) from rfl, (Wing.ring_linear ..).map_zero]
  simp

/-- Stream condition when the fields do not use knots of this color. -/
theorem stream_auto [FourierTheory]
    (b : ∀ y, V y → Hull.Good y ∧ u.Loop y)
    (e : ∀ y, V y → u.Blank h y) :
    c.Stream u η h V := by
  intro k _ _ p a y hy s o
  refine ⟨y, hy, s, ?_⟩
  by_cases n : y = 0
  · rw [n]; exact .zero o
  obtain ⟨good, loop⟩ := b y hy
  exact False.elim (((s.blank_iff good loop n).mp (e y hy))
    (by rw [p.pegs, a]; exact Finset.mem_singleton_self _))

theorem blue_of_whistle (v : c.Pale u η V) (h : η ≠ 0) : c.Blue u η V where
  toPale := v
  stream _ _ _ w p := (h (w.symm.trans p.whistle_zero)).elim

end Console

/-! ## Warming and width -/

namespace Console

variable [LinearOrder α]
variable {c : Console m β ρ} {u : Stop m ι} {l : Sleeve β ι ρ}
  {D : Set (MI σ)}
variable {d : MI σ} {T J : Grammar σ β ι ρ}
  {y : Sheet β ι ρ} {s : Set (Hue m)}

theorem Cold.empty (t : c.Cold u l D T) : c.Warm u l D ∅ T T where
  sound := t.sound
  mild := t.mild
  uses hd hy := (t.still hd hy).skip _
  inc _ hy := hy
  mean hd hy := by rw [(t.still hd hy).mean]; exact hy
  panel _ _ hh := hh.elim
  stream _ _ hh := hh.elim

namespace Warm

variable (g : c.Warm u l D s T J)
include g

theorem coat (a : c.Calm u l) (hd : d ∈ D) (hy : J d y) : c.Coat u 0 y :=
  a.coat (g.mild hd hy).breeze

theorem keeps_mean (hd : d ∈ D) (hy : J d y) : J d (u.mean y) :=
  g.inc hd (g.mean hd hy)

theorem osc (hd : d ∈ D) (hy : J d y) : J d (u.osc y) :=
  (g.sound.stable hd).sub hy (g.keeps_mean hd hy)

theorem crew (t : c.Cold u l D T) (hd : d ∈ D) : Crew c.air (J d) where
  toStable := g.sound.stable hd
  mul hp hy := g.sound.toAlg.coeff_mul hd
    (g.inc g.sound.down.zero (t.base _ hp)) hy
  dx := g.sound.dx hd
  hol hy b z := ⟨_, ((g.mild hd hy).uniform b).hol z⟩

theorem panel_any (hd : d ∈ D) (h) : u.Panel c.band h (J d) := by
  by_cases hh : h ∈ s
  · exact g.panel hd h hh
  · exact Stop.panel_auto (g.sound.stable hd) (fun _ hy => (g.uses hd hy).skips hh)

theorem blue [FourierTheory] (t : c.Cold u l D T) (a : c.Calm u l) (hd : d ∈ D) :
    c.Blue u 0 (J d) where
  crew := g.crew t hd
  coat := g.coat a hd
  panel := g.panel_any hd
  stream h := by
    by_cases hh : h ∈ s
    · exact g.stream hd h hh
    · exact stream_auto (fun _ hy => ⟨(g.sound.stable hd).good hy, (g.coat a hd hy).loop⟩)
        (fun _ hy => ((g.uses hd hy).skips hh).blank)

theorem more [FourierTheory] (t : c.Cold u l D T) (a : c.Calm u l) {s'} (e : s ⊆ s') :
    c.Warm u l D s' T J :=
  { g with
    uses hd hy := (g.uses hd hy).more e
    panel hd h _ := g.panel_any hd h
    stream hd h _ := (g.blue t a hd).stream h }

end Warm

section
variable [FourierTheory]

/-- A mode witness at a point. -/
theorem witness (hy : Hull.Good y) (ly : u.Loop y) {b z} (n : y b z ≠ 0) :
    ∃ k, CartInt k ∧ u.coeff y k b z ≠ 0 := by
  contrapose! n
  rw [← u.line_dialAt y b z]
  have hz : u.line y b z = u.line 0 b z := by
    apply fourierCoeffZ_inj (u.lifts_line hy ..) (ly b z)
      (.const _) (fun _ _ _ => rfl)
    intro k hk
    change u.coeff y k b z = u.coeff (0 : Sheet β ι ρ) k b z
    rw [n k hk, u.coeff_zero]
    rfl
  rw [hz]
  rfl

/-- An active field is supported in the area (in particular on the shutter). -/
theorem Coat.area {η} (g : c.Coat u η y) (hy : Hull.Good y)
    (p : c.Active u y) {b z} (n : y b z ≠ 0) :
    z.2.2 ∈ c.area := by
  obtain ⟨k, hk, v⟩ := witness hy g.loop n
  have a := p k hk (fun e => v (by rw [e]; rfl))
  exact ⟨k, a, g.face k a b z v⟩

end

theorem shutter {x} (hx : x ∈ c.area) : x ∈ c.skin.shutter := by
  obtain ⟨_, _, v⟩ := hx; exact v.1

theorem Mild.fee [FourierTheory] (mild : c.Mild l y)
    (a : c.Calm u l) (p : c.Active u y) (b) :
    UniformZ l.fee (y b) := by
  have good := a.coeffs.good mild.breeze
  refine ⟨good b, fun z => ?_⟩
  by_cases h : ∀ t ∈ disc l.fee z, y b t = 0
  · exact (Hol.const 0).congr (fun t ht => (h t ht).symm)
  push Not at h
  obtain ⟨t, ht, v⟩ := h
  rw [← disc_eq ht]
  exact mild.wide b t (shutter ((a.coat mild.breeze).area good p v))

theorem Warm.active_osc (g : c.Warm u l D s T J) (a : c.Calm u l)
    (hd : d ∈ D) (hy : J d y) : c.Active u (u.osc y) :=
  (g.coat a hd (g.osc hd hy)).active_iff.mpr (u.mean_osc y)

end Console

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave
