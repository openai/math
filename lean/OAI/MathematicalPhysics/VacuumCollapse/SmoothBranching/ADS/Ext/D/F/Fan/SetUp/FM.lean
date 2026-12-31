module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.RunLip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunReed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch

/-!
# Final fan: Clock prerequisites

Part of ADS demit.
* Spin: Passive-clock modes
* Quartz: Clock windows
* Fork: Cartesian momentum for clock windows
* Chime: Rebound of a clock source
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.FM

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
# Spin: Passive-clock modes

For the hard **clock** sector of the final fan (ADS demit).
The slot packets live on the ξ, η torus (passive parameters).
View `ClockHard` by frequency, including width through the
dynamically shifted pocket coordinates.
-/

section

open ZoomCalc T.Glide E.Place
open scoped Matrix

open scoped ComplexConjugate

variable [Zoom]

abbrev Carrier := KV 2
abbrev BasePt := Sky × K4
abbrev Signals := Carrier → BasePt → KM

def panel (f : Braid) (z : Carrier × BasePt) : KM :=
  f (Pict.key z.1 z.2.1) z.2.2

def audio (f : Braid) : Signals := Clock.mode (panel f)

def hear (f : Braid) (k : Carrier) (a : Sky) : MF :=
  fun x => audio f k (a, x)

def play (m : Signals) : Braid :=
  fun j x => Clock.paint m (Pict.pass j, Pict.sky j, x)

variable {f g : Braid} {m n : Signals} {k : Carrier}

theorem panel_lifts (h : Lifts (Function.uncurry f)) : Lifts (panel f) :=
  let l : Lifts (fun z : Carrier × BasePt => Pict.key z.1 z.2.1) :=
    .pi fun
      | .inl i => LiftsOn.id.snd.fst.apply i
      | .inr i => LiftsOn.id.fst.apply i
  (l.pair LiftsOn.id.snd.snd).post h

theorem audio_zero : audio 0 = 0 := Clock.mode_zero
theorem audio_add (f g) : audio (f+g) = audio f + audio g := Clock.mode_add ..
theorem audio_sub (f g) : audio (f-g) = audio f - audio g := Clock.mode_sub ..

theorem hear_zero (k a) : hear 0 k a = 0 := by funext x; rw [hear, audio_zero]; rfl
theorem hear_add (f g k a) : hear (f+g) k a = hear f k a + hear g k a := by
  funext x; rw [hear, audio_add]; rfl
theorem hear_sub (f g k a) : hear (f-g) k a = hear f k a - hear g k a := by
  funext x; rw [hear, audio_sub]; rfl

theorem entry (f k a x i j) :
    audio f k (a, x) i j = fourierCoeffZ (fun r => f (Pict.key r a) x i j) k :=
  Clock.mode_entry ..

theorem play_key (m r a x) :
    play m (Pict.key r a) x = synthZ (fun k => m k (a, x)) r := rfl

def StereoPair (m n : Signals) : Prop :=
  ∀ k, CartInt k → ∀ z i j, conj (m k z i j) = n (-k) z i j

theorem stereoPair (h : Pict.Pair f g) : StereoPair (audio f) (audio g) := by
  rintro k _ ⟨a, x⟩ i j
  unfold Pict.Pair at h
  simp only [entry, conj_fourierCoeffZ, h]

def unmat (i : Rotate.Iso) : KM →ₗ[KC] KM where
  toFun := i.unmat
  map_add' := by intros; rw [Rotate.Iso.unmat, mul_add, add_mul]; rfl
  map_smul' := by intros; rw [Rotate.Iso.unmat, Matrix.mul_smul, Matrix.smul_mul]; rfl

def skyOf (n : Spot) : Sky := ![n.τ, 0, n.v]

def more (n : Spot) (v : Carrier) : Spot := (v+n.1, n.2)

variable [Request] [Design] [Forecast] (p : SetUp)

def area : Set K4 := p.t.b.pocketChart '' {q | p.Core q}

/-- A nonzero frequency in a box (a coarse box is enough). -/
structure Valid (k : Carrier) : Prop where
  int : CartInt k
  price : Price (-width₂ p.t.y) k
  ne : k ≠ 0

def roster : Set Carrier := {k | Valid p k}

def hum (k : Carrier) (m : BasePt → KM) (n : Spot) : KM :=
  waveZ k (p.shift n) • m (skyOf n, p.t.b.pocketChart n.q)

structure Clear (k : Carrier) (m : BasePt → KM) : Prop where
  symm z : (m z).IsSymm
  support {a x} : m (a, x) ≠ 0 → x ∈ area p
  turn a b x : m (still a + b, x) = a.turn.unmat (m (b, a.turn.pos x))
  beat {a} : p.scene.beat a → ∀ b x, m (a+b, x) = m (b, x)
  fixed τ v ζ ζ' x : m (![τ, ζ, v], x) = m (![τ, ζ', v], x)
  hol {n : Spot} : p.Core n.q → Hol (hum p k m) (p.zone n)

/-- Good modes. Boundedness needed separately. -/
structure Sent (m : Signals) : Prop where
  lifts : Clock.LiftsSeq m
  off : Clock.Supported (roster p) m
  clear {k : Carrier} : Valid p k → Clear p k (m k)

theorem weight [ClockTheory] : Clock.Weight (roster p) p.t.f := by
  have w := Clock.weight_price (i := Feed) (width₂ p.t.y)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, max_eq_left (by xpay p.t.y.pos [])] at w
  norm_num at w
  exact (w.of_subset (fun _ h => h.price)).mono (by xpay p.t.y.pos [])

theorem bounded : Clock.Bounded (roster p) := ⟨_, fun _ h _ => h.price⟩

variable {p}

theorem Valid.neg (h : Valid p k) : Valid p (-k) :=
  ⟨h.int.neg, h.price.neg, neg_ne_zero.mpr h.ne⟩

theorem more_maps {n z : Spot} (hz : z ∈ p.zone n) (v) :
    more z v ∈ p.zone (more n v) := by
  refine ⟨fun i => ?_, hz.2⟩
  dsimp only [more, Pi.add_apply]
  rw [add_sub_add_left_eq_sub]
  exact hz.1 i

variable (p)
theorem pocket_at (f : Braid) (n) :
    p.pocket f n = panel f (p.shift n, skyOf n, p.t.b.pocketChart n.q) := by
  unfold pocket keyAt
  rw [mul_zero]
  rfl

theorem more_at (f : Braid) (n v) :
    p.pocket f (more n v) = panel f (v + p.shift n, skyOf n, p.t.b.pocketChart n.q) := by
  have e : p.shift (more n v) = v + p.shift n := add_sub_assoc ..
  rw [pocket_at, e]; rfl

variable {p}

theorem periodic (h : p.Tone f) : Clock.Periodic (panel f) :=
  fun z r _ hk => congrFun (h.period _ r hk) z.2

theorem lifts_each (h : p.Tone f) (z) : Lifts (fun r => panel f (r, z)) :=
  (LiftsOn.id.pair (.const _)).post (panel_lifts h.lifts)

section
variable [FourierTheory] (h : p.Tone f)
include h

theorem pair_of (g' : p.Tone g) (e : StereoPair (audio f) (audio g)) :
    Pict.Pair f g := by
  intro c x i j
  let z := (Pict.sky c, x)
  have w := fourierCoeffZ_inj ((lifts_each h z).entry i j).conj
    (fun r u hu => congrArg (fun m : KM => conj (m i j)) (periodic h z r u hu))
    ((lifts_each g' z).entry i j)
    (fun r u hu => congrArg (fun m : KM => m i j) (periodic g' z r u hu)) (by
      intro l hl
      have a := e _ hl.neg z i j
      rw [entry, entry, conj_fourierCoeffZ, neg_neg] at a
      exact a)
  rw [← Pict.key_eta c]
  exact congrFun w (Pict.pass c)

theorem arc_iff (n : K → Spot) :
    (∀ r, Arc (fun t => p.pocket f (more (n t) r))) ↔
    ∀ k, CartInt k → Arc (fun t => hum p k (audio f k) (n t)) := by
  simp only [more_at]
  rw [arc_iff_fourierCoeffZ
    (f := fun t v => panel f (v + p.shift (n t), skyOf (n t), p.t.b.pocketChart (n t).q))]
  · apply forall_congr' fun k => forall_congr' fun hk => ?_
    let z t := (skyOf (n t), p.t.b.pocketChart (n t).q)
    congr! 2 with t
    exact fourierCoeffZ_translate (lifts_each h (z t)) (periodic h _) _ hk
  · exact fun _ _ => (LiftsOn.id.add (.const _)).post (lifts_each h _)
  · intro t _ x r hr
    dsimp only
    rw [add_right_comm x]
    exact periodic h _ _ _ hr

end

/-! ## Reading hard fields -/

section
variable (h : p.ClockHard f)
include h

omit [Request] [Design] [Forecast] h in
theorem audio_eq {a x b y}
    (e : ∀ r, f (Pict.key r a) x = f (Pict.key r b) y) :
    audio f k (a, x) = audio f k (b, y) := by
  simp only [audio, Clock.mode_apply, panel, e]

theorem support {a x} (e : audio f k (a, x) ≠ 0) : x ∈ area p := by
  contrapose! e
  have g (r) : panel f (r, a, x) = 0 := not_not.mp fun n => e (h.support _ _ n)
  simp only [audio, Clock.mode_apply, g, fourierCoeffZ_zero]

theorem still_sky (r a) :
    f (Pict.key r ![a 0, 0, a 2]) = f (Pict.key r a) :=
  (h.still _ _ 0 (a 1) r).trans
    (congrArg (f ∘ Pict.key r) (by funext i; fin_cases i <;> rfl : ![a 0, a 1, a 2] = a))

theorem pocket_sky (q a r) :
    p.pocket f (r + p.clock (starPoint p.t.b q (a 0)), ![a 0, a 2], q) =
    panel f (r, a, p.t.b.pocketChart q) := by
  rw [pocket_at, panel]
  change f (Pict.key (r + _ - p.clock (starPoint p.t.b q (a 0))) ![a 0, 0, a 2]) _ = _
  rw [add_sub_cancel_right, still_sky h]
  rfl

theorem hol_tuner {x} (hx : x ∈ area p) (a r₀) :
    Hol (fun r => panel f (r, a, x)) (disc (width₂ p.t.y) r₀) := by
  obtain ⟨q, hq, rfl⟩ := hx
  let m r : Spot := (r + p.clock (starPoint p.t.b q (a 0)), ![a 0, a 2], q)
  refine ((h.hol (n := m r₀) hq).comp
    ((Hol.id.add (.const _)).pair (.const _)) ?_).congr (fun _ _ => pocket_sky h q a _)
  rintro r ⟨v, l, e⟩
  refine ⟨fun i => ⟨v, ?_, ?_⟩, mem_box_self, mem_box_self⟩
  · fin_cases i
    · exact (show width p.t.y ≤ width₂ p.t.y by xpay p.t.y.pos []).trans_lt l
    · exact l
  · simpa [m] using e i

variable [FourierTheory]

theorem valid {a x} (hk : CartInt k) (e : audio f k (a, x) ≠ 0) : Valid p k := by
  refine ⟨hk, (hol_iff_fourierCoeffZ (lifts_each h.toTone (a, x)) (periodic h.toTone _)).mp
    (hol_tuner h (support h e) a) _ hk e, ?_⟩
  rintro rfl
  apply e
  ext i j : 1
  rw [entry, h.mean]
  rfl

theorem quiet : Clock.Supported (roster p) (audio f) := by
  rintro k hk hn
  funext ⟨a, x⟩
  exact not_not.mp fun e => hn (valid h hk e)

theorem clear (hk : CartInt k) : Clear p k (audio f k) where
  symm := Clock.isSymm_mode (f := panel f) (fun _ => h.symm ..) _
  support := support h
  turn a b x := by
    have e r : panel f (r, still a + b, x) =
        unmat a.turn (panel f (r, b, a.turn.pos x)) :=
      congrFun (h.sync.turn r a b) x
    simp only [audio, Clock.mode_apply, e, ← map_fourierCoeffZ]; rfl
  beat ha _ _ := audio_eq fun _ => congrFun (h.sync.beat ha ..) _
  fixed _ _ _ _ _ := audio_eq fun _ => congrFun (h.still ..) _
  hol {n} hn _ hu vu := (arc_iff h.toTone _).mp (fun r =>
    h.hol (n := more n r) hn (((Arc.const r).add hu.fst).pair hu.snd)
      (fun _ ht => more_maps (vu ht) r)) _ hk

variable [ClockTheory]

theorem sent : Sent p (audio f) where
  lifts := Clock.lifts_mode_seq (panel_lifts h.lifts)
  off := quiet h
  clear hk := clear h hk.int

theorem cost {x q} (b : ∀ k, Valid p k → ∀ a, Price q (hear f k a x)) (j) :
    Price (q-p.t.f) (f j x) := by
  rw [← Pict.key_eta j]
  exact Clock.price_of_mode (x := (Pict.sky j, x)) (panel_lifts h.lifts) (periodic h.toTone)
    (weight p) (fun _ hk hn => congrFun (quiet h _ hk hn) _) (fun _ hk _ => b _ hk _) _

omit [FourierTheory] in
theorem paid {q} (b : Price q f) (k a) : Price q (hear f k a) :=
  fun x => Clock.price_mode (x := (a, x)) (panel_lifts h.lifts) (fun _ => b _ _) k

end

/-! ## Playing modes to a hard field -/

theorem hum_zero : hum p k 0 = 0 := by
  funext v; simp [hum]

theorem Clear.zero : Clear p k 0 where
  symm _ := Matrix.isSymm_zero
  support e := (e rfl).elim
  turn _ _ _ := by simp [Rotate.Iso.unmat]
  beat _ _ _ := rfl
  fixed _ _ _ _ _ := rfl
  hol _ := by rw [hum_zero]; exact .const _

namespace Sent

variable (h : Sent p m)
include h

theorem heard (hk : CartInt k) : Clear p k (m k) := by
  by_cases g : Valid p k
  · exact h.clear g
  · rw [h.off _ hk g]
    exact Clear.zero

variable [ClockTheory]

theorem audio_play (hk : CartInt k) : audio (play m) k = m k :=
  Clock.mode_paint h.lifts (bounded p) h.off hk

theorem play_price {q : ℝ} (b : ∀ k, Valid p k → Price q (m k)) :
    Price (q-p.t.f) (play m) :=
  fun _ _ => Clock.price_paint h.lifts (weight p)
    (fun _ hk hn => congrFun (h.off _ hk hn) _) (fun _ hk _ => b _ hk _) _

theorem play_lifts : Lifts (Function.uncurry (play m)) := by
  have l : Lifts (fun z : Pict.Key Feed × K4 => (Pict.pass z.1, Pict.sky z.1, z.2)) :=
    .pair (.pi fun _ => LiftsOn.id.fst.apply _) (.pair (.pi fun _ => LiftsOn.id.fst.apply _) (.snd .id))
  exact l.post (Clock.band_paint h.lifts (bounded p) h.off).lifts

theorem tone {q : ℝ} (b : ∀ k, Valid p k → Price q (m k)) : p.Tone (play m) where
  lifts := h.play_lifts
  bounded := ⟨_, h.play_price b⟩
  symm _ _ := Clock.isSymm_paint (fun _ hk => (h.heard hk).symm) _
  sync := {
    turn := by
      intro r a b
      ext x : 1
      rw [Rotate.Iso.pull, play_key, play_key]
      change _ = unmat a.turn _
      rw [map_synthZ]
      exact congrFun (synthZ_congr fun _ hk => (h.heard hk).turn a b x) _
    beat := by
      intro a ha r b
      ext x : 1
      rw [play_key, play_key]
      exact congrFun (synthZ_congr fun _ hk => (h.heard hk).beat ha b x) _
  }
  support j x := by
    contrapose!
    intro e
    rw [← Pict.key_eta j, play_key, ← synthZ_zero (Pict.pass j)]
    exact congrFun (synthZ_congr fun _ hk => not_not.mp fun d => e ((h.heard hk).support d)) _
  period _ _ _ hk := funext fun _ => Clock.periodic_paint m _ _ _ hk

theorem hard [FourierTheory] {q : ℝ} (b : ∀ k, Valid p k → Price q (m k)) :
    p.ClockHard (play m) where
  toTone := h.tone b
  still τ v ζ ζ' r := by
    ext x : 1
    rw [play_key, play_key]
    exact congrFun (synthZ_congr fun _ hk => (h.heard hk).fixed τ v ζ ζ' x) _
  mean a x i j := by
    have u : (0 : Carrier) ∉ roster p := fun e => e.ne rfl
    rw [← entry, h.audio_play .zero, h.off _ .zero u]; rfl
  hol {n} hn u hu vu := by
    have e := (arc_iff (h.tone b) u).mpr (fun k hk => by
      rw [h.audio_play hk]; exact (h.heard hk).hol hn hu vu) 0
    simpa [more] using e

end Sent

/-! ## The equation per mode -/

def tap (f : Braid) (a : Sky) : Carrier × K4 → KM :=
  fun z => f (Pict.key z.1 a) z.2

section
omit [Request] [Design] [Forecast]
variable {w : ℝ} (h : Pict.Width w f)
include h

theorem tap_uniform (a) : UniformZ w (tap f a) := by
  let s (z : Carrier × K4) := Pict.key z.1 a
  have l : Lifts s := .pi fun | .inl _ => .const _ | .inr i => LiftsOn.id.fst.apply i
  refine ⟨(l.pair (.snd .id)).post h.lifts, fun z => ?_⟩
  have g : Hol s (disc w z) :=
    fun _ hu _ => fun | .inl _ => .const _ | .inr i => hu.fst.apply i
  refine (h.hol (s z, z.2)).comp (g.pair Hol.id.snd) ?_
  rintro y ⟨u, p, g₁, g₂⟩
  refine ⟨u, p, ?_, g₂⟩
  change Price u (s y - s z)
  rintro (i|i)
  · change Price _ (a i - a i)
    rw [sub_self]; exact Price.zero
  · exact g₁ i

theorem uniform [ClockTheory] (k a) : UniformZ w (hear f k a) :=
  Clock.uniform_mode (tap_uniform h a) k
end

variable [ClockTheory] {w : ℝ}

theorem hear_L (h : Pict.Width w f) (k a) :
    hear (p.L f) k a = Raw.L p.s.Λ p.house (hear f k a) :=
  Clock.mode_lin (tap_uniform h a) _ _ _

theorem hear_div [RawTheory] {q} (h : Pict.Width w f) (div : p.Div q f) (k a) :
    Raw.PriceOn p.b.roi q (Raw.div p.house (hear f k a)) :=
  fun _ hx => Primer.price_divMode (tap_uniform h a) (fun _ => div _ _ hx) k

end

/-!
# Quartz: Clock windows

For the hard clock solve (ADS demit). At any passive-clock frequency
in our box we can treat both clocks together, as a single
noncharacteristic problem. This part builds the windows.
-/

section

open ZoomCalc T.Glide E.Place
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast] (p : SetUp)

open Axis Pane

/-- Sites for clock windows (center of window). -/
structure Garden (g : Glass) (z : K4) : Prop extends p.Eye g where
  patch : z ∈ Glass.patch
  core : p.Core (g.port z)

abbrev room : ℝ := 0.25 * p.firstSpeed

namespace Garden

variable {p} {g : Glass} {z : K4} (h : Garden p g z)

include h

theorem move {u} (hu : u ∈ disc 0 z) : Garden p g u := by
  have a := Eye.patch h.patch hu
  have b := (h.geo.go h.patch a le_rfl).mpr (by
    obtain ⟨_, q, w⟩ := hu
    exact ⟨_, q, by intro i; fin_cases i; exact w 2; exact w 3⟩)
  obtain ⟨c, d⟩ := b
  rw [zero_add] at c d
  exact ⟨h.toEye, a, h.core_move h.core c (d.mono p.dfee_le)⟩

end Garden

omit [Request] [Design] [Forecast] in
private theorem short (y : K) : ∃ v, Turn v ∧ |y + v| ≤ 100 := by
  have π := K.pi_pos
  have w : 0 < 2 * K.pi := by positivity
  obtain ⟨i, h, l, r⟩ := IntK.exists_floor (y/(2*K.pi))
  refine ⟨-i*(2*K.pi), ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [Turn, mul_div_cancel_right₀ _ w.ne']
    exact h.neg
  · linarith only [(le_div_iff₀ w).mp l]
  · have p : K.pi ≤ 4 := by
      simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.pi_le_four
    linarith only [(div_lt_iff₀ w).mp r, p]

def jump (v : K) : K4 := Pi.single 3 (p.t.b.a * v)

section
variable {p} (h : p.OK) {q : K4}
include h

theorem jump_core (e : p.Core q) {v} (hv : Turn v) :
    p.Core (q + jump p v) :=
  h.core_turn e (by simp [jump]) (by simp [jump]) hv

theorem jump_pos (e : p.Core q) {v} (hv : Turn v) :
    p.t.b.pocketChart (q + jump p v) = p.t.b.pocketChart q := by
  apply (h.regular.chart_eq (q := p.t.b.pocket _) (r := p.t.b.pocket _)
    (h.shelf_pocket (jump_core h e hv).shelf) (h.shelf_pocket e.shelf)).mpr
  simpa [Deck, jump, Ann.pocket, turn_zero, add_div, h.regular.a.pos.ne'] using hv

theorem find_eye (e : p.Core q) :
    ∃ (g : Glass) (v : K), p.Eye g ∧ Turn v ∧ g.y = (q + jump p v) 3 := by
  obtain ⟨v, hv, d⟩ := short (q 3 / p.t.b.a)
  have s := jump_core h e hv
  let y := (q + jump p v) 3
  have ey : y ∈ Glass.eyes p.t.b := ⟨
    s.2.2.pocket_of_one_le h.regular p.t.Δ_pos.le (by norm_num), by
      simpa [y, jump, add_div, h.regular.a.pos.ne']⟩
  have b := h.ready.geometry y ey
  refine ⟨_, v, ⟨h, ?_, h.ink ey⟩, hv, b.eye_eq⟩
  rw [b.eye_eq]; exact b

end

variable {p} {g : Glass}

theorem back (h : p.Eye g) {q : K4} (s : p.Core q) (w : Price p.t.db (q 3 - g.y)) :
    Garden p g (g.back q) ∧ (p.loup g).chart (g.back q) = p.t.b.pocketChart q := by
  have f : q ∈ Glass.window p.t.db g.y := ⟨h.depth s.shelf, w⟩
  refine ⟨⟨h, h.geo.into_back f, ?_⟩, congrArg _ (h.geo.right f)⟩
  rwa [h.geo.right f]

theorem cover (h : p.OK) {x} (hx : x ∈ area p) :
    ∃ g z, Garden p g z ∧ (p.loup g).chart z = x := by
  obtain ⟨q, s, rfl⟩ := hx
  obtain ⟨g, v, m, hv, y⟩ := find_eye h s
  rw [← jump_pos h s hv]
  exact ⟨_, _, back m (jump_core h s hv) (by rw [y, sub_self]; exact Price.zero)⟩

def here (p : SetUp) (n : Spot) := p.t.b.pocketChart n.q

/-! ## Clock combination and speed -/

variable (p)

def ringK (k : Carrier) (i : Feed) := 2 * K.pi * k i

def pitch (k : Carrier) (q : K4) :=
  ringK k 0 * p.clock q 0 + ringK k 1 * p.clock q 1

def phase (g : Glass) (k : Carrier) := pitch p k ∘ g.port

def drum (g : Glass) (k : Carrier) :=
  if k 1 = 0 then ringK k 0 * p.tempo g else ringK k 1 * p.S.slope g

def grad (f : K4 → K) (q : K4) : K4 := fun i => difZ f q (Pi.single i 1)

def reed (g : Glass) (k : Carrier) (z : K4) : K4 :=
  fun i => grad (phase p g k) z i / drum p g k

theorem phase_eq (g : Glass) (k) (z) :
    KC.phase (phase p g k z) = waveZ k (p.clock (g.port z)) := by
  simp only [phase, pitch, ringK, Function.comp_apply, waveZ, KC.wave,
    pairZ_pi, Fin.sum_univ_two, pairZ_k]
  congr 1
  ring

omit [Request] [Design] [Forecast] in
private theorem turn_price : ExactPrice 0 (2*K.pi) := by
  simpa only [map_ofNat, zero_add] using (ExactPrice.real (c := 2) (by norm_num)).mul ExactPrice.pi_const

omit [Request] [Design] [Forecast] in
theorem low_int {a : K} (ha : IntK a) (e : a ≠ 0) : Low 0 a := by
  have b : IntK |a| := (abs_choice a).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha.neg)
  exact ExactPrice.one.2.of_abs_le (by simpa using IntK.zero.add_one_le b (abs_pos.mpr e))

omit [Request] [Design] [Forecast] in
theorem small_int {a : K} (ha : IntK a) (e : High 0 a) : a = 0 :=
  not_not.mp fun d => low_int ha d e

variable {p} {k : Carrier}

namespace Valid

variable (v : Valid p k)
include v

theorem first (e : k 1 = 0) : k 0 ≠ 0 := by
  intro a
  apply v.ne
  funext i
  fin_cases i; exact a; exact e

theorem pay (i) : Price (-width₂ p.t.y) (ringK k i) := by
  simpa [ringK] using turn_price.1.mul (v.price i)

theorem low {i} (e : k i ≠ 0) : Low 0 (ringK k i) := by
  have u := low_int (ints.mp v.int i) e
  simpa [ringK] using turn_price.2.mul u

theorem low_drum (h : p.Eye g) : Low (-p.firstSpeed) (drum p g k) := by
  unfold drum; split
  · rename_i e
    simpa using (v.low (v.first e)).mul h.tempo.2
  · rename_i e
    exact ((v.low e).mul h.slope.2).mono (by xpay p.t.y.pos [])

theorem speed (h : p.Eye g) :
    p.firstSpeed ≤ logPitch (drum p g k) ∧ logPitch (drum p g k) ≤ p.t.f := by
  have l := v.low_drum h
  have r : Price (-p.t.f) (drum p g k) := by
    unfold drum; split
    · exact ((v.pay _).mul h.tempo.1).mono (by xpay p.t.y.pos [])
    · exact ((v.pay _).mul h.slope.1).mono (by xpay p.t.y.pos [])
  have m := exact_pitch l.ne_zero
  exact ⟨by simpa using m.low_iff.mp l, by simpa using m.price_iff.mp r⟩

end Valid

section
variable (h : p.Eye g)
include h

theorem hol_phase (k) : Hol (phase p g k) Glass.patch :=
  ((Hol.const _).mul h.tock_hol).add ((Hol.const _).mul h.also_hol)

theorem phase_adapted (k) : Adapted 0 Glass.patch (phase p g k) where
  hol _ hz := (hol_phase h k).mono (Eye.patch hz)
  lifts := by
    have z := h.ink.lifts.post h.lifts_clock
    exact ((LiftsOn.const _).mul (z.apply 0)).add ((LiftsOn.const _).mul (z.apply 1))

variable [ArcTheory] {z : K4}

omit h [Request] [Design] [Forecast] [ArcTheory] in
theorem patch_wide : WideZ (Glass.patch : Set K4) :=
  ⟨_, fun _ hz => Eye.patch hz⟩

theorem hol_reed (k) : Hol (reed p g k) Glass.patch := by
  simp only [reed, grad, div_eq_mul_inv, hol_pi_iff]
  exact fun i => ((hol_phase h k).hol_difZ_const patch_wide (Pi.single i 1)).mul (.const _)

theorem reed_adapted [TransferTheory] [FilterTheory] (k) :
    Adapted 0 Glass.patch (reed p g k) where
  hol _ hz := (hol_reed h k).mono (Eye.patch hz)
  lifts := by
    refine .pi fun i => ?_
    simp only [reed, grad, div_eq_mul_inv]
    exact ((phase_adapted h k).lifts.difZ_const_dir (hol_phase h k) patch_wide _).mul (.const _)

theorem phase_dif (hz : z ∈ Glass.patch) (l : K4) :
    difZ (phase p g k) z l =
      ringK k 0 * difZ (p.tock g) z l + ringK k 1 * difZ (p.also g) z l := by
  have a := ((h.tock_hol.mono (Eye.patch hz)).at_disc mem_disc_self).hasDifZ l
  have b := ((h.also_hol.mono (Eye.patch hz)).at_disc mem_disc_self).hasDifZ l
  exact ((a.const_smul (ringK k 0)).add (b.const_smul (ringK k 1))).difZ

theorem close (v : Valid p k) (hz : z ∈ Glass.patch) {l : K4} (hl : Price 0 l) :
    Price (tilt p.t.y) (difZ (phase p g k) z l / drum p g k - l 1) := by
  rw [phase_dif h hz, drum]
  split
  · rename_i e
    have b : ringK k 1 = 0 := by simp [ringK, e]
    rw [b, zero_mul, add_zero, mul_div_mul_left _ _ (v.low (v.first e)).ne_zero]
    have u := (h.tock_slope hz hl).div h.tempo.2
    rw [sub_div, mul_div_cancel_left₀ _ h.tempo.ne_zero] at u
    exact u.mono (by xpay p.t.y.pos [])
  rename_i d
  rw [add_div, add_sub_assoc, mul_div_mul_left _ _ (v.low d).ne_zero]
  refine (((v.pay _).mul (h.tock_price hz hl)).div
    ((v.low d).mul h.slope.2)).mono (by xpay p.t.y.pos []) |>.add ?_
  have e := (h.also_slope hz hl).div h.slope.2
  rw [sub_div, mul_div_cancel_left₀ _ h.slope.ne_zero] at e
  have q := h.speed.1.mul (hl 3)
  rw [add_zero] at q
  simpa only [sub_sub, sub_add_cancel] using (e.mono (by xpay p.t.y.pos [])).sub q

omit h [ArcTheory] [Request] [Design] [Forecast] in
theorem pin (i) : Price 0 (Pi.single i 1 : K4) := by
  intro j; simp only [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem straight (v : Valid p k) (hz : z ∈ Glass.patch) :
    Price (tilt p.t.y) (reed p g k z - Pi.single 1 1) := by
  intro i
  have s : (Pi.single 1 1 : K4) i = (Pi.single i 1 : K4) 1 := by simp [Pi.single_apply, eq_comm]
  rw [Pi.sub_apply, s]
  exact close h v hz (pin i)

theorem pay (v : Valid p k) (hz : z ∈ Glass.patch) : Price 0 (reed p g k z) := by
  simpa using ((straight h v hz).mono (by xpay p.t.y.pos [])).add (pin 1)

end

variable (p)

def bar (g : Glass) (k : Carrier) (z : K4) : K4 :=
  ((p.loup g).M z)⁻¹ *ᵥ reed p g k z

def sq (g : Glass) (k : Carrier) (z : K4) : K :=
  reed p g k z ⬝ᵥ bar p g k z

abbrev fee : ℝ := 1e-18 * p.firstSpeed

def scene (g : Glass) (k : Carrier) (z : K4) : Pane.Scene where
  sec := false
  φ := phase p g k
  n := drum p g k
  k := reed p g k
  gauge u := (sq p g k u)⁻¹ • bar p g k u
  fee := fee p
  rate := 0.5 * p.firstSpeed
  speed := logPitch (drum p g k)
  S := disc (room p) z
  rail _ := none
  socket _ := 0
  taper _ := 1

def radio (g : Glass) (k : Carrier) (z : K4) : Axis.Window :=
  (p.loup g).window (scene p g k z)

variable {p}

theorem room_pos (p : SetUp) : 0 < room p := by xpay p.t.y.pos []

theorem fee_pos (p : SetUp) : 0 < fee p := by xpay p.t.y.pos []

variable [Factory]

section
variable (h : p.Eye g) {u : K4}
include h

theorem exact_M (hu : u ∈ Glass.patch) :
    ExactPrice 0 ((p.loup g).M u).det := by
  have a := Factory.plate h.ink
  have v := (a.price_vol hu).pow 2
  rw [a.vol hu, mul_pow, K.sq_sqrt (neg_pos.mpr (a.det_M hu)).le] at v
  have b : (p.loup g).sign ^ 2 = 1 := by
    unfold Pane.Plate.sign; split <;> norm_num
  simpa [b] using v.neg

omit [Factory] in
theorem close_M (hu : u ∈ Glass.patch) :
    Price (tilt p.t.y) ((p.loup g).M u - Glass.plane) :=
  (h.geo.flat hu).mono (by xpay p.t.y.pos [])

theorem price_U (hu : u ∈ Glass.patch) : Price 0 ((p.loup g).M u)⁻¹ := by
  have m : Price 0 ((p.loup g).M u) := by
    simpa using ((close_M h hu).mono (by xpay p.t.y.pos [])).add plane_price
  simpa using m.matrix_invZ (exact_M h hu).2

variable [ArcTheory]

theorem bar_close (v : Valid p k) (hu : u ∈ Glass.patch) :
    Price (tilt p.t.y) (bar p g k u - Pi.single 1 1) := by
  have e : (Glass.plane *ᵥ Pi.single 1 1 : K4) = Pi.single 1 1 := by
    rw [Pin.Reed.plane_vec]
    funext i; fin_cases i <;> simp
  have a := (close_M h hu).mulVec (pin 1)
  rw [add_zero, Matrix.sub_mulVec, e] at a
  have b := (price_U h hu).mulVec ((straight h v hu).sub a)
  rw [zero_add, sub_sub_sub_cancel_right, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (exact_M h hu).ne_zero.isUnit, Matrix.one_mulVec] at b
  exact b

theorem bar_price (v : Valid p k) (hu : u ∈ Glass.patch) :
    Price 0 (bar p g k u) := by
  simpa using ((bar_close h v hu).mono (by xpay p.t.y.pos [])).add (pin 1)

theorem sq_exact (v : Valid p k) (hu : u ∈ Glass.patch) :
    ExactPrice 0 (sq p g k u) := by
  have a : Price (0 + tilt p.t.y) (reed p g k u ⬝ᵥ (bar p g k u - Pi.single 1 1)) :=
    Price.sum fun i _ => (pay h v hu i).mul (bar_close h v hu i)
  have b := straight h v hu 1
  simp only [zero_add, dotProduct_sub, dotProduct_single, mul_one] at a
  have e : Price (tilt p.t.y) (sq p g k u - 1) := by
    simpa [sq] using a.add b
  simpa using ExactPrice.one.add (e.high (by xpay p.t.y.pos []))

end

variable [ArcTheory] [TransferTheory] [FilterTheory]

namespace Garden

variable {z : K4} (h : Garden p g z)
include h

theorem primed (v : Valid p k) : (p.loup g).Ready (scene p g k z) where
  fee := fee_pos p
  rate := show 0 ≤ 0.5*p.firstSpeed by xpay p.t.y.pos []
  speed := by
    change 0.5 * p.firstSpeed + 10^9 * fee p ≤ _
    exact le_trans (by xpay p.t.y.pos []) (v.speed h.toEye).1
  sub := fun _ hx => Eye.patch h.patch (disc_anti (room_pos p).le hx)
  wide := by
    intro x hx
    change disc (0.5*p.firstSpeed) x ⊆ disc (room p) z
    rw [← disc_eq hx]
    exact disc_anti (by xpay p.t.y.pos [])
  taper := fun _ _ => Price.one.mono (neg_nonpos.mpr (fee_pos p).le)
  rail e := by contradiction
  socket e := by contradiction
  n := exact_pitch (v.low_drum h.toEye).ne_zero
  φ := phase_adapted h.toEye k
  k := reed_adapted h.toEye k
  grad := by
    intro x _ i
    exact (mul_div_cancel₀ _ (v.low_drum h.toEye).ne_zero).symm
  virtual _ u hu := by
    have s := Eye.patch h.patch (disc_anti (room_pos p).le hu)
    have a := sq_exact h.toEye v s
    refine ⟨(pay h.toEye v s).mono (neg_nonpos.mpr (fee_pos p).le), ?_, ?_,
      a.2.mono (fee_pos p).le⟩
    · exact (a.inv.1.smul (bar_price h.toEye v s)).mono (show -fee p ≤ -0 + 0 by
        simpa using (fee_pos p).le)
    · change _ ⬝ᵥ (_ • bar p g k u) = 1
      rw [dotProduct_smul]
      exact inv_mul_cancel₀ a.ne_zero
  secular e := by contradiction

theorem ticket (v : Valid p k) : (p.loup g).Ticket (scene p g k z) :=
  Factory.ticket h.ink (h.primed v)

theorem window (v : Valid p k) : p.Perched g z (radio p g k z) :=
  h.perch h.patch h.core.1 (room_pos p).le
    (show room p < 0.5*p.firstSpeed by xpay p.t.y.pos []) rfl (h.primed v) (v.speed h.toEye).2

end Garden

/-! ## Softness -/

section
omit [Factory] [ArcTheory] [TransferTheory] [FilterTheory]
variable (p)

def latency (τ : K) : Carrier :=
  let x := p.t.l.M*(τ/(p.t.b.red*p.t.b.pocketUnit))
  ![x, p.S.beats*x]

def look (g : Glass) (a : Sky) (z : K4) : Spot :=
  (latency p (a 0), ![a 0, a 2], g.port z)

variable {p} {z : K4}

theorem look_shift (h : p.OK) (a u) :
    p.shift (look p g a u) = -p.clock (g.port u) := by
  rw [shift, starPt, starPoint, h.clock_slide]
  exact show latency p (a 0) - (p.clock (g.port u) + latency p (a 0)) = _ by simp

theorem Garden.look_zone (h : Garden p g z) (a) {u} (hu : u ∈ disc (room p) z) :
    look p g a u ∈ p.zone (look p g a z) := by
  have d := disc_anti (room_pos p).le hu
  have u' := Eye.patch h.patch d
  have w := h.geo.drift_fiber h.patch u' (room_pos p).le hu
  have t := (h.geo.go h.patch u' (room_pos p).le).mpr (by
    obtain ⟨_, v, w'⟩ := hu
    exact ⟨_, v, by intro i; fin_cases i; exact w' 2; exact w' 3⟩)
  refine ⟨mem_box_self, mem_box_self, fun i => ?_⟩
  fin_cases i
  · exact (w.apply 0).mono (show time p.t.y ≤ _ by xpay p.t.y.pos [])
  · exact (w.apply 1).mono (show time p.t.y ≤ _ by xpay p.t.y.pos [])
  · exact t.1.mono (show 2*p.t.db + width p.t.y ≤ _ by xpay p.t.y.pos [])
  · exact t.2.mono (show p.t.db + width p.t.y ≤ _ by xpay p.t.y.pos [])

theorem Clear.sky (a : Sky) (τ v : K) {m : BasePt → KM}
    (s : Clear p k m) (e : a 0 = τ) (d : a 2 = v) (x) :
    m (![τ, 0, v], x) = m (a, x) := by
  rw [s.fixed _ _ _ (a 1), ← e, ← d,
    show ![a 0, a 1, a 2] = a by funext i; fin_cases i <;> rfl]

theorem Garden.demod {f : Braid} (h : Garden p g z) (c : Clear p k (audio f k)) (a) :
    Hol (fog (radio p g k z) (hear f k a)) (radio p g k z).S := by
  have j : Hol (look p g a) (disc (room p) z) :=
    (Hol.const _).pair ((Hol.const _).pair (h.geo.hol.mono
      (fun _ hu => Eye.patch h.patch (disc_anti (room_pos p).le hu))))
  refine ((c.hol (n := look p g a z) h.core).comp j (fun _ hu => h.look_zone a hu)).congr ?_
  intro u _
  change hum _ _ _ _ = _
  rw [hum, look_shift h.toOK, waveZ_neg_right, ← phase_eq]
  change _ • audio f k (![a 0, 0, a 2], _) = _
  rw [c.sky a _ _ rfl rfl]
  rfl

end

end

/-!
# Fork: Cartesian momentum for clock windows

On the core, transport the clock frequency covector into the
Cartesian chart. It's well defined (deck symmetry), liftable via
the reader for the tube, analytic for dynamic width and turns with
the sky. Use it in the principal formula at every clock window
to get compatible local inversions.
-/

section

open ZoomCalc T.Glide E.Place
open scoped Matrix

open Pane Rotate

variable [Zoom] [Request] [Design] [Forecast] (p : SetUp)

abbrev roomSet : Set K4 := {q | p.Core q}

abbrev jp := T.Glide.jac p.t.b.pocketChart

def jpInv (q : K4) : KMat 4 4 :=
  ((Pouch.matrix p.t.b q)⁻¹).map KC.re

def fork (k : Carrier) (q : K4) : K4 :=
  (jpInv p q)ᵀ *ᵥ grad (pitch p k) q

variable {p}

open Filter

section
omit [Request] [Design] [Forecast]

theorem cm_det (m) : (cm m).det = ↑m.det :=
  ((algebraMap K KC).map_det m).symm

theorem cm_inv {m} (s : (m : KMat 4 4).det ≠ 0) :
    (cm m)⁻¹ = cm (m⁻¹) := by
  apply Matrix.inv_eq_right_inv
  change (algebraMap K KC).mapMatrix m * (algebraMap K KC).mapMatrix m⁻¹ = _
  rw [← map_mul, Matrix.mul_nonsing_inv _ s.isUnit, map_one]

theorem dot_grad [ArcTheory] {f : K4 → K} {q : K4} (s : HolAt f q) (v : K4) :
    grad f q ⬝ᵥ v = difZ f q v := by
  have e : v = ∑ i, v i • (Pi.single i 1 : K4) := by
    funext j; simp [Pi.single_apply]
  change _ = s.difZLinear v
  conv_rhs => rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (s.difZLinear.map_smul ..).symm
end

section
variable (h : p.OK) {q : K4}
include h

theorem at_pitch (k q) : HolAt (pitch p k) q :=
  let t := (h.hol_clock q).at_disc mem_disc_self
  ((HolAt.const _).mul (t.apply 0)).add ((HolAt.const _).mul (t.apply 1))

theorem tube {x} (hx : x ∈ area p) : x ∈ p.t.b.tube := by
  obtain ⟨_, e, rfl⟩ := hx
  exact h.regular.toCharted.into (q := p.t.b.pocket _) (h.shelf_pocket e.shelf)

theorem domain (e : p.Core q) : q ∈ Pouch.domain p.t.b :=
  h.regular.quiet_near (Door.quiet h.regular (by
    rw [Ann.x_atDepth _ h.regular.a.pos.ne']
    exact h.valid.halo_le (p.t.db_halo₂ (h.depth e.shelf))))

theorem germ (e : p.Core q) : ∀ᶠ s in nhdsZ q, p.Core s := by
  filter_upwards [disc_mem_nhdsZ (2*p.t.db)] with s d
  exact h.core_move e (d.apply 2) ((d.apply 3).mono (by xpay p.t.y.pos []))

variable [PouchTheory]

theorem at_jp (e : p.Core q) : HolAt p.t.b.pocketChart q :=
  ((PouchTheory.rates h.regular).chart.hol q (domain h e)).at_disc mem_disc_self

theorem det (e : p.Core q) : (jp p q).det ≠ 0 := by
  intro u
  apply (PouchTheory.sound h.regular (h.shelf_pocket e.shelf)).det_ne
  rw [show Pouch.matrix p.t.b q = cm (jp p q) from rfl, cm_det, u]
  simp

theorem jpInv_eq (e : p.Core q) : jpInv p q = (jp p q)⁻¹ := by
  simp only [jpInv, show Pouch.matrix p.t.b q = cm (jp p q) from rfl, cm_inv (det h e)]
  ext; simp [cm]

variable [ArcTheory]

theorem dual (e : p.Core q) (k v) :
    fork p k q ⬝ᵥ difZ p.t.b.pocketChart q v = difZ (pitch p k) q v := by
  rw [fork, jpInv_eq h e, ← jac_mulVec (at_jp h e), Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (det h e).isUnit, Matrix.one_mulVec]
  exact dot_grad (at_pitch h k q) v

theorem is_dual (e : p.Core q) (k) {r : K4}
    (a : ∀ v, r ⬝ᵥ difZ p.t.b.pocketChart q v = difZ (pitch p k) q v) :
    fork p k q = r := by
  funext i
  have b := (dual h e k ((jp p q)⁻¹ *ᵥ Pi.single i 1)).trans (a _).symm
  rwa [← jac_mulVec (at_jp h e), Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (det h e).isUnit, Matrix.one_mulVec,
    dotProduct_single, dotProduct_single, mul_one, mul_one] at b

theorem fork_neg (e : p.Core q) (k) : fork p (-k) q = -fork p k q :=
  is_dual h e _ fun v => by
    have n : pitch p (-k) = -pitch p k := by
      funext x; simp [pitch, ringK, add_comm]
    rw [neg_dotProduct, dual h e, n]
    exact ((at_pitch h k q).hasDifZ v).neg.difZ.symm

end

/-! ## Displacements -/

structure Hop (p : SetUp) (d : K4) : Prop where
  eq : d 2 = 0
  turn : Turn (d 3 / p.t.b.a)

namespace Hop

variable {d q : K4} (j : Hop p d) (h : p.OK)

include j h

theorem core (e : p.Core q) : p.Core (q+d) :=
  h.core_turn e (by simp [j.eq]) (by
    rw [mul_div_cancel₀ _ h.regular.a.pos.ne']; rfl) j.turn

theorem const_mod :
    ∃ r, ∀ x, CartInt (p.clock (x+d) - p.clock x - r) := by
  refine ⟨![p.t.l.M*d 0, p.S.beats*(p.t.l.M*d 0)], fun x => ?_⟩
  rw [show x+d = slide (d 0) (d 1) (x + Pi.single 3
    (p.t.b.a * (d 3 / p.t.b.a))) by
      rw [mul_div_cancel₀ _ h.regular.a.pos.ne']
      funext i; fin_cases i <;> simp [slide, j.eq]]
  rw [h.clock_slide, add_sub_right_comm]
  rw [add_sub_cancel_right]; exact h.clock_turn x j.turn

variable [ArcTheory]

theorem pitch_mod (k q) :
    ∃ c, ∀ᶠ x in nhdsZ q, pitch p k (x+d) = pitch p k x + c := by
  let f (x : K4) := p.clock (x+d) - p.clock x
  have l x := (h.hol_clock x).at_disc mem_disc_self
  have m : HolAt f q := ((l _).comp (HolAt.id.add (.const _))).sub (l _)
  obtain ⟨r, b⟩ := j.const_mod h
  refine ⟨ringK k 0 * f q 0 + ringK k 1 * f q 1, ?_⟩
  filter_upwards [m.contAtZ.tendsto (disc_mem_nhdsZ 0)] with x hx
  have z := (b x).sub (b q)
  rw [sub_sub_sub_cancel_right] at z
  change High 0 (f x - f q) at hx
  have e : p.clock (x+d) = f q + p.clock x :=
    sub_eq_iff_eq_add.mp (sub_eq_zero.mp
      (funext fun i => small_int (ints.mp z i) (hx.apply i)))
  simp only [pitch, e, Pi.add_apply]
  ring

omit j h [Request] [Design] [Forecast] [ArcTheory] in
theorem shift (q d v : K4) : HasDifZ (·+d) q v v := by
  simpa using HasDifZ.id (x := q) (v := v) |>.add (.const d)

theorem dif (k q v) : difZ (pitch p k) (q+d) v = difZ (pitch p k) q v := by
  obtain ⟨c, g⟩ := j.pitch_mod h k q
  have e := (((shift q d v).comp (at_pitch h k _)).congr g).difZ
  have a := (((at_pitch h k q).hasDifZ v).add (.const c)).difZ
  exact (e.symm.trans a).trans (add_zero _)

theorem turn_fork [PouchTheory] (e : p.Core q) (k) (i : Iso)
    (b : ∀ x, p.Core x → p.t.b.pocketChart (x+d) = i.pos (p.t.b.pocketChart x)) :
    fork p k q = i.mᵀ *ᵥ fork p k (q+d) := by
  refine is_dual h e k fun v => ?_
  have y := j.core h e
  have f := (((shift q d v).comp (at_jp h y)).congr
    ((germ h e).mono fun x g => b x g)).difZ
  have z := ((((at_jp h e).hasDifZ v).linear i.m.mulVecLin).add (.const i.a)).difZ
  have t : i.m *ᵥ difZ p.t.b.pocketChart q v = difZ p.t.b.pocketChart (q+d) v :=
    (f.symm.trans (z.trans (add_zero _))).symm
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, t, dual h y, j.dif h]

end Hop

omit [Zoom] [Request] [Design] [Forecast] in
theorem pocket_shift {R : Type} [Field R] (b : Ann R) (q x y) :
    b.pocket (q + (y-x)) - b.pocket q = b.pocket y - b.pocket x := by
  funext i
  fin_cases i <;> dsimp [Ann.pocket, Ann.atDepth] <;>
    simp [add_mul, add_div, sub_mul, sub_div]

variable (p)

open Classical in
/-- The clock covector at Cartesian points in the core. -/
def note (k : Carrier) (x : K4) : K4 :=
  if hx : x ∈ area p then fork p k hx.choose else 0

variable {p} [PouchTheory] [ArcTheory]
variable (h : p.OK) {q r x : K4}
include h

theorem same (e : p.Core q) (d : r ∈ p.t.b.pocketBand)
    (b : p.t.b.pocketChart r = p.t.b.pocketChart q) (k) :
    p.Core r ∧ fork p k q = fork p k r := by
  have l := h.shelf_pocket e.shelf
  have a := (h.regular.chart_eq (q := p.t.b.pocket _) (r := p.t.b.pocket _) d l).mp b
  have j : Hop p (r-q) := {
    eq := by
      rw [Pi.sub_apply, ← Door.level_chart h.regular d,
        ← Door.level_chart h.regular l, b, sub_self]
    turn := by rw [Pi.sub_apply, sub_div]; exact a.2.2.2 }
  have z := j.turn_fork h e k .ident fun u eu => by
    rw [Iso.pos_ident]
    exact (h.regular.chart_eq (q := p.t.b.pocket _) (r := p.t.b.pocket _)
      (h.shelf_pocket (j.core h eu).shelf) (h.shelf_pocket eu.shelf)).mpr
        (by rwa [pocket_shift])
  simpa using And.intro (j.core h e) z

theorem note_chart (e : p.Core q) (k) :
    note p k (p.t.b.pocketChart q) = fork p k q := by
  have hx : p.t.b.pocketChart q ∈ area p := ⟨_, e, rfl⟩
  rw [note, dite_eq_left hx]
  exact (same h hx.choose_spec.1 (h.shelf_pocket e.shelf) hx.choose_spec.2.symm k).2

theorem note_neg (hx : x ∈ area p) (k) : note p (-k) x = -note p k x := by
  obtain ⟨_, e, rfl⟩ := hx
  rw [note_chart h e, note_chart h e, fork_neg h e]

omit h [Request] [Design] [Forecast] [PouchTheory] [ArcTheory] in
theorem turn_pos (a : Sky) (x) :
    a.turn.pos x = AxK.shiftT (a 0) (AxK.rot (a 1) x) := by
  rw [Sky.turn, Iso.pos_az]; funext i; fin_cases i <;> rfl

omit [ArcTheory] [PouchTheory] in
theorem spin (a : Sky) : ∃ d, Hop p d ∧
    ∀ q, p.Core q → p.t.b.pocketChart (q+d) = a.turn.pos (p.t.b.pocketChart q) := by
  let d := p.t.b.unpocket (slide (a 0) (a 1) (p.t.b.pocket 0))
  have r : d 2 = 0 ∧ d 3 = 0 := by
    have x := h.regular.unpocket_pocket 0
    refine ⟨Eq.trans ?_ (congrFun x 2), Eq.trans ?_ (congrFun x 3)⟩ <;>
      simp [d, Ann.unpocket, slide]
  refine ⟨d, ⟨r.1, by rw [r.2, zero_div]; exact turn_zero⟩, fun q e => ?_⟩
  rw [turn_pos, Ann.pocketChart, Function.comp_apply, Function.comp_apply,
    ← h.regular.chart_slide (q := p.t.b.pocket _) (h.shelf_pocket e.shelf)]
  have x := pocket_shift p.t.b q 0 d
  rw [sub_zero, show p.t.b.pocket d = _ from h.regular.pocket_unpocket _,
    slide, add_sub_cancel_left] at x
  exact congrArg _ (sub_eq_iff_eq_add'.mp x)

theorem note_turn (hx : x ∈ area p) (k) (a : Sky) :
    note p k x = a.turn.mᵀ *ᵥ note p k (a.turn.pos x) := by
  obtain ⟨d, j, b⟩ := spin h a
  obtain ⟨q, e, rfl⟩ := hx
  rw [← b q e, note_chart h e, note_chart h (j.core h e)]
  exact j.turn_fork h e k a.turn b

omit [PouchTheory] [ArcTheory] in
theorem cart_turn (hx : x ∈ area p) (a : Sky) :
    p.t.b.gCart (a.turn.pos x) = a.turn.m * p.t.b.gCart x * a.turn.mᵀ := by
  have e := tube h hx
  have d : AxK.rot (a 1) x ∈ p.t.b.tube := by
    change p.t.b.Wide (p.t.b.pitch _)
    rw [h.regular.pitch_rot]; exact e
  rw [turn_pos, (h.regular.toric d).time, (h.regular.toric e).axial,
    show AxK.rotM (a 1) = a.turn.m by ext i j; fin_cases i <;> fin_cases j <;> rfl]

/-! ## Lifts -/

omit h [ArcTheory] [PouchTheory] in
theorem lifts_unpocket : Lifts p.t.b.unpocket := by
  unfold Ann.unpocket
  simp only [div_eq_mul_inv]
  refine .pi fun i => ?_
  fin_cases i
  · exact (((LiftsOn.id.apply 0).mul (.const _)).mul (.const _))
  · exact (((LiftsOn.id.apply 1).mul (.const _)).mul (.const _))
  · exact (LiftsOn.const _).mul ((LiftsOn.id.apply 2).sub (.const _))
  · exact (LiftsOn.id.apply 3).mul (.const _)

section
variable [TransferTheory] [FilterTheory]

omit [PouchTheory] in
theorem grad_lifts :
    Lifts (fun z : Carrier × K4 => grad (pitch p z.1) z.2) := by
  have a := h.lifts_clock.difZ_local fun q _ => ⟨Set.subset_univ _, h.hol_clock q⟩
  refine .pi fun i => ?_
  let v : K4 := Pi.single i 1
  have n : Lifts (fun z : Carrier × K4 => (z.2, v)) := LiftsOn.id.snd.pair (.const _)
  have b := a.comp n fun _ _ => ⟨trivial, trivial⟩
  have r i : Lifts (fun z : Carrier × K4 => ringK z.1 i) :=
    (LiftsOn.const _).mul (LiftsOn.id.fst.apply i)
  refine (((r 0).mul (b.apply 0)).add ((r 1).mul (b.apply 1))).congr ?_
  intro z _
  have c := ((h.hol_clock z.2).at_disc mem_disc_self).hasDifZ v
  exact (((c.apply 0).const_smul (ringK z.1 0)).add
    ((c.apply 1).const_smul (ringK z.1 1))).difZ.symm

theorem fork_lifts :
    LiftsOn (Function.uncurry (fork p)) (Set.univ ×ˢ roomSet p) := by
  have m := (PouchTheory.rates h.regular).minv_rate.lifts
  refine .mulVec (.matrix fun i j => ?_) ((grad_lifts h).mono (Set.subset_univ _))
  exact ((m.entry j i).re).comp LiftsOn.id.snd (fun _ e => domain h e.2)

theorem note_lifts [D.Geo.Locate] :
    LiftsOn (Function.uncurry (note p)) (Set.univ ×ˢ area p) := by
  obtain ⟨f, fr⟩ := h.regular.toRegular.exists_reader
  obtain ⟨g, gr⟩ := lifts_unpocket (p := p)
  obtain ⟨m, mr⟩ := fork_lifts h
  refine ⟨fun z => m (z.1, g (f z.2)), ?_⟩
  rintro ⟨k, x⟩ ⟨_, hx⟩ z ez
  obtain ⟨q, hq, c, u⟩ := fr x (tube h hx) ez.snd
  obtain ⟨r, hr, rfl⟩ := hx
  have a := h.regular.pocket_unpocket q
  have d : p.t.b.unpocket q ∈ p.t.b.pocketBand := by
    have i {y} : y ∈ p.t.b.pocketBand ↔ p.t.b.pocket y ∈ p.t.b.band := Iff.rfl
    rwa [i, a]
  have t := same h hr d (by rwa [Ann.pocketChart, Function.comp_apply, a]) k
  change Reads (note _ _ _) _
  rw [note_chart h hr, t.2]
  exact mr (a := (k, p.t.b.unpocket q)) ⟨trivial, t.1⟩ (ez.fst.pair (gr trivial u))

end

omit h [Zoom] [Request] [Design] [Forecast] [ArcTheory] [PouchTheory] in
private theorem thousand : (1e3 : ℝ) = 1000 := by norm_num

/-! ## Through pocket zones -/

variable {n z : Spot}

omit h [PouchTheory] [ArcTheory] in
theorem zone_disc (hz : z ∈ p.zone n) :
    z.q ∈ disc (2000*p.t.w) n.q := by
  refine high_pi_iff.mpr fun i => (hz.2.2 i).mono ?_
  fin_cases i <;> simp <;> xpay p.t.y.pos []

omit h [PouchTheory] [ArcTheory] in
theorem zone_tiny (hz : z ∈ p.zone n) :
    z.q ∈ disc (1e3*p.t.w) n.q :=
  disc_anti (by rw [thousand]; xpay p.t.y.pos []) (zone_disc hz)

omit [PouchTheory] [ArcTheory] in
theorem here_area (e : p.Core n.q) (hz : z ∈ p.zone n) :
    here p z ∈ area p :=
  ⟨_, h.zone_core e hz, rfl⟩

omit [ArcTheory] in
theorem here_hol (e : p.Core n.q) : Hol (here p) (p.zone n) :=
  ((PouchTheory.rates h.regular).chart.hol _ (domain h e)).comp
    Hol.id.snd.snd fun _ hz => zone_tiny hz

theorem here_disc (e : p.Core n.q) (hz : z ∈ p.zone n) :
    here p z ∈ disc (100*p.t.w) (here p n) := by
  let c := (PouchTheory.rates h.regular).chart
  have t := ((c.hol _ (domain h e)).sub (.const _)).high_sub_disc
    (fun _ hy => (c.diff _ (domain h e) _ hy).price)
    (zone_tiny hz) mem_disc_self (zone_disc hz)
  rw [sub_sub_sub_cancel_right] at t
  exact t.mono (by rw [thousand]; xpay p.t.y.pos [])

theorem fork_hol (e : p.Core q) (k) :
    Hol (fork p k) (disc (1e3*p.t.w) q) := by
  have t := (PouchTheory.rates h.regular).minv_rate.hol _ (domain h e)
  have u := (h.hol_clock q).mono (disc_anti (show _ ≤ 1e3*p.t.w by
    rw [thousand]; xpay p.t.y.pos []))
  have l : Hol (pitch p k) (disc (1e3*p.t.w) q) :=
    ((Hol.const _).mul (u.apply 0)).add ((Hol.const _).mul (u.apply 1))
  intro m a b i
  change Arc (fun s => ∑ j, (jpInv p (m s)) j i * grad (pitch p k) (m s) j)
  refine Arc.sum fun j _ => ?_
  have d := l.hol_difZ_const (.disc ..) (Pi.single j 1) a b
  have v := ((t a b).entry j i).re.mul d
  exact v

theorem note_hol (e : p.Core n.q) (k) :
    Hol (fun z => note p k (here p z)) (p.zone n) :=
  ((fork_hol h e k).comp Hol.id.snd.snd (fun _ hz => zone_tiny hz)).congr
    fun _ hz => (note_chart h (h.zone_core e hz) k).symm

/-! ## In a clock patch -/

omit h
theorem Garden.note_patch {g} {y : K4} {k}
    (s : Garden p g y) (v : Valid p k) :
    drum p g k • reed p g k y =
      ((p.loup g).jac y)ᵀ *ᵥ note p k ((p.loup g).chart y) := by
  have r := (s.geo.hol.mono (Eye.patch s.patch)).at_disc mem_disc_self
  have f := at_pitch s.toOK k (g.port y)
  have t := at_jp s.toOK s.core
  rw [show (p.loup g).chart y = p.t.b.pocketChart (g.port y) from rfl,
    note_chart s.toOK s.core]
  funext i
  have a : fork p k (g.port y) ⬝ᵥ
      ((p.loup g).jac y *ᵥ (Pi.single i 1)) = grad (phase p g k) y i := by
    have b := jac_mulVec (t.comp r) (Pi.single i 1)
    rw [t.difZ_comp r] at b
    rw [show (p.loup g).jac y *ᵥ _ = _ from b, dual s.toOK s.core]
    exact (f.difZ_comp r _).symm
  rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at a
  rw [Pi.smul_apply, smul_eq_mul, reed, Matrix.mulVec_transpose, a,
    mul_div_cancel₀ _ (v.low_drum s.toEye).ne_zero]

end

/-!
# Chime: Rebound of a clock source

For the final hard clock solve (ADS demit). Here is the global
pointwise principal response operator at a given clock frequency.
`note` allows us to apply the virtual principal formula in Cartesian
coordinates. We check in particular liftability through all the
variables, dynamic width, and rotation and pair symmetries.
-/

open ZoomCalc T.Glide E.Place
open scoped Matrix

open Pane Pin Rotate
open scoped ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] (p : SetUp)

/-! ## Principal kick -/

def g (x : K4) := cm (p.t.b.gCart x)
def u (x : K4) := cm ((p.t.b.gCart x)⁻¹)
def rod (k : Carrier) (x : K4) := cv (note p k x)
def negDet (x : K4) := -(p.t.b.gCart x).det
def damp (x : K4) := -(negDet p x).sqrt⁻¹

def freq (k : Carrier) (x : K4) := SW.sq (u p x) (rod p k x)

def kick (d : KC) (m w : KM) (r : Vc) (q : KC) (f : KM) : KM :=
  d • SW.virtual m r (q • (w *ᵥ r)) q f

def rebound (k : Carrier) (x : K4) : KM → KM :=
  kick ↑(damp p x) (g p x) (u p x) (rod p k x) (freq p k x)⁻¹

theorem linear (k x) : IsLinearMap KC (rebound p k x) where
  map_add := by
    intros; simp only [rebound, kick, (SW.lin_virtual ..).map_add, smul_add]
  map_smul := by
    intros; simp only [rebound, kick, (SW.lin_virtual ..).map_smul]; exact smul_comm ..

omit [Request] [Design] [Forecast] in
private theorem sym_cut (r v : Vc) (y : KM) : (SW.cut r v y).IsSymm := by
  simp [SW.cut, SW.symm, Matrix.IsSymm, Matrix.transpose_add, add_comm, mul_assoc]

theorem symm (k x f) : (rebound p k x f).IsSymm :=
  Matrix.IsSymm.smul (Matrix.IsSymm.smul (sym_cut ..) _) _

omit [Request] [Design] [Forecast] in
theorem ink {ι : Type} (I : Ink ι) {d q : ι → KC} {m w f : ι → KM} {r : ι → Vc}
    (hd : I.color 0 d) (hm : I.M 0 m) (hw : I.M 0 w)
    (hr : I.V 0 r) (hq : I.color 0 q) (hf : I.M 0 f) :
    I.M 0 fun i => kick (d i) (m i) (w i) (r i) (q i) (f i) :=
  I.scale hd (I.virtual hm hr (fun j => I.mul hq (I.mv hw hr j)) hq hf)

variable {p} {k : Carrier} {x : K4}

section
variable (h : p.OK)
include h

theorem positive (hx : x ∈ area p) : 0 < negDet p x :=
  neg_pos.mpr (h.regular.cart_det (tube h hx))

theorem cart_ne (hx : x ∈ area p) : (p.t.b.gCart x).det ≠ 0 :=
  (neg_pos.mp (positive h hx)).ne

theorem g_inv (hx : x ∈ area p) : (g p x)⁻¹ = u p x := cm_inv (cart_ne h hx)

theorem damp_eq (hx : x ∈ area p) : (damp p x : KC) = -(Raw.vol (g p) x)⁻¹ := by
  rw [damp, Raw.vol, g, cm_det]
  simp only [KC.ofK_neg, KC.ofK_inv]
  rw [← KC.sqrt_ofK (positive h hx), negDet, KC.ofK_neg]

end

section
omit [Request] [Design] [Forecast]

theorem mv (m r) : cm m *ᵥ cv r = cv (m *ᵥ r) :=
  (funext ((algebraMap K KC).map_mulVec m r)).symm

theorem sq_cast (m r) : SW.sq (cm m) (cv r) = ↑(SW.sq m r) := by
  rw [SW.sq, mv]
  exact ((algebraMap K KC).map_dotProduct ..).symm

open Axis Axis.Window in
private theorem y_neg {w : Window} {z} {a b : MF}
    (e : a (w.chart z) = - b (w.chart z)) : w.Y a z = - w.Y b z := by
  simp [Y, metric, e]

end

def ping (p : SetUp) (k : Carrier) (f : MF) : MF :=
  fun x => rebound p k x (f x)

/-! ## In the windows -/

section
variable [PouchTheory] [ArcTheory] [Factory] [TransferTheory] [FilterTheory]

namespace Garden

variable {a : Glass} {z y : K4}

def factor (p : SetUp) (a : Glass) (k : Carrier) : KC :=
  (↑((((p.loup a).unit)^2)⁻¹) : KC) * (drum p a k : KC)^2

theorem intercept (v : Valid p k) (s : Garden p a z) (hy : y ∈ disc (room p) z) :
    let w := radio p a k z
    let x := (p.loup a).chart y
    freq p k x ≠ 0 ∧
    freq p k x = factor p a k * ↑(sq p a k y) ∧
    (∀ f, w.Y (ping p k f) y = -w.principal f y) := by
  intro w x
  have b := s.move (disc_anti (room_pos p).le hy)
  have hx : x ∈ area p := ⟨_, b.core, rfl⟩
  have t := s.ticket v
  have e : w.n • w.p y = (w.jac y)ᵀ *ᵥ rod p k x := by
    have j : (w.jac y)ᵀ = cm (((p.loup a).jac y)ᵀ) := congrArg _ (t.jac y)
    rw [j, rod, mv]
    dsimp only [x]
    rw [← b.note_patch v]
    exact (funext fun i => (KC.ofK_mul (drum p a k) (reed p a k y i)).symm)
  have hit := t.intrinsic rfl y hy rfl _ e
  dsimp only at hit
  rw [show (p.loup a).cart = g p from rfl, g_inv s.toOK hx] at hit
  obtain ⟨n, q, _, l⟩ := hit
  refine ⟨n, q.trans (congrArg (_ * ·) (sq_cast ..)), fun f => ?_⟩
  refine Eq.trans ?_ (congrArg Neg.neg (l f)).symm
  apply y_neg
  change ping p k f x = _
  rw [ping, rebound, kick, damp_eq s.toOK hx, neg_smul]
  rfl

open Axis Axis.Window in
theorem answers (v : Valid p k) (s : Garden p a z) (f) :
    (radio p a k z).Answers 0 f (ping p k f) where
  virtual _ y hy := by
    have e : (radio p a k z).slice 0 y = 0 := by
      simp [slice, Y, metric, (SW.lin_cut ..).map_zero]
    rw [algebraic, e, zero_sub, show (radio p a k z).taper y = 1 from rfl, one_smul]
    exact (s.intercept v hy).2.2 f
  plugged e := by contradiction
  along e := by contradiction

end Garden

theorem freq_ne (h : p.OK) (v : Valid p k) (hx : x ∈ area p) :
    freq p k x ≠ 0 := by
  obtain ⟨_, _, s, rfl⟩ := cover h hx
  exact (s.intercept v mem_disc_self).1

/-- Exact price of the square, uniform *for a single width test*.
Use a single patch over the whole test, so the normalization is constant. -/
theorem band (h : p.OK) (v : Valid p k) {n : Spot} (e : p.Core n.q) :
    ∃ r, ∀ z ∈ p.zone n, ExactPrice r (freq p k (here p z)) := by
  obtain ⟨a, t, j, d, y⟩ := find_eye h e
  obtain ⟨r, l⟩ : ∃ r, Garden.factor p a k ≠ 0 → ExactPrice r (Garden.factor p a k) := by
    by_cases c : Garden.factor p a k ≠ 0
    · obtain ⟨_, r⟩ := exists_exact c
      exact ⟨_, fun _ => r⟩
    exact ⟨0, fun w => (c w).elim⟩
  refine ⟨r, fun z hz => ?_⟩
  have b := h.zone_core e hz
  have pay : Price p.t.db ((z.q + jump p t) 3 - a.y) := by
    rw [y, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    exact (hz.2.2 3).price.mono
      (show p.t.db ≤ p.t.db + width p.t.y by xpay p.t.y.pos [])
  obtain ⟨g, w⟩ := back j (jump_core h b d) pay
  rw [here, ← jump_pos h b d, ← w]
  obtain ⟨n, c, _⟩ := g.intercept v mem_disc_self
  rw [c] at n ⊢
  simpa using (l (left_ne_zero_of_mul n)).mul (sq_exact j v g.patch).ofK

end

/-! ## Lifts -/

section
variable (h : p.OK)
include h

theorem lifts_det : LiftsOn (negDet p) (area p) := by
  obtain ⟨f, m⟩ := h.regular.cart_reg.lifts
  exact ⟨fun x => -(f x).det, fun _ hx _ e => (m (tube h hx) e).det.neg⟩

theorem lifts_damp : LiftsOn (damp p) (area p) :=
  ((lifts_det h).sqrt.inv (fun _ hx => (K.sqrt_pos.mpr (positive h hx)).ne')).neg

variable [PouchTheory] [ArcTheory] [Factory] [TransferTheory] [FilterTheory] [D.Geo.Locate]

theorem lifts_rebound {A R : Type} [Reps A R] {S : Set A}
    {i : A → Carrier} {z : A → K4} {f : A → KM}
    (ii : LiftsOn i S) (zz : LiftsOn z S) (ff : LiftsOn f S)
    (v : ∀ a ∈ S, Valid p (i a)) (e : Set.MapsTo z S (area p)) :
    LiftsOn (fun a => rebound p (i a) (z a) (f a)) S := by
  let I := Ink.lifts S
  have t : Set.MapsTo z S p.t.b.tube := fun _ ha => tube h (e ha)
  have G : I.M 0 (fun a => g p (z a)) :=
    fun j l => ((h.regular.cart_reg.lifts.comp zz t).entry j l).ofK
  have U : I.M 0 (fun a => u p (z a)) :=
    fun j l => ((h.regular.cart_inv_reg.lifts.comp zz t).entry j l).ofK
  have m := (note_lifts h).comp (ii.pair zz) fun _ ha => ⟨trivial, e ha⟩
  have r : I.V 0 (fun a => rod p (i a) (z a)) := fun j => (m.apply j).ofK
  have q : LiftsOn (fun a => freq p (i a) (z a)) S := I.sq U r
  have b : I.color 0 (fun a => ↑(damp p (z a))) := ((lifts_damp h).comp zz e).ofK
  have c : I.color 0 (fun a => (freq p (i a) (z a))⁻¹) :=
    q.inv fun _ ha => freq_ne h (v _ ha) (e ha)
  have l := ink I b G U r c (f := f) ff.entry
  exact LiftsOn.matrix fun j k => l j k

end

/-! ## Width -/

section
variable [PouchTheory] [ArcTheory] (h : p.OK) {n z : Spot}
include h

omit [PouchTheory] [ArcTheory] in
theorem center (e : p.Core n.q) : here p n ∈ p.t.b.tube :=
  tube h ⟨_, e, rfl⟩

theorem disc_map (e : p.Core n.q) :
    Set.MapsTo (here p) (p.zone n) (disc p.t.w (here p n)) :=
  fun _ hz => disc_anti (by xpay p.t.y.pos []) (here_disc h e hz)

theorem cart_hol (e : p.Core n.q) :
    Hol (fun z => p.t.b.gCart (here p z)) (p.zone n) :=
  (h.regular.cart_reg.hol _ (center h e)).comp (here_hol h e) (disc_map h e)

theorem det_width (e : p.Core n.q) :
    ∃ r, ∀ z ∈ p.zone n, ExactPrice r (negDet p (here p z)) := by
  have s := center h e
  have d := h.regular.cart_det s
  obtain ⟨r, l⟩ := exists_exact d.ne
  have b := (h.regular.cart_inv_reg.val _ s _ mem_disc_self).detZ
  rw [Matrix.det_nonsing_inv, Fintype.card_fin] at b
  norm_num at b
  have t := l.inv.price_iff.mp b
  refine ⟨r, fun z hz => ?_⟩
  have a := h.regular.cart_reg
  have c := (a.hol _ s).detZ.high_sub_disc (fun _ hy => (a.val _ s _ hy).detZ)
    (disc_map h e hz) mem_disc_self (here_disc h e hz)
  rw [Fintype.card_fin] at c
  norm_num at c
  have w : 0 < p.t.w := by xpay p.t.y.pos []
  simpa [negDet] using (l.add (c.mono (by linarith only [t, w]))).neg

variable [ElemTheory]

theorem damp_hol (e : p.Core n.q) :
    Hol (fun z => damp p (here p z)) (p.zone n) := by
  obtain ⟨r, a⟩ := det_width h e
  have t : Hol (fun z => negDet p (here p z)) (p.zone n) := (cart_hol h e).detZ.neg
  have s : Hol (fun z => (negDet p (here p z)).sqrt) (p.zone n) :=
    fun _ hz b =>
      have c := a _ (b zero_mem_delta)
      (t hz b).sqrt c.2 fun _ hu => (a _ (b hu)).1.sub c.1
  exact (s.inv (fun _ hz => (a _ hz).sqrt (positive h (here_area h e hz)).le)).neg

variable [Factory] [TransferTheory] [FilterTheory]

theorem hol_rebound (v : Valid p k) (e : p.Core n.q) {f} (m : Hol f (p.zone n)) :
    Hol (fun z => rebound p k (here p z) (f z)) (p.zone n) := by
  intro z hz b
  let I := Ink.path
  have G : I.M 0 (fun t => g p (here p (z t))) :=
    fun i j => ((cart_hol h e hz b).entry i j).ofK
  have s := (h.regular.cart_inv_reg.hol _ (center h e)).comp (here_hol h e) (disc_map h e)
  have U : I.M 0 (fun t => u p (here p (z t))) :=
    fun i j => ((s hz b).entry i j).ofK
  have r : I.V 0 (fun t => rod p k (here p (z t))) :=
    fun i => ((note_hol h e k hz b).apply i).ofK
  have q : Arc (fun t => freq p k (here p (z t))) := I.sq U r
  obtain ⟨_, a⟩ := band h v e
  have c : I.color 0 (fun t => (freq p k (here p (z t)))⁻¹) :=
    q.inv (fun _ ht => (a _ (b ht)).1) (a _ (b zero_mem_delta)).2
  have d : I.color 0 (fun t => ↑(damp p (here p (z t)))) := (damp_hol h e hz b).ofK
  have l := ink I d G U r c (f := fun t => f (z t)) (m hz b).entry
  exact fun i j => l i j

end

/-! ## Pairing -/

omit [Request] [Design] [Forecast] in
theorem kick_even (d m w r q f) :
    kick d m w (-r) q f = kick d m w r q f := by
  have t := Reed.virtual_rescale m r (q • (w *ᵥ r)) q f
    (show (-1 : KC) ≠ 0 by simp)
  simp only [inv_neg, inv_one, neg_smul, one_smul] at t
  rw [kick, Matrix.mulVec_neg, smul_neg, t]; rfl

theorem even [PouchTheory] [ArcTheory] (h : p.OK) (e : x ∈ area p) :
    rebound p (-k) x = rebound p k x := by
  have n : rod p (-k) x = -rod p k x := by
    funext i; simp [rod, note_neg h e, cv]
  funext f
  simp only [rebound, freq, n, kick_even, SW.sq, Matrix.mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg]

theorem real {f f' : KM} (b : ∀ i j, conj (f i j) = f' i j) (p : SetUp) (k x) :
    ∀ i j, conj (rebound p k x f i j) = rebound p k x f' i j := by
  let I := Ink.conjugate false true
  have c (y : K) : I.color 0 (fun _ => ↑y) :=
    (KC.conj_ofK _).symm
  have G : I.M 0 (fun _ => g p x) := fun _ _ => c _
  have U : I.M 0 (fun _ => u p x) := fun _ _ => c _
  have R : I.V 0 (fun _ => rod p k x) := fun _ => c _
  have q : freq p k x = conj (freq p k x) := I.sq U R
  have Q : I.color 0 (fun _ => (freq p k x)⁻¹) := by
    change _ = conj (_⁻¹)
    rw [map_inv₀, ← q]
  have F : I.M 0 (fun i => if i then f' else f) := fun i j => (b i j).symm
  have a := ink I (c (damp p x)) G U R Q F
  intro i j
  symm
  exact a i j

/-! ## Turns -/

namespace Push
omit [Request] [Design] [Forecast]
variable (i : Iso)

theorem sub (f a) : i.mat (f-a) = i.mat f - i.mat a := by
  simpa only [i.alg_apply] using map_sub i.alg f a

theorem pair (f a) : EE.pair (i.mat f) (i.mat a) = EE.pair f a := by
  have t (m n : KM) : EE.pair m n = (m*nᵀ).trace := rfl
  rw [t, t, ← i.mat_transpose, ← i.mat_mul, Iso.mat, Matrix.trace_mul_comm,
    ← mul_assoc, i.orth_mc, one_mul]

theorem proj (r v) : SW.proj (i.mc *ᵥ r) (i.mc *ᵥ v) = i.mat (SW.proj r v) := by
  rw [SW.proj, SW.proj, sub, i.mat_one, Iso.mat, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem virt (m r v q f) :
    SW.virtual (i.mat m) (i.mc *ᵥ r) (i.mc *ᵥ v) q (i.mat f) =
    i.mat (SW.virtual m r v q f) := by
  simp only [SW.virtual, SW.virtualTop, SW.cut, SW.test, SW.symm, proj, EE.raise,
    ← i.mat_transpose, ← i.mat_add, ← i.mat_mul, ← i.mat_smul, pair, ← sub]

theorem vector (m r) : i.mat m *ᵥ (i.mc *ᵥ r) = i.mc *ᵥ (m *ᵥ r) := by
  rw [Iso.mat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, i.orth_mc, mul_one]

theorem sq (m r) : SW.sq (i.mat m) (i.mc *ᵥ r) = SW.sq m r := by
  rw [SW.sq, vector, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, i.orth_mc, Matrix.one_mulVec]
  rfl

theorem hit (d m w r q f) :
    kick d (i.mat m) (i.mat w) (i.mc *ᵥ r) q (i.mat f) = i.mat (kick d m w r q f) := by
  rw [kick, kick, vector, ← Matrix.mulVec_smul, virt, i.mat_smul]

theorem cm_mul (a b) : cm (a*b) = cm a * cm b :=
  map_mul (algebraMap K KC).mapMatrix a b

theorem cm_turn (a) : cm (i.m*a*i.mᵀ) = i.mat (cm a) := by
  rw [cm_mul, cm_mul]; rfl

theorem inv {m} (a : (m : KMat 4 4).det ≠ 0) :
    (i.m*m*i.mᵀ)⁻¹ = i.m*m⁻¹*i.mᵀ := by
  apply Matrix.inv_eq_right_inv
  simp only [mul_assoc]
  rw [← mul_assoc i.mᵀ, i.orth, one_mul, ← mul_assoc m,
    Matrix.mul_nonsing_inv _ a.isUnit, one_mul, i.orth']

end Push

theorem push [PouchTheory] [ArcTheory] (h : p.OK) (e : x ∈ area p) (a : Sky) (f) :
    rebound p k (a.turn.pos x) (a.turn.mat f) = a.turn.mat (rebound p k x f) := by
  have G : g p (a.turn.pos x) = a.turn.mat (g p x) := by
    rw [g, g, cart_turn h e, Push.cm_turn]
  have U : u p (a.turn.pos x) = a.turn.mat (u p x) := by
    rw [u, u, cart_turn h e, Push.inv _ (cart_ne h e), Push.cm_turn]
  have R : rod p k (a.turn.pos x) = a.turn.mc *ᵥ rod p k x := by
    rw [rod, rod, note_turn h e k a, show a.turn.mc = cm a.turn.m from rfl,
      mv, Matrix.mulVec_mulVec, a.turn.orth', Matrix.one_mulVec]
  have D : damp p (a.turn.pos x) = damp p x := by
    rw [damp, damp, negDet, negDet, cart_turn h e,
      Matrix.det_mul_comm, ← mul_assoc, a.turn.orth, one_mul]
  simp only [rebound, freq, G, U, R, D, Push.sq, Push.hit]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.FM
