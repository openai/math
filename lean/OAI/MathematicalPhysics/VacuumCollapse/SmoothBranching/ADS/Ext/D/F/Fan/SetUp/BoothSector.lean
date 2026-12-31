module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothTrail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunPrimer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear

/-!
# The hard sectors

Sectors in which we'll apply two different solution procedures.
We verify here the sector rules of the dictionary in Codec. In
particular for each sector:
* the variable-width and phase-demodulation conditions we used
  imply joint (Cartesian point, parameter) regularity with the
  venue width;
* the sector is closed for price limits, and preserved by the
  linearized operator at the stationary venue.

We also carry out mode calculations for commutation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

section

variable {p : SetUp}

variable {f g : Braid} {A : p.Badge} {q : K4} {n : Spot}

abbrev field (p : SetUp) := p.t.b.pocketChart '' {q | p.Core q}

namespace OK

variable (h : p.OK)
include h

theorem work (s : p.Shelf q) :
    p.t.b.pocketChart q ∈ p.scene.work ↔ p.scene.workX (q 2) := by
  change p.scene.workX (p.t.b.level _) ↔ _
  rw [Door.level_chart h.regular (h.shelf_pocket s)]

theorem field_work : p.field ⊆ p.scene.work := by
  rintro _ ⟨q, (s : p.Core q), rfl⟩
  exact (h.work s.shelf).mpr s.1

variable [ArcTheory]

theorem field_disc {X} (b : X ∈ p.field) : disc p.t.F75 X ⊆ p.field := by
  obtain ⟨q, (s : p.Core q), rfl⟩ := b
  intro Y d
  let n : Spot := (0, 0, q)
  have k := h.tune_tiny (n := n) s.shelf d mem_disc_self mem_disc_self
  have c := h.tiny_cone (n := n) s.shelf k
  rw [h.cone_eq (n := n) s] at c
  exact ⟨_, h.zone_core (n := n) s c, by
    simpa using! (h.tiny_patch s.shelf d).1⟩

theorem off_disc {X Y} (b : X ∉ p.field) (d : Y ∈ disc p.t.F75 X) : Y ∉ p.field :=
  fun c => b (h.field_disc c ((disc_eq d).symm ▸ mem_disc_self))

omit [ArcTheory] in
theorem core_peer {q'} (a : p.Core q) (e : Geo.Peer p.t.b q' q) :
    p.Core q' :=
  h.core_turn a e.depth (by rw [mul_div_cancel₀ _ h.regular.a.pos.ne']; abel) e.turn

omit [ArcTheory] in
theorem chart_core (s : q ∈ p.t.b.pocketBand) (b : p.t.b.pocketChart q ∈ p.field) :
    p.Core q :=
  let ⟨_, (a : p.Core _), e⟩ := b
  h.core_peer a (Geo.Peer.of_chart h.regular s (h.shelf_pocket a.shelf) e.symm)

variable [ElemTheory]

theorem cone_core {m} (d : m ∈ p.cone n) :
    p.Core m.q ↔ p.Core n.q := by
  have F : ∀ {u v : Spot}, v ∈ p.cone u → p.Core u.q → p.Core v.q :=
    fun i e => h.zone_core e ((h.cone_eq e) ▸ i)
  exact ⟨F (by rw [h.cone_move d]; exact boxAt_self), F d⟩

end OK

namespace Tone

theorem fresh (t : p.Tone f) (h : p.OK) : Fresh p.scene f :=
  fun k _ s => h.field_work (t.support k _ s)

theorem off (t : p.Tone f) {X} (b : X ∉ p.field) (k) : f k X = 0 :=
  not_ne_iff.mp fun e => b (t.support k _ e)

theorem outside (t : p.Tone f) (h : p.OK) (s : p.Shelf q) (o : ¬ p.Core q) (k) :
    f k (p.t.b.pocketChart q) = 0 :=
  t.off (fun c => o (h.chart_core (h.shelf_pocket s) c)) k

theorem width [ArcTheory] [ElemTheory] [FourierTheory]
    (t : p.Tone f) (h : p.OK) (u : p.Uses A f) : Width p.t.F75 f where
  lifts := t.lifts
  hol := by
    rintro ⟨k, X⟩
    by_cases b : X ∈ p.field
    · obtain ⟨q, (c : p.Core q), rfl⟩ := b
      exact fun _ a m i j => (u i j).width h c.shelf k a m
    exact (Hol.const _).congr fun y d => (t.off (h.off_disc b (High.snd d)) y.1).symm

theorem zero : p.Tone 0 where
  lifts := LiftsOn.const _
  bounded := ⟨0, .zero⟩
  sync := .zero
  symm := .zero
  period _ _ _ _ := rfl
  support _ _ hz := (hz rfl).elim

theorem add (t : p.Tone f) (s : p.Tone g) : p.Tone (f+g) where
  lifts := t.lifts.add s.lifts
  bounded :=
    let ⟨_, a⟩ := t.bounded
    let ⟨_, b⟩ := s.bounded
    ⟨_, (a.mono (min_le_left ..)).add (b.mono (min_le_right ..))⟩
  sync := t.sync.add s.sync
  symm := t.symm.add s.symm
  period a r _ i := congrArg₂ (· + ·) (t.period a r i) (s.period a r i)
  support k X z := by_contra fun b => z (by simp [t.off b, s.off b])

theorem sub (t : p.Tone f) (s : p.Tone g) : p.Tone (f-g) where
  lifts := t.lifts.sub s.lifts
  bounded :=
    let ⟨_, a⟩ := t.bounded
    let ⟨_, b⟩ := s.bounded
    ⟨_, (a.mono (min_le_left ..)).sub (b.mono (min_le_right ..))⟩
  sync := t.sync.sub s.sync
  symm := t.symm.sub s.symm
  period a r _ i := congrArg₂ (· - ·) (t.period a r i) (s.period a r i)
  support k X z := by_contra fun b => z (by simp [t.off b, s.off b])

end Tone

omit [Zoom] [Request] [Design] [Forecast] in
private theorem link_price {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
    {q} {a b c d : X} (ha : Price q (a-c)) (hb : Price q (b-d)) (e : c = d) :
    Price q (a-b) := by
  subst d
  simpa using ha.sub hb

omit [Request] [Design] [Forecast] in
private theorem tie_key
    {k m} {f : Braid}
    (h : ∀ r, ∃ g, Price r (f-g) ∧ g k = g m) : f k = f m :=
  eq_of_price fun r =>
    let ⟨_, w, e⟩ := h r
    link_price (w k) (w m) e

theorem Uses.lifts (t : p.Uses A f) : Lifts (Function.uncurry f) :=
  LiftsOn.matrix (fun i j => (t i j).lifts)

theorem Tone.closed (l : Lifts (Function.uncurry f))
    (u : ∀ r, ∃ g, p.Tone g ∧ Price r (f-g)) : p.Tone f where
  lifts := l
  bounded := by
    obtain ⟨g, t, w⟩ := u 0
    obtain ⟨r, b⟩ := t.bounded
    exact ⟨min 0 r, by
      simpa using (w.mono (min_le_left _ r)).add (b.mono (min_le_right ..))⟩
  support k X z := by_contra fun b => z (eq_of_price fun r =>
    let ⟨g, t, w⟩ := u r
    (t.off b k) ▸ (show Price r (f k X - g k X) from w k X))
  symm k X := Matrix.ext fun i j => eq_of_price fun r =>
    let ⟨_, t, w⟩ := u r
    link_price (w k X j i) (w k X i j) ((t.symm k X).apply i j)

  period a r _ i := tie_key fun q =>
    let ⟨_, t, w⟩ := u q
    ⟨_, w, t.period a r i⟩
  sync := {
    beat b r a := tie_key fun q =>
      let ⟨_, t, w⟩ := u q
      ⟨_, w, t.sync.beat b r a⟩
    turn r a b := by
      obtain ⟨c, m⟩ := exists_price a.turn.mc
      apply eq_of_price; intro q
      obtain ⟨g, t, w⟩ := u (max q (q-2*c))
      refine link_price ((w.mono (le_max_left ..)) _) ?_ (t.sync.turn r a b)
      intro X
      have d : Price (q-2*c) (f (Pict.key r b) (a.turn.pos X) - g (Pict.key r b) (a.turn.pos X)) :=
        w.mono (le_max_right ..) _ _
      have mt : Price c a.turn.mcᵀ := fun i j => m j i
      simpa only [Pi.sub_apply, Rotate.Iso.pull, Rotate.Iso.unmat, mul_sub, sub_mul,
        show c+(q-2*c)+c = q by ring] using (mt.mul d).mul m }

/-! ### Venue and linearized operator -/

namespace OK

variable (h : p.OK)
include h

theorem width_le : p.t.F75 ≤ p.s.w :=
  (h.lawful.room .fan).trans h.mint.room_le

theorem venue_patch (a X) : Raw.Patch p.s.w (p.s.venue a) X where
  nonneg := h.mint.w_pos.le
  hol := ((h.mint.venue_uniform a).hol X).mono (fun _ x => High.mono x h.mint.room_le)
  price _ _ := (h.mint.venue_background a _).price
  symm _ _ := (h.mint.venue_background a _).symmetric
  pos := by simpa using neg_pos.mpr (h.mint.venue_background a X).negative
  low := by simpa using (h.mint.venue_background a X).lower.neg

variable [RawTheory]

theorem L_price (u : Width p.s.w f) {r} (b : Price r f) :
    Price (r - 10000 * p.s.w) (p.L f) :=
  fun k X => RawTheory.L_price (h.venue_patch 0 X) h.mint.price_Λ
    ((u.freeze k).hol X) (fun _ _ => b k _)

theorem L_zero (a) {X} {f : MF} (u : UniformZ p.s.w f)
    (z : ∀ Y ∈ disc p.s.w X, f Y = 0) :
    Raw.L p.s.Λ (p.s.venue a) f X = 0 := by
  apply eq_of_price; intro q
  rw [sub_zero]
  have w : Raw.PriceOn (disc p.s.w X) (q+10000*p.s.w) f := fun _ d => (z _ d).symm ▸ Price.zero
  simpa using RawTheory.L_price (h.venue_patch a X) h.mint.price_Λ (u.hol X) w

theorem L_eq_lin (u : Width p.s.w f) (b : ∃ q, Price q f) (s : Fresh p.scene f) :
    p.L f = lin p.s f := by
  obtain ⟨r, b⟩ := b
  funext k X
  change Raw.L p.s.Λ (p.s.venue 0) (f k) X =
    Raw.L p.s.Λ (p.s.venue (Pict.sky k)) (f k) X
  by_cases c : X ∈ p.b.carriage
  · apply eq_of_price; intro q
    have z : Raw.PriceOn (disc p.s.w X) (q+10000*p.s.w-r)
        (p.s.venue 0 - p.s.venue (Pict.sky k)) := by
      intro Y d
      have e := h.lawful.carriage_width c (High.mono d h.width_le)
      rw [Pi.sub_apply]
      exact (show p.s.venue 0 Y - p.s.venue (Pict.sky k) Y = 0 from
        sub_eq_zero.mpr ((h.lawful.venue_carriage e _).trans
          (h.lawful.venue_carriage e _).symm)).symm ▸ Price.zero
    simpa using RawTheory.L_change (h.venue_patch 0 X) (h.venue_patch _ X)
      h.mint.price_Λ z ((u.freeze k).hol X) (q := r) (fun _ _ => b k _)
  have z : ∀ Y ∈ disc p.s.w X, f k Y = 0 :=
    fun Y d => s.out k fun y => c (h.lawful.carriage_width (p.b.work_carriage .fan y)
      (High.mono (show X ∈ disc p.s.w Y from (disc_eq d).symm ▸ mem_disc_self) h.width_le))
  exact (h.L_zero _ (u.freeze k) z).trans (h.L_zero _ (u.freeze k) z).symm

end OK

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [HullTheory] [RawTheory]

theorem Tone.linear (t : p.Tone f) (h : p.OK) (w : p.Wireless)
    (m : p.Uses Set.univ f) :
    p.Tone (p.L f) ∧ p.Uses Set.univ (p.L f) := by
  have u := t.width h m
  have y := u.mono h.width_le
  have s := h.uses_lin w m u t.bounded t.symm t.sync
  rw [← h.L_eq_lin y t.bounded (t.fresh h)] at s
  exact ⟨{
    lifts := s.1.lifts
    bounded :=
      let ⟨_, b⟩ := t.bounded
      ⟨_, h.L_price y b⟩
    symm := s.2.1
    sync := s.2.2
    period a r _ i := congrArg (Raw.L _ _) (t.period a r i)
    support k X z := by_contra fun b => z (h.L_zero _ (y.freeze k) fun _ d =>
      t.off (h.off_disc b (High.mono d h.width_le)) k)
  }, s.1⟩

end

namespace Uses

theorem mono (t : p.Uses A f) {B} (m : A ⊆ B) : p.Uses B f := fun i j => (t i j).mono m

variable [HullTheory] [ArcTheory] [IntegrationTheory]

theorem zero : p.Uses A 0 := fun _ _ => Trail.zero

theorem add (t : p.Uses A f) (s : p.Uses A g) : p.Uses A (f+g) :=
  fun i j => (t i j).add (s i j)
theorem sub (t : p.Uses A f) (s : p.Uses A g) : p.Uses A (f-g) :=
  fun i j => (t i j).sub (s i j)

theorem closed (u : ∀ r, ∃ g, p.Uses A g ∧ Price r (f-g)) : p.Uses A f :=
  fun i j => Trail.closed fun r =>
    let ⟨_, t, w⟩ := u r
    ⟨_, t i j, fun z => w z.1 z.2 i j⟩

end Uses

open Studio in
theorem OK.L_pair [RawTheory] (h : p.OK) (u : Width p.t.F75 f) (v : Width p.t.F75 g)
    (b : ∃ r, Price r f) (c : ∃ r, Price r g) (pr : Pict.Pair f g) :
    Pict.Pair (p.L f) (p.L g) := by
  intro k
  let i : p.s.Tag Unit := .inl ()
  let t (f : Braid) := p.s.single 0 (f k + p.s.venue 0) 0
  have ph : Price (-p.s.w) (p.s.venue 0) := fun _ => (h.mint.venue_background _ _).price
  have fine {f} (u : Width p.t.F75 f) (b : ∃ r, Price r f) : (t f).Fine :=
    h.mint.fine_single
      (((u.mono (h.lawful.room .fan)).freeze k).add (h.mint.venue_uniform 0))
      (let ⟨_, w⟩ := b
       ⟨_, ((w.apply k).mono (min_le_left ..)).add (ph.mono (min_le_right ..))⟩)
      (fun _ => UniformZ.zero) (fun _ => ⟨0, Price.zero⟩)
  have pair : (t f).Pair (t g) := by
    refine h.mint.pair_single (fun x i j => ?_) (fun _ _ => map_zero _)
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_apply, Matrix.add_apply, map_add, pr, h.mint.venue_real]

  have m := (h.mint.pair (fine u b) (fine v c) pair).bare
    ((MI.size_basis i).le.trans h.mint.cap_pos)
  -- bare evaluation as in Studio.Rescue
  have l (f : Braid) : (t f).bare (MI.basis i) = p.L f k := by
    have bg : ∀ z, Logic.Background p.s.w ((t f).meter 0 z) := by
      unfold t
      rw [Take.meter_apply, single_head]
      exact fun _ => h.mint.venue_background _ _
    rw [Take.bare_apply, Logic.dens_basis i bg
      (by rw [Take.meter_apply]; exact Clocks.free_inert _), Take.meter_apply, Take.meter_apply]
    unfold t i
    rw [single_head, single_entry, add_sub_cancel_right]
    rfl
  rw [show p.s.flip (MI.basis i) = MI.basis i from h.mint.flip_basis i, l, l] at m
  exact m

/-! ### Mode primitives -/

abbrev zmode (f : Braid) (a : Sky) (j : KV 2) : MF :=
  fun X => fourierCoeffZ (fun r => f (Pict.key r a) X) j

section
omit [Request] [Design] [Forecast]
theorem coeff_entry {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (F : A → KM) (j i l) :
    fourierCoeffZ F j i l = fourierCoeffZ (fun u => F u i l) j :=
  map_fourierCoeffZ (show KM →ₗ[KC] KC from
    ⟨⟨fun m => m i l, fun _ _ => rfl⟩, fun _ _ => rfl⟩) F j

theorem orbit_mat (f τ v r j X) :
    orbit f τ v r j X = fourierCoeffZ (fun u => f (Pict.key r ![τ, 2*K.pi*u, v]) X) j :=
  Matrix.ext fun i l => (coeff_entry _ _ i l).symm

theorem orbit_zero (τ v r j) : orbit 0 τ v r j = 0 :=
  funext fun _ => Matrix.ext fun _ _ => fourierCoeffZ_zero _

theorem orbit_add (f g τ v r j) :
    orbit (f+g) τ v r j = orbit f τ v r j + orbit g τ v r j :=
  funext fun _ => Matrix.ext fun _ _ => fourierCoeffZ_add _ _ _

theorem orbit_sub (f g τ v r j) :
    orbit (f-g) τ v r j = orbit f τ v r j - orbit g τ v r j :=
  funext fun _ => Matrix.ext fun _ _ => fourierCoeffZ_sub _ _ _

theorem zmode_zero (a j) : zmode 0 a j = 0 := funext fun _ => fourierCoeffZ_zero _

theorem zmode_add (f g a j) : zmode (f+g) a j = zmode f a j + zmode g a j :=
  funext fun _ => fourierCoeffZ_add _ _ _

theorem zmode_sub (f g a j) : zmode (f-g) a j = zmode f a j - zmode g a j :=
  funext fun _ => fourierCoeffZ_sub _ _ _

abbrev strand (τ v : K) (r : KV 2) (u : K) : Key Feed :=
  Pict.key r ![τ, 2*K.pi*u, v]

theorem lifts_strand (τ v r) : Lifts (strand τ v r) := by
  refine lifts_key (.const _) (LiftsOn.pi fun i => ?_)
  fin_cases i
  · exact LiftsOn.const _
  · exact (LiftsOn.const _).mul .id
  · exact LiftsOn.const _

variable [FourierTheory]

theorem orbit_price_at (l : Lifts (Function.uncurry f)) {X R}
    (w : ∀ k, Price R (f k X)) (τ v r j) :
    Price R (orbit f τ v r j X) := by
  rw [orbit_mat]
  exact price_fourierCoeffZ (((lifts_strand τ v r).mono (Set.subset_univ _) |>.pair
      (.const X)).post l)
    (fun _ _ => w _) _

theorem zmode_price_at (l : Lifts (Function.uncurry f)) {X R}
    (w : ∀ k, Price R (f k X)) (a j) :
    Price R (zmode f a j X) :=
  price_fourierCoeffZ (((lifts_key LiftsOn.id (.const a)).pair (.const X)).post l)
    (fun _ _ => w _) _

omit [FourierTheory] in
theorem zmode_entry (f a j X i l) :
    zmode f a j X i l = fourierCoeffZ (fun r => f (Pict.key r a) X i l) j :=
  coeff_entry _ _ _ _

/-- Stillness in the axial coordinate. -/
def Still (f : Braid) : Prop :=
  ∀ (τ v ζ ζ' r), f (Pict.key r ![τ, ζ, v]) = f (Pict.key r ![τ, ζ', v])

theorem Still.orbit (s : Still f) (τ v ζ r) {j} (i : IntK j) :
    orbit f τ v r j = if j=0 then f (Pict.key r ![τ, ζ, v]) else 0 := by
  funext X
  rw [orbit_mat, show (fun u => f (strand τ v r u) X) =
      (fun _ => f (Pict.key r ![τ, ζ, v]) X) from funext fun _ => congrFun (s ..) X,
    fourierCoeffZ_const _ (cartInt_k.mpr i)]
  split <;> rfl

end

/-! ### Clock -/

theorem ClockHard.zmean (t : p.ClockHard f) (a) : zmode f a 0 = 0 :=
  funext fun X => Matrix.ext fun i j => (zmode_entry ..).trans (t.mean a X i j)

theorem ClockHard.uses [ArcTheory] [ElemTheory] [FourierTheory] (t : p.ClockHard f)
    (h : p.OK) (z : (0 : p.S.Letter) ∈ A) : p.Uses A f := by
  intro i j
  refine trail_still h (t.lifts.entry i j) z
    (fun {_} _ a r {_} e => congrArg (fun F : MF => F _ i j) (t.period a r e))
    (fun {_} _ {_} e r a => congrArg (fun F : MF => F _ i j) (t.sync.beat e r a))
    ?_ (g := fun n => p.pocket f n i j) ?_ ?_
  · intro q s o a r r'
    unfold entry
    simp only [t.outside h s (fun c => o c.2.2)]
  · intro n _ ζ
    exact congrArg (fun F : MF => F (p.t.b.pocketChart n.q) i j) (t.still ..)
  · intro n s
    have m : Hol (p.pocket f) (p.cone n) := by
      by_cases c : p.Core n.q
      · rw [h.cone_eq c]; exact t.hol c
      exact (Hol.const 0).congr fun _ d =>
        (t.outside h (h.cone_shelf s d) (mt (h.cone_core d).mp c) _).symm
    exact fun _ a b => m a b i j

theorem color_zero [FourierTheory] (s : Still f) (n i j) :
    p.color (entry f i j) 0 n = p.pocket f n i j := by
  rw [← orbit_color, s.orbit _ _ (2*K.pi*0) _ IntK.zero, ite_eq_left rfl]; rfl

theorem clock_hard [FourierTheory] (h : p.OK) (t : p.Tone f) (u : p.Uses A f)
    (s : Still f) (z : ∀ a, zmode f a 0 = 0) : p.ClockHard f where
  toTone := t
  still := s
  mean a X i j := by rw [← zmode_entry, z]; rfl
  hol c := by
    rw [← h.cone_eq c]
    have m (i j) := (u i j).hol c.shelf (here_zero ..)
    refine fun _ a b i j => Hol.congr (g := fun n => p.pocket f n i j) (m i j) ?_ a b
    intro n _
    rw [strip, sound_zero, neg_zero, KC.wave_zero, one_mul]
    exact color_zero s n i j

theorem ClockHard.zero : p.ClockHard 0 where
  toTone := .zero
  still _ _ _ _ _ := rfl
  mean _ _ _ _ := fourierCoeffZ_zero _
  hol _ := Hol.const 0

theorem ClockHard.add (t : p.ClockHard f) (s : p.ClockHard g) :
    p.ClockHard (f+g) where
  toTone := t.toTone.add s.toTone
  still _ _ _ _ _ := congrArg₂ (· + ·) (t.still ..) (s.still ..)
  mean a X i j := by
    rw [← zmode_entry, zmode_add, t.zmean, s.zmean, add_zero]
    rfl
  hol c := (t.hol c).add (s.hol c)

theorem ClockHard.sub (t : p.ClockHard f) (s : p.ClockHard g) :
    p.ClockHard (f-g) where
  toTone := t.toTone.sub s.toTone
  still _ _ _ _ _ := congrArg₂ (· - ·) (t.still ..) (s.still ..)
  mean a X i j := by
    rw [← zmode_entry, zmode_sub, t.zmean, s.zmean, sub_zero]
    rfl
  hol c := (t.hol c).sub (s.hol c)

theorem ClockHard.width [ArcTheory] [ElemTheory] [FourierTheory]
    (t : p.ClockHard f) (h : p.OK) : Width p.t.F75 f :=
  t.toTone.width h (t.uses h (Set.mem_univ _))

theorem ClockHard.closed [ArcTheory] [ElemTheory] [FourierTheory]
    [IntegrationTheory] [HullTheory] (h : p.OK)
    (u : ∀ r, ∃ g, p.ClockHard g ∧ Price r (f-g)) : p.ClockHard f := by
  have m : p.Uses Set.univ f := Uses.closed fun r =>
    let ⟨_, t, w⟩ := u r
    ⟨_, t.uses h (Set.mem_univ _), w⟩
  refine clock_hard h (Tone.closed m.lifts (fun r =>
    let ⟨_, t, w⟩ := u r
    ⟨_, t.toTone, w⟩)) m (fun _ _ _ _ _ => tie_key fun r =>
      let ⟨_, t, w⟩ := u r
      ⟨_, w, t.still ..⟩) (fun a => eq_of_price fun r => ?_)
  obtain ⟨g, t, w⟩ := u r
  rw [← t.zmean a, ← zmode_sub]
  exact fun _ => zmode_price_at (f := f-g) (m.lifts.sub t.lifts) (fun _ => w _ _) _ _

/-! ### Ax -/

theorem AxHard.width [ArcTheory] [ElemTheory] [FourierTheory]
    (t : p.AxHard f) (h : p.OK) : Width p.t.F75 f :=
  t.toTone.width h t.uses

namespace AxHard

variable [ArcTheory] [IntegrationTheory] [HullTheory]

theorem zero : p.AxHard 0 := ⟨.zero, fun _ _ _ => orbit_zero .., .zero⟩

theorem add (t : p.AxHard f) (s : p.AxHard g) : p.AxHard (f+g) where
  toTone := t.toTone.add s.toTone
  uses := t.uses.add s.uses
  mean _ _ _ := by rw [orbit_add, t.mean, s.mean, add_zero]

theorem sub (t : p.AxHard f) (s : p.AxHard g) : p.AxHard (f-g) where
  toTone := t.toTone.sub s.toTone
  uses := t.uses.sub s.uses
  mean _ _ _ := by rw [orbit_sub, t.mean, s.mean, sub_zero]

theorem closed [FourierTheory] (u : ∀ r, ∃ g, p.AxHard g ∧ Price r (f-g)) :
    p.AxHard f := by
  have m : p.Uses Set.univ f := Uses.closed fun r =>
    let ⟨_, t, w⟩ := u r
    ⟨_, t.uses, w⟩
  refine ⟨Tone.closed m.lifts (fun r =>
    let ⟨_, t, w⟩ := u r
    ⟨_, t.toTone, w⟩), ?_, m⟩
  intro τ v r
  apply eq_of_price; intro q
  obtain ⟨g, t, w⟩ := u q
  rw [← t.mean τ v r, ← orbit_sub]
  exact fun _ => orbit_price_at (f := f-g) (m.lifts.sub t.lifts) (fun _ => w _ _) _ _ _ _

end AxHard

section
omit [Request] [Design] [Forecast]

variable {w : ℝ}

theorem disc_key {r r' : KV 2} {a a'} (hr : r' ∈ disc w r) (ha : a' ∈ disc w a) :
    Pict.key r' a' ∈ disc w (Pict.key r a) := by
  refine high_pi_iff.mpr ?_
  rintro (i|i)
  · exact High.apply ha i
  · exact High.apply hr i

theorem hol_key {X : Type} [Arcs X] {U} {r : X → KV 2} {a : X → Sky}
    (hr : Hol r U) (ha : Hol a U) :
    Hol (fun x => Pict.key (r x) (a x)) U := by
  refine hol_pi_iff.mpr ?_
  rintro (i|i)
  · exact ha.apply i
  · exact hr.apply i

abbrev onZ (f : Braid) (a : Sky) (z : KV 2 × K4) := f (Pict.key z.1 a) z.2

abbrev onA (f : Braid) (τ v : K) (r : KV 2) (z : K × K4) := f (strand τ v r z.1) z.2

theorem width_z (u : Width w f) (a) : UniformZ w (onZ f a) where
  lifts := ((lifts_key LiftsOn.id.fst (.const a)).pair LiftsOn.id.snd).post u.1
  hol x := (u.2 (Pict.key x.1 a, x.2)).comp
    ((hol_key Hol.id.fst (.const a)).pair Hol.id.snd)
    (fun _ d => High.pair (disc_key (High.fst d) mem_disc_self) (High.snd d))

theorem width_a (u : Width w f) (τ v r) : UniformZ w (onA f τ v r) where
  lifts := ((LiftsOn.id.fst.post (lifts_strand τ v r)).pair LiftsOn.id.snd).post u.1
  hol x := by
    refine (u.2 (strand τ v r x.1, x.2)).comp
      (f := fun y : K × K4 => (strand τ v r y.1, y.2)) ?_ ?_
    · refine (hol_key (.const r) (hol_pi_iff.mpr ?_)).pair Hol.id.snd
      intro i; fin_cases i
      · exact Hol.const _
      · exact (Hol.const _).mul Hol.id.fst
      · exact Hol.const _
    intro y d
    refine High.pair (disc_key mem_disc_self (high_pi_iff.mpr ?_)) (High.snd d)
    intro i; fin_cases i
    · exact (mem_disc_self : τ ∈ disc w τ)
    · change High _ (_*y.1 - _*x.1)
      rw [← mul_sub]
      simpa using ((Price.ofNat 2).mul Price.pi_const).mul_high (High.fst d)
    · exact (mem_disc_self : v ∈ disc w v)

end

/-! ### Fourier-mode field operations -/

section

variable [ClockTheory] {w : ℝ}

omit [Request] [Design] [Forecast] in
theorem zmode_width (u : Width w f) (a j) :
    UniformZ w (zmode f a j) :=
  Clock.uniform_mode (width_z u a) j

theorem zmode_L (u : Width w f) (a j) :
    zmode (p.L f) a j = Raw.L p.s.Λ p.house (zmode f a j) :=
  Clock.mode_lin (width_z u a) p.s.Λ p.house j

theorem zmode_div [RawTheory] (u : Width w f) {q X}
    (d : ∀ k, Price q (Raw.div p.house (f k) X)) (a j) :
    Price q (Raw.div p.house (zmode f a j) X) :=
  Primer.price_divMode (width_z u a) (fun _ => d _) j

omit [Request] [Design] [Forecast] [ClockTheory] in
theorem orbit_fn (f τ v r j) :
    orbit f τ v r j =
      fun X => fourierCoeffZ (fun u => onA f τ v r (u, X)) j :=
  funext fun _ => orbit_mat ..

variable [IntegrationTheory]

omit [Request] [Design] [Forecast] in
theorem orbit_width (u : Width w f) (τ v r j) :
    UniformZ w (orbit f τ v r j) := by
  rw [orbit_fn]; exact Primer.uniformModeK (width_a u τ v r) _

theorem orbit_L (u : Width w f) (l : Lifts (Function.uncurry (p.L f))) (τ v r j) :
    orbit (p.L f) τ v r j = Raw.L p.s.Λ p.house (orbit f τ v r j) := by
  rw [orbit_fn, orbit_fn]; exact Primer.linModeK (width_a u τ v r)
    (fun X => ((lifts_strand τ v r).pair (.const X)).post l) j

theorem orbit_div [RawTheory] (u : Width w f) {q X}
    (d : ∀ k, Price q (Raw.div p.house (f k) X)) (τ v r j) :
    Price q (Raw.div p.house (orbit f τ v r j) X) := by
  rw [orbit_fn]
  exact Primer.price_divModeK (width_a u τ v r) (fun _ => d _) _

end

section
variable [ClockTheory]
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [HullTheory] [RawTheory]

theorem OK.clock_sector (h : p.OK) (w : p.Wireless) :
    p.Sector p.ClockHard where
  width t := t.width h
  fresh t := t.fresh h
  zero := .zero
  add := ClockHard.add
  sub := ClockHard.sub
  closed := ClockHard.closed h
  lin t := by
    obtain ⟨q, u⟩ := t.linear h w (t.uses h (Set.mem_univ _))
    refine clock_hard h q u (fun _ _ _ _ _ => congrArg (Raw.L _ _) (t.still ..)) (fun a => ?_)
    rw [zmode_L (t.width h), t.zmean, RawTheory.L_zero]

theorem OK.ax_sector (h : p.OK) (w : p.Wireless) :
    p.Sector p.AxHard where
  width t := t.width h
  fresh t := t.fresh h
  zero := .zero
  add := AxHard.add
  sub := AxHard.sub
  closed := AxHard.closed
  lin t := by
    obtain ⟨q, u⟩ := t.linear h w t.uses
    refine ⟨q, fun τ v r => ?_, u⟩
    rw [orbit_L (t.width h) q.lifts, t.mean, RawTheory.L_zero]

end

end

section
variable {X R : Type} [Reps X R] {U : Set X}

omit [Request] [Design] [Forecast] in
theorem vec2 {a b : X → K}
    (la : LiftsOn a U) (lb : LiftsOn b U) :
    LiftsOn (fun x => ![a x, b x]) U := by
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact la
  · exact lb

omit [Request] [Design] [Forecast] in
theorem vec3 {a b d : X → K}
    (la : LiftsOn a U) (lb : LiftsOn b U) (ld : LiftsOn d U) :
    LiftsOn (fun x => ![a x, b x, d x]) U := by
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact la
  · exact lb
  · exact ld

omit [Request] [Design] [Forecast] in
theorem vec4 {a b d e : X → K}
    (la : LiftsOn a U) (lb : LiftsOn b U) (ld : LiftsOn d U)
    (le : LiftsOn e U) :
    LiftsOn (fun x => ![a x, b x, d x, e x]) U := by
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact la
  · exact lb
  · exact ld
  · exact le

omit [Request] [Design] [Forecast] in
theorem vec6 {a b d e f g : X → K}
    (la : LiftsOn a U) (lb : LiftsOn b U) (ld : LiftsOn d U)
    (le : LiftsOn e U) (lf : LiftsOn f U) (lg : LiftsOn g U) :
    LiftsOn (fun x => ![a x, b x, d x, e x, f x, g x]) U := by
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact la
  · exact lb
  · exact ld
  · exact le
  · exact lf
  · exact lg

omit [Request] [Design] [Forecast] in
theorem lift_orbit [FourierTheory] {τ v j : X → K} {r : X → KV 2} {y : X → K4}
    {f : Braid} (l : Lifts (Function.uncurry f))
    (lt : LiftsOn τ U) (lv : LiftsOn v U) (lr : LiftsOn r U)
    (lj : LiftsOn j U) (ly : LiftsOn y U) :
    LiftsOn (fun x => orbit f (τ x) (v x) (r x) (j x) (y x)) U := by
  simp only [orbit_mat]
  refine liftsOn_fourierCoeffZ ?_ lj
  exact ((lifts_key (lr.comp LiftsOn.id.fst (fun _ e => e.1))
    (vec3 (lt.comp LiftsOn.id.fst (fun _ e => e.1)) ((LiftsOn.const (2*K.pi)).mul LiftsOn.id.snd)
      (lv.comp LiftsOn.id.fst (fun _ e => e.1)))).pair
    (ly.comp LiftsOn.id.fst (fun _ e => e.1))).post l

end

section
omit [Request] [Design] [Forecast]

theorem lift_pass : Lifts (Pict.pass (τ := Feed)) :=
  .pi (fun i => LiftsOn.id.apply (Sum.inr i))

theorem lift_sky : Lifts (Pict.sky (τ := Feed)) :=
  .pi (fun i => LiftsOn.id.apply (Sum.inl i))

abbrev slice (f : Braid) (j : K) : Braid :=
  fun k => orbit f (sky k 0) (sky k 2) (pass k) j

variable [IntegrationTheory] [FourierTheory] {w : ℝ} {f : Braid}

theorem slice_width (u : Width w f) (j) : Width w (slice f j) where
  lifts :=
    let l := LiftsOn.id.fst.post lift_sky
    lift_orbit u.1 (l.apply 0) (l.apply 2) (LiftsOn.id.fst.post lift_pass)
      (.const _) LiftsOn.id.snd
  hol x := by
    unfold Function.uncurry slice
    simp only [orbit_mat, fourierCoeffZ_apply, waveZ, pairZ_k]
    apply hol_integralZ
    · intro z _
      let key' (y : Key Feed × K4) := strand (sky y.1 0) (sky y.1 2) (pass y.1) z
      have hk : Hol key' (disc w x) := by
        refine hol_key (hol_pi_iff.mpr fun i => Hol.id.fst.apply (Sum.inr i)) (hol_pi_iff.mpr ?_)
        intro i; fin_cases i
        · exact Hol.id.fst.apply (Sum.inl 0)
        · exact Hol.const _
        · exact Hol.id.fst.apply (Sum.inl 2)

      have h : Hol (fun y => f (key' y) y.2) (disc w x) := by
        refine (u.2 (key' x, x.2)).comp (hk.pair Hol.id.snd) (fun y e => ?_)
        refine High.pair (disc_key (high_pi_iff.mpr fun i => (High.fst e).apply (Sum.inr i))
          (high_pi_iff.mpr ?_)) (High.snd e)
        intro i; fin_cases i
        · exact (High.fst e).apply (Sum.inl 0)
        · exact (mem_disc_self (x := 2*K.pi*z))
        · exact (High.fst e).apply (Sum.inl 2)
      exact fun _ a b i k => (Arc.const _).mul (h a b i k)
    · exact fun _ _ => Lifts.integrableZ
        (((LiftsOn.const _).mul .id).wave.smul (((lifts_strand _ _ _).pair (.const _)).post u.1))
        _

theorem orbit_width_joint (u : Width w f) (τ v j) :
    UniformZ w (fun y : KV 2 × K4 => orbit f τ v y.1 j y.2) :=
  width_z (slice_width u j) ![τ, 0, v]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
