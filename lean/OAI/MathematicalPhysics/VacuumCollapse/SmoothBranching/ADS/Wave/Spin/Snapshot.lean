module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlayed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Sliding through the vacancy

Reflecting proof. Completes `SpinLaw` by realizing the snapshots
of `Spin.Chorus`. As the live core sites move together,
use the play clocks to interpolate all parameters.
This simulates rotation at high speed (the spin rate of the packets),
since motion by integer steps amounts to reindexing combined with rotation
(and dropping vacant sites).

The gap estimate on moving grids is essential to stay within the
domain of analyticity. We get it using mere comparability of all
pair separations under sliding and an extra interpolation margin
at the reference input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Spin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc

/-! ## Gap control -/

section
variable [Zoom] {x y z : K}

structure CloseGap (x y : K) : Prop where
  nonzero : K.sin y ≠ 0
  diff : Price 20 ((x-y) / K.sin y)

namespace CloseGap

theorem same (h : CloseGap x y) : valZ (K.sin x) = valZ (K.sin y) := by
  zprice +sign [h.nonzero, h.diff, K.abs_sin_sub_sin_le x y]

theorem symm (h : CloseGap x y) : CloseGap y x where
  nonzero := by zprice [h.same, h.nonzero]
  diff := by zprice [h.same, h.diff]

theorem trans (h : CloseGap x y) (g : CloseGap y z) : CloseGap x z where
  nonzero := g.nonzero
  diff := by zprice [h.diff, g.diff, g.same, sub_add_sub_cancel x y z]

private theorem diff_price (h : High 0 (x-y)) (bound : valZ (K.sin y) ≤ valZ (K.sin x)) :
    Price 0 ((x-y) / K.sin y) := by
  have a : |x - y| ≤ K.pi / 2 := by zprice +sign [h]
  have b : valZ (K.sin y) ≤ valZ (K.sin (x-y)) := by rw [K.sin_sub]; zprice [bound]
  zprice +sign [b, K.abs_le_two_abs_sin a]

/-- If lattice distances stay boundedly distorted during a
play, then on a smaller window separations hardly change. -/
theorem sample [PlayLaw] [ArcTheory] {p} {d : K → K}
    (h : Plays p d) (hp : 0 < p) (hne : K.sin (d 0) ≠ 0)
    (size : ∀ n, IntK n → High (-p) n → Price 0 (d n))
    (bound : ∀ n, IntK n → High (-p) n → valZ (K.sin (d 0)) ≤ valZ (K.sin (d n)))
    {n} (hn : IntK n) (hs : Price (20-p) n) :
    CloseGap (d n) (d 0) := by
  let f x := (d x - d 0) / K.sin (d 0)
  have hf : Plays p f := by
    simp only [f, div_eq_mul_inv]
    exact (h.sub (.const _)).mul (.const _)
  have cost m (i : IntK m) (j : High (-p) m) : Price 0 (f m) := by
    obtain ⟨q, hq, hm⟩ := j
    exact diff_price ((h.price_sub_zero hp size i ⟨q, hq, hm⟩ hm).high (by linarith))
      (bound m i ⟨q, hq, hm⟩)
  have a := hf.price_sub_zero hp cost hn (hs.high (by linarith)) hs
  exact ⟨hne, by simpa only [f, add_sub_cancel, sub_self, zero_div, sub_zero, zero_add,
    add_sub_cancel_right] using a⟩

end CloseGap
end

section
variable [Request] [Design] [Block] [Loom]

theorem distortion_val {q} (h : Dial q) {i j k l : Site}
    (g : k.steps l ≤ 2 * i.steps j) :
    valZ (K.sin (q i - q j)) ≤ valZ (K.sin (q k - q l)) := by
  have b := div_le_div_of_nonneg_right g Loom.N_pos.le
  rw [mul_div_assoc] at b
  have a : |K.sin (q k - q l)| ≤ 800 * |K.sin (q i - q j)| := by
    linarith only [b, (h.sin k l).2, (h.sin i j).1]
  zprice +sign [a]

variable [Script]
namespace Vacancy

variable {E : Site → Prop} {M : ℝ} {v : Vacancy E M}

structure Tick (n : K) : Prop where
  int : IntK n
  short : High (-slowRate) n

abbrev tick (n : K) := mon slowRate * n

abbrev Slide (v : Vacancy E M) (n) (e) :=
  Shift E v.core v.live v.mask n e

theorem slide (v : Vacancy E M) {n} (hn : Tick n) : ∃ e, v.Slide n e :=
  v.shift hn.int (hn.short.mono (by price []))

theorem offset {n e} (h : v.Slide n e) {i} (hi : v.live i) (hc : v.core i) :
    i.offset n = e i := by
  rw [Site.offset, ← h.add hc hi, Site.pick_val]

variable [Loft] [Vapor] [Through] [PlayedAD]

theorem tilt {i} (hc : v.core i) : Loft.tilt i ≠ 0 :=
  (PlayedAD.zones i).not.mpr (by zprice [v.low hc])

variable [LoftLaws] [HullLaw] [RawAD]

variable {r : ℝ} {x : Sh}

omit [PlayedAD] [Script] in
theorem from_reference (hx : Sh.Coast r x) {i j} (hne : i ≠ j) :
    CloseGap (x.q i - x.q j) (Loft.o.q i - Loft.o.q j) := by
  let f t := (t / mon 1) • (x - Loft.o) + Loft.o
  have f0 : f 0 = Loft.o := by simp [f]
  have f1 : f (mon 1) = x := by simp [f, (mon_pos 1).ne']
  have hf : Arc f :=
    .gadd (.gsmul (by simp only [div_eq_mul_inv]; exact .mul .id (.const _)) (.const _)) (.const _)
  have h : Set.MapsTo f delta (Sh.yard false r) := by
    intro t ht
    refine ⟨hx.tier, (hx.regular.fits.smul hx.tier _).add (Loft.fits hx.tier) hx.tier, ?_⟩
    rw [show f t - Loft.o = _ from add_sub_cancel_right ..]
    zprice [hx.regular.price, ht]
  have a := (Loft.near (ext := false) hx.tier).ledger
  have u (i) : (f 0).grid.u i ≠ 0 := f0.symm ▸ (a.u_pos i).ne'
  have b := (RawAD.travel hf h).grid.rel_q (t := mon 1) (by zprice []) (u i) (u j)
  rw [f0, f1] at b
  exact ⟨(a.grid.apart (a.u_pos i).ne' (a.u_pos j).ne' hne).1, b⟩

theorem gap [PlayLaw] [ArcTheory] (hx : Sh.Coast r x) {i j}
    (hi : v.live i) (hj : v.live j) (hne : i ≠ j)
    {n e} (hn : Tick n) (h : v.Slide n e) :
    CloseGap (x.q (e i) - x.q (e j)) (x.q i - x.q j) := by
  have base := from_reference hx hne
  refine (from_reference hx (e.injective.ne hne)).trans (CloseGap.trans ?_ base.symm)
  classical
  let f (i : Site) (n : K) := Loft.o.q (if v.core i then i.offset n else i)
  have f0 (i) : f i 0 = Loft.o.q i := by simp [f]
  have fn {m e} (h : v.Slide m e) {i} (hi : v.live i) :
      f i m = Loft.o.q (e i) := by
    unfold f; congr 1
    split
    · exact offset h hi ‹_›
    · exact (h.fixed ‹_›).symm
  have play (i) : Plays faster (f i) := by
    unfold f
    by_cases hc : v.core i
    · have : faster = 0.4 * Jj := by price []
      simp only [ite_eq_left hc, this]
      exact PlayedAD.q (tilt hc)
    · simp only [ite_eq_right hc]; exact .const _
  have a := (Loft.near (ext := false) hx.tier).ledger
  rw [← fn h hi, ← fn h hj, ← f0 i, ← f0 j]
  refine CloseGap.sample ((play i).sub (play j)) (by price []) ?_ ?_ ?_
      hn.int (hn.short.price.mono (by price []))
  · rw [f0, f0]; exact base.nonzero
  · exact fun _ _ _ => (a.grid.q_price _).sub (a.grid.q_price _)
  · intro m hm hs
    obtain ⟨_, s⟩ := v.shift hm hs
    rw [fn s hi, fn s hj, f0, f0]
    exact distortion_val a.output.dial (s.distortion hi hj)

end Vacancy

end
/-! ## Price and lifting along sample arcs -/

section
variable [Request] [Design] [Block]

open Vacancy

theorem tick_mem {n} (hn : Tick n) : tick n ∈ delta := playTick hn.short

section
variable [PlayLaw] {t : K}
  {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] {p : ℝ}

theorem tick_price [Gauze B] {f : K → B} (hf : Arc f)
    (h : ∀ n, Tick n → Price p (f (tick n)))
    (ht : t ∈ delta) : Price p (f t) :=
  PlayLaw.arc_price hf (show 0 < slowRate by price []) (fun n i j => h n ⟨i, j⟩) _ ht

variable {A R S : Type} [Reps A R] [Reps B S]
  [Cart B] [AddCommGroup S] [Module ℝ S] [RepsCart B S] {U : Set A}

theorem tick_lift {f : K → A → B} (hf : Arc f)
    (h : ∀ n, Tick n → Price p (f (tick n)))
    (hl : ∀ n, Tick n → LiftsOn (f (tick n)) U)
    (ht : t ∈ delta) : LiftsOn (f t) U := by
  let g x n := f (tick n) x
  have pos : 0 < slowRate := by price []
  have play x : Plays slowRate (g x) := ⟨_, hf x, fun _ _ _ => rfl⟩
  have l := PlayLaw.lift pos (U := U) (fun x _ => play x)
    (fun x _ n i j => h n ⟨i, j⟩ x) (fun n i j => hl n ⟨i, j⟩) ht
  have e : (fun x => playArc slowRate (g x) t) = f t := funext fun x =>
    (play x).unique pos (hf x) (fun _ _ _ => rfl) ht
  rwa [← e]

end
namespace Vacancy

open scoped Classical
variable [Loom] [Script] {E : Site → Prop} {M : ℝ} (v : Vacancy E M)

section
variable {B : Type} [AddCommGroup B] [Arcs B]

/-- Play the live core sites, keep the live wings,
and zero out the non-live sites. -/
def sweep (f : Site → B) (t : K) (i : Site) : B :=
  if v.live i then
    if v.core i then i.clock f t else f i
  else 0

variable [Loft] [Vapor] [Through] [PlayedAD] {f : Site → B} (hf : Slow f)
include hf

theorem arc_sweep : Arc (v.sweep f) := by
  intro i
  unfold sweep
  by_cases hi : v.live i
  · simp only [ite_eq_left hi]
    by_cases hc : v.core i
    · simp only [ite_eq_left hc]
      exact hf.arc (tilt hc)
    simp only [ite_eq_right hc]
    exact .const _
  simp only [ite_eq_right hi]
  exact .const _

theorem read_sweep {n} (hn : Tick n) {e} (h : v.Slide n e) (i) :
    v.sweep f (tick n) i = if v.live i then f (e i) else 0 := by
  unfold sweep
  split
  · split
    · rw [hf.read (tilt ‹_›) hn.int hn.short, offset h ‹_› ‹_›]
    · rw [h.fixed ‹_›]
  rfl

variable [Prices B] {p} (hp : Price p f)
include hp

theorem tick_sweep [PriceGroup B] (n) (hn : Tick n) : Price p (v.sweep f (tick n)) := by
  obtain ⟨_, h⟩ := v.slide hn
  intro i
  rw [v.read_sweep hf hn h]
  split
  · exact hp _
  · exact .zero

variable [Module K B] [Cart B] [PlayLaw]

theorem price_sweep {t} (ht : t ∈ delta) : Price p (v.sweep f t) :=
  tick_price (v.arc_sweep hf) (v.tick_sweep hf hp) ht

theorem lifts_sweep {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (hl : Lifts f) {t} (ht : t ∈ delta) : Lifts (v.sweep f t) := by
  refine tick_lift (v.arc_sweep hf) (v.tick_sweep hf hp) ?_ ht
  intro n hn
  obtain ⟨e, h⟩ := v.slide hn
  rw [funext (v.read_sweep hf hn h)]
  exact v.patch_live.ite ((hl.comp h.lifts (by exact Set.mapsTo_univ ..)).mono (Set.subset_univ _))
    (.const _)

end
end Vacancy
end

/-! ## Permuting admissible inputs -/

variable [Request] [Design] [Block] [Loom]

def reindex (b : Boat) {e : Site ≃ Site} (h : Lifts e) : Boat where
  grid := ⟨b.grid.q ∘ e, b.grid.u ∘ e⟩
  x := b.x ∘ e
  speed := {b.speed with ν := ⟨b.speed.ν.val ∘ e, b.speed.ν.lifts.comp h (Set.mapsTo_univ ..)⟩}

theorem reindex_lifts {X : Bank} (h : Bank.Lifts X)
    {e : Site ≃ Site} (he : Lifts e) : Bank.Lifts (X ∘ e) :=
  h.comp ((he.comp (.fst .id) (Set.mapsTo_univ ..)).pair (.snd .id)) (fun _ hi => hi)

variable [Loft]

theorem reindex_fair {b lam plate} (h : Fair b lam plate)
    {e : Site ≃ Site} (he : Lifts e) (ez : e 0 = 0) :
    Fair (reindex b he) (lam ∘ e) (plate ∘ e) := by
  have d := h.deck
  have iff0 i : e i = 0 ↔ i = 0 := by simpa only [ez] using (e.injective.eq_iff (a := i) (b := 0))
  exact {
    deck := {
      tier := d.tier
      nosat := by rw [Function.comp_apply, ez]; exact d.nosat
      valid := fun i hi => by simpa only [iff0, Function.comp_apply] using d.valid (e i) hi
      full := fun i => d.full _
      drop := fun i => d.drop _
      fits := ⟨fun i => d.fits.site _, reindex_lifts d.fits.lifts he⟩
      absent := fun i => d.absent _
      reg := {
        lifts_q := d.reg.lifts_q.comp he (Set.mapsTo_univ ..)
        lifts_u := d.reg.lifts_u.comp he (Set.mapsTo_univ ..)
        q_price := fun _ => d.reg.q_price _
        nonneg := fun _ => d.reg.nonneg _
        small := fun _ => d.reg.small _
        lower := fun _ => d.reg.lower _
        apart := fun hi hj hn => d.reg.apart hi hj (e.injective.ne hn)
      }
      x_price := fun _ => d.x_price _
      speed_price := ⟨d.speed_price.1, d.speed_price.2.1, fun _ => d.speed_price.2.2 _⟩
      primary := by simpa [reindex, ez] using d.primary
      start := by simpa [reindex, ez] using d.start
    }
    ridge := {
      primary := by simpa [reindex, ez] using h.ridge.primary
      ordinary := fun hi => h.ridge.ordinary ((iff0 _).not.mpr hi)
      rotation := h.ridge.rotation
      size := fun _ => h.ridge.size _
      near := by simpa [reindex, ez] using h.ridge.near
    }
    cabin := ⟨fun _ => h.cabin.1 _, fun _ => h.cabin.2.1 _, h.cabin.2.2⟩
    occ := by
      obtain ⟨l, p, hp, b⟩ := h.occ
      exact ⟨l.comp he (Set.mapsTo_univ ..), p, hp, fun _ => b _⟩
    axial := h.axial
  }

variable [Script] [Vapor]

structure Scene where
  x : Sh
  r : ℝ
  coast : Sh.Coast r x
  E : Site → Prop
  M : ℝ
  theater : Theater E
  v : Vacancy E M
  s : K
  size : Price (-1) s
  θ : K

/-! ## Realizing a snapshot -/

-- The remaining helpers assume the background contracts for this construction,
-- even if individual lemmas need less.

section
set_option linter.unusedSectionVars false

theorem player [Through] [LoftLaws] [HullLaw] [RawAD]
    {r x} (hx : Sh.Coast r x) : Player x where
  filled i := (hx.near.ledger.u_pos i).ne'
  size := Sh.eye_X.price hx.self_regular.price
  tip := hx.self_regular.tip
  base := {
    deck := hx.near.day_deck.mono (acres_tier hx.tier).2 le_rfl
    ridge := x.sloop_one ▸ hx.safe.ridge Price.one
    cabin := x.sloop_one ▸ hx.near.cabin 1
    occ := hx.near.occ
    axial := by
      change cross3 _ (x.rate • axisZ) = 0
      simp [axisZ, cross3]
      funext i; fin_cases i <;> rfl
  }

namespace Scene
open Vacancy
variable (S : Scene)

abbrev angle (n : K) := S.θ - turnStep * n
abbrev refAt (a : K) := strings S.x (S.v.dials S.s) (shade S.v.core a)
abbrev plate := stand (shade S.v.core S.θ)

theorem live₀ : S.v.live 0 := S.v.outside S.theater.zero
theorem fixed₀ : ¬ S.v.core 0 := fun h => S.theater.zero (S.v.sub h)

variable [Through] [PlayedAD] [LoftLaws] [HullLaw] [RawAD]

theorem regular : Sh.Regular S.r (-c 40) S.x := S.coast.self_regular
theorem waft : S.x.Waft := S.coast.waft
theorem base : Fair S.x.day S.x.lam Loft.tray := (player S.coast).base

theorem fair_ref [KPolarAPI] [FitTheory] (a) :
    Fair (S.refAt a) S.x.lam (stand (shade S.v.core a)) :=
  (player S.coast).fair (S.v.tuned S.theater S.size) (lifts_shade S.v.patch _)

variable [PlayLaw] [ArcTheory]

/-! ### Grid -/

def grid (t : K) : Grid := ⟨S.v.sweep S.x.q t, S.v.sweep S.x.u t⟩

variable {t : K}

theorem gap_grid (ht : t ∈ delta) {i j}
    (hi : S.v.live i) (hj : S.v.live j) (hne : i ≠ j) :
    CloseGap ((S.grid t).q i - (S.grid t).q j) (S.x.q i - S.x.q j) := by
  refine ⟨(from_reference S.coast hne).symm.nonzero, tick_price
    (f := fun t => (((S.grid t).q i - (S.grid t).q j) - _) / _) ?_ ?_ ht⟩
  · have a := S.v.arc_sweep S.waft.q
    simp only [div_eq_mul_inv]
    exact .mul (.sub ((a i).sub (a j)) (.const _)) (.const _)
  · intro n hn
    obtain ⟨e, h⟩ := S.v.slide hn
    have read := S.v.read_sweep S.waft.q hn h
    simpa only [grid, read, ite_eq_left hi, ite_eq_left hj] using (gap S.coast hi hj hne hn h).diff

theorem up (i) : 0 < S.x.u i := S.coast.near.ledger.u_pos i

theorem scale (ht : t ∈ delta) {i} (hi : S.v.live i) :
    Price 20 ((S.grid t).u i / S.x.u i - 1) := by
  simp only [grid, sweep, ite_eq_left hi]
  split
  · exact (S.waft.u_clock (tilt ‹_›) _ ht).mono (by price [])
  rw [div_self (S.up i).ne', sub_self]; exact .zero

theorem pos (ht : t ∈ delta) {i} (hi : S.v.live i) : 0 < (S.grid t).u i := by
  zprice +sign [S.scale ht hi, S.up i]

theorem scale_val (ht : t ∈ delta) {i} (hi : S.v.live i) :
    valZ ((S.grid t).u i) = valZ (S.x.u i) := by
  zprice [S.scale ht hi]

theorem live (ht : t ∈ delta) {i} : (S.grid t).u i ≠ 0 ↔ S.v.live i :=
  ⟨fun h => by_contradiction (fun hi => h (by simp [grid, sweep, hi])),
    fun hi => (S.pos ht hi).ne'⟩

theorem grid_arc : Grid.GapArc S.grid := by
  have zero_delta : (0 : K) ∈ delta := High.zero
  have zero {f} (hf : Slow (E := K) f) {i} (hi : S.v.live i) : S.v.sweep f 0 i = f i := by
    rw [sweep, ite_eq_left hi]; split
    · exact hf.read_zero (tilt ‹_›)
    · rfl
  refine { arc := ⟨S.v.arc_sweep S.waft.q, S.v.arc_sweep S.waft.u⟩
           zero_iff := fun ht i => not_iff_not.mp ((S.live ht).trans (S.live zero_delta).symm)
           rel_u := ?_
           rel_q := ?_ }
  · intro t ht i
    by_cases hu : (S.grid 0).u i = 0
    · rw [hu, div_zero]; exact .zero
    have hi := (S.live zero_delta).mp hu
    rw [sub_div, div_self hu, show (S.grid 0).u i = _ from zero S.waft.u hi]
    exact S.scale ht hi
  · intro t ht i j hi hj
    rw [S.live zero_delta] at hi hj
    by_cases hn : i = j
    · subst i; simp only [sub_self, zero_div]; exact .zero
    simp only [grid, zero S.waft.q hi, zero S.waft.q hj]
    exact (S.gap_grid ht hi hj hn).diff

theorem reg (ht : t ∈ delta) : (S.grid t).Reg (c 112) := by
  have r : S.x.grid.Reg (c 112) := S.base.deck.reg
  exact {
    lifts_q := S.v.lifts_sweep S.waft.q r.q_price r.lifts_q ht
    lifts_u := S.v.lifts_sweep S.waft.u r.small r.lifts_u ht
    q_price := S.v.price_sweep S.waft.q r.q_price ht
    small := S.v.price_sweep S.waft.u r.small ht
    nonneg i := by
      by_cases h : (S.grid t).u i = 0
      · exact h.ge
      exact (S.pos ht ((S.live ht).mp h)).le
    lower i := by
      by_cases h : (S.grid t).u i = 0
      · rw [h, inv_zero]; exact .zero
      have b : Price (-(c 112:ℝ)) (S.x.u i)⁻¹ := r.lower i
      zprice [b, S.scale_val ht ((S.live ht).mp h)]
    apart := by
      intro i j hi hj hn
      rw [S.live ht] at hi hj
      have b : Price (-2*Jj) (K.sin (S.x.q i - S.x.q j))⁻¹ :=
        (r.apart (S.up i).ne' (S.up j).ne' hn).2
      have a := S.gap_grid ht hi hj hn
      exact ⟨a.symm.nonzero, by zprice [a.same, b]⟩
  }

/-! ### Speed -/

theorem slowν : Slow S.x.speed.ν.val := by
  change Slow S.x.phases.val
  rw [Sh.phases, dite_eq_left S.coast.near.ledger.frequencies]
  intro i hi
  change Plays _ (fun n => (S.x.u (i.offset n))⁻¹ • _)
  obtain ⟨p, hp⟩ := exists_exact (S.up i).ne'
  refine Plays.smul (Plays.inv (S.waft.u i hi) (by price []) (r := p) ?_
    (by simpa using hp.low)) (S.regular.nu i hi)
  intro n hn hs
  rw [← S.waft.u.read hi hn hs]
  zprice [S.waft.u_clock hi _ (playTick hs), hp]

open scoped Classical

def speed (t : K) : Speed :=
  let f := S.v.sweep S.x.speed.ν.val t
  {S.x.speed with ν := if h : Lifts f then ⟨f, h⟩ else 0}

theorem priceν : Price (-(c 112:ℝ)) S.x.speed.ν.val := S.base.deck.speed_price.2.2

theorem ν_eq (ht : t ∈ delta) :
    (S.speed t).ν.val = S.v.sweep S.x.speed.ν.val t := by
  simp only [speed, dite_eq_left (S.v.lifts_sweep S.slowν S.priceν S.x.speed.ν.lifts ht)]

theorem speed_arc : Arc S.speed := by
  refine Speed.arc_iff.mpr ⟨.const _, .const _, ?_⟩
  exact (S.v.arc_sweep S.slowν).congr fun _ ht => (S.ν_eq ht).symm

/-! ### Packets -/

abbrev back := fun j => Site.unturn j (S.x.X j)

def packet (t : K) : Bank :=
  fun i => if S.v.live i then
    if S.v.core i then
      (S.s * i.clock S.v.mask t) •
        Sheaf.turn (Loft.wind i) (S.θ + i.spin) (i.clock S.back t)
    else (S.refAt S.θ).x i
  else 0

variable [KPolarAPI] [FitTheory]

theorem arc_packet : Arc S.packet := by
  intro i
  unfold packet
  split
  · split
    · rename_i h
      exact .gsmul (.mul (.const _) (S.v.plays h).arc)
        (Sheaf.arc_act (S.regular.spin i (tilt h)).arc _ _)
    · exact .const _
  exact .const _

theorem read_packet {n e} (hn : Tick n) (h : S.v.Slide n e) :
    S.packet (tick n) = (S.refAt (S.angle n)).x ∘ e := by
  funext i
  simp only [packet, Function.comp_apply, refAt, strings, setX, shade]
  split
  · rename_i hi
    split
    · rename_i hc
      have off := offset h hi hc
      have ecore := (h.keep i).mpr hc
      have halo := ((PlayedAD.pane (tilt hc)).offset hn.int hn.short).2
      rw [off] at halo
      have m : i.clock S.v.mask (tick n) = S.v.mask (i.offset n) :=
        (S.v.plays hc).samples n hn.int hn.short
      have b : i.clock S.back (tick n) = S.back (i.offset n) :=
        (S.regular.spin i (tilt hc)).samples n hn.int hn.short
      have angle : S.θ + i.spin + -(e i).spin = S.angle n := by
        simp only [Site.spin, h.add hc hi, Scene.angle]; ring
      rw [m, b, off, dials, sockets, ite_eq_left (S.v.sub ecore), ite_eq_left ecore]
      rw [back, Site.unturn, halo.wind, ← Sheaf.orbit_add, angle]
    · rename_i hc
      rw [h.fixed hc, ite_eq_right hc]
  · rename_i hi
    have he := (h.sector i).mpr (by_contradiction (fun g => hi (S.v.outside g)))
    rw [dials, sockets, ite_eq_left he, h.vacant hi, mul_zero, zero_smul]

theorem fit (ht : t ∈ delta) (i) :
    Sheaf.Fits (S.plate i) false 1.1 (S.packet t i) := by
  unfold packet
  split
  · split
    · rename_i hc
      have p := PlayedAD.pane (tilt hc)
      have fit := (p.bank_clock S.coast.tier (player S.coast).size S.regular.fits.X
        S.regular.spin t ht).1.mono (acres_tier S.coast.tier).2
      have buf : i.hood.Buffered false 1.1 :=
        (S.base.deck.buffered i (S.up i).ne').rotate _
      have eq : S.plate i = i.hood.rotate (KS3.az (S.θ + i.spin)) := by
        simp only [plate, stand, shade, ite_eq_left hc, Site.hood, Canopy.rotate,
          ← mul_assoc, ← azimuth_add, add_neg_cancel_right]
      rw [eq]
      exact (fit.act buf _ _).smul _
    · exact (S.fair_ref S.θ).deck.fits.site i
  exact .zero

theorem tick_packet (n) (hn : Tick n) : Price (-Jj) (S.packet (tick n)) := by
  obtain ⟨_, h⟩ := S.v.slide hn
  rw [S.read_packet hn h]
  exact fun _ => (S.fair_ref _).ridge.size _

theorem lifts_packet (ht : t ∈ delta) : Bank.Lifts (S.packet t) := by
  refine tick_lift (p := -Jj) (f := fun t (a : Site × Word × _) => S.packet t a.1 a.2.1 a.2.2)
    (fun a => S.arc_packet a.1 a.2.1 a.2.2)
    (fun n hn a => S.tick_packet n hn a.1 a.2.1 a.2.2) ?_ ht
  intro n hn
  obtain ⟨_, h⟩ := S.v.slide hn
  rw [S.read_packet hn h]
  exact reindex_lifts (S.fair_ref _).deck.fits.lifts h.lifts

/-! ### Admissibility -/

abbrev boat (t : K) : Boat := ⟨S.grid t, S.speed t, S.packet t⟩
abbrev lam := S.v.sweep S.x.lam

theorem absent (ht : t ∈ delta) (i) (h : (S.grid t).u i = 0) :
    S.packet t i = 0 :=
  ite_eq_right (fun hi => (S.live ht).mpr hi h)

theorem fair (ht : t ∈ delta) : Fair (S.boat t) (S.lam t) S.plate := by
  have f := S.fair_ref S.θ
  have packet_price := tick_price S.arc_packet S.tick_packet ht
  have zero {g : Site → K} : S.v.sweep g t 0 = g 0 := by
    simp only [sweep, ite_eq_left S.live₀, ite_eq_right S.fixed₀]
  have uz : (S.boat t).grid.u 0 = S.x.u 0 := zero
  have qz : (S.boat t).grid.q 0 = S.x.q 0 := zero
  refine {
    deck := { f.deck with
      valid := fun i _ => f.deck.valid i (S.up i).ne'
      fits := ⟨S.fit ht, S.lifts_packet ht⟩
      absent := S.absent ht
      reg := S.reg ht
      x_price := packet_price.mono (by price [])
      speed_price := ⟨S.base.deck.speed_price.1, S.base.deck.speed_price.2.1, ?_⟩
      primary := uz.symm ▸ (S.up 0).ne'
      start := qz.trans S.base.deck.start }
    ridge := {
      primary := by rw [uz]; exact S.base.ridge.primary
      ordinary := ?_
      rotation := S.base.ridge.rotation
      size := packet_price
      near := ?_
    }
    cabin := ⟨S.v.price_sweep S.waft.u S.base.cabin.1 ht,
      packet_price.mono (by price []), S.base.cabin.2.2⟩
    occ := ?_
    axial := S.base.axial }
  · change Price _ (S.speed t).ν.val
    rw [S.ν_eq ht]
    exact S.v.price_sweep S.slowν S.priceν ht
  · intro i hi hu
    change Price Vv ((S.grid t).u i) ∧ Low _ ((S.grid t).u i)
    have b : Price Vv (S.x.u i) ∧ Low (Vv + 2*Jj) (S.x.u i) :=
      S.base.ridge.ordinary hi (S.up i).ne'
    zprice [S.scale_val ht ((S.live ht).mp hu), b]
  · have e : (S.boat t).x 0 = (S.refAt S.θ).x 0 := by
      simp only [packet, ite_eq_left S.live₀, ite_eq_right S.fixed₀]
    rw [e]
    exact f.ridge.near
  · obtain ⟨l, p, hp, h⟩ := S.base.occ
    exact ⟨S.v.lifts_sweep S.regular.lam h l ht, p, hp, S.v.price_sweep S.regular.lam h ht⟩

/-! ### Reading samples -/

theorem flux {n e} (hn : Tick n) (h : S.v.Slide n e) :
    Boat.Flux (reindex (S.refAt (S.angle n)) h.lifts) (S.boat (tick n)) where
  d0 := rfl
  Ω := rfl
  u i hu := (S.v.read_sweep S.waft.u hn h i).trans
    (ite_eq_left ((S.live (tick_mem hn)).mp hu))
  q i hu := (S.v.read_sweep S.waft.q hn h i).trans
    (ite_eq_left ((S.live (tick_mem hn)).mp hu))
  ν i hu := by
    change (S.speed (tick n)).ν.val i = _
    rw [S.ν_eq (tick_mem hn)]
    exact (S.v.read_sweep S.slowν hn h i).trans (ite_eq_left ((S.live (tick_mem hn)).mp hu))
  x := S.read_packet hn h

variable {p : ℝ} {P : Obs} (probe : Probe S.E p P)
include probe

theorem read {n e} (hn : Tick n) (h : S.v.Slide n e) (i) :
    P (S.boat (tick n)) (S.lam (tick n)) i =
      S.v.showing P S.x S.s (S.angle n) (e i) := by
  have f := S.fair_ref (S.angle n)
  have g := S.fair (tick_mem hn)
  have hz := h.fixed S.fixed₀
  have r := reindex_fair f h.lifts hz
  have a := S.flux hn h
  rw [probe.ghost r g a]
  · exact probe.reindex f r ⟨hz, h.lifts, h.symm, rfl, rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ h.sector i
  rw [← a.x]
  intro j hj
  exact (S.v.read_sweep S.regular.lam hn h j).trans (ite_eq_left
    ((S.live (tick_mem hn)).mp (mt (g.deck.absent j) hj)))

theorem plays (i) (path : K → Site)
    (eq : ∀ {n e}, S.v.Slide n e → path n = e i) :
    Plays slowRate (fun n => S.v.showing P S.x S.s (S.angle n) (path n)) := by
  have a : Boat.Move S.boat := ⟨S.grid_arc, S.speed_arc, S.arc_packet⟩
  refine ⟨_, probe.arc a (S.v.arc_sweep S.regular.lam)
    (fun _ ht => S.fair ht) i, fun n hi hs => ?_⟩
  obtain ⟨_, h⟩ := S.v.slide ⟨hi, hs⟩
  beta_reduce
  rw [eq h]
  exact S.read probe ⟨hi, hs⟩ h i

end Scene
end

variable [Through] [PlayedAD] [LoftLaws] [HullLaw] [RawAD]
variable [PlayLaw] [ArcTheory] [KPolarAPI] [FitTheory]

theorem chorus {r x} (hx : Sh.Coast r x) : Chorus x where
  toPlayer := player hx
  taper := PlayedAD.taper
  offset h i s := ((PlayedAD.pane h).offset i s).1
  snapshot e hs p v := {
    fixed := fun {i} hi θ =>
      Scene.plays ⟨_, _, hx, _, _, e, v, _, hs, θ⟩ p i (fun _ => i)
        (fun h => (h.fixed hi).symm)
    moved := fun {i} hc hi θ =>
      Scene.plays ⟨_, _, hx, _, _, e, v, _, hs, θ⟩ p i i.offset
        (fun h => Vacancy.offset h hi hc)
  }

public theorem law [ScriptOK] [Motif.GridLaw] [ElemTheory] [Degree.PairTheory] [SpinFar] :
    SpinLaw where
  tipped hx y b := (chorus hx).tipped y b
  slow hx y b := (chorus hx).slow y b
  torque hx y b := (chorus hx).vanish y b
  axial hx y b := (chorus hx).axial y b

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Spin.law

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Spin
