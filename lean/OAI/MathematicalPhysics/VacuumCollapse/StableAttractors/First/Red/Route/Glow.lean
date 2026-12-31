module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Voyage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionSheathExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral

/-!
# Dependence of transport and gas on metric

Estimates and remainders for the gas part of [V] C1.4–5.
Only two components of the cell are involved: metric and launch command.
The latter gets squared to give the actual launch data.

`Voyage` set up the linear formalism at given metric:
* `Trip` = pair of brightness and stress (`Reached`: estimated at orders
  s and s+.01).
* `ticket` of this pair = transport applied to brightness, and discrepancy
  between moment and stress (`Paid`: estimated at orders s and s+1);
  `checkIn` = launch data.
* `Sail.arrive` recovers the estimate on the pair from `ticket` and `checkIn`
  estimates, under mild extra regularity. We use this throughout.

Singleton arguments (“ordinary”: existence, exact identities) and asymptotic
estimates (“external”) alternate: e.g. to solve the linearized equation first
use estimates on constant sequences to verify source regularity.
Public interfaces in `Transport`, `Fill`, and `BankAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open MeasureTheory
open Gear hiding norm C
open Sheath hiding strip mom
open Tide hiding Band
open scoped FastGear

local notation "η" => Sheath.mom

/-! ## Polarized launch

Launch-data estimates reduce to product on the launch space. For one factor
we pack with a wider cutoff (`wick`).
-/

def wick (a : GasDir) := packWith pouch.mask a

theorem spark_eq (a b : GasDir) : loadPack (a*b) = fun y => pack a y * wick b y := by
  funext y
  change loadPack (a*b) y = pack a y * (pouch.m y * b (spac y) (η y))
  rw [← mul_assoc, mul_comm _ (pouch.m y), wrap_pack a]
  exact (mul_assoc ..).symm

section

variable {k : ℋ ℕ} {t s : ℝ} {r r' : ℋ ℝ} {u v : ℋ GasDir}
variable {T B : Bool}

theorem pace_wick (p : Pace false B k s u r) : Pace false B k s (wick u) r := by
  obtain ⟨C, c, q⟩ := pouch.adaptor.transfer 3 2 s
  refine (Stow.pack_pace p).transfer c fun M _ H => (H.and p.has).mono ?_
  rintro _ ⟨w, h⟩
  apply Level.of_uniform
  · exact mul_eq_zero_of_right _ (h.1.zeroX _)
  · exact ((q h.1).1 w.has.2.bd).has.per
  · rw [mul_assoc]
    exact (q h.1).2 w.uniform

theorem span6 (w : Span t s) : Tide.Band 6 t s :=
  ⟨by linarith only [w.high], w.neg, w.pos⟩

theorem ignite_product (w : Span t s) (p : Pace T B k s u r) (q : UO k t v r') :
    Pace T B k s (loadPack (u*v)) (r*r') := by
  simp only [spark_eq]
  exact bilin (ContinuousLinearMap.mul ℝ ℝ) (span6 w) (Stow.pack_pace p) (pace_wick q)

theorem ignite (w : Span t s) (p : Pace T B k s u r) (q : Bounded k t v) :
    Pace T B k s (loadPack (u*v)) r := by
  simpa only [mul_one] using ignite_product w p q

theorem ignite₂ (w : Span t s) (q : Bounded k t v) (p : Pace T B k s u r) :
    Pace T B k s (loadPack (2*v*u)) r :=
  (ignite w p (q.add q)).congr (Ev.all (by intros; rw [two_mul, mul_comm]))

end

/-! ## Brightness and variation -/

/-- Solution pair. -/
def glow (c : Cell) : Trip := (bright c, G c)

/-- Linearized solution pair. -/
def ray (c h : Cell) : Trip := (dbright c h, dG c h)

/-- Metric part in linearization of `ticket`. -/
def light (g : Met) (b : Br) (h : Met) := pair (drail g h) (loadPack b)

theorem light_lin (g : Met) (b : Br) {h h' : Met}
    (p : COn 1 h {0}ᶜ) (q : COn 1 h' {0}ᶜ) (s t : ℝ) :
    light g b (s•h+t•h') = s • light g b h + t • light g b h' := by
  simp [light, drail_lin g p q]

theorem Turn.light_eq {g h : Met} (p : Turn g) (c : COn 1 h {0}ᶜ) {b} (hb : Beam b) :
    light g b h = (pack (dtr g h b), dmom g h b) := p.pair_drail c hb

/-- Cell suitable for solving at order n. -/
structure Label (n k : ℕ) (c : Cell) : Prop where
  slot : Slot n k c.g
  seed : Has k n c.β

/-- Base cell suitable also for linearization (one extra brightness derivative). -/
structure Loaded (n k : ℕ) (c : Cell) : Prop extends Label n k c where
  spare : Has k (n+1) (bright c)

/-- Admissible variation (no symmetry required here; contrast `Loaded.ray_D`). -/
structure Path (n k : ℕ) (h : Cell) : Prop where
  met : Has k (n+1) h.g
  seed : Has k n h.β

/-- Cells under uniform-local controls. -/
structure Lineup (n : ℕ) (k : ℋ ℕ) (c : ℋ Cell) : Prop where
  sail : Sail n k c.g
  seed : Bounded k n c.β

/-- Base cells under uniform-local controls. -/
structure Plump (n : ℕ) (k : ℋ ℕ) (c : ℋ Cell) : Prop extends Lineup n k c where
  spare : Bounded k (n+1) (bright c)

/-- Cost of variation: metric order s+1 and launch command order s.
As in `Pace`, `B` for big rather than little O; `T` for total rather than uniform-local. -/
structure Cost (B : Bool) (k : ℋ ℕ) (s : ℝ) (h : ℋ Cell) (r : ℋ ℝ) (T := true) : Prop where
  met : Pace T B k (s+1) h.g r
  seed : Pace T B k s h.β r

variable {n j : ℕ} {s t : ℝ} {B : Bool}

section

variable {k : ℕ} {c h h' : Cell}

theorem Slot.high_beam {g : Met} (p : Slot n k g) {b} (h : Has k n b) : Beam b :=
  p.beam h (by linarith only [p.twenty])

namespace Path

variable (p : Path n k h)
include p

theorem three (w : (20:ℝ) ≤ n) : COn 3 h.g {0}ᶜ :=
  has_COn p.met (n := 3) (by push_cast; linarith)

theorem smooth (w : (20:ℝ) ≤ n) : COn 1 h.g {0}ᶜ :=
  (p.three w).lower (by decide)

theorem lin (q : Path n k h') (a b : ℝ) : Path n k (a•h+b•h') :=
  ⟨(p.met.smul a).add (q.met.smul b), (p.seed.smul a).add (q.seed.smul b)⟩

theorem sub (q : Path n k h') : Path n k (h-h') :=
  ⟨p.met.sub q.met, p.seed.sub q.seed⟩

theorem cost : Cost true k n h 1 := ⟨const_O p.met, const_O p.seed⟩

end Path

namespace Label

variable (p : Label n k c)
include p

theorem twenty : (20:ℝ) ≤ n := p.slot.twenty

theorem ten : 10 ≤ n := (by decide : 10 ≤ 20).trans p.slot.high

theorem path : Path n k c := ⟨p.slot.has, p.seed⟩

theorem lineup : Lineup n k c :=
  ⟨p.slot.sail, p.path.cost.seed.uloc p.slot.sail.pos⟩

/-- Nonlinear brightness solution. -/
theorem bright_sol :
    Has k n (bright c) ∧ initial (bright c) = c.β * c.β ∧ tr c.g (bright c) = 0 := by
  simp only [bright, pow_two]
  exact p.slot.solve p.ten le_rfl (p.seed.1.mul p.seed.1)
    (lot (ignite (p.slot.sail.reach le_rfl) p.path.cost.seed p.lineup.seed)) (has_zero ..)

theorem has : Has k n (bright c) := p.bright_sol.1

theorem beam : Beam (bright c) := p.slot.high_beam p.has

theorem start : initial (bright c) = c.β * c.β := p.bright_sol.2.1

theorem tr_eq : tr c.g (bright c) = 0 := p.bright_sol.2.2

theorem check : checkIn (glow c) = loadPack (c.β*c.β) := congrArg pack p.start

theorem tick : ticket c.g (glow c) = 0 := by
  rw [p.slot.turn.ticket_eq (z := glow c) p.beam]
  simp [glow, p.tr_eq, G, pack_zero]

theorem glaze : Glaze 2 (bright c) :=
  p.has.1.glaze.mpr ⟨pack_origin _,
    has_COn (Stow.pack_has p.has) (n := 2) (by push_cast; linarith only [p.twenty])⟩

theorem D_eq : D c.g (G c) = 0 := by
  funext x
  rw [G, D_mom (p.slot.wild.good x) p.beam, p.tr_eq]
  simp

end Label

end

section External

variable {k : ℋ ℕ} {c h : ℋ Cell} {r : ℋ ℝ}

theorem fee_zero (h : Ev (0 ≤ r)) : Paid B k s 0 r := ⟨pace_zero h, pace_zero h⟩

theorem Fee.congr {T} {z z' : ℋ EchoPair} (h : Fee T B k s z r) (e : Ev (z = z')) :
    Fee T B k s z' r :=
  ⟨h.1.congr (e.mono fun eq => congrArg _ eq), h.2.congr (e.mono fun eq => congrArg _ eq)⟩

theorem Fee.neg {T} {z : ℋ EchoPair} (h : Fee T B k s z r) : Fee T B k s (-z) r :=
  ⟨h.1.neg, h.2.neg⟩

theorem laden_sub {b b' : ℋ Br} (h : Laden k b) (q : Laden k b') : Laden k (b-b') :=
  (h.and q).mono fun a => a.1.sub a.2

namespace Lineup

variable (p : Lineup n k c)
include p

theorem twenty : (20:ℝ) ≤ n := p.sail.twenty

theorem label : Ev (Label n k c) := (p.sail.slot.and p.seed.has).mono fun h => ⟨h.1, h.2⟩

theorem has : HasE k n (bright c) := p.label.mono fun a => a.has

theorem laden : Laden k (bright c) := low p.has (by linarith only [p.twenty])

theorem fair : Ev (Fair (loadPack (bright c))) := p.sail.fair p.laden

/-- Solution estimate with stress gain. -/
theorem reach (l : O k n c.β 1) : Reached true k n (glow c) 1 :=
  p.sail.arrive le_rfl p.laden
    ((ignite (p.sail.reach le_rfl) l p.seed).congr (p.label.mono fun a => a.check.symm))
    ((fee_zero l.nn).congr (p.label.mono fun a => a.tick.symm))

end Lineup

abbrev Ready (n : ℕ) (k : ℋ ℕ) (h : ℋ Cell) := Ev (Path n k h)

namespace Plump

theorem loaded (p : Plump n k c) : Ev (Loaded n k c) :=
  (p.label.and p.spare.has).mono fun a => ⟨a.1, a.2⟩

/-- Pay for linearizing the background (uses spare derivative). -/
theorem pay (p : Plump n k c) (q : Ready n k h) (w : Span n s) (l : Cost B k s h r) :
    Paid B k s (light c.g (bright c) h.g) r :=
  (p.sail.cap.slant w (q.mono fun a => a.smooth p.twenty) l.met).left
    w p.fair (Stow.pack_pace p.spare)

end Plump
end External

section Ordinary

variable {k : ℕ} {c h h' : Cell}

theorem Label.seen (p : Label n k c) : Has k (n+0.01) (G c) :=
  lot (p.lineup.reach p.path.cost.seed).seen

namespace Loaded

variable (p : Loaded n k c)
include p

theorem plump : Plump n k c := ⟨p.lineup, (const_O p.spare).uloc p.slot.sail.pos⟩

variable (q : Path n k h)
include q

theorem source : Has k n (dtr c.g h.g (bright c)) := by
  have a := lot (p.plump.pay (Ev.all q) (p.slot.sail.reach le_rfl) q.cost).1
  rw [p.slot.turn.light_eq (q.smooth p.twenty) p.beam] at a
  exact Stow.has p.has.1.dtr a

/-- Linearized brightness solution. -/
theorem ray_sol :
    Has k n (dbright c h) ∧ initial (dbright c h) = 2*c.β*h.β ∧
      tr c.g (dbright c h) = -dtr c.g h.g (bright c) := by
  refine p.slot.solve p.ten le_rfl (l := 2*c.β*h.β) ?_ ?_ (p.source q).neg
  · rw [two_mul, add_mul]
    exact (p.seed.1.mul q.seed.1).add (p.seed.1.mul q.seed.1)
  · exact lot (ignite₂ (p.slot.sail.reach le_rfl) p.lineup.seed q.cost.seed)

theorem ray_has : Has k n (dbright c h) := (p.ray_sol q).1

theorem ray_beam : Beam (dbright c h) := p.slot.high_beam (p.ray_has q)

theorem ray_check : checkIn (ray c h) = loadPack (2*c.β*h.β) :=
  congrArg pack (p.ray_sol q).2.1

theorem ray_tick : ticket c.g (ray c h) = -light c.g (bright c) h.g := by
  rw [p.slot.turn.ticket_eq (z := ray c h) (p.ray_beam q),
    p.slot.turn.light_eq (q.smooth p.twenty) p.beam]
  simp only [ray, dG, (p.ray_sol q).2.2]
  refine Prod.ext (map_neg loadPack _) ?_
  simp

/-- Linearized conservation (`D_eq` is original conservation). -/
theorem ray_D (s : h.g.Symm) : D c.g (dG c h) = -dD c.g h.g (G c) := by
  funext x
  simp only [dG, G, Pi.neg_apply, eq_neg_iff_add_eq_zero]
  have t : x ≠ 0 → TemporalAt 3 c.g x :=
    fun hx => ⟨p.path.three p.twenty x hx, (p.slot.turn _ hx).2⟩
  rw [D_dmom t (q.three p.twenty x) s p.beam p.glaze
    (p.ray_beam q) (by rw [p.tr_eq]; rfl), (p.ray_sol q).2.2]
  simp

theorem ray_lin (q' : Path n k h') (a b : ℝ) :
    ray c (a•h+b•h') = a • ray c h + b • ray c h' := by
  have r := q.lin q' a b
  apply sub_eq_zero.mp
  apply p.slot.dark
  · exact p.slot.high_beam
      ((p.ray_has r).sub (((p.ray_has q).smul a).add ((p.ray_has q').smul b)))
  · simp only [map_sub, map_add, map_smul, p.ray_check r, p.ray_check q, p.ray_check q']
    rw [show (a•h+b•h').β = a•h.β+b•h'.β from rfl,
      mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul, sub_self]
  · simp only [map_sub, map_add, map_smul, p.ray_tick r, p.ray_tick q, p.ray_tick q',
      smul_neg, ← neg_add]
    rw [← light_lin _ _ (q.smooth p.twenty) (q'.smooth p.twenty)]
    exact sub_self _

end Loaded
end Ordinary

namespace Plump

variable {k : ℋ ℕ} {c h : ℋ Cell} {r : ℋ ℝ}
variable (p : Plump n k c) (q : Ready n k h)
include p q

theorem ray_has : HasE k n (dbright c h) :=
  (p.loaded.and q).mono fun a => a.1.ray_has a.2

theorem ray_laden : Laden k (dbright c h) :=
  low (p.ray_has q) (by linarith only [p.twenty])

/-- Linearized solution estimate, across integer orders. -/
theorem ray_reach (hj : j ≤ n) (l : Cost B k j h r) :
    Reached B k j (ray c h) r :=
  p.sail.arrive hj (p.ray_laden q)
    ((ignite₂ (p.sail.reach hj) p.seed l.seed).congr
      ((p.loaded.and q).mono fun a => (a.1.ray_check a.2).symm))
    ((p.pay q (p.sail.reach hj) l).neg.congr
      ((p.loaded.and q).mono fun a => (a.1.ray_tick a.2).symm))

end Plump

theorem Loaded.ray_seen {k : ℕ} {c h : Cell} (p : Loaded n k c) (q : Path n k h) :
    Has k (n+0.01) (dG c h) :=
  lot (p.plump.ray_reach (Ev.all q) le_rfl q.cost).seen

/-! ## Secants -/

section Secant

variable {k : ℋ ℕ} {c c' c₀ : ℋ Cell} {r : ℋ ℝ}

theorem Lineup.ready (p : Lineup n k c') (q : Lineup n k c) : Ready n k (c'-c) :=
  (p.label.and q.label).mono fun a => a.1.path.sub a.2.path

def residue (x y z : Cell) := glow x - glow y - ray z (x-y)

section

variable {k : ℕ} {x y z : Cell}

theorem check_diff (a : Label n k x) (b : Label n k y) :
    checkIn (glow x - glow y) = loadPack ((x.β-y.β) * (x.β+y.β)) := by
  rw [map_sub, a.check, b.check, ← map_sub, mul_self_sub_mul_self, mul_comm]

theorem tick_diff (a : Label n k x) (b : Label n k y) :
    ticket x.g (glow x - glow y) = -pair (rail x.g-rail y.g) (loadPack (bright y)) := by
  rw [map_sub, a.tick, ticket_shift _ y.g, b.tick, zero_add, zero_sub]
  rfl

theorem check_residue (a : Label n k x) (b : Label n k y) (c : Loaded n k z) :
    checkIn (residue x y z) = loadPack ((x.β-y.β) * ((x.β-z.β)+(y.β-z.β))) := by
  rw [residue, map_sub, check_diff a b, c.ray_check (a.path.sub b.path),
    show (x-y).β = x.β-y.β from rfl, ← map_sub, mul_comm (2*z.β), ← mul_sub,
    two_mul, add_sub_add_comm]

theorem tick_residue (a : Label n k x) (b : Label n k y) (c : Loaded n k z) :
    ticket x.g (residue x y z) = -(
      pair (rail x.g-rail y.g-drail z.g (x.g-y.g)) (loadPack (bright z)) +
      pair (rail x.g-rail y.g) (loadPack (bright y-bright z)) +
      pair (rail x.g-rail z.g) (loadPack (dbright z (x-y)))) := by
  rw [residue, map_sub, tick_diff a b,
    ticket_shift _ z.g, c.ray_tick (a.path.sub b.path)]
  simp only [ray, light, show (x-y).g = x.g-y.g from rfl, map_sub, LinearMap.sub_apply]
  abel

end

/-- Lipschitz increment bound. -/
theorem Plump.increment (q : Plump n k c) (p : Lineup n k c') (d : Cost B k n (c'-c) r) :
    Reached B k n (glow c'-glow c) r := by
  have span := p.sail.reach le_rfl
  refine p.sail.arrive le_rfl (laden_sub p.laden q.laden) ?_ ?_
  · exact (ignite span d.seed (p.seed.add q.seed)).congr
      ((p.label.and q.label).mono fun h => (check_diff h.1 h.2).symm)
  · exact ((p.sail.cap.diff q.sail.cap span d.met).left span q.fair
      (Stow.pack_pace q.spare)).neg.congr
      ((p.label.and q.label).mono fun h => (tick_diff h.1 h.2).symm)

namespace Plump

/-- Secant remainder. Total distance c' − c times uniform-local offsets
from base c₀ (including brightness offset at c). At one order lower:
in `tick_residue`, this loss is exclusively from the third term. -/
theorem remainder {r' : ℋ ℝ} (z : Plump n k c₀) (p : Lineup n k c') (q : Lineup n k c)
    (e : Cost true k n (c'-c₀) r' false) (f : Cost true k n (c-c₀) r' false)
    (b : UO k (n+1) (bright c-bright c₀) r')
    (d : Cost true k n (c'-c) r) :
    Reached true k (n-1) (residue c' c c₀) (r*r') := by
  have w := p.sail.cap.span
  have v := p.sail.reach (Nat.sub_le n 1)
  have y := z.ray_laden (p.ready q)
  have facts := p.label.and (q.label.and z.loaded)
  have prev : ((n-1:ℕ):ℝ) = n-1 := by
    rw [Nat.cast_sub ((by decide : 1 ≤ 20).trans p.sail.high), Nat.cast_one]
  have up : ((n-1:ℕ):ℝ)+1 ≤ n := by rw [prev, sub_add_cancel]
  rw [← prev]
  refine p.sail.arrive (Nat.sub_le ..) (laden_sub (laden_sub p.laden q.laden) y) ?_ ?_
  · exact ((ignite_product w d.seed (e.seed.add f.seed)).lower v.pos).congr
      (facts.mono fun h => (check_residue h.1 h.2.1 h.2.2).symm)
  · have m := p.sail.cap.rail_remainder q.sail.cap z.sail.cap w e.met f.met d.met
    have one := m.left w z.fair (Stow.pack_pace z.spare)
    have two := (p.sail.cap.diff q.sail.cap w d.met).left_product w
      (q.sail.fair (laden_sub q.laden z.laden)) (Stow.pack_pace b)
    have three := (p.sail.cap.diff z.sail.cap w e.met).right_product v (z.sail.fair y)
      (Stow.pack_pace ((z.ray_reach (p.ready q) le_rfl d).beam.lower up))
    exact (((one.add two).lower v.pos).add three).neg.congr
      (facts.mono fun h => (tick_residue h.1 h.2.1 h.2.2).symm)

theorem quadratic (q : Plump n k c) (p : Lineup n k c') (d : Cost true k n (c'-c) r) :
    Reached true k (n-1) (residue c' c c) (r*r) := by
  refine q.remainder p q.toLineup ⟨d.met.uloc p.sail.pos, d.seed.uloc p.sail.pos⟩ ?_ ?_ d
  · simp only [sub_self]; exact ⟨pace_zero d.met.nn, pace_zero d.met.nn⟩
  · simp only [sub_self]; exact pace_zero d.met.nn

lemma factor_both {E F : Type} [Gear E] [Gear F] {x : ℋ E} {y : ℋ F}
    (a : Uo k t x 1) (b : Uo k s y 1) :
    ∃ u : ℋ ℝ, Cv u 0 ∧ UO k t x u ∧ UO k s y u := by
  obtain ⟨u, c, -, p⟩ := Gear.exists_tiny
    (fun z => Level false k t x z ∧ Level false k s y z) (by
      intro ε h
      have e := (a ε h).and (b ε h)
      simp only [mul_one] at e
      exact e.mono fun v => ⟨ε, h, le_rfl, v⟩)
  exact ⟨u, c, pace_big (p.mono And.left), pace_big (p.mono And.right)⟩

/-- With infinitesimal offsets, residuals are little-o of the distance.
For stress we get this even at level n: factor out a common infinitesimal
and apply the previous estimate one level down; interpolate with big-O
at the high level. -/
theorem secant (z : Plump n k c₀) (p : Lineup n k c') (q : Lineup n k c)
    (e : Cost false k n (c'-c₀) 1 false) (f : Cost false k n (c-c₀) 1 false)
    (b : Uo k (n+1) (bright c-bright c₀) 1)
    (d : Cost true k n (c'-c) r) :
    o k (n-1) (residue c' c c₀).1 r ∧ o k n (residue c' c c₀).2 r := by
  obtain ⟨u, cv, h, l⟩ := factor_both ((e.met.prod f.met).prod b) (e.seed.prod f.seed)
  have lo := z.remainder p q ⟨h.fst.fst, l.fst⟩ ⟨h.fst.snd, l.snd⟩ h.snd d
  rw [show (r*u : ℋ ℝ) = (u*r : ℋ ℝ) by funext; exact mul_comm ..] at lo
  refine ⟨lo.beam.tiny_mul cv d.met.nn, ?_⟩
  have pc : Plump n k c :=
    ⟨q, (b.big.add z.spare).congr (Ev.all (sub_add_cancel ..))⟩
  have high : O k (n+0.01) (residue c' c c₀).2 r :=
    (pc.increment p d).seen.sub (z.ray_reach (p.ready q) le_rfl d).seen
  exact high.squeeze (lo.seen.tiny_mul cv d.met.nn) (by linarith only)

end Plump
end Secant

/-! ## Fractional gain for metric perturbations -/

theorem dG_eq {c c' h h' : Cell} (a : c.g = c'.g) (b : c.β = c'.β)
    (u : h.g = h'.g) (v : h.β = h'.β) : dG c h = dG c' h' := by
  rw [dG, dG, dbright, dbright, bright, bright, a, b, u, v]

section Interpolate

def pureDir : Met →ₗ[ℝ] Cell := LinearMap.inl ..

/-- Operator to interpolate. -/
def shape (c : Cell) (f : Met) := dG c (pureDir f)

abbrev Found (k : ℕ) (n : ℕ) (f : Met) := Has k (n+1) f

section

variable {k : ℕ} {f g : Met}

theorem direction (h : Found k n f) : Path n k (pureDir f) := ⟨h, has_zero ..⟩

theorem Loaded.shape_lin {c : Cell} (p : Loaded n k c)
    (h : Found k n f) (l : Found k n g) (a b : ℝ) :
    shape c (a•f+b•g) = a • shape c f + b • shape c g := by
  simp only [shape, map_add, map_smul]
  exact congrArg Prod.snd (p.ray_lin (direction h) (direction l) a b)

end

/-- Operator norm estimate from s+1 to s+.01 (on domain of order n+1). -/
abbrev Sharp (n k : ℕ) (s : ℝ) (c : Cell) (M : ℝ) :=
  DSS.LevelBound k (n+1) (s+1) (s+0.01) (shape c) M

theorem Sharp.mono {k : ℕ} {c : Cell} {M M'} (p : Sharp n k s c M) (h : M ≤ M') :
    Sharp n k s c M' :=
  fun f hf => (p f hf).mono (mul_le_mul_of_nonneg_right h (DSS.hnorm_nonneg ..))

namespace Plump

variable {k : ℋ ℕ} {c : ℋ Cell}

theorem sharp_nat (p : Plump n k c) (hj : j ≤ n) : ∃ M > 0, Ev (Sharp n k j c M) := by
  have h (f : ℋ Met) (hf : Ev (Found k n f)) : O k (j+0.01) (shape c f) (DSS.hnorm k (j+1) f) := by
    have q := big_norm (low hf (show (j:ℝ)+1 ≤ n+1 by exact_mod_cast Nat.succ_le_succ hj))
    exact (p.ray_reach (hf.mono fun a => direction a) hj ⟨q, pace_zero q.nn⟩).seen
  obtain ⟨M, m, z⟩ := pace_uniform (shape c) (DSS.hnorm k (j+1)) (Found k n) h
  exact ⟨M, m, z.mono fun a f hf => (a f hf).dyadic⟩

theorem sharp (p : Plump n k c) (hs : 0 ≤ s) (l : s ≤ n) : ∃ M > 0, Ev (Sharp n k s c M) := by
  obtain ⟨A, a, u⟩ := p.sharp_nat (Nat.zero_le _)
  obtain ⟨B, b, v⟩ := p.sharp_nat le_rfl
  have pos : (0:ℝ) < n := by linarith only [p.twenty]
  obtain ⟨F, f, w⟩ := DSS.interp 4 (Mat 4) (Mat 4) 4 ((0:ℕ)+1) (n+1) ((0:ℕ)+0.01) (n+0.01)
    (s/n) ⟨by positivity, (div_le_one pos).mpr l⟩
  refine ⟨F * max A B, by positivity, (p.loaded.and (u.and v)).mono ?_⟩
  rintro _ ⟨z, x, y⟩
  have hh := w (shape c) z.slot.pos (by push_cast; linarith only [pos]) le_rfl
    (by positivity) ?_ ?_ (x.mono (le_max_left A B)) (y.mono (le_max_right A B))
  · have e (d : ℝ) : (1-s/n)*((0:ℕ)+d)+s/n*(n+d) = s+d := by
      rw [Nat.cast_zero, zero_add, mul_add, sub_mul, one_mul, div_mul_cancel₀ _ pos.ne']
      abel
    rw [e, e] at hh
    exact hh
  · intro r q h g
    simpa using z.shape_lin h g 1 1
  · intro t r h
    simpa using z.shape_lin h h t 0

/-- Thus in purely metric directions we estimate stress gain also at fractional levels. -/
theorem gain (p : Plump n k c) {h : ℋ Cell} (q : Ready n k h) (hs : 0 ≤ s) (l : s ≤ n)
    (mode : Ev (h.β = 0) ∨ ∃ j : ℕ, s = j)
    {d : ℋ ℝ} (w : Cost B k s h d) : Pace true B k (s+0.01) (dG c h) d := by
  rcases mode with z|⟨j, rfl⟩
  · obtain ⟨M, m, u⟩ := p.sharp hs l
    refine w.met.transfer m fun K _ H => (p.loaded.and (u.and (q.and (z.and H)))).mono ?_
    rintro _ ⟨a, b, e, y, x⟩
    refine Level.of_dyadic (a.ray_seen e).1 ?_
    have t := b h.g e.met
    rw [shape, dG_eq (c' := c) (h' := h) (h := pureDir h.g) rfl rfl rfl y.symm] at t
    rw [mul_assoc]
    exact t.mono (mul_le_mul_of_nonneg_left x.2 m.le)
  · exact (p.ray_reach q (by exact_mod_cast l) w).seen

end Plump
end Interpolate

/-! ## Scaling and vacuous cases -/

section Scale

variable {k : ℕ} {c h : Cell}

theorem scale_start (s : ℝ) (b : Br) : initial (Gear.scale s b) = Gear.scale s (initial b) := by
  funext x
  change b (s • X.cons 0 x) = b (X.cons 0 (s•x))
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem Slot.scale {g : Met} (p : Slot n k g) (l : 0 < t) : Slot n k (Gear.scale t g) := by
  have s : Sail n k (Gear.scale t g) := ⟨p.high, p.sail.room.scale p.high (Ev.all l)⟩
  exact Ev.const_iff.mp s.slot

theorem Label.scale_bright (p : Label n k c) (l : 0 < t) :
    bright (Gear.scale t c) = Gear.scale t (bright c) := by
  have u := (p.slot.scale l).unique (p.slot.high_beam (p.has.scale l))
  rw [tr_scale l, p.tr_eq, scale_zero, scale_start, p.start] at u
  rw [bright, show (fun x p => (Gear.scale t c).β x p ^ 2) = Gear.scale t (c.β*c.β)
    from funext fun _ => funext fun _ => pow_two _]
  exact u

theorem Loaded.scale_ray (p : Loaded n k c) (q : Path n k h) (l : 0 < t) :
    dbright (Gear.scale t c) (Gear.scale t h) = Gear.scale t (dbright c h) := by
  have u := (p.slot.scale l).unique (p.slot.high_beam ((p.ray_has q).scale l))
  rw [tr_scale l, (p.ray_sol q).2.2, scale_neg, ← dtr_scale l, scale_start, (p.ray_sol q).2.1] at u
  rw [dbright, p.scale_bright l]
  exact u

end Scale

section Zero

variable (g h : Met) (b : Br)

theorem mom_nil : mom g 0 = 0 := by ext; simp [mom]
theorem dtr_nil : dtr g h 0 = 0 := by ext; simp [dtr, Beam.tr_zero]
theorem dmom_nil : dmom g h 0 = 0 := by ext; simp [dmom, mom_nil]
theorem dtr_zero : dtr g 0 b = 0 := by ext; simp [dtr]
theorem dmom_zero : dmom g 0 b = 0 := by ext; simp [dmom]

variable {c : Cell}

theorem bright_nil (v : c.β = 0) : bright c = 0 ∧ G c = 0 := by
  have z : bright c = 0 := by
    simpa [bright, v] using! solve_zero c.g
  exact ⟨z, by rw [G, z, mom_nil]⟩

theorem ray_nil (v : c.β = 0) (h : Cell) : dbright c h = 0 ∧ dG c h = 0 := by
  have z : dbright c h = 0 := by
    simpa [dbright, v, (bright_nil v).1, dtr_nil] using! solve_zero c.g
  exact ⟨z, by rw [dG, z, mom_nil, (bright_nil v).1, dmom_nil, add_zero]⟩

theorem ray_zero (c : Cell) : dbright c 0 = 0 ∧ dG c 0 = 0 := by
  have z : dbright c 0 = 0 := by
    rw [dbright, show (0:Cell).g = 0 from rfl, show (0:Cell).β = 0 from rfl, dtr_zero]
    simpa using! solve_zero c.g
  exact ⟨z, by rw [dG, z, mom_nil, show (0:Cell).g = 0 from rfl, dmom_zero, add_zero]⟩

end Zero

/-! ## Pointwise estimates for banked runs

Combine uniform sup stability with a quadratic estimate. See `gas_taylor`
in `BankAPI`.
-/

variable {k : ℋ ℕ} {g : ℋ Met}

open Angular in
theorem Sail.meter (p : Sail n k g) :
    ∃ C : ℝ, Ev (∀ {b δ}, RepGas 4 b → Soft b δ → ∀ x, ‖mom g b x‖ ≤ C*δ) := by
  obtain ⟨K, c, d, r⟩ := p.cap.metric.deck
  have hf : _root_.ContinuousOn (Function.uncurry kernel) (K ×ˢ belt) := fun _ hz =>
    (smoothKernel (d hz.1) (ne_zero hz.2)).continuousAt.continuousWithinAt
  obtain ⟨C, l⟩ := (c.prod compact).exists_bound_of_continuousOn hf
  refine ⟨max C 0 * angle.real Set.univ, r.mono ?_⟩
  intro _ a b δ m h x
  have nn := h.nn
  by_cases hx : x = 0
  · rw [hx, m.mom_zero, _root_.norm_zero]
    positivity
  have e : mom g b x = ∫ y, b x y • kernel (g x) y ∂angle := by
    simp only [mom, Angular.integral_eq, mul_smul]
  rw [e, mul_comm _ δ, ← mul_assoc]
  refine norm_integral_le_of_norm_le_const (ae_belt.mono fun y hy => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hy.1)).trans
    (h.weight m x y (ne_zero hy)))
    ((l (g x, y) ⟨a x hx, hy⟩).trans (le_max_left ..)) (norm_nonneg _) nn

def Quiet (z : Trip) (δ : ℝ) := Soft z.1 δ ∧ ∀ x, ‖z.2 x‖ ≤ δ

theorem Quiet.add {z w : Trip} {δ ε} (p : Quiet z δ) (q : Quiet w ε) : Quiet (z+w) (δ+ε) :=
  ⟨p.1.add q.1, fun x => (norm_add_le ..).trans (add_le_add (p.2 x) (q.2 x))⟩

theorem Quiet.mono {z : Trip} {δ ε} (p : Quiet z δ) (l : δ ≤ ε) : Quiet z ε :=
  ⟨p.1.mono l, fun x => (p.2 x).trans l⟩

def cargo (g : Met) (b : Br) : Trip := (b, mom g b)

theorem Turn.cargo_sub {g : Met} (p : Turn g) {b c} (h : Beam b) (l : Beam c) :
    cargo g b - cargo g c = cargo g (b-c) := by
  unfold cargo
  rw [mom_eq_view p.temp h, mom_eq_view p.temp l, mom_eq_view p.temp (h.sub l),
    show pack (b-c) = pack b - pack c from map_sub loadPack .., map_sub]
  rfl

/-- Approximate transport solution (exact launch data). -/
def Close (c : Cell) (b : Br) (δ : ℝ) :=
  Beam b ∧ initial b = c.β * c.β ∧ Soft (tr c.g b) δ

variable {c h : ℋ Cell}

/-- Uniform sup stability. -/
theorem Lineup.stable (p : Lineup n k c) :
    ∃ C : ℝ, Ev (∀ b δ, Close c b δ → Quiet (cargo c.g b - glow c) (C*δ)) := by
  obtain ⟨A, q⟩ := p.sail.meter
  obtain ⟨K, l⟩ := p.sail.room
  obtain ⟨D, d, t⟩ := Room.decay_uniform p.sail.high K
  refine ⟨max D (A*D), (p.label.and (q.and l)).mono ?_⟩
  rintro _ ⟨x, u, v⟩ b δ ⟨m, i, s⟩
  have f := m.sub x.beam
  have y : Soft (b-bright c) (D*δ) := by
    refine Soft.listen ?_ f ?_ x.slot.wild (t v) d
    · rwa [m.tr_sub x.beam, x.tr_eq, sub_zero]
    · exact sub_eq_zero.mpr (i.trans x.start.symm)
  change Quiet (cargo _ _ - cargo c.g (bright c)) _
  rw [x.slot.turn.cargo_sub m x.beam]
  refine ⟨y.mono (mul_le_mul_of_nonneg_right (le_max_left ..) s.nn),
    fun z => (u f.rep y z).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) s.nn

variable {r : ℋ ℝ}

theorem Reached.quiet (hk : Ev (0 < k)) {z : ℋ Trip} {s : ℝ} (hs : 9 ≤ s)
    (p : Reached true k s z r) : ∃ C : ℝ, Ev (Quiet z (C*r)) := by
  obtain ⟨A, a, g⟩ := packed_eval 4 4 s (by push_cast; linarith)
  obtain ⟨B, b, l⟩ := DSS.ub_eval 4 (Mat 4) (s+0.01) (by push_cast; linarith)
  obtain ⟨M, m, u⟩ := p.beam.uloc hk
  obtain ⟨N, x, v⟩ := p.seen.uloc hk
  refine ⟨max (A*M) (B*N), (p.beam.nn.and (u.and v)).mono ?_⟩
  rintro _ ⟨y, f, h⟩
  dsimp only at f h
  have pos : 0 ≤ max (A*M) (B*N) * r := by positivity
  constructor
  · intro z₁ p hp
    refine (g _ f.has.1 _ (Stow.pack_level f).uniform z₁ p hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) y
  · intro z₁
    by_cases e : z₁ = 0
    · rwa [e, h.atZero, _root_.norm_zero]
    refine (l h.uniform e).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) y

theorem Lineup.perturb (p : Lineup n k c)
    (w : Cost true k n h r) (d : Cv r 0) (s : Ev h.g.Symm) : Lineup n k (c+h) := by
  refine ⟨⟨p.sail.high, p.sail.room.stable p.sail.high ?_ ?_⟩,
    p.seed.add (((w.seed.uloc p.sail.pos).tiny d).big)⟩
  · refine (p.label.and s).mono ?_
    rintro _ ⟨l, b⟩ x
    have a : (c.g x).Symm := by
      by_cases hx : x = 0
      · rw [hx, l.slot.has.1]
        exact fun _ _ => rfl
      exact (l.slot.temp x hx).lorentz.symm
    exact fun i j => congrArg₂ (·+·) (a i j) (b x i j)
  · exact ((w.met.uloc p.sail.pos).tiny d).congr (Ev.all (add_sub_cancel_left ..).symm)

/-- Combine sup stability with the quadratic error estimate. -/
theorem Plump.approx (p : Plump n k c) (w : Cost true k n h r)
    (d : Cv r 0) (s : Ev h.g.Symm) {K : ℋ ℝ} (l : Huge K) :
    Ev (∀ b δ, Close (c+h) b δ →
      Quiet (cargo (c+h : Cell).g b - glow c - ray c h) (K*(δ+r^2))) := by
  have low : (9:ℝ) ≤ n-1 := by linarith only [p.twenty]
  have q := p.perturb w d s
  obtain ⟨A, i⟩ := q.stable
  obtain ⟨B, j⟩ := (p.quadratic q (r := r) (by simpa using w)).quiet p.sail.pos low
  evt [i, j, l A, l B] with i j k₁ k₂
  intro b δ cl
  have y := ((i b δ cl).add j).mono (show _ ≤ K*(δ+r^2) by
    rw [mul_add, sq]
    exact add_le_add (mul_le_mul_of_nonneg_right k₁ cl.2.2.nn)
      (mul_le_mul_of_nonneg_right k₂ (mul_self_nonneg _)))
  rwa [residue, add_sub_cancel_left, ← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route
