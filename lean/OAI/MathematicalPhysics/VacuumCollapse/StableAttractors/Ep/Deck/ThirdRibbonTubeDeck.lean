module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteering
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeScope

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Deck of a ribbon

Working data for constructing a tube, setup of the estimates,
and the seed-based ingredients.

Recall:
* `A` rail: station reference line (ruling) and timing data.
* `D` reed: actual host with plot for variations.
* `σ` seed: mostly functions of shutter label `u`, prescribing how to
  choose a ruling, parametrize it and place screen basis vectors;
  also plotted.
* Tube coordinates `(u,X,t)`; aim for an embedding already filling
  the `X=0` axis by null rays. At fixed `u`, the ray in the actual host
  from launch `σ.label u`, queried at clock `σ.slide ... u t`.

Here:
* Set up scales, margins and costs.
* Lift the seed functions, including slide and transverse term in
  screen adjustment, to three tiers of estimates (`Solid`).
* Slide construction: waist-jet positioning in a shrinking interval
  (`Slide.waist`); monotonicity with lower bound (`tick`).
* Finally, interpolated estimates (`Glide`) so we can pull back raw
  ray estimates with the right costs (`macro_path`, `tail_path`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

open Ribbon Kit Cyl Set Filter Function

open scoped Dominance Price

variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail}

/-! ## Working hypotheses -/

/-- Common bundle of hypotheses without the seed.
`eligible` includes bounds on reference line and host (two cases:
interior and extended). -/
structure Ready (D : Reed n) (A : ℋ Rail) : Prop where
  good : Source.Good cfg rates
  eligible : D.Eligible A
  span : ∃ h : ℋ ℝ, Ev (h ∈ Icc 0.80 0.98) ∧
    ∀ [Cur], A.c.s = ribbonSpan h

/-- Also with suitable plotted seed. -/
structure Ride (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : Prop
    extends Ready D A where
  loaded : D.Loaded A σ

namespace Ready

variable (h : Ready D A)
include h

theorem pilot : Rail.Pilot A := h.eligible.elim (·.1.toPilot) (·.1.toPilot)

theorem valid : D.Valid := h.eligible.elim (·.2.toValid) (·.2.toValid)

theorem goodSpan [Ladder] : GoodSpan K A.c.s D.R := by
  obtain ⟨_, hh, e⟩ := h.span
  simp only [e]
  exact Tariff.span h.good hh h.valid.cap

end Ready

/-! ## Validity as a test for the ribbon solver -/

private theorem env (hv : D.Valid) (A : ℋ Rail) (i : Fin n) :
    K.g.StepEnv (fun t => D.pc (t + A.c.center) i) where
  pos := (hv.step i).pos.mono fun h t => h _
  near h := (hv.step i).near (by simpa only [add_sub_add_right_eq_sub] using h)
  past h := (hv.step i).past (h.mono (fun h => add_le_add_left h _))

theorem test (hv : D.Valid) (hp : Rail.Pilot A) (hg : GoodSpan K A.c.s D.R) :
    (D.test A).Valid where
  good := hg
  hi_lo := by
    evt [hp.order] with ht
    dsimp only [Reed.test]
    price
  hi_d := by
    obtain ⟨b, hb⟩ := hp.hi.exists_cv
    obtain ⟨c, hc⟩ := hg.κ_bound.exists_cv
    change K.Bd 0 (Real.exp (A.c.s.κ * A.c.hi))
    have he : Cv (Real.exp (A.c.s.κ * A.c.hi)) (Real.exp (c * b)) :=
      Cv.post (Tendsto.mul hc hb) Real.continuous_exp.continuousAt
    dominance only [he.dom]
  taper_mag := (Shutter.reg hg).T_mag
  taper_near := Shutter.taper_near hg
  env := env hv A

theorem Ready.test [Ladder] (h : Ready D A) : (D.test A).Valid :=
  Deck.test h.valid h.pilot h.goodSpan

/-! ## Scales -/

variable {t u : ℋ ℝ} {x : ℋ (X 4)}

namespace Ready

variable (h : Ready D A)
include h

theorem r_eq [Cur] : A.c.s.r = shutter := by
  obtain ⟨_, _, e⟩ := h.span
  rw [e]; rfl

theorem R0_eq [Cur] : A.c.s.R0 = R0 := by
  obtain ⟨_, _, e⟩ := h.span
  rw [e]; rfl

theorem κ_eq [Cur] : A.c.s.κ = rates.κ := by
  obtain ⟨_, _, e⟩ := h.span
  rw [e]; rfl

theorem α_eq [Cur] : A.c.s.α = rates.α := by
  obtain ⟨_, _, e⟩ := h.span
  rw [e]; rfl

theorem r_pos : Ev (0 < A.c.s.r) := by
  evt []
  rw [h.r_eq]
  price only [H.pos]

theorem narrow : Fleck A.c.s.r 0 := by
  simpa only [@h.r_eq] using Tariff.narrow

theorem width : Fleck A.c.s.width 0 := by
  simpa only [Span.width, @h.R0_eq] using Tariff.width

theorem width_pos : Ev (0 < A.c.s.width) := by
  evt []
  unfold Span.width
  rw [h.R0_eq]
  price only [H.pos]

theorem κ_bd : ordinary.Dom A.c.s.κ 1 := by
  simp only [@h.κ_eq]
  exact cv_const.dom

theorem cap : Ev (RI ≤ D.R ∧ D.R ≤ RX) := h.valid.cap

variable [Ladder]

theorem R_pos : Ev (0 < D.R) := (h.goodSpan.pos).mono fun hp => by price only [hp]

theorem R_r : Ev (A.c.s.r⁻¹ ^ (10 ^ 10 : ℝ) ≤ D.R) := by
  evt [h.cap] with hp
  rw [h.r_eq]
  price +logs only [H.one_lt, hp]

theorem cost : K.Modt D.R := by
  dominance only [h.cap.mono (fun v => v.2), h.R_pos]

theorem sep : Ev (D.R⁻¹ ^ (0.001 : ℝ) ≤ A.c.s.width ∧
    A.c.s.width ≤ A.c.s.r ^ (10 ^ 10 : ℝ)) := by
  evt [h.cap] with hp
  unfold Span.width
  rw [h.r_eq, h.R0_eq]
  price +logs only [H.one_lt, hp]

end Ready

/-! ## Domains and margins

We can move on the scale of tube width squared on each enlargement:
`On ⊂ Box ⊂ Berth ⊂ Room`, see `box_close`, `berth_close`, `room_close`.
`Reach` allows a time halo.
-/

/-- Enlargement of the working tube (`On`). Embedding estimates on
this or a larger domain so as to estimate the inverse even at boundaries. -/
@[expose] def Box (A : ℋ Rail) (x : ℋ (X 4)) :=
  Ev (x ∈ Rig.box A.c.s A.c.hi)

/-- Extends Box in time through the halo; allows extra label room. -/
structure Berth (A : ℋ Rail) (x : ℋ (X 4)) : Prop where
  label : Ev (|x 0| ≤ 14 * A.c.s.r)
  thin : Ev (‖xx x‖ ≤ 3 * A.c.s.width)
  reach : Rail.Reach A (x 3)

/-- A slightly wider domain for transverse neighbors at the same time. -/
structure Room (A : ℋ Rail) (x : ℋ (X 4)) : Prop where
  label : Ev (|x 0| ≤ 16 * A.c.s.r)
  thin : Ev (‖xx x‖ ≤ 4 * A.c.s.width)
  reach : Rail.Reach A (x 3)

omit [Epoch] in
theorem xx_sub (x y : X 4) : ‖xx x - xx y‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (x - y) (tx i)

omit [Epoch] in
theorem On_box (hx : On A x) : Box A x := by
  evt [hx]
  rcases hx with ⟨⟨h1, h2⟩, h3, h4⟩
  unfold Rig.box
  rw [mem_ofPred_eq]
  price!

omit [Epoch] in
theorem reach_near (ht : Rail.Reach A t) (hu : Fleck u t) : Rail.Reach A u := by
  obtain ⟨v, hv, hv'⟩ := ht
  exact ⟨_, hv, hu.trans hv'⟩

namespace Ready
open scoped VPrice

variable (h : Ready D A)
include h

theorem reach_box (hx : Box A x) : Rail.Reach A (x 3) := by
  let t : ℋ ℝ := min A.c.hi (max A.c.s.lo (x 3))
  refine ⟨t, ?_, h.width.of_le ?_⟩
  · evt [h.pilot.order] with hp
    dsimp only [t]
    price
  · evt [hx]
    rcases hx with ⟨_, _, ht⟩
    dsimp only [t]
    price!

theorem berth (hx : Box A x) : Berth A x where
  label := by evt [hx]; price! only [hx.1]
  thin := by evt [hx]; price! only [hx.2.1]
  reach := h.reach_box hx

theorem on_test (hx : (D.test A).In x) : On A x := by
  rcases hx with ⟨hc, k, ht⟩
  dsimp only [Reed.test] at hc ht
  evt [hc, ht, h.width_pos] with hc ht hp
  exact ⟨hc, ht.1, by price!⟩

theorem on_berth (hx : On A x) : Berth A x := h.berth (On_box hx)

theorem room_label (hx : Room A x) : Fleck (x 0) 0 :=
  Fleck.zero_iff.mpr (by dominance only [hx.label, Fleck.zero_iff.mp h.narrow])

theorem room_xx (hx : Room A x) : Fleck (xx x) 0 :=
  Fleck.zero_iff.mpr (by dominance only [hx.thin, Fleck.zero_iff.mp h.width])

variable [Ladder]

theorem within {E : Type} [NormedAddCommGroup E] {z : ℋ E}
    (hz : K.g.Dom z (A.c.s.width ^ 2)) :
    Ev (‖z‖ ≤ A.c.s.width ∧ ‖z‖ ≤ A.c.s.r) := by
  have hw : Ev (‖z‖ < A.c.s.width) := by
    dominance only [hz, h.width_pos, Fleck.zero_iff.mp h.width]
  evt [hw]
  refine ⟨hw.le, hw.le.trans ?_⟩
  unfold Span.width
  rw [h.R0_eq, h.r_eq]
  price +logs only [H.one_lt]

theorem less : K.g.Dom D.R⁻¹ (A.c.s.width ^ 2) := by
  have hw : Ev (D.R⁻¹ ≤ A.c.s.width ^ 2) := by
    evt [h.cap] with hp
    unfold Span.width
    rw [h.R0_eq]
    price +logs only [H.one_lt, hp]
  dominance only [hw, h.R_pos]

omit [Ladder] in
theorem wisp {E : Type} [NormedAddCommGroup E] {y z : ℋ E}
    (hy : K.g.Dom (y - z) (A.c.s.width ^ 2)) : Fleck y z :=
  Fleck.of_not_lo (by dominance only [hy, Fleck.zero_iff.mp h.width])

variable {y : ℋ (X 4)}

theorem box_close (hx : On A x) (hy : K.g.Dom (y - x) (A.c.s.width ^ 2)) : Box A y := by
  evt [hx, h.within hy] with hx hy
  rcases hx with ⟨⟨h1, h2⟩, h3, h4⟩
  unfold Rig.box
  rw [mem_ofPred_eq]
  vprice! only [h1, h2, h3, h4, hy, xx_sub y x]

theorem berth_close (hx : Box A x) (hy : K.g.Dom (y - x) (A.c.s.width ^ 2)) :
    Berth A y where
  label := by evt [hx, h.within hy] with hx hy; vprice! only [hx.1, hy]
  thin := by evt [hx, h.within hy] with hx hy; vprice! only [hx.2.1, hy, xx_sub y x]
  reach := reach_near (h.reach_box hx) ((h.wisp hy).coord 3)

theorem room_close (hx : Berth A x) (hy : K.g.Dom (y - x) (A.c.s.width ^ 2)) :
    Room A y where
  label := by evt [hx.label, h.within hy] with hx hy; vprice only [hx, hy]
  thin := by evt [hx.thin, h.within hy] with hx hy; vprice only [hx, hy, xx_sub y x]
  reach := reach_near hx.reach ((h.wisp hy).coord 3)

end Ready

omit [Epoch] in
theorem Berth.room (hx : Berth A x) : Room A x where
  label := by evt [hx.label] with h; price
  thin := by evt [hx.thin] with h; price
  reach := hx.reach

/-! ## Clock and depth bounds -/

namespace Ready

variable (h : Ready D A)
include h

omit h [Epoch] in
theorem upper (ht : Rail.Reach A t) : Ev (t ≤ A.c.hi + 1) := by
  obtain ⟨u, hu, hu'⟩ := ht
  evt [hu, hu'.ev (show (0 : ℝ) < 1 by price)] with hu he
  price

theorem time (ht : Rail.Reach A t) : K.g.Dom t 1 := by
  obtain ⟨u, hu, hu'⟩ := ht
  have : Ev (|u| ≤ |A.c.hi| + |A.c.s.lo|) := by evt [hu]; price
  dominance only [this, hu'.not_lo, h.pilot.lo, h.pilot.hi]

theorem bounded (ht : Rail.Reach A t) (he : Ev (A.mast ≤ t)) : ordinary.Dom t 1 := by
  have : Ev (|t| ≤ |A.c.hi| + 1 + |A.mast|) := by
    evt [he, upper ht] with he hu
    price
  dominance only [this, h.pilot.hi, h.pilot.mast]

theorem ratio (hu : ordinary.Dom (u - t) 1) : ordinary.Dom (A.c.s.d u) (A.c.s.d t) := by
  obtain ⟨_, hcv⟩ :=
    (show ordinary.Dom (A.c.s.κ * (u - t)) 1 by dominance only [hu, h.κ_bd]).exists_cv
  have hh := (hcv.post Real.continuous_exp.continuousAt).dom
  dominance only [hh, Frost.ratio_eq (A := A) (u := u) (t := t)]

omit [Epoch] h in
theorem d_pos (A : ℋ Rail) (t : ℋ ℝ) : Ev (0 < A.c.s.d t) := Ev.all (Real.exp_pos _)

theorem depth_lo (ht : ordinary.Dom t 1) : ordinary.Dom (1 : ℋ ℝ) (A.c.s.d t) := by
  have hb := h.ratio (u := 0) (t := t) (by dominance only [ht])
  simpa only [Span.d, mul_zero, Real.exp_zero] using hb

theorem depth (ht : Rail.Reach A t) : ordinary.Dom (A.c.s.d t) 1 := by
  let s : ℋ ℝ := A.c.hi + 1
  have he : Ev (A.c.s.d t ≤ A.c.s.d s) := by
    evt [upper ht] with hb
    unfold Span.d
    rw [h.κ_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb h.good.pos.le)
  have hb := h.ratio (u := s) (t := 0) (by dsimp only [s]; dominance only [h.pilot.hi])
  have hd : ordinary.Dom (A.c.s.d s) 1 := by
    simpa only [Span.d, mul_zero, Real.exp_zero] using hb
  dominance only [he, hd, d_pos A t]

end Ready

/-! ## Prices of plotted derivatives

Internal embedding estimates will use progressively looser (higher cost)
pricing. Crossing a price break (`gap`) can buy powers of `R`,
since even a small change of exponent makes a big difference!

Representative reserve exponents:
* `eye` (raw estimates)
* `brush` (seed estimates)
* `pen` (en route to the embedding)
* `rig` (embedding)
-/

/-- Cost of plot derivatives at time `t`, with `salt^e` reserve. -/
@[expose] def Price (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (e : ℝ) : ℋ (X n) :=
  (salt ^ e) • D.pc (t + A.c.center)

@[expose] section

def eye : ℝ := 0.0001
def brush : ℝ := 0.000005
def pen : ℝ := 0.000001
def rig : ℝ := 0.0000001

abbrev spend (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) : ℋ (X n) := D.pc (t + A.c.center)

end

variable {e e' : ℝ}

theorem weaker (he : e' ≤ e) (ht : Weaker (spend D A t) (spend D A u)) :
    Weaker (Price D A t e) (Price D A u e') := by
  have hb : K.g.Dom (salt ^ e) (salt ^ e') := by
    dominance only [he, Tariff.salt_pos, Fleck.zero_iff.mp Tariff.small_salt]
  exact fun i => hb.mul_real (ht i)

namespace Ready

variable (h : Ready D A)
include h

theorem cost_near (ht : Fleck t u) : Weaker (spend D A t) (spend D A u) :=
  fun i => (env h.valid A i).near (by dominance only [ht.not_lo])

theorem cost_past (ht : Ev (t ≤ u)) : Weaker (spend D A t) (spend D A u) :=
  fun i => (env h.valid A i).past ht

variable [Ladder]

theorem unit : Ev (1 ≤ D.R) := h.goodSpan.pos.mono fun hp => hp.2.2.2.1.le

theorem gap (he : e' + 10⁻¹ ^ 8 ≤ e) (ht : Weaker (spend D A t) (spend D A u)) :
    Gap D.R (Price D A t e) (Price D A u e') := by
  have hd : K.g.Dom (salt ^ e) (D.R⁻¹ ^ 10000 * salt ^ e') := by
    apply Gauge.Dom.of_le
    evt [h.cap] with hp
    unfold salt
    price +logs only [he, hp, H.one_lt]
  intro i
  simpa only [mul_assoc] using! hd.mul_real (ht i)

end Ready

/-! ## Seed estimates -/

@[expose] section

/-- Scope for estimates on tube variables. High cost `R`,
low cost inverse shutter width, compact through one derivative. -/
def here (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) (e : ℝ := pen) :
    Scope n (X 4) (Fin 4) :=
  ⟨D.p, x, Price D A (x 3) e, (fun _ => D.R), A.c.s.r⁻¹, 120, 1⟩

end

theorem slot_path (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) (e : ℝ) (i : Fin 4) :
    (here D A x e).Path (fun _ y => y i) (fun _ => D.R) A.c.s.r⁻¹ :=
  (here D A x e).path_coord i

namespace Ready

variable [Ladder] (h : Ready D A)
include h

omit [Ladder] in
theorem coin : K.g.Dom (1 : ℋ ℝ) A.c.s.r⁻¹ := by
  dominance only [h.r_pos, Fleck.zero_iff.mp h.narrow]

theorem coupon : K.g.Dom (1 : ℋ ℝ) D.R := by
  dominance only [h.unit]

omit [Ladder] in
theorem slot_slow (i : Fin 4) :
    (here D A x e).Path (fun _ y => y i) (fun _ => D.R) 1 :=
  (slot_path D A x e i).to (fun _ => .refl) h.coin

theorem slot (i : Fin 4) (hb : ordinary.Dom (x i) 1) :
    (here D A x e).Solid (fun _ y => y i) 1 :=
  ((h.slot_slow i).to_glide h.coupon hb).toSolid

theorem xxSolid (hx : Room A x) :
    (here D A x e).Solid (fun _ => xx) 1 :=
  .pi fun i => h.slot (tx i) (show ordinary.Dom (xx x i) 1 from
    ((h.room_xx hx).coord i).bounded .zero)

end Ready

@[expose] def command (D : Reed n) (A : ℋ Rail) (u t : ℋ ℝ) (j : ℕ∞) :
    Scope n ℝ Unit :=
  ⟨D.p, u, Price D A t brush, (fun _ => D.R), A.c.s.r⁻¹, 120, j⟩

variable [Ladder] {σ : ℋ (X n → Seed)}

namespace Ride

variable (h : Ride D A σ)
include h

/-- Seed estimates even including mixed plot derivatives through
the required low orders (`gap_cut`). -/
theorem commands (t : ℋ ℝ) (hu : Ev (|u| ≤ 16 * A.c.s.r)) :
    (command D A u t 1).Solid (fun q => (σ q).arc) 1 ∧
    (command D A u t 0).Solid (fun q => (σ q).lift) 1 := by
  have hp := h.loaded.plotted t u hu
  change K.g.Sym ⊤ (uncurry fun q => (σ q).coords) (D.p, u)
    (Sum.elim (Price D A t 0.00001) (fun _ => D.R)) 1 Mask.simple.left at hp
  have he : Gap D.R (Price D A t 0.00001) (Price D A t brush) :=
    h.gap (by unfold brush; price) (.refl _)
  have hl₀ := h.loaded.base.low u hu
  obtain ⟨hi, hlow⟩ := gap_cut (k := 120) h.unit he (by decide) h.coin
    hp (hl₀.lower (by decide))
  obtain ⟨ha, hl, _⟩ := h.loaded.base.compact u hu
  have hc : ordinary.Sym 0 (σ D.p).lift u 1 1 :=
    (Gauge.Drift.build0 (hl₀.snd.uc.lower bot_le)).sym hl
  exact ⟨⟨hi.fst, hlow.fst, ha⟩, hi.snd, hlow.snd, hc⟩

theorem arc (hx : Room A x) : (here D A x brush).Solid (fun q y => (σ q).arc (y 0)) 1 := by
  exact (slot_path D A x brush 0).next (g := fun q => (σ q).arc)
    (h.commands (x 3) hx.label).1

theorem lift (hx : Room A x) :
    ({here D A x brush with j := 0} : Scope n (X 4) (Fin 4)).Solid
      (fun q y => (σ q).lift (y 0)) 1 := by
  apply (({here D A x brush with j := 0} : Scope n (X 4) (Fin 4)).path_coord 0).next
    (g := fun q => (σ q).lift)
  exact (h.commands (x 3) hx.label).2

end Ride

section first
omit [Epoch] [Ladder]

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_one {f : ℋ (E → F)} {x : ℋ E}
    (hu : UCAt 1 f x)
    (hv : ordinary.Dom (f x) 1)
    (hd : ∀ i, ordinary.Dom (pd i f x) 1) :
    ordinary.Sym 1 f x 1 1 :=
  (Gauge.Drift.build1 hu (fun i => by simpa using hd i)).sym hv

/-- Through one derivative a fast factor is fine if the other
factor is small (even after paying for that derivative). -/
theorem compact_mul {f g : ℋ (E → ℝ)} {x : ℋ E} {b : ℋ ℝ}
    (hf : K.g.Sym 1 f x (fun _ => b) 1) (hv : ordinary.Dom (f x) 1)
    (hg : ordinary.Sym 1 g x 1 1)
    (hs : ¬ K.Lo 0 (b * g x)) :
    ordinary.Sym 1 (fun y => f y * g y) x 1 1 := by
  refine compact_one ?_ (by dominance only [hv, hg.val]) ?_
  · intro n hn
    evt [hf.uc n hn, hg.uc n hn] with hf hg
    exact hf.mul hg
  intro i
  have he : Ev (pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x) := by
    evt [hf.uc.diff le_rfl, hg.uc.diff le_rfl] with hf hg
    exact pd_mul i hf hg
  have hg' : ordinary.Dom (pd i g x) 1 := by simpa using hg.drift.p1 le_rfl i
  dominance only [hs, hv, he, hf.drift.p1 le_rfl i, hg']

end first

namespace Ride
variable (h : Ride D A σ)
include h

/-- Thus although `lift` doesn't have compact first derivatives,
`lift·X` does, by room thinness. -/
theorem extra (hx : Room A x) :
    (here D A x brush).Solid (fun q y => (σ q).lift (y 0) ⬝ᵥ xx y) 1 := by
  suffices h' : ∀ i, (here D A x brush).Solid
      (fun q y => (σ q).lift (y 0) i * xx y i) 1 by
    simp only [dotProduct, Fin.sum_univ_two]
    exact (h' 0).add (h' 1)
  intro i
  have f := (h.lift hx).apply i
  have g := (h.xxSolid (e := brush) hx).apply i
  constructor
  · exact (f.high.mul g.high).mono (by dominance only)
  · exact (f.low.mul g.low).mono (by dominance only)
  · refine compact_mul (f.base.lower (by change 1 ≤ (120 : ℕ∞); decide)) f.val g.compact ?_
    change ¬ K.Lo 0 (A.c.s.r⁻¹ * xx x i)
    have hb : Ev (|xx x i| ≤ 4 * A.c.s.width) := by
      evt [hx.thin] with hx
      exact le_trans (norm_le_pi_norm (xx x) i) hx
    unfold Span.width at hb
    simp only [@h.R0_eq] at hb
    simp only [@h.r_eq]
    dominance only [hb]

end Ride

/-! ## The clock slide

A potentially order-one change in clock speed and a small shift.
Flatten the speed change first, then transition the resulting
small shift on an intermediate scale; this avoids requiring
the shift much smaller than the speed-change interval.
-/

namespace Slide
omit [Epoch] [Ladder]

open Real (smoothTransition)
open Topology

@[expose] def mask (y : ℝ) := smoothTransition (2 - y ^ 2)
@[expose] def quad (y : ℝ) := mask y * (y ^ 2 / 2)

theorem mask_smooth : ContDiff ℝ (⊤ : ℕ∞) mask :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem mask_out (y : ℝ) (hy : 2 ≤ |y|) : mask y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by price)

theorem clip_deriv (y : ℝ) : HasDerivAt Seed.clip (mask y) y :=
  intervalIntegral.integral_hasDerivAt_right (mask_smooth.continuous.intervalIntegrable 0 y)
    mask_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    mask_smooth.continuous.continuousAt

theorem clip_smooth : ContDiff ℝ (⊤ : ℕ∞) Seed.clip := by
  have h : deriv Seed.clip = mask := funext fun y => (clip_deriv y).deriv
  have : ContDiff ℝ ((⊤ : ℕ∞) + (1 : WithTop ℕ∞)) Seed.clip :=
    contDiff_succ_iff_deriv.mpr
      ⟨fun y => (clip_deriv y).differentiableAt, by simp, by rw [h]; exact mask_smooth⟩
  simpa using this

/-- Identity on the unit interval. -/
theorem clip_in {y : ℝ} (hy : |y| ≤ 1) : Seed.clip y = y := by
  change (∫ x in (0 : ℝ)..y, mask x) = _
  rw [intervalIntegral.integral_congr (g := fun _ => 1)]
  · simp
  · intro x hx
    rw [mem_uIcc] at hx
    exact Real.smoothTransition.one_of_one_le (by price only [hy, hx])

def Flat (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∀ y z, (2 ≤ y ∧ 2 ≤ z) ∨ (y ≤ -2 ∧ z ≤ -2) → f y = f z

theorem mask_flat : Flat mask :=
  ⟨mask_smooth, fun y z h => by rw [mask_out y (by price), mask_out z (by price)]⟩

theorem quad_flat : Flat quad :=
  ⟨mask_smooth.mul ((contDiff_id.pow 2).div_const _),
   fun y z h => by
    simp [quad, mask_out y (by price), mask_out z (by price)]⟩

theorem clip_flat : Flat Seed.clip := by
  refine ⟨clip_smooth, fun y z h => ?_⟩
  change (∫ x in (0 : ℝ)..y, mask x) = ∫ x in (0 : ℝ)..z, mask x
  have he : (∫ x in y..z, mask x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro x hx
      rw [mem_uIcc] at hx
      exact mask_out x (by price)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mask_smooth.continuous.intervalIntegrable 0 y)
    (mask_smooth.continuous.intervalIntegrable y z), he, add_zero]

theorem Flat.sym {f : ℝ → ℝ} (hf : Flat f) (x : ℋ ℝ) :
    ordinary.Sym ⊤ f x 1 1 := by
  have : Ev (x ∈ Icc (-2) 2 ∨ 2 < x ∨ x < -2) := by evt []; price
  rw [Ev.or_iff, Ev.or_iff] at this
  rcases this with h|h|h
  · exact (Gauge.Safe.of_compact isCompact_Icc h).sym (fun _ _ => hf.1.contDiffAt)
  · refine (Gauge.Sym.fixed (f 2)).congr ?_
    evt [h]
    filter_upwards [lt_mem_nhds h] with z hz
    exact hf.2 z 2 (.inl ⟨le_of_lt hz, le_rfl⟩)
  · refine (Gauge.Sym.fixed (f (-2))).congr ?_
    evt [h]
    filter_upwards [gt_mem_nhds h] with z hz
    exact hf.2 z (-2) (.inr ⟨le_of_lt hz, le_rfl⟩)

theorem Flat.zoom {f : ℝ → ℝ} (hf : Flat f) (x r : ℋ ℝ) :
    ordinary.Sym ⊤ (fun y => f (y / r)) x (fun _ => r⁻¹) 1 := by
  let L : ℋ (ℝ →L[ℝ] ℝ) := r⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hx : ordinary.Fits ⊤ L x (fun _ => r⁻¹) 1 := by
    apply Gauge.Fits.of_linear
    rintro _ _
    simpa [L] using Gauge.Dom.refl (G := ordinary) (a := r⁻¹)
  have hh := (hf.sym (L x)).comp (f := L) (x := x) hx
  simpa [Function.comp_def, L, div_eq_mul_inv, mul_comm] using! hh

@[expose] section

def fog (r y : ℝ) := mask (y / Real.sqrt r)
def step (r y : ℝ) := r * (fog r y * Seed.clip (y / r))
def bend (r y : ℝ) := r * quad (y / Real.sqrt r)

end

/-- Three adjustments:
* offset times `fog`, a bump at scale `√r`;
* speed change times `step`, linear term clipped at scale `r`, then cut off by `fog`;
* acceleration times `bend`, a quadratic cut off by `fog`. -/
theorem slide_eq (p : Seed) (s : Span) (u t : ℝ) (hr : 0 < s.r) :
    p.slide s u t = t +
      (fog s.r t * p.offset u + (p.a u - 1) * step s.r t + p.b u * bend s.r t) := by
  simp only [Seed.slide, step, bend, fog, quad, mask, div_pow, Real.sq_sqrt hr.le]
  rw [mul_left_comm s.r _ (_ / 2), ← mul_div_assoc s.r, mul_div_cancel₀ _ hr.ne']
  simp only [mul_add]
  ac_rfl

variable {r : ℋ ℝ}

theorem fog_sym (r x : ℋ ℝ) :
    ordinary.Sym ⊤ (fog r) x (fun _ => (Real.sqrt r)⁻¹) 1 :=
  mask_flat.zoom ..

theorem step_sym (hr : Ev (0 < r)) (hs : Fleck r 0) (x : ℋ ℝ) :
    ordinary.Sym ⊤ (step r) x (fun _ => r⁻¹) r := by
  have hc := (fog_sym r x).cost (c' := fun _ => r⁻¹) (fun _ => by
    dominance only [hr, Fleck.zero_iff.mp hs])
  have hb : ordinary.Dom r r := .refl
  simpa only [mul_one] using!
    (Gauge.Sym.const hb).mul (hc.mul (clip_flat.zoom x r))

theorem bend_sym (r x : ℋ ℝ) :
    ordinary.Sym ⊤ (bend r) x (fun _ => (Real.sqrt r)⁻¹) r := by
  have hb : ordinary.Dom r r := .refl
  simpa only [mul_one] using! (Gauge.Sym.const hb).mul (quad_flat.zoom x (Real.sqrt r))

theorem step_hasDeriv {r t : ℝ} (hr : 0 < r)
    (hh : DifferentiableAt ℝ (fog r) t) :
    HasDerivAt (step r)
      (fog r t * mask (t / r) + r * deriv (fog r) t * Seed.clip (t / r)) t := by
  have hc := (clip_deriv (t / r)).comp t ((hasDerivAt_id' t).div_const r)
  refine ((hh.hasDerivAt.mul hc).const_mul r).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [mul_add, mul_left_comm r (fog r t), mul_left_comm r (mask _), mul_div_cancel₀ _ hr.ne']
  rw [mul_one, add_comm, mul_assoc r]

/-- Up to power-small, convex combination of 1 and prescribed speed:
only differentiating the clipped linear term contributes. -/
theorem velocity (W : ℋ Seed) (s : ℋ Span)
    (hr : Ev (0 < s.r)) (hs : Fleck s.r 0)
    (hv : ordinary.Dom (W.offset u) s.r)
    (ha : ordinary.Dom (W.a u) 1)
    (hb : ordinary.Dom (W.b u) 1)
    (t : ℋ ℝ) :
    Fleck (deriv (W.slide s u) t) (1 + (W.a u - 1) * (fog s.r t * mask (t / s.r))) := by
  have hf := fog_sym s.r t
  have hg := bend_sym s.r t
  have he : Ev (deriv (W.slide s u) t - (1 + (W.a u - 1) * (fog s.r t * mask (t / s.r))) =
      deriv (fog s.r) t * W.offset u +
      (W.a u - 1) * (s.r * deriv (fog s.r) t * Seed.clip (t / s.r)) +
      W.b u * deriv (bend s.r) t) := by
    evt [hr, hf.uc.diff le_top, hg.uc.diff le_top] with hr hf hg
    rw [funext (fun t => slide_eq W s u t hr)]
    have hd := (hasDerivAt_id' t).add
      (((hf.hasDerivAt.mul_const (W.offset u)).add
        ((step_hasDeriv hr hf).const_mul (W.a u - 1))).add
        (hg.hasDerivAt.const_mul (W.b u)))
    erw [hd.deriv]
    rw [mul_add]
    abel
  have hf' : ordinary.Dom (deriv (fog s.r) t) (1 * (Real.sqrt s.r)⁻¹) :=
    hf.drift.p1 le_top ()
  have hg' : ordinary.Dom (deriv (bend s.r) t) (s.r * (Real.sqrt s.r)⁻¹) :=
    hg.drift.p1 le_top ()
  apply Fleck.of_not_lo
  have hc := (clip_flat.sym (t / s.r)).val
  dominance only [hr, Fleck.zero_iff.mp hs, he, hf', hg', hc, hv, ha, hb]

theorem convex (r t a : ℝ) :
    min 1 a ≤ 1 + (a - 1) * (fog r t * mask (t / r)) := by
  have h (y : ℝ) : 0 ≤ mask y ∧ mask y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  unfold fog
  have hd : 0 ≤ mask (t / Real.sqrt r) * mask (t / r) ∧
      mask (t / Real.sqrt r) * mask (t / r) ≤ 1 := by
    price only [h (t / Real.sqrt r), h (t / r)]
  price only [hd]

theorem outside (W : Seed) (s : Span) (u t : ℝ)
    (hr : 0 < s.r) (ht : 2 * s.r ≤ t ^ 2) : W.slide s u t = t := by
  have h : Real.smoothTransition (2 - t ^ 2 / s.r) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by price)
  simp [Seed.slide, h]

theorem waist (s : Span) (hr : 0 < s.r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (W : Seed) (u : ℝ),
      W.slide s u t = W.offset u + W.a u * t + W.b u * (t ^ 2 / 2) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hr zero_lt_one)] with t ht W u
  simp only [Seed.slide]
  rw [Real.smoothTransition.one_of_one_le (by price), clip_in (by price)]
  rw [mul_assoc (_ - 1), mul_div_cancel₀ _ hr.ne', one_mul, sub_mul, one_mul]
  abel

end Slide

namespace Ready

variable (h : Ready D A)
include h

/-- For the step and bend terms. Handle compact first derivative directly. -/
theorem small_window {f : ℋ (ℝ → ℝ)}
    (hf : ordinary.Sym ⊤ f (x 3) (fun _ => A.c.s.r⁻¹) A.c.s.r) :
    (here D A x e).Solid (fun _ y => f (y 3)) 1 := by
  have hp := slot_path D A x e 3
  have hr := h.r_pos
  have hs := Fleck.zero_iff.mp h.narrow
  have hc : K.g.Dom A.c.s.r⁻¹ D.R := by
    dominance only [hr, hs, h.R_r]
  have hh : K.g.Sym ⊤ f (x 3) (fun _ => A.c.s.r⁻¹) 1 :=
    hf.of_ordinary.mono (by dominance only [hs])
  have hstd : ordinary.Sym 1 f (x 3) (fun _ => 1) 1 :=
    compact_one (hf.uc.lower le_top) (by dominance only [hs, hf.val])
      fun i => by dominance only [hf.drift.p1 le_top i]
  exact ⟨(hp.high.postSym (hh.cost (fun _ => hc)) :),
    (hp.low.postSym (hh.lower le_top) :), hp.compact.postSym hstd⟩

open Slide

/-- For the offset term. `compact_mul` as for `extra`, but now
using that `fog` is slow enough (`√r`) relative to offset size (`r`). -/
theorem halo_window
    {f : ℋ (X n → X 4 → ℝ)}
    (hf : (here D A x e).Solid f 1)
    (hv : ordinary.Dom (f D.p x) A.c.s.r) :
    (here D A x e).Solid (fun q y => fog A.c.s.r (y 3) * f q y) 1 := by
  have hp := slot_path D A x e 3
  have hw := fog_sym A.c.s.r (x 3)
  have hr := h.r_pos
  have hs := Fleck.zero_iff.mp h.narrow
  constructor
  · have ha := hp.high.postSym (hw.of_ordinary.cost (fun _ => by
      dominance only [hr, hs, h.R_r]))
    exact (ha.mul hf.high).mono (by dominance only)
  · have ha := hp.low.postSym ((hw.of_ordinary.lower le_top).cost (fun _ => by
      dominance only [hr, hs]))
    exact (ha.mul hf.low).mono (by dominance only)
  · have hc : K.g.Fits 1 (fun y : X 4 => y 3) x
        (fun _ => (Real.sqrt A.c.s.r)⁻¹) (fun _ => (Real.sqrt A.c.s.r)⁻¹) := by
      exact Scope.pick_fits .id (Axes.coord (3 : Fin 4)) (fun _ => 3) (fun _ _ => rfl)
    have ha := hc.postSym (hw.of_ordinary.lower le_top)
    exact compact_mul ha hw.val hf.compact (by
      change ¬ K.Lo 0 ((Real.sqrt A.c.s.r)⁻¹ * f D.p x)
      dominance only [hr, hs, hv])

end Ready

section
omit [Epoch] [Ladder]
variable {v w : ℋ ℝ}

/-- Positive margin persists through a blend with 1. -/
theorem blend_lower (hp : Ev (0 < v)) (hv : ordinary.Dom (1 : ℋ ℝ) v)
    (hw : Ev (min 1 v ≤ w)) :
    Ev (0 < w) ∧ ordinary.Dom (1 : ℋ ℝ) w := by
  refine ⟨?_, by dominance only [hp, hv, hw]⟩
  evt [hp, hw]
  exact (lt_min zero_lt_one hp).trans_le hw

theorem nearby_lower (he : Fleck v w)
    (hw : Ev (0 < w) ∧ ordinary.Dom (1 : ℋ ℝ) w) :
    Ev (0 < v) ∧ ordinary.Dom (1 : ℋ ℝ) v := by
  obtain ⟨hp, hw⟩ := hw
  have : Ev (|v - w| < w) := by dominance only [he.not_lo, hp, hw]
  exact ⟨this.mono (fun a => by price), by dominance only [he.not_lo, hw]⟩

end

namespace Ride
variable (h : Ride D A σ)
include h
open Slide

theorem shift (hx : Room A x) :
    (here D A x brush).Solid (fun q y => (σ q).slide A.c.s (y 0) (y 3) - y 3) 1 := by
  have hW := (h.arc hx).snd
  have ho := h.halo_window hW.fst (h.loaded.base.compact _ hx.label).2.2.1
  have h₁ := (hW.snd.fst.sub (.fixed 1)).times
    (h.small_window (step_sym h.r_pos h.narrow _))
  have h₂ := hW.snd.snd.times (h.small_window ((bend_sym A.c.s.r _).cost
    (fun _ => by dominance only [h.r_pos, Fleck.zero_iff.mp h.narrow])))
  refine ((ho.add h₁).add h₂).eq ?_
  evt [h.r_pos] with hr
  intro q y
  simp only [slide_eq _ _ _ _ hr, add_sub_cancel_left, Seed.arc]

omit [Ladder] in
theorem cash (hu : Ev (|u| ≤ 16 * A.c.s.r)) :
    ordinary.Dom ((σ D.p).slide A.c.s u t - t) A.c.s.r := by
  obtain ⟨hx, _, ho, _⟩ := h.loaded.base.compact _ hu
  have ha : ordinary.Dom ((σ D.p).a u) 1 := hx.snd.snd.fst.val
  have hb : ordinary.Dom ((σ D.p).b u) 1 := hx.snd.snd.snd.val
  have hw :=
    (((fog_sym A.c.s.r t).val.mul_real ho).add
      ((ha.sub .refl).mul_real (step_sym h.r_pos h.narrow t).val)).add
      (hb.mul_real (bend_sym A.c.s.r t).val)
  simp only [one_mul] at hw
  refine hw.congr ?_
  evt [h.r_pos] with hr
  rw [slide_eq _ _ _ _ hr, add_sub_cancel_left]

omit [Ladder] in
theorem near (hu : Ev (|u| ≤ 16 * A.c.s.r)) (t : ℋ ℝ) :
    Fleck ((σ D.p).slide A.c.s u t) t := by
  exact Fleck.of_not_lo (by dominance only [h.cash (t := t) hu, Fleck.zero_iff.mp h.narrow])

omit [Ladder] in
/-- Slide speed bounded away from zero. -/
theorem tick (hu : Ev (|u| ≤ 16 * A.c.s.r)) (t : ℋ ℝ) :
    Ev (0 < deriv ((σ D.p).slide A.c.s u) t) ∧
      ordinary.Dom (1 : ℋ ℝ) (deriv ((σ D.p).slide A.c.s u) t) := by
  obtain ⟨hx, _, ho, hp, hm⟩ := h.loaded.base.compact _ hu
  let v : ℋ ℝ := deriv ((σ D.p).slide A.c.s u) t
  let w : ℋ ℝ :=
    1 + ((σ D.p).a u - 1) * (fog A.c.s.r t * mask (t / A.c.s.r))
  have he : Fleck v w :=
    velocity _ _ h.r_pos h.narrow ho hx.snd.snd.fst.val hx.snd.snd.snd.val t
  exact nearby_lower he (blend_lower hp hm (Ev.all (convex ..)))

end Ride

/-! ## Seed paths -/

namespace Ready

variable (h : Ready D A)
include h

theorem fleck_close {E : Type} [NormedAddCommGroup E] {y z : ℋ E} (hy : K.g.Dom (y - z) D.R⁻¹) :
    Fleck y z :=
  h.wisp (hy.trans h.less)

theorem room_of_near (hx : Berth A x) {y : ℋ (X 4)} (hy : K.g.Dom (y - x) D.R⁻¹) :
    Room A y :=
  h.room_close hx (hy.trans h.less)

theorem near_zero {y : ℋ (X 4)} (hy : K.g.Dom (y - x) D.R⁻¹) :
    Weaker (Price D A (y 3) e) (Price D A (x 3) e) :=
  weaker le_rfl (h.cost_near ((h.fleck_close hy).coord 3))

/-- Interpolate on the deck. -/
theorem glide {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℋ ℝ} {f : ℋ (X n → X 4 → F)}
    (he : e' + 10⁻¹ ^ 8 ≤ e)
    (hf : ∀ y : ℋ (X 4), K.g.Dom (y - x) D.R⁻¹ → (here D A y e).Solid f s) :
    (here D A x e').Glide D.R f s := by
  have hg := h.gap he (Weaker.refl (spend D A (x 3)))
  refine ⟨(hf x (by simp only [sub_self]; exact .zero)).weaken (hg.incl h.unit), ?_⟩
  refine gap_glide h.unit h.cost hg (fun y hy => ?_)
  have hh := (hf y hy).weaken (h.near_zero hy)
  exact ⟨hh.high, hh.compact.drift.of_ordinary⟩

theorem pen_glide {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n → X 4 → F)}
    (hx : Berth A x) (hf : ∀ y : ℋ (X 4), Room A y → (here D A y brush).Solid f 1) :
    (here D A x).Glide D.R f 1 :=
  h.glide (e := brush) (by unfold pen brush; price)
    fun y hy => hf y (h.room_of_near hx hy)

theorem xx_glide (hx : Berth A x) : (here D A x).Glide D.R (fun _ => xx) 1 :=
  h.pen_glide hx fun _ => h.xxSolid

end Ready

namespace Ride

variable (h : Ride D A σ)
include h

theorem extra_glide (hx : Berth A x) :
    (here D A x).Glide D.R (fun q y => (σ q).lift (y 0) ⬝ᵥ xx y) 1 :=
  h.pen_glide hx fun _ => h.extra

theorem label_glide (hx : Berth A x) :
    (here D A x).Glide D.R (fun q y => (σ q).label (y 0)) 1 :=
  h.pen_glide hx fun _ hy => (h.arc hy).fst

theorem slide_path (hx : Berth A x) :
    (here D A x).Path (fun q y => (σ q).slide A.c.s (y 0) (y 3)) (fun _ => D.R) 1 := by
  have hg := h.pen_glide hx fun _ => h.shift
  simpa only [sub_add_cancel] using! hg.path.add (h.slot_slow 3)

omit [Ladder] in
theorem freeze (x : ℋ (X 4)) :
    K.g.Drift ⊤ (fun z : X n × X 4 => (σ z.1).y) (D.p, x)
      (Sum.elim (Price D A (x 3) pen) (fun _ => D.R)) A.c.s.ℓ Mask.simple.left := by
  have ha : Weaker (Price D A (x 3) 0.00001) (Price D A (x 3) pen) :=
    weaker (by unfold pen; price) (.refl _)
  exact ((h.loaded.freeze (x 3)).cost ha).extra ..

/-- Though transverse query prices are huge in the high estimates,
this works because transverse position label doesn't depend on `u`
and we gain `ℓ` even for its plot derivatives. -/
theorem label_path (hx : Berth A x) :
    (here D A x).Path (fun q y => (σ q).label (y 0))
      (Sum.elim (X.cons D.R (fun _ => A.c.s.ℓ⁻¹)) (fun _ => D.R)) 1 := by
  have hh := h.label_glide hx
  refine ⟨?_, hh.path.low, hh.path.compact⟩
  apply Gauge.Fits.of_coord
  have room : K.g.Dom (D.R * (1 * D.R⁻¹)) 1 := by dominance only
  rintro (i|i)
  · cases i using Fin.cases with
    | zero => exact ⟨_, hh.glide.coord _, room⟩
    | succ i =>
      refine ⟨A.c.s.ℓ, ?_, ?_⟩
      · exact (h.freeze x).apply i
      · change K.g.Dom (A.c.s.ℓ⁻¹ * A.c.s.ℓ) 1
        dominance only
  · exact ⟨_, hh.glide.coord _, room⟩

theorem macro_path (hx : Berth A x) :
    (here D A x).Path
      (fun q y => ((σ q).slide A.c.s (y 0) (y 3), (σ q).label (y 0)))
      (D.high A (x 3)).finalCap 1 :=
  (h.slide_path hx).pair (h.label_path hx)

theorem tail_path (hx : Berth A x) :
    (here D A x).Path
      (fun q y => (y 3, (σ q).label (y 0))) (D.high A (x 3)).finalCap 1 := by
  exact (h.slot_slow 3).pair (h.label_path hx)

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
