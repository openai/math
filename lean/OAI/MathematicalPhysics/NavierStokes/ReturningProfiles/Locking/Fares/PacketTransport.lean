module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.FaresTheory
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Stencil
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Helm.Swing
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.Fuel
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deck
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac

/-!
# Packet transport bills

Secant version of the regularity estimates of §11 on a journey leg.
The visibility gain for the travel packet solver is used in the
feedback estimates.
-/

open OAI.Analysis.AsymptoticField
open SeparatedParameters Tropical OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Fares

open StableCascade.Asymptotic StableCascade.CascadeTransport StableCascade.Helm StableCascade.PacketTravel
  StableCascade.MemoryGeometry StableCascade.CapsuleExposure StableCascade.ParabolicEvolution Set
open StableCascade.PhysicalCascade (high m)
open scoped Analysis.VectorCalculus.FastVector FastWire

/-! ## A few secant tools -/

/-- Carry a secant bill through endpoints by continuity. -/
lemma extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Leg} {f : ℝ → Fork → E} {P : Sec} {M : ℝ}
    (hc : ∀ b, ContinuousOn (fun s => f s b) l.span)
    (h : ∀ s ∈ Leg.spin l, P.Bill M (f s)) {t} (ht : t ∈ l.span) :
    P.Bill M (f t) := by
  have cl : closure (Leg.spin l) = l.span := closure_Ico l.start_lt_stop.ne
  rw [← cl] at hc ht
  constructor
  · intro p
    exact le_on_closure (fun s hs => (h s hs).diff p)
      ((hc _).sub (hc _)).norm continuousOn_const ht
  · exact le_on_closure (fun s hs => (h s hs).defect)
      (((hc _).sub (hc _)).sub (((hc _).sub (hc _)).const_smul _)).norm continuousOn_const ht

lemma spray_iff {kb kd} {x : Fork → Sheet} {P : Sec} {A M : ℝ} :
    mass kb (x .base) ≤ A ∧ P.Spray kd M x ↔ P.Jets kb kd m A M (fun b => ⇑(x b)) univ := by
  constructor
  · rintro ⟨h₀, h⟩
    exact ⟨(mass_iff ..).mp h₀,
      fun p => (mass_iff (chg p x) kd).mp (h.diff p),
      (Sm.norm_le_iff (bend P.t x)).mp h.defect⟩
  · intro h
    exact ⟨(mass_iff ..).mpr h.base,
      fun p => (mass_iff (chg p x) kd).mpr (h.diff p), (Sm.norm_le_iff (bend P.t x)).mpr h.defect⟩

/-- Recover a low-norm bill on a breeze from all its snapshots.
For the spatial grade of each change one may have stronger
snapshot information. -/
lemma low {q : Sm.Mask} {P : Sec} {k : ℕ} {M : ℝ} {f : Fork → Breeze m q}
    (hk : m ≤ k) (h : ∀ t, P.Spray k M (fun b => f b t)) : P.Bill M f := by
  constructor
  · intro p
    refine (Breeze.norm_le_iff _).mpr fun t => ?_
    rw [chg, Breeze.sub_apply]
    have d := (Sm.norm_atOrder_mono _ hk).trans ((h t).diff p)
    simpa only [Sm.atOrder_self, chg] using d
  · refine (Breeze.norm_le_iff _).mpr fun t => ?_
    simp only [bend, chg, Breeze.sub_apply, Breeze.smul_apply]
    simpa only [bend, chg] using (h t).defect

open StableCascade.FrameRegistration.Raw in
/-- Read a pose chart at scale-independent cost. -/
lemma steering :
    ∃ M : ℝ, ∀ (P : Sec) (a : Fork → FrameRegistration.Sim ℝ), P.Bill 1 a → (∀ b, a b ∈ goodSim) →
      P.Seats 2 M (fun b => (frame (a b)).seat) := by
  obtain ⟨C, _, h⟩ := Sec.smooth_load (s := goodSim)
    (convex_closedBall ..) (isCompact_closedBall ..) (fun _ _ => contDiff_lin.contDiffAt) 1
  exact ⟨max C (‖vec‖ * 1), fun P a ha ha' =>
    ⟨fun b => frame_bounds (ha' b),
      ((h ha ha').bill.weaken (le_max_left ..)).congr (fun b => frame_lin (ha' b)),
      (ha.snd.snd.map vec).weaken (le_max_right ..)⟩⟩

/-! ## Sufficiently large scales -/

section
variable [Scale] [par : Params]

/-- The standing estimates we will call on: steering and throttle. -/
class Book (i : ℕ) : Prop where
  read {P : Sec} {a} : P.Bill 1 a → (∀ b, a b ∈ FrameRegistration.Raw.goodSim) →
    P.Seats 2 (high 900 i) (fun b => (FrameRegistration.Raw.frame (a b)).seat)
  gas (l r) : Pod.Sound r (Root.system i) l → Raw.Fueled.Prices l r i

lemma book [HarmonicTransfer.FarApart] [Raw.ThrottleLaw] : Ev i, Book i := by
  obtain ⟨M, h⟩ := steering
  filter_upwards [Raw.ThrottleLaw.prices, show Ev i, M ≤ high 900 i by growth] with i g c
  exact ⟨fun s t => (h _ _ s t).weaken le_rfl c, g⟩

/-! ## Preparing the PDE charge

Two technical lemmas for paying a shot. `vary`: the tangent and
Taylor remainder estimates, at grade of choice. `sum_tangents`:
combine these for the secant estimate.
-/

abbrev motorMax := high 929.4
abbrev routeMax := high 929.98
abbrev fee := high 929.97

/-- The charge to present for the coefficients on one cell, even for the stronger changes. -/
structure Pressure (P : Sec) (i k : ℕ) (w : Fork → Wire) : Prop where
  low : P.Bill (motorMax i) w
  diff (p) : weight k (chg p w).1 ≤ P.cost p * motorMax i

variable {i : ℕ} {l : Leg}

section
variable [Separated par] [Funded i]

/-- Secant estimates from the three tangents. -/
lemma sum_tangents {k} (m_le : m ≤ k) {P : Sec} (y : Fork → Sheet)
    (cost : ∀ b, mass k (y b) ≤ Fares.fee i)
    (z : Prong → Sheet)
    (h : ∀ p, mass k (z p) ≤ P.cost p * Fares.fee i ∧
      mass k (chg p y - z p) ≤ P.cost p ^ 2 * Fares.fee i)
    (hz : mass m (z .fst - P.t • z .snd) ≤ P.d * Fares.fee i) :
    P.Spray k (routeMax i) y := by
  constructor
  · intro p
    change mass k (chg p y) ≤ _
    rcases le_total (P.cost p) 1 with c | c
    · rw [← sub_add_cancel (chg p y) (z p)]
      exact (mass_add (h p).2 (h p).1).trans (by bank [c, P.cost_pos p])
    · exact (mass_sub (cost _) (cost _)).trans (by bank [c])
  · have rem p := (Sm.norm_atOrder_mono (chg p y - z p) m_le).trans (h p).2
    exact (P.defect_linearize z hz rem).trans (by bank [P.d_pos])

/-- Price a single direction, and the remainder on applying
that direction if landing in good conditions. -/
lemma vary {k} (vouch : Raw.CrossFare k i)
    (x d : Raw.Press l i) (hx : Raw.Cleared l i x.1)
    (rx : Ready k l.start l.stop (Raw.blurWidth i) x.1)
    (mx : mass k x.2.toSm ≤ cargoMax i)
    {b : ℝ}
    (dv : weight k d.1.1 ≤ b * motorMax i)
    (dw : ‖d.1‖ ≤ b * motorMax i)
    (dz : mass k d.2.toSm ≤ b * 1)
    (t) :
    mass k (Raw.delta l i x d t) ≤ b * Fares.fee i ∧
    ∀ y, x + d = y → Raw.Cleared l i y.1 → Ready k l.start l.stop (Raw.blurWidth i) y.1 →
      mass k (Raw.pump l i y t - Raw.pump l i x t - Raw.delta l i x d t)
        ≤ b ^ 2 * Fares.fee i := by
  have hb : 0 ≤ b := (mass_nonneg ..).trans (dz.trans_eq (mul_one _))
  let p := bill k (Raw.blurWidth i) d.1
  have p0 : 0 ≤ p := bill_nonneg _ _ (scalePower_pos ..)
  have pay : p ≤ b * high 929.9 i := by
    have diff : ‖d.1.2‖ ≤ b * motorMax i := (le_max_right ..).trans dw
    unfold p bill ParabolicEvolution.fee
    bank [dv, diff, hb, vouch.fee, overhead_pos k]
  have label_cost :
      firstBill p (mass k x.2.toSm) (mass k d.2.toSm) ≤ b * high 929.96 i := by
    unfold firstBill
    bank [mx, dz, p0, pay, hb]
  have nn : 0 ≤ firstBill p (mass k x.2.toSm) (mass k d.2.toSm) := by
    unfold firstBill; positivity
  constructor
  · refine (weight_at _ (Breeze.incl (Raw.delta l i x d)) t).trans
      ((hx.variation_weight x.2 rx d).trans ?_)
    bank [nn, hb, label_cost, vouch.trim, Trim.factor_pos k]
  · rintro _ rfl hy ry
    exact (weight_at _ (Breeze.incl
      (Raw.pump l i (x + d) - Raw.pump l i x - Raw.delta l i x d)) t).trans <|
      (hx.taylor x.2 d hy rx ry).trans (by
        bank [nn, hb, pay, p0, label_cost, vouch.trim, Trim.factor_pos k])

end

/-!
## The geometry charge

Read the moving cradle from actual shot data and price it.
For the gust insertion this only matters in the half-open
interval; for vorticity outlets we include the endpoint,
extending by continuity.
-/

variable [Width] [Roster] [PacketTravel.Direct] [Reservation] [FrameRegistration.Score] [Gimbal]
variable {P : Sec} {kb kd : ℕ} {A : ℝ} {v : Fork → Voyage l i}

namespace Dry
variable (h : Dry P kb kd A v)
include h

lemma vapor (t) : P.Bill 1 (fun b => (v b).vapor t) :=
  ⟨fun p => (Raw.vapor_norm _ t).trans (h.prep.fst.diff p),
    (Raw.vapor_norm _ t).trans h.prep.fst.defect⟩

variable [Separated par] [Funded i]

lemma width {t} (ht : t ∈ Leg.spin l) : P.Bill 1 (fun b => ((v b).frame t).l) :=
  (h.vapor t).snd.fst.snd.fst.congr (fun b => (h.used b).posed.frame_l ht)

/-- Charge the power multiplier on spin. -/
lemma power (j) {t} (ht : t ∈ Leg.spin l) :
    P.Load (high 900 i) (high 900 i) (fun b => ((v b).dial j t).power) := by
  have rate : P.Load 2 1 (fun b => (v b).rate t) := by
    refine ⟨fun b => ?_, ((h.vapor t).fst.const_add 1).congr
      (fun b => ((h.used b).posed.read ht).rate.symm)⟩
    have u := (h.used b).posed.rate t
    exact (Real.norm_of_nonneg u.pos.le).le.trans u.2
  have w (b) := (h.used b).posed.safe_l ht
  have x := (h.width ht).inv (fun b => (w b).pos) (fun b => (w b).inv_le)
  simp only [fun b => (h.used b).posed.power ht j, div_eq_mul_inv, mul_inv_rev, sq]
  exact (rate.mul (x.mul x)).weaken (by bank) (by bank)

variable [Book i]

lemma swing {t} (ht : t ∈ l.span) :
    P.Seats 2 (high 900 i) (fun b => ((v b).swing t).toSeat) := by
  have step (s) (hs : s ∈ Leg.spin l) : P.Seats 2 (high 900 i) (fun b => ((v b).swing s).toSeat) := by
    simp only [fun b => (h.used b).posed.frame_swing hs]
    exact Book.read (h.vapor s).snd.fst fun b => FrameRegistration.Raw.mem_goodSim.mpr
      ((Voyage.halves (Voyage.halves ((h.used b).posed.tame hs)).2).1.trans (by norm_num))
  exact ⟨fun b => (h.used b).posed.swing_bounds ht,
    extend (fun b => (h.used b).posed.moves.lin.cont) (fun _ hs => (step _ hs).lin) ht,
    extend (fun b => (h.used b).posed.moves.c.cont) (fun _ hs => (step _ hs).c) ht⟩

variable [Charts i]

/-- Price the action of this seat on changes in the leg packets. -/
lemma seat {t} (ht : t ∈ l.span) (j) :
    P.Seats (ticketPrice i) (ticketPrice i) (fun b => (v b).seat t j) :=
  ((Sec.Seats.const (Raw.pod_bounds (Charts.pod j) ht)).trans (h.swing ht)).weaken
    (by bank) (by bank)

/-- The charge for the actual gust correction. Use the full two
extra grades even for the restart, as gust always supplies them. -/
lemma uplift (j t) :
    P.Jets (m+2) (m+1) m (high 910 i)⁻¹ (high 903 i) (fun b => ⇑((v b).addend j t)) univ := by
  simp only [fun b => (h.used b).ready.airborne t j]
  by_cases ht : t ∈ Leg.spin l
  · simp only [indicator_of_mem ht, Voyage.uplift,
      fun b => (h.used b).posed.norm_lin ht, sq]
    have w : P.Load 2 1 (fun b => ((v b).frame t).l) := by
      refine ⟨fun b => ?_, h.width ht⟩
      have q := (h.used b).posed.safe_l ht
      exact (Real.norm_of_nonneg q.pos.le).le.trans q.2
    exact ((h.gust t ht).act_compact ((h.seat (Ico_subset_Icc_self ht) j).turn.smul (w.mul w))
      (by decide) (scalePower_pos ..).le (fun b => h.gust_support b t ht)).weaken (by bank) (by bank)
  · simp only [indicator_of_notMem ht]
    exact Sec.Jets.zero.weaken (by bank) (by bank)

end Dry

/-!
## Single-voyage absolute bounds

First use the **small** prices to pay upper grades on each
voyage individually. For near feedback, by calendar preload.
Keep these warrants ready even when inflating prices.
-/

def height (kb kd : ℕ) : Fork → ℕ
  | .base => kb
  | .tip _ => kd

lemma Dry.ceiling (h : Dry P kb kd A v) (b) : height kb kd b ≤ Raw.high := by
  cases b
  · exact h.kb_hi.trans (by decide)
  · exact h.kd_hi.trans (by decide)

lemma Dry.cap (h : Dry P kb kd A v) : A ≤ cargoMax i :=
  (le_add_of_nonneg_right zero_le_one).trans h.room

structure Pass (P : Sec) (kb kd : ℕ) (A : ℝ) (v : Fork → Voyage l i) : Prop
    extends Dry P kb kd A v where
  cargo_abs (b j) : mass (height kb kd b) ((v b).packet j).toSm ≤ cargoMax i
  light (b) {t} : t ∈ Leg.spin l →
    ∀ j, mass (height kb kd b) ((v b).dial j t).near ≤ (high 900 i)⁻¹
  water : WaterBid P kd v

namespace Pass

variable (h : Pass P kb kd A v)
include h

lemma floor (b) : kd ≤ height kb kd b := by
  cases b
  · exact h.kb_lo
  · exact le_rfl

lemma preload {k} (b j) (hk : k ≤ height kb kd b) :
    Ready k l.start l.stop (Raw.blurWidth i) ((v b).wire j) ∧
    ∀ t, mass k ((v b).path j t) ≤ high 900 i * mass k ((v b).packet j).toSm := by
  have p := ((h.used b).ready.ticket j).preload (hk.trans (h.ceiling b))
    (right_mem_Icc.mpr l.start_lt_stop.le)
    (fun _ ht => (mass_mono _ hk).trans (h.light b ht j))
  exact ⟨p.1, fun t => p.2 t (.inr rfl) _⟩

end Pass

variable [Separated par] [Funded i] [Charts i] [Book i]

lemma Start.pass [Calendar] [Wet] (wet : Snap i) {Q}
    (g : Start Q kb kd A v) (r : Q.Relax 1 P 1)
    {fax : Fork → Mesh.RawFax i} (recv : ∀ b, (v b).Recycled (fax b))
    (w : WaterBid P kd v) :
    Pass P kb kd A v := by
  have paid (b j) : mass (height kb kd b) ((v b).packet j).toSm ≤ cargoMax i := by
    cases b with
    | base => exact (mass_iff ..).mpr ((g.cargo j).base.weaken g.cap)
    | tip p =>
      refine (mass_iff ..).mpr (((g.cargo j).tip g.kb_lo p).weaken ?_)
      exact (add_le_add le_rfl (by bank [g.small p])).trans g.room
  refine
    { g.toDry with
      cargo := g.cargo.relax le_rfl r
      gust := fun t ht => (g.gust t ht).relax le_rfl r
      prep := g.prep.relax r
      cargo_abs := paid
      light := ?_
      water := w }
  intro b t ht
  refine (g.used b).ready.light wet (recv b) (g.ceiling b)
    (fun j => (paid b j).trans (by bank)) ?_ t ht
  intro s _ j
  have u := g.uplift j s
  cases b with
  | base =>
    exact (mass_iff ..).mpr ((u.base.order g.kb_hi).weaken (by bank))
  | tip p =>
    exact (mass_iff ..).mpr (((u.tip (by decide) p).order g.kd_hi).weaken (by bank [g.small p]))

namespace Pass

variable (h : Pass P kb kd A v)
include h

/-!
## The coefficient charge

Through the raw dial, including motion of the cradle and the gust
insertion, pay the actual wires. In the working norm, can use
the chord law for `throttle`. It covers diffusion and also stronger
norms for *dry* drift. Thus to pay stronger norms on the changes
of full drift we can work simply with the wet correction.
-/

lemma dial (j t) :
    P.Spray kd (high 904 i) (fun b => ((v b).dial j t).near) := by
  have jets := (spray_iff (kb := m+2)).mp ⟨le_rfl, h.water.1 j t⟩
  have total := jets.add ((h.uplift j t).order le_rfl h.kd_hi le_rfl)
  exact (spray_iff.mpr (total.weaken le_rfl (by bank))).2

/-- Wet correction on spin. -/
lemma wet (j) {t} (ht : t ∈ Leg.spin l) :
    P.Spray kd (high 905 i) (fun b => ((v b).dial j t).power • ((v b).dial j t).near) :=
  have near := (spray_iff (x := fun b => ((v b).dial j t).near)).mp ⟨h.light .base ht j, h.dial j t⟩
  (spray_iff.mpr (((h.power j ht).smul_jets near h.kb_lo h.kd_lo).weaken le_rfl (by bank))).2

/-- The chord cost for coefficient formation. -/
lemma throttle (j) :
    P.Bill (high 929.33 i)
      (fun b => Raw.throttle l (Voyage.pod j) ((v b).pond j)) := by
  have pond : P.Bill (high 904 i) (fun b => (v b).pond j) :=
    (h.prep.weaken (by bank)).prod
      ((low h.kd_lo (h.dial j)).prod (h.water.2.weaken (by bank)))
  have prices := Book.gas _ _ (Charts.pod j)
  have tips (b) := ((h.used b).ready.ticket j).ready.at_raw
  have ht : P.t ∈ Icc 0 1 := ⟨P.t_pos.le, P.t_le⟩
  exact (pond.chord (scalePower_pos ..).le (sq_nonneg _) tips
    (Raw.Propulsion.at_line (tips _) (tips _) ht)
    (fun a b => ⟨prices.lip a b, prices.chord a b ht⟩)).weaken (by bank)

/-- Even the higher changes. -/
lemma pressure (j) :
    Pressure P i kd (fun b => (v b).wire j) := by
  simp only [fun b => ((h.used b).ready.ticket j).drive]
  let y b := Raw.throttle l (Voyage.pod j) ((v b).pond j)
  have fuel (b) : Raw.Fueled l (Voyage.pod j) ((v b).pond j) (y b) :=
    ((h.used b).ready.ticket j).ready.fuel
  have bill := h.throttle j
  refine ⟨bill.fst.weaken (by bank), fun p => (Breeze.norm_le_iff _).mpr fun t => ?_⟩
  change mass kd (((y (.tip p)).1.1 - (y .base).1.1) t) ≤ _
  rw [Breeze.sub_apply]
  by_cases ht : t ∈ Leg.spin l
  · rw [Rotor.blend (fuel _) ht, Rotor.blend (fuel _) ht, add_sub_add_comm]
    have d : mass kd (((y (.tip p)).2 t).atOrder m - ((y .base).2 t).atOrder m) ≤ _ :=
      ((Sm.norm_atOrder_le ((chg p (fun b => (y b).2)) t) (h.kd_hi.trans (by decide)))).trans
        (((chg p (fun b => (y b).2)).norm_apply_le t).trans (bill.snd.diff p))
    exact (mass_add d ((h.wet j ht).diff p)).trans (by bank [P.cost_pos p])
  · rw [((fuel _).off ht).1, ((fuel _).off ht).1, sub_self, mass_zero]
    bank [P.cost_pos p]

/-!
## The PDE charge

Variation estimates for a packet in a travelling chart, assuming
the charge for the actual coefficients on the fork. No loss
of spatial derivatives: use the price for varying the solution
operator itself, even for diffusion.

Start at the base voyage. For the two tips, charge the tangent
in the direction of change and a quadratic Taylor remainder,
both at the grade of the changes. For the defect, combine those
tangents linearly *before estimating*, dropping back into
the defect grade. All Taylor estimates need good weather
only at the two endpoints used — no convexity.

In place of differentiating twice in a real parameter
(§11 “Packet transport”), this gives exactly the
secant bounds. In place of differentiating a closed system
we have the near and far velocities open. The normalizations
keep the vorticity at packet level; hence a later gain
multiplying by the actual visibility on emissions.
-/

/-- Charge for all the packet paths at their transit grades for
changes and at working grade for the defect. -/
lemma toll (j t) : P.Spray kd (routeMax i) (fun b => (v b).path j t) := by
  have paid := h.pressure j
  let x (b) : Raw.Press l i := ((v b).wire j, (v b).packet j)
  have path (b) : (v b).path j = Raw.pump l i (x b) := rfl
  have tick (b) := (h.used b).ready.ticket j
  have pre (b) := h.preload b j (h.floor b)
  have hx := (tick .base).cleared
  have mx (b) : mass kd ((v b).packet j).toSm ≤ cargoMax i :=
    (mass_mono _ (h.floor b)).trans (h.cargo_abs b j)
  have cargo := h.cargo j
  refine sum_tangents h.kd_lo _ ?_ (fun p => Raw.delta l i (x .base) (chg p x) t) ?_ ?_
  · intro b
    exact ((pre b).2 t).trans (by bank [mx b])
  · intro p
    have allow := (tick .base).allowance (h.kd_hi.trans (by decide))
    have g := vary allow (x .base) (chg p x) hx (pre .base).1 (mx .base)
      (paid.diff p) (paid.low.diff p) ((mass_iff ..).mpr (cargo.diff p)) t
    refine ⟨g.1, ?_⟩
    simp only [chg, path]
    exact g.2 _ (add_sub_cancel ..) (tick _).cleared (pre _).1
  · have dw : ‖(bend P.t x).1‖ ≤ P.d * motorMax i := paid.low.defect
    have allow := (tick .base).allowance (show m ≤ _ by decide)
    have g := vary allow (x .base) (bend P.t x) hx (hx.ready le_rfl)
      ((mass_mono _ h.kd_lo).trans (mx .base))
      ((le_max_left ..).trans dw) dw ((mass_iff ..).mpr cargo.defect) t
    have lin : IsLinearMap ℝ (Raw.delta l i (x .base)) := hx.linear _
    rw [bend, lin.map_sub, lin.map_smul] at g
    exact g.1

/-- Repack in jet form with base cost. -/
lemma paths (j t) :
    P.Jets kb kd m (high 900 i * A) (routeMax i) (fun b => ⇑((v b).path j t)) univ :=
  spray_iff.mp ⟨((h.preload .base j le_rfl).2 t).trans (mul_le_mul_of_nonneg_left
    ((mass_iff ..).mpr (h.cargo j).base) (scalePower_pos ..).le), h.toll j t⟩

/-!
## Emit, on the leg

Return the bill for the movement of these packets, at a small rate;
the visibility gain applies even in pricing the defect on the fork.
Inputs include wall data, with the near-feedback relation used
once already (to establish absolute bounds).
-/

section
variable [Wet] (wet : Snap i)
include wet

/-- Return to this leg as near field. Even at a higher grade
the charge gets the gain. -/
lemma emit_near (j t) : P.Spray kd (Fares.gain i) (fun b => (v b).near j t) := by
  simp only [fun b => (v b).near_eq wet j t]
  constructor
  · intro p
    rw [chg, ← map_sub]
    have mk : kd ≤ 1000011 := h.kd_hi.trans (by decide)
    refine (Voyage.collect wet mk (A := P.cost p * routeMax i) ?_ j).trans
      (by bank [P.cost_pos p])
    intro a
    rw [Pi.sub_apply, Breeze.sub_apply]
    exact (h.toll a t).diff p
  · simp only [bend, chg, ← map_sub, ← map_smul]
    refine (Voyage.collect wet (show m ≤ 1000011 by decide) (A := P.d * routeMax i) ?_ j).trans
      (by bank [P.d_pos])
    intro a
    simp only [Pi.sub_apply, Pi.smul_apply, Breeze.sub_apply, Breeze.smul_apply]
    exact (h.toll a t).defect

open Raw.Water

/-- For broadcast by one crew. -/
lemma cast (k : Group l) :
    P.Bill (high 930 i) (fun b => ((v b).plume k).2) := by
  let x b := ((v b).steam, (v b).tracks k)
  -- Cast uses the full history norm, even outside the leg.
  have hx : P.Bill (routeMax i) x :=
    (h.prep.fst.weaken (by bank)).prod (.pi fun j => low h.kd_lo (h.toll (port k.2 j)))
  let cap := Raw.cutPrice i
  let D (y : Raw.Steam × (Track l k.1).raw i) := Damped l y.1 ∧ ‖y.2‖ ≤ cap
  have tips (b) : D (x b) :=
    ⟨fun _ ht => (h.used b).posed.tame ht,
      (pi_norm_le_iff_of_nonempty _).mpr fun _ =>
        (Breeze.norm_le_iff _).mpr fun t => (h.used b).ready.path_bound _ t⟩
  have ht : P.t ∈ Icc 0 1 := ⟨P.t_pos.le, P.t_le⟩
  have center : D (P.mid x) := by
    constructor
    · intro t hm
      have mem (b) : Raw.vapor (x b).1 t ∈ Metric.closedBall calm (1/4) :=
        (dist_eq_norm ..).le.trans ((tips b).1 t hm)
      exact (dist_eq_norm ..).ge.trans ((convex_closedBall calm _).add_smul_sub_mem
        (mem .base) (mem (.tip .snd)) ht)
    · have mem (b) := mem_closedBall_zero_iff.mpr (tips b).2
      exact mem_closedBall_zero_iff.mp ((convex_closedBall 0 _).add_smul_sub_mem
        (mem .base) (mem (.tip .snd)) ht)
  have fee : 0 ≤ Raw.wetFee i * cap := by bank
  refine (hx.chord fee fee tips center (F := Raw.Take i)
    (f := fun y => Wet.rawCast l k.1 i y.1 y.2) ?_).weaken (by bank)
  intro a b ha hb
  have ⟨s, d⟩ := max_le_iff.mp (le_refl ‖b - a‖)
  have c := (wet l k.1).cast_chord ha.1 hb.1 s (by bank) ha.2 d ht
  exact ⟨c.lip, c.defect⟩

/-- To other chambers. -/
lemma emit_remote : P.Bill (Fares.gain i) (fun b => (v b).spray.2) := by
  let out : RawPlume l i →ₗ[ℝ] Raw.Take i := LinearMap.snd ..
  change P.Bill _ (fun b => out _)
  simp only [Voyage.spray, map_sum, map_smul]
  refine (Sec.Bill.sum (A := fun _ => (high 935.5 i)⁻¹) ?_).weaken ?_
  · intro k _
    exact ((cast h wet k).const_smul _).weaken
      (by bank [Voyage.vis_le (i := i) k.1])
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have c : (Fintype.card (Group l) : ℝ) ≤ 8 := Allowance.card_crew_le (rides l)
    bank [c]

end

/-!
## Land, display and close out the bill

Landing multiplies the path by the normalization factor, so loses
no grades. For display in leg coordinates we use the full two
extra grades for the action by a moving cradle, like for the
gust insertion.

With all bills paid, close the step at a fixed leg.
-/

lemma lands : P.Cargo (route l) (CascadeTransport.lands l) kb kd (high 904 i * A)
    (high 930 i) (fun b => (v b).lands) := by
  have normalize : P.Load (high 900 i) 1 (fun b => (v b).gain) := by
    refine ⟨fun b => ?_, h.prep.snd.snd.fst⟩
    have u := (h.used b).posed.m
    rw [(h.used b).posed.gain_eq]
    split
    · bank [u.pos, u.inv_le]
    · bank
  intro j
  simp only [Voyage.lands_port]
  have nn := (h.cargo j).base.nonneg univ_nonempty
  exact (normalize.smul_jets (h.paths j l.stop) h.kb_lo h.kd_lo).weaken
    (by bank [nn]) (by bank [nn, h.cap])

lemma display [Widths i] (hb : kb = m+2) (hd : kd = m+1) (t) (ht : t ∈ l.span) :
    P.Jets (m+2) (m+1) m 1 (Fares.gain i) (fun b => (v b).q t) univ := by
  subst kb kd
  let cost (_ : Port l i) := (high 935.5 i)⁻¹
  have s : ∑ j, cost j ≤ Fares.gain i := by
    simp only [cost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    bank [Widths.card (i := i) l]
  refine (Sec.Jets.sum ?_).weaken (s.trans (by bank)) s
  intro j _
  have pay := mul_le_mul_of_nonneg_left h.cap (show 0 ≤ high 900 i from (scalePower_pos ..).le)
  have p := (h.paths j t).weaken pay le_rfl
  have supp (b) (x) (hx : (v b).path j t x ≠ 0) : ‖x‖ ≤ high 900 i :=
    (mem_closedBall_zero_iff.mp (((v b).path j).support_subset t hx)).trans
      (Raw.radius_width.trans (by bank))
  exact ((p.act_compact (h.seat ht j).push (by decide) (scalePower_pos ..).le supp).const_smul _).weaken
    (by unfold cost; bank [Voyage.ratio_le j])
    (by unfold cost; bank [Voyage.ratio_le j])

end Pass

variable [Widths i] [Wet]

lemma resources (wet : Snap i) : Resources i := by
  intro _ l Q P kb kd A v fax g rise recv w
  have h := g.pass wet rise recv w
  have r := h.emit_remote wet
  exact ⟨h.lands, h.emit_near wet, r.fst, r.snd, h.display⟩

end

public theorem close :
    WStep (HarmonicTransfer.FarApart Count Roster.Sound PodLaw DirectOk Secure FrameRegistration.Score Gimbal Wet.SnapLaw
      Raw.ThrottleLaw) (: Versatile) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  filter_upwards [eventually_funded, widths, charts, Wet.SnapLaw.good, book] with i _ _ _ w _
  exact resources w

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Fares
