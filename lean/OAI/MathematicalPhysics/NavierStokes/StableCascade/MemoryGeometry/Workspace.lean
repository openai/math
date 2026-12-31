module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Mount
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Solver
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Winches

/-!
# Studio workspaces

The generic tools: gauges, rows and frames.
Then yards and specific positions. A commission combines
the layouts, the leases and the quotas.
Given such a commission for a studio, obtain rows (e.g.,
for the spent sign crew arriving on Side), and script availability for
each of minus, main, and spectator use.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField
open ResponseSwitch (Phase)
open LocalizedVorticity Book PacketExpression
open Set Metric
open scoped FastVector

/-!
## Lots, boards and charts

General kit interface. A patch around an origin, together with a
cleared work region for that radius, gives bank status, certificates
for the terminal grids, and layout checks on the boards. No solver
composition here.
-/

section

open SDK

variable {X : Type} {c : Caps} {l : Reel} {E : ℝ} {z : R3} {R : ℝ} {A : Set R3}

/-- Local work radius and global seat. -/
structure Lot (c : Caps) (l : Reel) (z : R3) (R : ℝ) (A : Set R3) : Prop where
  fits : l.Fits c z R
  edge : closedBall z (l.seat R) ⊆ A
  gap : R + 1 ≤ l.seat R

/-- Common power facts and licenses for one cell scale. -/
structure Gauge (c : Caps) (l : Reel) (E : ℝ) : Prop where
  grants : License c l
  funds : c.Funds
  allows : c.Allows E
  refinement : ∃ m, (c.cell E).Refinement m

abbrev pitchGrid (p : Cell) : Grid := ⟨p.pitch, p.h * p.P⟩

abbrev localize (z : R3) (x : X → R3) := fun i => x i - z

theorem globalize (z : R3) (x : X → R3) :
    (fun i => z + localize z x i) = x := funext fun _ => add_sub_cancel _ _

variable {x : X → R3} {lane : X → ℕ}

theorem Patched.book {p : Cell} {F : Bundle X} (h : Patched (pitchGrid p) z F lane x) :
    ∃ s : X → Place, Function.Injective s ∧ F.Rects s ∧ (∀ i, (s i).lane = lane i) ∧
      localize z x = point p ∘ s := by
  obtain ⟨a, rect, atSite⟩ := h.layout
  let s i : Place := ⟨lane i, a i⟩
  have he i : x i = z + point p (s i) := atSite i
  refine ⟨s, ?_, rect, fun _ => rfl, funext fun i => sub_eq_iff_eq_add'.mpr (he i)⟩
  intro i j hij
  exact h.inj (congrArg Place.lane hij) (by rw [he, he, hij])

namespace Lot

theorem envelope [c.Funds] (h : Lot c l z R A) : ‖z‖ + R ≤ c.L / 8 :=
  (add_le_add le_rfl ((le_add_of_nonneg_right zero_le_one).trans h.gap)).trans
    (h.fits.2.le.trans (Caps.Funds.toCore (c := c)).outer.2)

theorem le [c.Funds] (h : Lot c l z R A) : R ≤ c.L :=
  ((le_add_of_nonneg_left (norm_nonneg z)).trans h.envelope).trans
    (div_le_self (by have := (Caps.Funds.toCore (c := c)).space.1; linarith) (by norm_num))

theorem pay (h : Lot c l z R A) {a b D} (p : Terminal.Paid c l z R a b D) :
    Paid c A a b D := Paid.seat p h.edge

end Lot

abbrev Rate (c : Caps) (f : ℝ) := f ∈ Icc (c.Q ^ (-2 : ℝ)) c.V

abbrev Radius (c : Caps) (r : ℝ) := r ∈ Icc 1 (c.N ^ (0.9 : ℝ))

open scoped Finance in
theorem rate_of_amp [c.Funds] (he : c.Allows E) {a : ℝ}
    (ha : a ∈ Icc c.Q⁻¹ c.V) : Rate c (a * (c.cell E).unit) := by
  unfold Cell.unit Cell.a
  constructor <;> finance [he, ha.1, ha.2]

open scoped Finance in
theorem rate_fee [c.Funds] (he : c.Allows E) : Rate c (c.fee E) :=
  rate_of_amp he ⟨le_rfl, by finance⟩

/-- Layout checks for a board within its assigned region. -/
structure Solid (c : Caps) (A : Set R3) (B : Board X) : Prop where
  ok : B.OK c
  apart : B.Apart
  within : B.Within A

section
variable [Fintype X]

/-- Positions within a leased lot with terminal-compatible lane assignments. -/
structure Rows (c : Caps) (l : Reel) (E : ℝ) (z : R3) (R : ℝ) (A : Set R3)
    (x : X → R3) (lane : X → ℕ) : Prop extends Gauge c l E, Lot c l z R A where
  layout : ∃ s, Terminal.Grid (c.cell E) R (localize z x) s ∧ ∀ i, (s i).lane = lane i

namespace Rows

open scoped Finance

theorem of_patch {F : Bundle X} (g : Gauge c l E) (k : Lot c l z R A)
    (h : Patched (pitchGrid (c.cell E)) z F lane x)
    (bound : ∀ i, dist (x i) z ≤ R) :
    Rows c l E z R A x lane := by
  obtain ⟨s, inj, _, lane_eq, he⟩ := h.book
  have := g.funds
  refine ⟨g, k, s, ⟨?_, g.refinement, he, ?_⟩, lane_eq⟩
  · rw [he]
    obtain ⟨_, hr⟩ := g.refinement
    refine Book.bank g.allows k.le hr inj ?_ fun i => ?_
    · intro i
      rw [lane_eq]
      exact (show (lane i : ℝ) ≤ 4 by exact_mod_cast h.small i).trans (by finance [])
    · rw [← show localize z x i = point (c.cell E) (s i) from congrFun he i]
      exact bound i
  · intro i
    rw [lane_eq]
    exact (h.small i).trans (by decide)

variable (h : Rows c l E z R A x lane)
include h

theorem bank : Bank (c.cell E) R (localize z x) :=
  let ⟨_, p, _⟩ := h.layout
  p.bank

theorem dist_le (i) : dist (x i) z ≤ R := h.bank.inside i

theorem center (i) : ‖x i‖ ≤ c.L / 8 :=
  haveI := h.funds
  (norm_le_insert' _ _).trans ((add_le_add le_rfl (h.bank.inside i)).trans h.envelope)

theorem station : Bridge.Station c l E x A := ⟨z, R, h.fits, h.edge, h.bank⟩

theorem solid {f r} (hf : Rate c f) (hr : Radius c r) :
    Solid c A ((c.cell E).board x f r) := by
  have := h.funds
  have within (i) : ‖z + localize z x i‖ ≤ c.L / 8 := by
    simpa [localize] using h.center i
  have hb := Book.board h.allows h.bank.seated within hf hr
  rw [globalize] at hb
  refine ⟨hb.1, hb.2, fun i => ?_⟩
  apply subset_trans (closedBall_subset_closedBall' _) h.edge
  rw [add_comm]
  have small : r * (c.cell E).h ≤ 1 := by finance [h.allows, hr.2]
  exact (add_le_add (h.dist_le i) small).trans h.gap

theorem classic {r} (hr : Radius c r) : Solid c A (Terminal.stock c E x r) :=
  haveI := h.funds
  h.solid (rate_fee h.allows) hr

theorem cut : Solid c A (c.cut E x) :=
  haveI := h.funds
  h.classic (by unfold Cell.regRad; constructor <;> finance [])

end Rows

end

/-! ### Script frames -/

/-- A DSL bench funding page quota `D`. -/
def Chartered (c : Caps) (E : ℝ) (n : ℕ) (D : ℝ)
    (A : Set R3) (z : R3) (w : ℕ) : Prop :=
  Bench c E A z w n ∧ D ≤ pages w

def corner (z : R3) (r : ℝ) := z - diag3 (4 * r)

abbrev aperture (l : Reel) (r : ℝ) := 8 * r * (10 ^ 6 * l.m ^ 10)

/-- Ability to house patched scripts at the same corner and bit width. -/
structure Frame (c : Caps) (E : ℝ) (n : ℕ) (D : ℝ) (A : Set R3) (z : R3) (r : ℝ)
    (w : ℕ) : Prop where
  charter : Chartered c E n D A (corner z r) w
  houses {X : Type} {x : X → R3} {F : Bundle X} {lane} :
    Patched (pitchGrid (c.cell E)) z F lane x →
    (∀ i, dist (x i) z ≤ r) →
      Placed c E (corner z r) w n F x

namespace Frame

variable {r D : ℝ} {n w : ℕ}

/-- Estimate for corner indexing in one coordinate. -/
private theorem fits_one {g u v b : ℝ} {a : ℤ}
    (hg : 0 < g) (hr : 1 ≤ r) (hd : dist u v ≤ r) (hb : |b| ≤ 1)
    (he : u - (v - 4 * r) = g * a + b) (hw : 8 * r = g * 2 ^ w) :
    0 ≤ a ∧ a < 2 ^ w := by
  rw [Real.dist_eq, abs_le] at hd
  rw [abs_le] at hb
  constructor
  · exact_mod_cast (show (0 : ℝ) ≤ a from (mul_nonneg_iff_of_pos_left hg).mp (by linarith))
  · have : (a : ℝ) < 2 ^ w := (mul_lt_mul_iff_right₀ hg).mp (by linarith)
    exact_mod_cast this

open scoped Finance in
private theorem fits [c.Funds] (he : c.Allows E) (hr : 1 ≤ r) (hn : 9 ≤ n)
    (hw : 8 * r = (c.cell E).pitch * 2 ^ w) {u : R3} {s : Place} (hs : s.lane ≤ 4)
    (hd : dist u z ≤ r) (heq : u - corner z r = point (c.cell E) s) :
    s.Fits w n := by
  refine ⟨by omega, fun i => ?_⟩
  have hi := congrArg (fun a : R3 => a i) heq
  dsimp only at hi
  rw [point_apply] at hi
  refine fits_one ?_ hr ((PiLp.dist_apply_le _ _ i).trans hd) ?_ hi hw
  · unfold Cell.pitch; finance [he]
  · have : (s.lane : ℝ) ≤ 4 := by exact_mod_cast hs
    unfold Cell.P; finance [he, this]

private theorem inflate (k : Lot c l z R A)
    (h : Roomy c E (closedBall z (l.seat R)) z w n) :
    Roomy c E A z w n := by
  intro C _ s hi hs
  constructor
  · intro a b step hl hv
    obtain ⟨d, hd, hp⟩ := (h hi hs).solve hl hv
    exact ⟨_, hd, k.pay hp⟩
  · intro a b K _ f t hl hf hr ht
    obtain ⟨d, hd, hp⟩ := (h hi hs).copy hl hf hr ht
    exact ⟨_, hd, k.pay hp⟩

theorem openFrame (g : Gauge c l E) (k : Lot c l (corner z r) (aperture l r) A)
    (hr : 1 ≤ r) (hf : Finer (c.cell E).pitch (4 * r))
    (hp : D ≤ ((c.cell E).pitch⁻¹) ^ 3) (hb : (10 : ℝ) ^ 5 ≤ n) (hm : n ≤ c.M ^ (1e-12 : ℝ)) :
    ∃ w, Frame c E n D A z r w := by
  have := g.funds
  have ha : Aligned (c.cell E).pitch (z - corner z r) := by
    rw [corner, sub_sub_cancel]; exact .diagonal hf
  obtain ⟨w, he⟩ : Finer (c.cell E).pitch (8 * r) := by
    obtain ⟨w, he⟩ := hf
    exact ⟨w + 1, by rw [pow_succ, ← mul_assoc, ← he]; ring⟩
  have hn : 9 ≤ n := by exact_mod_cast le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 5) hb
  have hw : 1 ≤ (c.cell E).pitch * 2 ^ w := by rw [← he]; pay [hr]
  have room : Space c l E (corner z r) (aperture l r) w n :=
    ⟨g.allows, k.fits, g.refinement, hw, by rw [← he], hm⟩
  refine ⟨w, ⟨⟨g.allows, hm, hb, inflate k (g.grants.book.books room)⟩, ?_⟩, ?_⟩
  · rw [pages, mul_comm, pow_mul]
    refine hp.trans ?_
    pay [hw, show (0 : ℝ) < 2 ^ w by positivity]
  · intro X x F lane h hb
    obtain ⟨s, inj, rect, hlane, hx⟩ := (h.recenter ha).book
    have hs i : (s i).lane ≤ 4 := (hlane i).symm ▸ h.small i
    refine ⟨s, ⟨⟨inj, fun i => ?_, fun i => ?_⟩, rect⟩, ?_⟩
    · exact fits g.allows hr hn he (hs i) (hb i) (congrFun hx i)
    · have := hs i; omega
    · exact funext fun i => (sub_eq_iff_eq_add'.mp (congrFun hx i)).symm

end Frame

/-- Sufficient conditions for dyadic refinement in gauges. -/
theorem refinement [c.Funds] (hN : Dyad c.N)
    (hf : Finer ((c.cell E).h * (c.cell E).P ^ 2) (c.cell E).pitch) :
    ∃ m, (c.cell E).Refinement m := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨w, hw⟩ := hN.bits (Caps.Funds.toCore (c := c)).N.1
  exact ⟨m, ⟨2 ^ w, by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hw⟩, hm⟩

end

/-!
## Workspaces

Position wards and smaller working lots with sufficient buffers.
Lot radii here needn't be cube side lengths. A script will typically
work around a specially chosen corner in these workspaces.
-/

/-- Workspace with power-of-margin clearance within a region. -/
structure Yard (c : Caps) (l : Reel) (z : R3) (r : ℝ) (A : Set R3) : Prop where
  large : 1 ≤ r
  margin : 2 ≤ l.m
  edge : ‖z‖ + r * l.m ^ 100 ≤ c.outer
  ball : closedBall z (r * l.m ^ 100) ⊆ A

namespace Yard

variable {c : Caps} {l : Reel} {z : R3} {r : ℝ} {A : Set R3}

theorem lot_at (h : Yard c l z r A) {w : R3} {R : ℝ} (hr : 1 ≤ R)
    (hd : dist w z + l.seat R < r * l.m ^ 100) : Lot c l w R A := by
  refine ⟨⟨hr, ?_⟩, subset_trans (closedBall_subset_closedBall' ?_) h.ball, ?_⟩
  · calc ‖w‖ + l.seat R
        ≤ dist w z + ‖z‖ + l.seat R := add_le_add (norm_triangle w z) le_rfl
      _ < ‖z‖ + r * l.m ^ 100 := by
          rw [add_comm (dist _ _), add_assoc]
          exact add_lt_add_right hd _
      _ ≤ _ := h.edge
  · rw [add_comm]; exact hd.le
  · pay [hr, h.margin]

theorem lot (h : Yard c l z r A) : Lot c l z r A :=
  h.lot_at h.large (by rw [dist_self]; pay [h.large, h.margin])

theorem frameLot (h : Yard c l z r A) : Lot c l (corner z r) (aperture l r) A := by
  have hd : dist (corner z r) z ≤ 3 * (4 * r) := by
    rw [dist_comm, corner, dist_eq_norm, sub_sub_cancel]
    exact norm_diag _ (by pay [h.large])
  exact h.lot_at (by pay [h.large, h.margin]) (by pay [h.large, h.margin, hd])

end Yard

namespace Root

variable (x : Root)

/-- Radius for minus script and dark screening. -/
abbrev scene := 2 * x.W

/-- Radius for the main script and ignition. -/
abbrev floor := 4 * x.c

/-- Radius for individual writing stations (script or daybreak). -/
abbrev pad := 32 * x.B

abbrev led := x.recipient + x.δ 1

abbrev spentCenter := x.donor + x.δ 1

variable [x.Tuned]

theorem led_bound : ‖x.led‖ ≤ 4 * x.spanW 0.80 := by
  weave [norm_triangle x.led x.recipient, x.δ_dist x.recipient 1, x.recipient_norm]

theorem spent_bound : ‖x.spentCenter‖ ≤ 16 * x.spanW 0.80 := by
  weave [norm_triangle x.spentCenter x.donor, x.δ_dist x.donor 1, x.donor_norm]

end Root

namespace Studio

variable {d : Dim} (T : Studio d)

/-- The booking: geometric and computational resources for **both**
chambers (over a single Studio). -/
structure Commission : Prop extends Mounted T where
  grants (r) : License (T.caps r) (T.reel r)
  funds (r) : (T.caps r).Funds
  library (r) : (T.caps r).Library
  console : T.x.ConsoleOK d

variable [T.x.Tuned]

theorem inside : T.Inside where
  seat p := by
    cases p
    · apply closedBall_subset_closedBall'
      rw [dist_zero_right, T.x.recipient_norm]
      weave
    · exact Subset.rfl
  exposure := closedBall_subset_closedBall' (by weave [T.x.δ_dist T.x.recipient 1])
  glass := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right, T.x.stand_norm]
    weave
  easel b := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    weave [T.x.center_le b]

theorem yard_scene : Yard (T.caps .late) (T.reel .late) T.x.recipient T.x.scene (T.seat .late) :=
  ⟨by weave, by weave, by rw [T.x.recipient_norm]; weave,
    closedBall_subset_closedBall (by weave)⟩

theorem yard_floor : Yard (T.caps .early) (T.reel .early) 0 T.x.floor (T.seat .early) :=
  ⟨by weave, by weave, by rw [norm_zero]; weave,
    closedBall_subset_closedBall (by weave)⟩

theorem yard_station (b) :
    Yard (T.caps .early) (T.reel .early) (T.x.center b) T.x.pad (T.x.easel b) :=
  ⟨by weave, by weave, by weave [T.x.center_le b],
    closedBall_subset_closedBall (by weave)⟩

theorem yard_glass : Yard (T.caps .early) (T.reel .early) T.x.stand 1 T.x.glass :=
  ⟨le_rfl, by weave, by rw [T.x.stand_norm]; weave, closedBall_subset_closedBall (by weave)⟩

theorem yard_led : Yard (T.caps .late) (T.reel .late) T.x.led 1 T.x.exposure :=
  ⟨le_rfl, by weave, by weave [T.x.led_bound], closedBall_subset_closedBall (by weave)⟩

theorem yard_spent :
    Yard (T.caps .late) (T.reel .late) T.x.spentCenter 1 (T.caps .late).pay.seat :=
  ⟨le_rfl, by weave, by weave [T.x.spent_bound],
    closedBall_subset_closedBall' (by rw [dist_zero_right]; weave [T.x.spent_bound])⟩

theorem lanes_cap : T.x.lanes ≤ T.x.M ^ (1e-12 : ℝ) := by weave [T.x.lanes_le]

variable [T.x.Grain]

namespace Commission

variable {T} (p : T.Commission)
include p

omit [T.x.Tuned] in
private theorem gauge {r E} (allows : (T.caps r).Allows E)
    (hf : Finer (T.x.h E * (128 * T.x.spacing r) ^ 2) (T.x.g E)) :
    Gauge (T.caps r) (T.reel r) E :=
  haveI := p.funds r
  ⟨p.grants r, p.funds r, allows, refinement (by cases r <;> grain) hf⟩

theorem minus : Gauge (T.caps .late) (T.reel .late) T.x.Em :=
  p.gauge ⟨by weave, by weave⟩ dyad_finer

theorem ingress : Gauge (T.caps .late) (T.reel .late) T.x.Ei :=
  p.gauge ⟨by weave, by weave⟩ dyad_finer

theorem station (b) : Gauge (T.caps .early) (T.reel .early) (T.x.E b) := by
  cases b <;> exact p.gauge ⟨by weave, by weave⟩ dyad_finer

omit [T.x.Grain] in
private theorem frame {r E z u A D} (g : Gauge (T.caps r) (T.reel r) E)
    (y : Yard (T.caps r) (T.reel r) z u A)
    (hf : Finer (T.x.g E) (4 * u)) (hD : D ≤ (T.x.g E)⁻¹ ^ 3) :
    ∃ w, Frame (T.caps r) E T.x.lanes D A z u w :=
  Frame.openFrame g y.frameLot y.large hf hD p.quota.base T.lanes_cap

theorem scene :
    ∃ w, Frame (T.caps .late) T.x.Em T.x.lanes (T.x.D .ord)
      (T.seat .late) T.x.recipient T.x.scene w :=
  p.frame p.minus T.yard_scene dyad_finer (by weave)

theorem floor :
    ∃ w, Frame (T.caps .early) T.x.Eo T.x.lanes (T.x.D .ord)
      (T.seat .early) 0 T.x.floor w :=
  p.frame (p.station .ord) T.yard_floor dyad_finer (by weave)

theorem easel :
    ∃ w, Frame (T.caps .early) T.x.Et T.x.lanes (T.x.D .spec)
      (T.x.easel .spec) (T.x.center .spec) T.x.pad w :=
  p.frame (p.station .spec) (T.yard_station .spec)
    dyad_finer (by weave)

/-! ### Banks -/

section Late
local notation "L" => Rows (T.caps Phase.late) (T.reel Phase.late)

theorem huskRows : L T.x.Em T.x.recipient T.x.scene (T.seat .late) T.husk Manifest.lane :=
  .of_patch p.minus T.yard_scene.lot p.patch p.husk_dist

theorem signRows : L T.x.Em T.x.led 1 T.x.exposure T.sign color :=
  .of_patch p.minus T.yard_led.lot p.stow.sign_patch p.sign_dist

theorem spentRows : L T.x.Ei T.x.spentCenter 1 (T.caps .late).pay.seat T.spent color :=
  .of_patch p.ingress T.yard_spent.lot p.stow.spent_patch p.spent_dist

end Late

section Early
local notation "M" => Rows (T.caps Phase.early) (T.reel Phase.early)

theorem directRows :
    M T.x.Eo 0 T.x.floor (T.seat .early) (T.finish .early) (fun _ => 0) :=
  .of_patch (p.station .ord) T.yard_floor.lot p.direct.patch
    fun i => (p.direct_dist i).trans T.yard_floor.large

theorem ainRows : M T.x.Eo 0 T.x.floor (T.seat .early) (T.ain .early) (fun _ => 0) :=
  .of_patch (p.station .ord) T.yard_floor.lot p.ain_early.patch
    fun _ => (p.direct_dist (.inr _)).trans T.yard_floor.large

theorem grRows : M T.x.Eo T.x.stand 1 T.x.glass T.gr (fun _ => 0) :=
  .of_patch (p.station .ord) T.yard_glass.lot p.stand.patch p.gr_dist

theorem pocketRows :
    M T.x.Eo (T.x.center .spec) T.x.pad (T.x.easel .spec) T.pocket (fun _ => 0) :=
  .of_patch (p.station .ord) (T.yard_station .spec).lot p.pocket_o.patch
    fun i => (p.pocket_dist i).trans (T.yard_station .spec).large

theorem grownRows :
    M T.x.Et (T.x.center .spec) T.x.pad (T.x.easel .spec) T.pocket (fun _ => 0) :=
  .of_patch (p.station .spec) (T.yard_station .spec).lot p.pocket.patch p.pocketRows.dist_le

theorem paintRows (b) :
    M (T.x.E b) (T.x.center b) T.x.pad (T.x.easel b) (T.paint b) color :=
  .of_patch (p.station b) (T.yard_station b).lot (p.paint b) (p.paint_dist b)

end Early

/-! ### Script arrangements -/

/-- At the minus station: cargo ready after assignment;
and full exit placement. -/
theorem minusScript :
    let c := T.caps .late
    let E := T.x.Em
    let n := T.x.lanes
    ∃ z w, Chartered c E n (T.x.D .ord) (T.seat .late) z w ∧
      Placed c E z w n (T.deck.cargo .late) (T.ain .late) ∧
      Placed c E z w n T.deck.husk T.husk := by
  obtain ⟨w, f⟩ := p.scene
  exact ⟨_, w, f.charter, f.houses p.ain_late.patch p.ain_dist,
    f.houses p.patch p.husk_dist⟩

/-- At main: after ingress (cargo), at writing input (hand), and
in writing: the spectator pocket and the ordinary array together. -/
theorem mainScript :
    let c := T.caps .early
    let E := T.x.Eo
    let n := T.x.lanes
    ∃ z w, Chartered c E n (T.x.D .ord) (T.seat .early) z w ∧
      Placed c E z w n (T.deck.cargo .early) (T.ain .early) ∧
      Placed c E z w n T.deck.hand T.hand ∧
      Placed c E z w n
        ((T.deck.pocket .spec).sum (T.deck.paint .ord))
        (Sum.elim T.pocket (T.paint .ord)) := by
  obtain ⟨w, f⟩ := p.floor
  refine ⟨_, w, f.charter, f.houses p.ain_early.patch p.ainRows.dist_le,
    f.houses p.hand.patch (fun i => (p.hand_dist i).trans T.yard_floor.large),
    f.houses (lane := Sum.elim (fun _ => 0) color)
      (.join p.pocket_zero.patch (p.paint .ord) ?_) ?_⟩
  · intro i j he
    change 0 = j.1.val + 1 at he; omega
  · rintro (i | i)
    · change dist (T.pocket i) 0 ≤ _
      refine (dist_triangle _ (T.x.center .spec) _).trans ?_
      rw [dist_zero_right, T.x.spec_norm]
      weave [p.pocket_dist i]
    · exact (p.paint_dist .ord i).trans (by weave [])

/-- For spectator scripts after enlarging the pocket cells. -/
theorem spectatorScript :
    let c := T.caps .early
    let E := T.x.Et
    let n := T.x.lanes
    ∃ z w, Chartered c E n (T.x.D .spec) (T.x.easel .spec) z w ∧
      Placed c E z w n (T.deck.pocket .spec) T.pocket ∧
      Placed c E z w n (T.deck.paint .spec) (T.paint .spec) := by
  obtain ⟨w, f⟩ := p.easel
  exact ⟨_, w, f.charter, f.houses p.pocket.patch p.grownRows.dist_le,
    f.houses (p.paint .spec) (p.paint_dist .spec)⟩

end Commission

end Studio

abbrev Studio.Certified {d : Dim} (T : Studio d) :=
  T.x.Tuned ∧ T.x.Grain ∧ T.Commission

/-- Authorization for studio workspaces. -/
class Commissioned [Scale] [Params] [Width] [Rental] [Roster] [Fleet] : Prop where
  awarded : Ev i, (Studio.current i).Certified

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes
