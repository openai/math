module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Screen
public import OAI.MathematicalPhysics.NewtonianGravity.One.Seat
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Density
public import OAI.MathematicalPhysics.NewtonianGravity.PassDefs
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Install

/-!
# Seat estimates and processor sections (§J.2)

Interface for encounter-base geometry. At a panel (value of `q.panel`),
all estimates are with panel held fixed. Uniform in a group parameter
in a compact box and all microscopic deviations in the local variables.
Scale for these assertions is `a`, the small power of L set by installation knobs.

Experience of the processor section given by this specification: analytic
placement, exact symplectic density, same density at input and output,
and the normalized densities are tame positive units. See additionally
the digital interface for the maps of actual passage.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Three Filter
open scoped Topology FastNormed FastBox FastVolume

/-!
## Nominal levels (§J)

Use scaled energy and flight-angular momentum as arguments.
In these units the schedule envelope guarantees tiny levels at
*every* encounter.
-/

namespace Problem.Query

variable {P : Problem} (q : P.Query)

def e : ℝ := q.x.E / q.V ^ 2

def ang : Biv P.D.d := (q.V / q.L) • q.x.J

lemma e_mul : q.e * q.V ^ 2 = q.x.E :=
  div_mul_cancel₀ _ (pow_ne_zero _ q.V_pos.ne')

lemma smul_ang : (q.L / q.V) • q.ang = q.x.J := by
  rw [ang, smul_smul, ← inv_div q.V q.L, inv_mul_cancel₀ (div_pos q.V_pos q.L_pos).ne', one_smul]

private lemma joint_bound (hv : q.x.Valid) : |q.x.E| ≤ q.L ^ P.δ ∧ ‖q.x.J‖ ≤ q.L ^ P.δ := by
  have hL : q.x.song.L 0 ≤ q.L := by
    change _ ≤ q.song.L q.i
    rw [Song.L_zero, Song.L_eq]
    exact pow_le_pow_right₀ q.song.one_le_R q.c_le_h
  have h := hv.level.trans (Real.rpow_le_rpow (q.song.L_pos _).le hL P.margin.δpos.le)
  rwa [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at h

lemma e_le' (hv : q.x.Valid) : |q.e| ≤ q.L ^ (-P.δ) := by
  rw [e, abs_div, abs_of_pos (pow_pos q.V_pos _), div_le_iff₀ (pow_pos q.V_pos _),
    Real.rpow_neg q.L_pos.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos q.L_pos _), sq]
  exact mul_le_mul ((q.joint_bound hv).1.trans q.L_rpow_le_V) q.L_rpow_le_V
    (Real.rpow_nonneg q.L_pos.le _) q.V_pos.le

lemma ang_le' (hv : q.x.Valid) : ‖q.ang‖ ≤ q.L ^ (-P.δ) := by
  rw [ang, norm_smul, Real.norm_of_nonneg (div_pos q.V_pos q.L_pos).le, div_mul_eq_mul_div,
    div_le_iff₀ q.L_pos]
  calc
    _ ≤ q.L ^ (1 - P.δ - P.δ) * q.L ^ P.δ :=
      mul_le_mul q.V_le (q.joint_bound hv).2 (norm_nonneg _) (Real.rpow_nonneg q.L_pos.le _)
    _ = _ := by
      rw [← Real.rpow_add q.L_pos, sub_add_cancel, sub_eq_add_neg, Real.rpow_add q.L_pos,
        Real.rpow_one, mul_comm]

lemma e_le (hv : q.x.Valid) : |q.e| ≤ q.w ^ 100 :=
  (q.e_le' hv).trans q.envelope_le_w

lemma ang_le (hv : q.x.Valid) : ‖q.ang‖ ≤ q.w ^ 100 :=
  (q.ang_le' hv).trans q.envelope_le_w

lemma gain_pos : q.gain.Pos := q.song.step_pos _

lemma next_L : q.next.L = q.gain.ratio * q.L := by
  simpa only [dst_edge, src_edge] using! q.song.L_step (edge q.i)

lemma next_V : q.next.V = q.gain.2 * q.V := by
  simpa only [dst_edge, src_edge] using! q.song.V_step (edge q.i)

lemma next_e : q.next.e = q.e / q.gain.2 ^ 2 := by
  rw [e, e, next_V, mul_comm, mul_pow, div_div]
  rfl

private lemma gain_mul (g : Gain) (v L : ℝ) (hg : g.Pos) :
    (g.2 * v) / (g.ratio * L) = g.multiplier * (v / L) := by
  rw [mul_div_mul_comm, Gain.ratio, sq, ← mul_assoc, mul_comm (g.1 * _) g.2, ← div_div,
    div_self hg.2.ne', one_div, mul_inv]
  rfl

lemma next_ang : q.next.ang = q.gain.multiplier • q.ang := by
  rw [ang, ang, next_V, next_L, gain_mul _ _ _ q.gain_pos, smul_smul]
  rfl

end Problem.Query

/-!
## Encounter states and short passages (§J.2)

At the physical scale. We need only very rough control of the positions and
durations during these passages.
-/

section

/-- State-family certificate at fixed energy, for processors and terminal cuts. -/
structure StateOK {D : Dim} (r : Enc D) (m : Mass D.Body) (e : ℝ)
    (f : Spread D D.Z → Phase D.Body D.d) (x : Spread D D.Z) : Prop where
  analyticAt : AnalyticAt ℝ f x
  near : ∀ᶠ y in 𝓝 x,
    f y ∈ ordinary ∧ m.com (f y) = 0 ∧ m.H (f y) = e * r.speed ^ 2 ∧
    m.J (f y) = (r.L / r.speed) • y.1.1
  density :
    Symp.density (Symp.pull (Symp.ofPairing m.pairing) (fderiv ℝ f x)) =
      r.fullFactor * r.rho e x.1.1 x.1.2

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- `v`: speed scale, positive; `work`: upper bound in encounter units. -/
def Stint (m : Mass ι) (v work : ℝ) (fwd : Bool) (x y : Phase ι d) : Prop :=
  ∃ t, (if fwd then 0 ≤ t else t ≤ 0) ∧ |t| ≤ work / v ^ 3 ∧ m.Pass t x y ∧
    ∀ s z, s ∈ Set.uIcc 0 t → m.Pass s x z →
      m.com x = 0 → max ‖z.1 - x.1‖ ‖z.1 - y.1‖ ≤ work / v ^ 2

variable {m : Mass ι} {v a b : ℝ} {fwd : Bool} {x y : Phase ι d}

lemma Stint.pass (h : Stint m v a fwd x y) : ∃ t, m.Pass t x y :=
  let ⟨_, _, _, ht, _⟩ := h
  ⟨_, ht⟩

lemma Stint.mono (h : Stint m v a fwd x y) (hv : 0 < v) (hab : a ≤ b) :
    Stint m v b fwd x y := by
  obtain ⟨t, hf, ht, hp, hs⟩ := h
  exact ⟨t, hf, ht.trans (by gcongr), hp,
    fun s z h₁ h₂ h₃ => (hs s z h₁ h₂ h₃).trans (by gcongr)⟩

end

/-- Undo sign (±1) and convert to physical velocity units. -/
def toPhysical {ι : Type} [Fintype ι] {d : ℕ} (v sign : ℝ) :
    Phase ι d →L[ℝ] Phase ι d :=
  sign • similarity v⁻¹

/-- The yaw request: terminal reference longitude measured from
the processor meridian, which is set via the incoming tip. -/
def Panel.angle {D : Dim} (p : Panel D) (s : Side) : ℝ :=
  (p.tip s).yaw - (p.tip .past).level

namespace Problem.Query

variable {P : Problem} (q : P.Query)

/-- Reference spin, in encounter units. -/
@[no_expose] def spin : ℝ :=
  (P.install q.k q.site).j * (P.t.units P.m q.site q.y 0).action

/-- Processor action unit. -/
@[no_expose] def action (p : Panel P.D) : ℝ → Desk P.D.p P.D.d → ℝ :=
  ((P.install q.k q.site).charts q.n p.setting).S (P.setup q.site).w

@[no_expose] def embed (p : Panel P.D) (side : Bool) (e : ℝ) (b : Desk P.D.p P.D.d) (z : P.D.Z) :
    Phase P.D.Body P.D.d :=
  toPhysical q.V q.sign (((P.install q.k q.site).charts q.n p.setting).emb side
    (P.setup q.site).w e (b,z))

open MeasureTheory

def enc (p : Panel P.D) : Enc P.D where
  L := q.L
  speed := q.V
  y₀ := q.y
  w₀ :=
    let t := p.tip .past
    (2 * Real.sqrt q.spin) • Spinor.yaw t.level (Spinor.meridian t.pole)
  sign := q.sign
  S := q.action p
  embed := q.embed p

lemma factor_enc (p : Panel P.D) : q.factor = (q.enc p).factor := q.factor_eq

def state (side : Bool) (x : Tile P.D) : Phase P.D.Body P.D.d :=
  (q.enc (q.panel x.1.gr.zeta)).state side q.e ((q.ang, x.1), x.2)

def density (c : Seat P.D.p P.D.d) : ℝ :=
  (q.enc (q.panel c.gr.zeta)).density q.e q.ang c

/-- Flux in tile coordinates for actual levels and panel. -/
def flux : Measure (Tile P.D) :=
  volume.withDensity (fun x => ENNReal.ofReal (q.density x.1))

lemma state_of_panel {p : Panel P.D} (side : Bool) {x : Tile P.D}
    (h : q.panel x.1.gr.zeta = p) :
    q.state side x = (q.enc p).state side q.e ((q.ang, x.1), x.2) := by rw [← h]; rfl

lemma density_of_panel {p : Panel P.D} {c : Seat P.D.p P.D.d} (h : q.panel c.gr.zeta = p) :
    q.density c = (q.enc p).density q.e q.ang c := by rw [← h]; rfl

lemma flux_of_panel {p : Panel P.D} {s : Set (Tile P.D)} (hs : MeasurableSet s)
    (h : ∀ x ∈ s, q.panel x.1.gr.zeta = p) :
    q.flux.restrict s = ((q.enc p).flux q.e q.ang).restrict s := by
  rw [flux, Enc.flux, restrict_withDensity hs, restrict_withDensity hs]
  exact withDensity_congr_ae ((ae_restrict_mem hs).mono fun x hx =>
    congrArg _ (q.density_of_panel (h x hx)))

end Problem.Query

/-! ## Seat guarantees -/

namespace Enc

variable {D : Dim} (r : Enc D) (e : ℝ) (a : Biv D.d) (c : Seat D.p D.d)

/-- Pointwise properties at microscopic seat. -/
structure Warm (m : Mass D.Body) : Prop where
  positive : 0 < r.rho e a c
  rep : r.rho e a c / c.gr.weight D.p =
    r.rho (c.gr.resetEnergy e) (c.gr.resetAng a) c.rep
  sectionOk (b : Bool) (z : D.Z) : ‖z‖ ≤ 2 →
    StateOK r m e (r.state b e) ((a, c), z)

end Enc

namespace Problem.Seating

open NC

variable {P : Problem} {α : Type} (l : Filter α) (q : α → P.Query)
  (p : α → Panel P.D) (g : α → Gr P.D.d)

local notation "r" => fun i => Query.enc (q i) (p i)
local notation "A" => fun i => Query.a (q i)
local notation "o" => fun i => Query.o (q i)
local notation "c₀" => fun i => Seat.center P.D.p (g i)

/-- A batch of queries, panels and group centers. -/
structure Batch : Prop where
  query : Tendsto q l P.queries
  panel : ∀ᶠ i in l, p i ∈ Set.range (q i).panel
  box : ∀ᶠ i in l, g i ∈ Gr.box P.D.d

/-- Estimates on a batch. For position, also the discrepancy with the synthetic
straight-flight convention, which omits the internal spin correction. -/
structure TameSeats : Prop where
  spin : InCompact l o (fun i => (q i).spin) (Set.Ioi 0)
  I : ∀ᶠ i in l, (r i).w₀.I = (q i).spin
  w₀ : InCompact l o (fun i => (r i).w₀) {w | w ≠ 0}
  w : Tame 3 l A c₀ (fun i => (r i).w)
  y : Tame 3 l A (fun i => (0, c₀ i)) (fun i => Function.uncurry (r i).y)
  y_err : Tame 3 l A (fun i => (0, c₀ i)) (fun i x =>
    (r i).y x.1 x.2 - makeY (q i).y x.2.xi x.2.gr x.1) (fun i => (q i).L⁻¹)
  rho : Tame 1 l A (fun i => (0, 0, c₀ i)) (fun i x => (r i).rho x.1 x.2.1 x.2.2)
  unit : ModUnit l A (fun i => (r i).rho 0 0 (c₀ i))

variable (e : α → ℝ) (a : α → Biv P.D.d) (c : α → Seat P.D.p P.D.d)

/-- A batch with inputs microscopically near the center. -/
structure Visit : Prop extends Batch l q p g where
  energy : Tiny l A e
  angular : Tiny l A a
  seat : Tiny l A (fun i => c i - c₀ i)

/-- Readings predictable at cheap visits. -/
structure Readings (S : Late P.Outer α) : Prop where
  w : Cheap S (fun i => (r i).w (c i))
  y : Cheap S (fun i => (r i).y (a i) (c i))
  rho : Cheap S (fun i => (r i).rho (e i) (a i) (c i))

end Problem.Seating

namespace Problem

open Seating NC

/-- Interface for the seat estimates of §J.2. -/
structure GoodInput (P : Problem) : Prop where
  tame ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p g⦄ :
    Batch l q p g → TameSeats l q p g
  warm ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p g e a c⦄ :
    Visit l q p g e a c → ∀ᶠ i in l, ((q i).enc (p i)).Warm (e i) (a i) (c i) P.m
  refs ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ ⦃p⦄ :
    Aware S q p → (∀ᶠ i in S.l, p i ∈ Set.range (q i).panel) →
      Cheap S (fun i => (q i).spin) ∧ Cheap S (fun i => ((q i).enc (p i)).w₀)
  cheap ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ ⦃p g e a c⦄ :
    Aware S q p → Visit S.l q p g e a c → Cheap S e → Cheap S a → Cheap S c →
      Readings q p e a c S

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
