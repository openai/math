module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.PlateKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Panel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Picard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Response of a calibrated system

For early colors, take the first variation; in physical rows,
subtract the reset acting on the target symbol. Pass sharp
estimates and the discrepancy relation from individual modes
through calibration. In particular the triple cancellation
test senses discrepancy differences.

* `Ready.detect`: triangle argument for nominal columns.
* `red_pane`: slice symbol estimates by variation calculus.
* `red_col`: expand by seats after subtracting reset.
* `sharp`, `triple`: now direct from the one-mode estimates via
  renewal and detection, respectively.

`Ready.response` from `PlateKit` and `Picard`; used by `Broadcast`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped BdRewrite Est EvRW

open Ep (K RefTime PrintDir PrintKit printVar printLine printGain linLowLF)
open ER Packet PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate EstAuto MatrixEst

variable {c : Tint} {p : ℋ (Canvas c)} {z : ℋ Z3}

/-! ## Three seats detect a discrepancy difference

Here `y j` is the radiated physical column, `M j` its leading
polarization (with weight `b j`), and `δ j` the discrepancy.
The calibration to sum zero, together with the prescribed last
weight one, ensures a subpower determinant even for the actual
columns. So if the discrepancy-weighted sum is small, the first
two discrepancies match to the corresponding accuracy. Here we
assume this smallness; in `triple` we get it via first variation.
-/

theorem wedge_bd {e d b : ℝ} {u v : ℋ Pair}
    (hu : K.Bd e u) (hv : K.Bd d v) (cost : e+d ≤ b) :
    K.Bd b (wedge u v) := by
  unfold wedge
  est

namespace Trip
open scoped Dominance

theorem weight [Epoch] {M₀ M₁ M₂ : ℋ Pair} {b₀ b₁ : ℋ ℂ}
    (h : K.Bd (-gain) (b₀ • M₀ + b₁ • M₁ + M₂)) (hM : K.Bd 0 M₁)
    (h₁ : K.Mag 0 (wedge M₁ M₂)) (h₂ : K.Mag 0 (wedge M₀ M₁)) :
    K.Mag 0 b₀ := by
  have he : K.Bd (-gain) (b₀ * wedge M₀ M₁ - wedge M₁ M₂) := by
    refine (wedge_bd h hM (add_zero _).le).congr (Ev.all ?_)
    intro
    simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmag : K.Mag 0 (b₀ * wedge M₀ M₁) := by
    bdrew [he] only [gain_pos]
    exact h₁
  dominance only [h₂, hmag]

variable {y M : ℋ (Fin 3 → Pair)} {b : ℋ (Fin 3 → ℂ)}

/-- Use calibration to recover that the first two weights are units,
then transfer the determinant estimate from leading to actual. -/
theorem det [Epoch]
    (sum : K.Negl (y 0 + y 1 + y 2)) (bd : ∀ j, K.Bd 0 (y j))
    (m : ∀ j, K.Bd 0 (M j)) (last : Ev (b 2 = 1))
    (close : ∀ j, K.Bd (-gain) (y j - b j • M j))
    (w : ∀ i j, i ≠ j → K.Mag 0 (wedge (M i) (M j))) :
    K.Mag 0 (wedge (y 0) (y 1)) := by
  have h := sum (-gain)
  bdrew [close 0, close 1, close 2] only at h
  evrw [last] at h
  simp only [one_smul] at h
  have w₀₁ := w 0 1 (by decide)
  have b₀ := weight h (m _) (w 1 2 (by decide)) w₀₁
  have he : Ev (b 0 • M 0 + b 1 • M 1 = _) := .all (add_comm _ _)
  evrw [he] at h
  have b₁ := weight h (m _) (w 0 2 (by decide)) (w 1 0 (by decide))
  have lead : K.Mag 0 (wedge (b 0 • M 0) (b 1 • M 1)) := by
    have he : Ev (wedge (b 0 • M 0) (b 1 • M 1) = b 0 * b 1 * wedge (M 0) (M 1)) := by
      refine Ev.all ?_
      intro
      simp only [wedge, Pi.smul_apply, smul_eq_mul]
      ring
    evrw [he]
    dominance only [b₀, b₁, w₀₁]
  unfold wedge
  bdrew [close 0, close 1] only [(bd 0).dom, (bd 1).dom, (m 0).dom, (m 1).dom,
    b₀.bd.dom, b₁.bd.dom, gain_pos]
  exact lead

theorem detect_alg (u v w : Pair) (a b c : ℂ) :
    wedge (a • u + b • v + c • w) (u + v) + wedge (u + v + w) (c • w) =
    (a - b) * wedge u v := by
  simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem detect {δ : ℋ (Fin 3 → ℂ)} {d : ℝ}
    (sum : K.Negl (y 0 + y 1 + y 2)) (bd : ∀ j, K.Bd 0 (y j))
    (hdet : K.Mag 0 (wedge (y 0) (y 1)))
    (moderate : K.Modt (δ 2 • y 2))
    (small : K.Bd d (δ 0 • y 0 + δ 1 • y 1 + δ 2 • y 2)) :
    K.Bd d (δ 0 - δ 1) := by
  obtain ⟨a, ha⟩ := moderate
  have tail := wedge_bd (sum (d-a)) ha (sub_add_cancel _ _).le
  have main := wedge_bd small ((bd 0).add (bd 1)) (add_zero _).le
  have h := (main.add tail).congr (.all (detect_alg ..))
  dominance only [h, hdet]

end Trip

variable [Epoch]

section
open scoped Price
variable [Ladder] [Ep.PrismWindow] [PlateKit]

/-- Nominal vectors at the center. -/
def Canvas.notes [Cur] (p : Canvas c) (i : ℤ) (j : Fin 3) : Pair :=
  physical ((p.seat j).piece (scene c) i 0 (p.aim.z, p.aim.ξ))

theorem Ready.detect (hp : Ready p) (trip : Ev (p.aim.trip = true)) (i : ℋ ℤ)
    {δ : ℋ (Fin 3 → ℂ)} {d : ℝ}
    (moderate : K.Modt (δ 2 • p.notes i 2))
    (small : K.Bd d (∑ j ∈ p.aim.slots, δ j • p.notes i j)) :
    K.Bd d (δ 0 - δ 1) := by
  have hk := hp.central
  have hx := plateau p
  have slots : Ev (p.aim.slots = Finset.univ) :=
    trip.mono fun t => by simp [Aim.slots, t]
  have target : Ev (p.target = 0) :=
    trip.mono fun t => by simp [Canvas.target, t]
  have mem (j) : Ev (j ∈ p.aim.slots) := slots.mono fun h => by simp [h]
  have cal := hx.raw_calib hk i 0
  unfold Canvas.raw Canvas.combine at cal
  evrw [slots, target] at cal
  simp only [phys_sum] at cal
  change K.Negl ((∑ j, p.notes i j) - 0) at cal
  evrw [slots] at small
  simp only [Fin.sum_univ_three, sub_zero] at cal small
  let M : ℋ (Fin 3 → Pair) := fun j => (p.seat j).M
  let b : ℋ (Fin 3 → ℂ) := fun j => (p.seat j).payload p.aim.ξ 0 p.aim.z
  have close (j) : K.Bd (-gain) (p.notes i j - b j • M j) :=
    ((hk.mode (mem j) 0).principal i hx.near).mono (by price)
  have hm (j) : K.Bd 0 (M j) := PlateKit.column (hp.seat (mem j))
  have bd (j) : K.Bd 0 (p.notes i j) :=
    .pi fun k => ((hk.mode (mem j) 0).sym .nominal i (hx.near.here hp)).kval.coord (.y k)
  have det := Trip.det (y := p.notes i) (M := M) (b := b) cal bd hm (.all (pad_last ..)) close
    (fun j j' => PlateKit.det hp (mem j) (mem j'))
  exact Trip.detect (y := p.notes i) (δ := δ) cal bd det moderate small

end

/-! ## Variation calculus

Here `Disk` is our domain of goodness with drives off.
Variations of arc-preserving maps on that disk are scaled polars,
in particular linear in powers (tame scalars): see `Incident.PrintVariation`.

Then we go on to show the reduced variation gives a good slice
symbol in its own right (`Pane`: cap estimates and frequency
tunes). This is separate from the sharp estimate, which will
need both stronger hypotheses on the variation and value-level
analysis of how the reset acts on calibrated columns.
-/

open Ep.PrintVariation

theorem quiet {x : ℋ LF} (hx : Disk x) : Low.Good (x, 0) where
  lf := hx
  drive _ _ _ := ⟨.zero, fun _ _ => .zero, fun _ => .zero⟩

omit [Epoch] in
set_option backward.isDefEq.respectTransparency.types false in
theorem row_plot {ι : Type} [Fintype ι] (rows : ι → BIndex)
    {m : PlotKind} {f : ℋ (ℝ → Matrix BIndex (Fin 2) ℂ)} (hf : K.Plot m f) :
    K.Plot m (fun t => (f t).submatrix rows id) := by
  change K.Plot m (fun t j => f t (rows j))
  change K.Plot _ (fun t j => f t j) at hf
  est

set_option backward.isDefEq.respectTransparency.types false in
theorem row_sym {ι : Type} [Fintype ι] (rows : ι → BIndex)
    {a : ℝ} {f : ℋ (Z3 → Matrix BIndex (Fin 2) ℂ)} (hf : K.ASym c.cap a f z) :
    K.ASym c.cap a (fun y => (f y).submatrix rows id) z := by
  change K.ASym _ _ (fun y j => f y (rows j)) z
  change K.ASym _ _ (fun y j => f y j) z at hf
  est

omit [Epoch] in
theorem var_col [Cur] {ι : Type} (u : LF) (f : LF → Matrix ι (Fin 2) ℂ) (r : Fin 2) :
    (printVar u f).col r = printVar u (fun x => (f x).col r) := by
  ext j
  simp only [printVar, Scale.pcoeff, Matrix.col_apply, Matrix.smul_apply, Matrix.sum_apply,
    Pi.smul_apply, Finset.sum_apply]

variable {u u' : ℋ LF}

section
variable [PrintKit]

theorem line_quiet (hu : PrintDir u) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Low.Good (printLine u t, 0) :=
  quiet (PrintKit.line hu ht)

/-- Taking first variation preserves slice symbols, paying ten
for undoing the scaling in `printLine`. -/
theorem var_pane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : PrintDir u) {f : ℋ (LF → Z3 → E)}
    (h : ∀ x : ℋ LF, Disk x → Pane p 60 (f x)) :
    Pane p 70 (fun z => printVar u (fun x => f x z)) where
  sym {z} hz := by
    have hs : K.ASym c.cap 60 (K.pcoeff .arc (fun t => f (printLine u t)) 1) z :=
      K.sym_pcoeff (fun t ht => (h _ (PrintKit.line hu ht.bd)).sym hz) _
    have h' : K.ASym c.cap 70
        (fun y => printGain • K.pcoeff .arc (fun t => f (printLine u t)) 1 y) z := by
      est [PrintKit.gain.bd]
    simpa only [Scale.pcoeff_apply, printVar] using h'
  plot hk _ hx := (Scale.Plot.const_bd PrintKit.gain.bd).smul
    (.pcoeff_right (fun _ ht => (h _ (PrintKit.line hu ht.bd)).plot hk hx) _)

end

/-! ## Notation for the variations -/

/-- First variation on selected rows; `.y` and `.c` give `dPhys` and `dCon`. -/
def Canvas.dv [Cur] (p : Canvas c) {ι : Type} (rows : ι → BIndex)
    (i : ℤ) (u : LF) (z : Z3) : Matrix ι (Fin 2) ℂ :=
  printVar u (fun x => (p.aim.branch (x, 0) i z).submatrix rows id)

/-- Reset applied to target. -/
def Canvas.mark [Cur] (p : Canvas c) (i : ℤ) (u : LF) (z : Z3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p.aim.trip then 0 else wipe c i u z

theorem red_eq [Cur] (p : Canvas c) (i : ℤ) (u : LF) (z : Z3) :
    p.aim.red c i u z = p.aim.dPhys i u z - p.mark i u z := rfl

theorem mark_col [Cur] (p : Canvas c) (i : ℤ) (u : LF) (r : Fin 2) (z : Z3) :
    (p.mark i u z).col r = wipe c i u z *ᵥ p.target.col r := by
  change _ = (wipe c i u z * p.target).col r
  simp only [Canvas.target, Canvas.mark]
  split
  · rw [Matrix.mul_zero]
  · rw [Matrix.mul_one]

/-- Contribution of one seat to a column of `dv`. -/
def Seat.change [Cur] (q : Seat c) {ι : Type} (rows : ι → BIndex)
    (i : ℤ) (u : LF) (r : Fin 2) (z : Z3) : ι → ℂ :=
  printVar u (fun x => q.piece (x, 0) i r z ∘ rows)

/-- Contribution of one seat to a physical column, after subtracting reset. -/
def Seat.error [Cur] (q : Seat c) (i : ℤ) (u : LF) (r : Fin 2) (z : Z3) : Pair :=
  q.red z.2 (q.payload z.2 r) i u z.1

theorem reset_sum [Cur] (p : Canvas c) (i : ℤ) (u : LF) (r : Fin 2) (z : Z3) :
    ∑ j ∈ p.aim.slots, (p.seat j).error i u r z =
    (∑ j ∈ p.aim.slots, (p.seat j).change .y i u r z) -
      play c z.2 (wipe c i u) (fun x => physical (p.raw (scene c) i r (x, z.2))) z.1 := by
  unfold Seat.error Seat.red
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [Canvas.raw, Canvas.combine, phys_sum]
  exact (play_sum _ _ _ _
    (fun j => (p.seat j).y z.2 ((p.seat j).payload z.2 r) i) _).symm

variable [Ladder] [Ep.PrismWindow] [PlateKit] [PrintKit]

/-! ## Coarse variation estimates -/

theorem dv_pane (p : ℋ (Canvas c)) {ι : Type} [Fintype ι] (rows : ι → BIndex)
    (hc : c ≠ .act) (i : ℋ ℤ) (hu : PrintDir u) :
    Pane p 70 (p.dv rows i u) := by
  refine var_pane hu (f := fun x z => (p.aim.branch (x, 0) i z).submatrix rows id) ?_
  intro x hx
  have hb : Pane p 60 (p.aim.branch (x, 0) i) := by
    simpa only [add_zero] using
      (branch_priced p (.general (quiet hx) 0 (by norm_num) (.inr ⟨hc, rfl⟩)) i).pane
  exact ⟨fun hz => row_sym rows (hb.sym hz), fun hk _ hx => row_plot rows (hb.plot hk hx)⟩

theorem red_pane (p : ℋ (Canvas c)) (hc : c ≠ .act) (i : ℋ ℤ) (hu : PrintDir u) :
    Pane p 70 (p.aim.red c i u) := by
  have hd := dv_pane p .y hc i hu
  have hw := ((PlateKit.wipe_law p).pane i hu).mono (show (2 : ℝ) ≤ 70 by norm_num)
  change Pane p 70 (fun z => p.dv .y i u z - p.mark i u z)
  unfold Canvas.mark
  obtain ⟨_ | _, he⟩ := Ev.exists_const p.aim.trip <;> evrw [he]
  · exact ⟨fun hz => (hd.sym hz).sub (hw.sym hz),
      fun hk _ hx => (hd.plot hk hx).sub (hw.plot hk hx)⟩
  · simpa only [↓reduceIte, sub_zero]

/-! ## Linearity and sync

Some identities also hold for the late color.
We will use them to estimate the reduced variation only on early colors.
-/

omit [Epoch] [Ladder] [Ep.PrismWindow] [PlateKit] [PrintKit] in
theorem reduced {E : Type} [NormedAddCommGroup E] {x y z : ℋ E}
    (p : ℋ (Canvas c)) (hx : K.Negl x) (hy : K.Negl y)
    (h : ∀ [Cur], z = x - (if p.aim.trip then 0 else y)) :
    K.Negl z := by
  simp only [h]
  obtain ⟨_ | _, he⟩ := Ev.exists_const p.aim.trip <;> evrw [he]
  · exact hx.sub hy
  · simpa only [↓reduceIte, sub_zero]

namespace Region

variable (hz : Region p z)
include hz

omit [PrintKit] in
theorem physArc (i : ℋ ℤ) :
    K.ArcMap Disk (fun u => p.aim.phys (u, 0) i z) :=
  Ep.PrintVariation.arc fun _ h hp => row_plot _ (hz.branch_plot
    (fun t ht => quiet (h t ht)) ⟨hp, fun _ _ _ _ => .zero⟩ i)

theorem red_add (i : ℋ ℤ) (hu : PrintDir u) (hu' : PrintDir u') :
    K.Negl (p.aim.red c i (u + u') z - (p.aim.red c i u z + p.aim.red c i u' z)) := by
  refine reduced p (var_add (hz.physArc i) hu hu')
    ((PlateKit.wipe_law p).add i hu hu' hz) ?_
  intro
  simp only [red_eq, Aim.dPhys, Canvas.mark]
  split <;> abel

theorem red_smul (i : ℋ ℤ) (hu : PrintDir u) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    K.Negl (p.aim.red c i (t • u) z - t • p.aim.red c i u z) := by
  refine reduced p (var_smul (hz.physArc i) hu ht)
    ((PlateKit.wipe_law p).smul i hu ht hz) ?_
  intro
  simp only [red_eq, Aim.dPhys, Canvas.mark]
  split
  · simp
  · rw [smul_sub, sub_sub_sub_comm]

theorem red_sync {τ : RefTime} (hu : PrintDir u) (hu' : PrintDir u')
    (he : τ.Agrees Ep.lfView u u') {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) :
    K.Negl (p.aim.red c i u z - p.aim.red c (i + τ.epochs) u' z) := by
  have agree : K.Negl (p.aim.dPhys i u z - p.aim.dPhys (i + τ.epochs) u' z) := by
    unfold Aim.dPhys
    refine var_congr fun t ht => ?_
    have h := hz.sync (line_quiet hu ht) (line_quiet hu' ht) (agree_line he ht)
      (fun _ _ _ _ _ _ => Scale.Negl.refl) hi
    exact negl_cols fun r a => .pi fun j => ((h a).el_at (.y j)).coord r
  refine reduced p agree ((PlateKit.wipe_law p).sync hu hu' he hi hz) ?_
  intro
  simp only [red_eq, Canvas.mark]
  split
  · simp
  · exact sub_sub_sub_comm ..

end Region

/-! ## Variation by seats -/

theorem Region.dv_col {ι : Type} [Fintype ι] (hz : Region p z) (rows : ι → BIndex)
    (i : ℋ ℤ) (hu : PrintDir u) (r : ℋ (Fin 2)) :
    K.Negl ((p.dv rows i u z).col r - ∑ j ∈ p.aim.slots, (p.seat j).change rows i u r z) := by
  simp only [Canvas.dv, var_col, Seat.change]
  have hv := var_congr (u := u) (u' := u)
    (f := fun x => ((p.aim.branch (x, 0) i z).submatrix rows id).col r)
    (g := fun x => ∑ j ∈ p.aim.slots, (p.seat j).piece (x, 0) i r z ∘ rows)
    (fun _ ht => hz.by_seat rows (line_quiet hu ht) i r)
  simpa only [printVar, Scale.pcoeff_sum, Finset.smul_sum] using hv

omit [PrintKit] in
theorem reset_action (i : ℋ ℤ) (hu : PrintDir u)
    (hk : Wide p z.2) (hx : Plateau p z.1) (r : ℋ (Fin 2)) :
    K.Negl (play c z.2 (wipe c i u) (fun x => physical (p.raw (scene c) i r (x, z.2))) z.1 -
      wipe c i u z *ᵥ p.target.col r) := by
  have hw := (PlateKit.wipe_law p).pane i hu
  have he := hx.near.here hk.toReady
  have hb := target_bd p r
  have cal (x : ℋ (X 3)) (h : K.Fine c.h (x-z.1)) := (hx.shift h).raw_calib hk i r
  refine Scale.Negl.trans ?_ (hw.play_const hk he ⟨_, hb⟩)
  exact hw.play_congr hk he cal

/-- Pass from reduced variations of the single modes to the combined reduced
variation: use calibration to pass the subtraction of reset through the sum.
The stencil in the reset sees only the plateau, so acts as on the constant
target (`reset_action`). -/
theorem red_col (i : ℋ ℤ) (hu : PrintDir u)
    (hk : Wide p z.2) (hx : Plateau p z.1) (r : ℋ (Fin 2)) :
    K.Negl ((p.aim.red c i u z).col r -
      ∑ j ∈ p.aim.slots, (p.seat j).error i u r z) := by
  have hg := (hk.region hx.near).dv_col .y i hu r
  have hw := reset_action i hu hk hx r
  change K.Negl (((p.dv .y i u z).col r - (p.mark i u z).col r) - _)
  simp only [mark_col, reset_sum]
  refine (hg.add hw).congr (.all ?_)
  intro
  abel

/-! ## Sharp variation -/

variable {h : ℋ TenF}

theorem constraint_sym (hc : c ≠ .act) (i : ℋ ℤ) (hh : Ep.Clean h)
    (hz : Region p z) :
    K.ASym c.cap (-0.065*Ep.b) (p.dv .c i (linLowLF h)) z := by
  have hu := PrintKit.clean_dir hh
  refine renew_cap (fun _ hy => (dv_pane p .c hc i hu).sym (hz.shift hy)) (fun y hy => ?_)
  have hy := hz.shift hy
  refine bd_cols fun r => ?_
  bdrew [hy.dv_col .c i hu r] only
  exact bd_slots fun _ hj => (hy.2.mode hj r).dCon hc i hh hy.here

section

variable (hc : c ≠ .act) (i : ℋ ℤ) (hh : Ep.Clean h)
    {e : ℝ} (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h))
include hc hh lo hi sz

theorem sharp (hk : Wide p z.2) (hx : Plateau p z.1) :
    K.ASym c.cap (e+c.loss) (p.aim.red c i (linLowLF h)) z := by
  have hu := PrintKit.clean_dir hh
  have hz : Region p z := hk.region hx.near
  refine renew_cap (fun _ hy => (red_pane p hc i hu).sym (hz.shift hy)) (fun y hy => ?_)
  have hk' := (hz.shift hy).2
  have hx' : Plateau p y.1 := hx.shift (y := y.1) (box_fst (z := y-z) (c := c) hy)
  refine bd_cols fun r => ?_
  bdrew [red_col (z := y) i hu hk' hx' r] only
  exact bd_slots fun _ hj => (hk'.mode hj r).sharp hc i hh lo hi sz hx'.near

theorem triple (hp : Ready p) (trip : Ev (p.aim.trip = true))
    {d : ℝ} (hd : e - 0.02*Ep.q ≤ d)
    (small : K.Bd d ((p.aim.red c i (linLowLF h) (p.aim.z, p.aim.ξ)).col 0)) :
    K.Bd d (p.aim.disc i (linLowLF h) 0 - p.aim.disc i (linLowLF h) 1) := by
  have hcQ : c = .Q := Ev.const_iff.mp ((Ev.imp_iff.mp hp.trip) trip)
  have hk := hp.central
  let E : ℋ (Fin 3 → Pair) := fun j => (p.seat j).error i (linLowLF h) 0 (p.aim.z, p.aim.ξ)
  let δ : ℋ (Fin 3 → ℂ) := p.aim.disc i (linLowLF h)
  have mem (j) : Ev (j ∈ p.aim.slots) := trip.mono fun ht => by simp [Aim.slots, ht]
  have diff (j) : K.Bd d (E j - δ j • p.notes i j) :=
    (PlateKit.disc (hp.seat (mem j)) hcQ
      (payload_unit (q := p.seat j) hk 0) i hh lo hi sz).mono hd
  refine hp.detect trip i (δ := δ) ?_ ?_
  · have hE : K.Bd (e+c.loss) (E 2) :=
      (hk.mode (mem 2) 0).sharp hc i hh lo hi sz (plateau p).near
    bdrew [← diff 2] only
    exact ⟨_, hE⟩
  · have sum : K.Bd d ((∑ j ∈ p.aim.slots, E j) - ∑ j ∈ p.aim.slots, δ j • p.notes i j) := by
      simp only [← Finset.sum_sub_distrib]
      exact bd_slots fun j _ => diff j
    bdrew [← sum] only
    bdrew [red_col i (PrintKit.clean_dir hh) (z := (p.aim.z, p.aim.ξ)) hk (plateau p) 0]
      only at small
    exact small

end

/-! ## Assembly -/

public theorem Ready.response (hp : Ready p) (hc : c ≠ .act) : Aim.Response p.aim c where
  sym i _ hu _ hz := (red_pane p hc i hu).sym (hp.zone hz)
  radial i _ hu _ hz := (red_pane p hc i hu).radial hp hz
  add i _ _ hu hu' _ hz := (hp.zone hz).red_add i hu hu'
  smul i _ hu _ ht _ hz := (hp.zone hz).red_smul i hu ht
  sync hu hu' he _ hi _ hz := (hp.zone hz).red_sync hu hu' he hi
  constraint i _ hh _ hz := constraint_sym hc i hh (hp.zone hz)
  sharp i _ hh _ lo hi sz _ hz := by
    obtain ⟨hx, hk⟩ := hp.core hz
    exact sharp hc i hh lo hi sz hk hx
  triple trip i _ hh _ lo hi sz _ hd small := triple hc i hh lo hi sz hp trip hd small

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
