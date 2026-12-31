module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Fair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Assembly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.ThirdWedgeUncutAuxLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.ThirdWedgeUncutAuxLocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Crossing from individual tapes to assembled waves (the sill)

EXLow. First work on just one tape in tube and centered master
coordinates. Read edge and carrier prices, apply the local ribbon and
auxiliary estimates. Track *separate* costs (`DuoCost`) to see smallness
even of wave amplitude times its gradient: `-0.798 + 0.763 < 0`. This
will justify tapering the constraint comparison all the way through
a terminal piece.

Then the chamber assembly, using `Album`: exact tapering rule as germs
and hence cost estimates on the two assembled tensor fields (`song`
and `noise`), including a common off-core gain. Also exact overlap
and periodicity.
See `X.Assembly` for the field definitions.

The constants below are in H units and allow the cap to precisely
follow a trial's own slope (essential for iterating the host equation).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price
open ER Ribbon Screen Set Filter Topology
variable [Epoch]

/-! ## Jets at hyperpoints

Here a "blot" is a single-point symbol bound `H.Sym r a f x` (size exponent
`a`, cap exponent `r`).
-/

section Jets
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x x' : ℋ (X 4)} {r r' a b : ℝ} {f : ℋ (X 4 → F)}

lemma relax (h : H.Sym r a f x) (le : r ≤ r') (le' : a ≤ b) : H.Sym r' b f x :=
  (h.kcost le).kmono le'

lemma grad_sym (h : H.Sym r a f x) :
    H.Sym r (a+r) (grad4 f) x :=
  Gauge.Sym.pi fun i => h.kpd i

lemma frame_sym {P : ℋ (X 4 → Mat 4)} {t : ℋ TenF} (h : H.Sym r a P x) (k : H.Sym r b t x) :
    H.Sym r (2*a+b) (fun y => inFrame (P y) (t y)) x :=
  (((k.clm unpackCLM).pull h).clm packCLM).mono (by dominance only)

/-- Map whose derivative has size exponent zero at cap `r`. -/
abbrev Slide (r : ℝ) (f : ℋ VecF) (x : ℋ (X 4)) : Prop :=
  H.Wander r (-r) f x

namespace Slide
variable {p : ℋ VecF}

lemma self (x : ℋ (X 4)) (r : ℝ) : Slide r id x := Gauge.Drift.kid x

lemma widen (h : Slide r p x) (le : r ≤ r') : Slide r' p x :=
  h.kpay le (by simp)

lemma jac (h : Slide r p x) : H.Sym r 0 (jac p) x :=
  Gauge.Sym.pi fun i => Gauge.Sym.pi fun j =>
    ((h.kpd j).apply i).kmono (by simp)

lemma take (k : Slide r p x') (h : H.Sym r a f x) (e : Ev (p x' = x)) :
    H.Sym r a (f ∘ p) x' :=
  (h.along_move (e.mono Eq.symm)).comp k.kfits

lemma take_cov (k : Slide r p x') {u : ℋ VecF} (h : H.Sym r a u x) (e : Ev (p x' = x)) :
    H.Sym r a (pullCov p u) x' :=
  (k.jac.tp.mv (k.take h e)).mono (by dominance only)

end Slide

end Jets

/-! ## Reading the screen -/

class WallDay : Prop extends Tide where
  screen : wall.Good

theorem hasWallDay [Tide] (h : ∃ S : Screen, S.Good) : WallDay :=
  ⟨Classical.epsilon_spec h⟩

-- Test parameters.

abbrev desk (w : Trial) (l : ℋ Kit.Lens) := wall.test w l
abbrev deskSeed : ℋ (Kit.Lens → X 0 → Seed) := fun l _ => uSeedOn tuned l

/-- Eligible trial plus ticket (query `x` in a tape box, not early). -/
structure Site (T : ℋ ℝ) (w : Trial) (l : ℋ Kit.Lens) (x : ℋ (X 4)) : Prop
    extends TrialOK T w, Ticket l x

variable {T : ℋ ℝ} {w : Trial} {l : ℋ Kit.Lens} {x : ℋ (X 4)}

section
variable [WallDay]

lemma TrialOK.run (h : TrialOK T w) : wall.Runs T w := WallDay.screen.run h

lemma TrialOK.rig (h : TrialOK T w) (hl : Ev l.Ok) : wall.Rig w l := h.run.rig _ hl

lemma TrialOK.prod (h : TrialOK T w) (hl : Ev l.Ok) :
    (wall.reed w).Product (xRail l) (deskSeed l) :=
  Tide.shop.outer hl (h.rig hl).outer (h.rig hl).loaded

lemma box_on (hl : Ev l.Ok) (hb : Ev (x ∈ (xAlbum l).box)) : On (xRail l) x := by
  unfold On
  evt [hb, width_pos hl] with hb p
  exact ⟨hb.1, hb.2.1, hb.2.2.trans (sub_le_self _ p.le)⟩

end

namespace Site
variable [WallDay] (s : Site T w l x)
include s

lemma rig : wall.Rig w l := s.toTrialOK.rig s.ok

lemma prod : (wall.reed w).Product (xRail l) (deskSeed l) := s.toTrialOK.prod s.ok

lemma valid : (desk w l).Valid := s.prod.test

omit [WallDay] in
lemma inside : (desk w l).In x := s.toTicket.test _

lemma onBox : On (xRail l) x := box_on s.ok s.box

lemma warm : ¬Frost (xRail l) (x 3) := s.tick.warm s.pos

lemma geo : (desk w l).Geometry (0 : ℋ (X 0)) (fun _ => rope w l) :=
  s.prod.geometry

lemma bounds : (desk w l).Bounds (0 : ℋ (X 0)) (fun _ => leaf w l) :=
  (s.rig.graph.strong s.valid s.geo s.rig.incoming).toBounds

lemma frayed : (desk w l).Frayed ((rope w l).tension (spanOf l) (leaf w l))
    ((desk w l).threadPrice (fun _ => 1)) :=
  s.rig.graph.frayed s.valid s.geo s.rig.incoming

lemma patch : (wall.reed w).Patch (xRail l) (fun _ => (rope w l).emb)
    (fun _ => (rope w l).back) x :=
  s.prod.drawn.patch s.onBox s.warm

lemma point : Ev (Tube.PointOK (spanOf l) (rope w l) x) :=
  (s.geo.point x s.inside).mono fun h => h.self_of_nhds

lemma back : Ev ((rope w l).back ((rope w l).emb x) = x) :=
  s.point.mono fun h => h.back

lemma drawn : (wall.reed w).Drawn (xRail l) (deskSeed l) (fun _ => rope w l) :=
  s.prod.drawn

lemma base : Ev ((rope w l).base = ((wall.loom w).center (xAlbum l).center).ambient) :=
  s.drawn.base.mono fun h => h 0

lemma fair : Fair (desk w l) x :=
  s.toTicket.fair (Ev.all rfl) s.rig.outer.cap s.valid

end Site

lemma desk_K (w : Trial) (l : ℋ Kit.Lens) : (desk w l).K = K := rfl

/-! ## Geometry -/

section Switch
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)} {a : ℋ ℝ}

lemma symKH {n : ℕ∞} (h : K.g.Sym n f x c a) : H.g.Sym n f x c a :=
  ⟨h.uc, fun w k _ => by dominance only [h.bound w k]⟩

lemma driftKH (h : K.g.Drift ⊤ f x c a) : H.g.Drift ⊤ f x c a :=
  ⟨h.uc, fun w e k _ => by dominance only [h.bound w e k]⟩

lemma symHK (h : H.g.Sym ⊤ f x c a) : K.g.Sym ⊤ f x c a :=
  ⟨h.uc, fun w k _ => by dominance only [h.bound w k]⟩

end Switch

-- Tube ↔ centered master.

abbrev pin (w : Trial) : ℋ (Kit.Lens → X 4 → X 4) := fun l => (rope w l).emb
abbrev unpin (w : Trial) : ℋ (Kit.Lens → X 4 → X 4) := fun l => (rope w l).back

lemma stamp_slide {f : ℋ VecF} {t : ℋ ℝ}
    (h : (wall.reed w).Stamp (xRail l) (fun _ => f) x t) :
    Slide w.slope f x := by
  have e [Cur] := Real.rpow_neg H.pos.le w.slope
  simp only [Slide, Scale.Wander, e]
  exact driftKH h.high.onFiber

namespace Site
variable [WallDay] (s : Site T w l x)
include s

lemma in_slide : Slide w.slope (pin w l) x := stamp_slide s.patch.fw

lemma out_slide : Slide w.slope (unpin w l) (pin w l x) :=
  stamp_slide (s.patch.right _ (.all ((dist_self _).trans_le (sq_nonneg _)))).1

lemma slow_le (i : Fin 4) :
    H.g.Dom ((desk w l).s.slow (desk w l).R x i) (H.val ^ w.slope) := by
  change H.g.Dom _ (desk w l).R
  dominance only [(s.fair.slow rfl s.inside i).1]

variable [Ladder]

lemma tape : H.Sym w.slope 0 (xAlbum l).tape x := by
  simp only [Scale.Sym, Real.rpow_zero]
  apply Case.sym_tape
  · change H.g.Dom (desk w l).s.r⁻¹ (desk w l).R
    dominance only [s.fair.r_mag, s.fair.R_lo]
  · change H.g.Dom (desk w l).s.width⁻¹ (desk w l).R
    dominance only [s.fair.width_mag, s.fair.R_lo]

lemma fine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
    (h : (desk w l).Fine (0 : ℋ (X 0)) (fun _ => f) (fun _ => 1)) :
    H.Sym w.slope 0.0001 f x := by
  have h' := symKH (h x s.inside [] (by decide)).onFiber
  apply (h'.cost s.slow_le).mono
  have p : Ev (0 < (desk w l).s.R0) := s.fair.R0_pos.mono fun h => zero_lt_one.trans h
  dominance only [s.fair.R0_mag, p]

lemma frame : H.Sym w.slope 0.0001 (fun z => ((rope w l).frm z).inv) x :=
  s.fine s.geo.frm_inv

omit [Ladder] in
lemma pull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a r : ℝ} {f : ℋ (X 4 → F)}
    (h : H.Sym r a f x) (le : w.slope ≤ r) :
    H.Sym r a (f ∘ unpin w l) (pin w l x) :=
  (s.out_slide.widen le).take h s.back

lemma push {f : ℋ TenF} {a r : ℝ}
    (h : H.Sym r a f x) (le : w.slope ≤ r) :
    H.Sym r (2*0.0001+a) ((rope w l).push f) (pin w l x) :=
  s.pull (frame_sym (s.frame.kcost le) h) le

end Site

/-! ## Coarse localization -/

/-- Optional exponent: cost zero or any desired exponent off the core. -/
def Tail (l : ℋ Kit.Lens) (x : ℋ (X 4)) (c : ℝ) : Prop :=
  c = 0 ∨ Ev (¬ (xAlbum l).Narrow x)

namespace Site
variable [WallDay] [Ladder] (s : Site T w l x)
include s

lemma tail {c : ℝ} (hc : Tail l x c) :
    ∃ j : ℕ, H.Bd c ((desk w l).s.rc x ^ j) := by
  rcases hc with (rfl|off)
  · exact ⟨0, by dominance only⟩
  obtain ⟨j, hj⟩ := exists_nat_ge (-c / (0.1 * σ0))
  have le : j * (-0.1 * σ0) ≤ c := by
    rw [div_le_iff₀ (by price only)] at hj
    price only [hj]
  exact ⟨j, by dominance only [s.fair.rc_small s.inside (Ev.all rfl) off, le]⟩

end Site

/-! ## Evaluation -/

/-- Evaluate at phase. -/
def gaze : ℋ (Kit.Lens → X 4 → X 4 × ℝ) := fun l y => (y, y 0 / (spanOf l).lam + 0)

lemma Fair.gaze_fits [Ladder] {D : Test (Fin 0)} (h : Fair D x) (hK : D.K = K) :
    H.g.Fits ⊤ (fun y : X 4 => (y, y 0 / D.s.lam + 0)) x
      (fun _ => H.val ^ (1.961:ℝ)) (Test.ang (D.s.core D.R)) := by
  simp only [div_eq_inv_mul, add_zero]
  apply Gauge.Fits.prodMk
  · exact (Slide.self x 1.961).fits fun i => by dominance only [h.core hK i]
  · apply Gauge.Drift.fits_one
    apply Gauge.Drift.of_linear
      (D.s.lam⁻¹ • (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ))
    intro i
    change H.g.Dom (D.s.lam⁻¹ * axis (X 4) i 0) _
    dominance only [h.phase_bd]

namespace Site
variable [WallDay] [Ladder] (s : Site T w l x)
include s

lemma costs {c : ℝ} (hc : Tail l x c) :
    H.Sym 1 (c-0.799) (leaf w l).p x ∧
    H.Sym 1.961 (c-1.199) ((leaf w l).h ∘ gaze l) x ∧
    H.Sym w.slope (c-0.799) (leaf w l).η x := by
  obtain ⟨j, hj⟩ := s.tail hc
  have g : H.g.Dom (Fair.score (desk w l) x 1 j) (H.val ^ (c-0.799)) := by
    unfold Fair.score
    dominance only [hj]
  refine ⟨(symKH (s.fair.p_est rfl s.bounds s.inside j).onFiber).mono g, ?_,
    (symKH (s.fair.noise_est rfl s.bounds s.inside j).onFiber).mono g⟩
  have h := s.fair.high_est rfl s.bounds s.inside (x 0 / (spanOf l).lam + 0) j
  exact Gauge.Sym.comp ((symKH h.onFiber).mono (by dominance only [g])) (s.fair.gaze_fits rfl)

end Site

/-! ## Master costs -/

/-- Tape mask, in centered master coordinates. -/
def mask (w : Trial) : ℋ (Kit.Lens → ScalF) :=
  fun l => (xAlbum l).tape ∘ unpin w l

/-- Two component costs (edge and carrier). -/
def DuoCost (x : ℋ (X 4)) (c : ℝ) (f : ℋ TenF) : Prop :=
  ∃ p h : ℋ TenF, H.Sym 1 (c-0.798) p x ∧ H.Sym 1.961 (c-1.198) h x ∧ Ev (f = p+h)

variable {c : ℝ}

lemma DuoCost.blot {f : ℋ TenF} (hf : DuoCost x c f) :
    H.Sym 2 (c-0.798) f x := by
  obtain ⟨p, h, hp, hh, e⟩ := hf
  apply ((hp.kcost (by norm_num)).add (relax hh (by norm_num) (by price only))).congr
  exact e.mono fun e => e.eventuallyEq

lemma DuoCost.grad_val {f : ℋ TenF} (hf : DuoCost x c f) :
    H.Bd (c+0.763) (grad4 f x) := by
  obtain ⟨p, h, hp, hh, e⟩ := hf
  have he : Ev (grad4 f x = grad4 p x + grad4 h x) := by
    evt [e, hp.uc 1 le_top, hh.uc 1 le_top] with e cp ch
    rw [e]
    exact funext fun i => pd_add i (cp.diff le_rfl) (ch.diff le_rfl)
  dominance only [he, (grad_sym hp).kval, (grad_sym hh).kval]

namespace Site
variable [WallDay] [Ladder] (s : Site T w l x)
include s

lemma mask_blot : H.Sym w.slope 0 (mask w l) (pin w l x) :=
  s.pull s.tape le_rfl

lemma noise_blot (hc : Tail l x c) :
    H.Sym w.slope (c-0.798) (rootNoise w l) (pin w l x) :=
  (s.push (s.costs hc).2.2 le_rfl).kmono (by price only)

lemma duo (hc : Tail l x c) : DuoCost (pin w l x) c (rootWave w l) := by
  refine ⟨_, _, (s.push (s.costs hc).1 (by price only [s.slope_cap])).kmono (by price only),
    (s.push (s.costs hc).2.1 (by price only [s.slope_cap])).kmono (by price only), ?_⟩
  evt []
  exact funext fun _ => (inFrame_linear _).map_add _ _

lemma wave_blot (hc : Tail l x c) :
    H.Sym 2 (c-0.798) (rootWave w l) (pin w l x) := (s.duo hc).blot

end Site

/-! ## Residual -/

-- Centered tape's equation settings and host.

abbrev cabin (w : Trial) : ℋ (Kit.Lens → Ambient) := fun l => (rope w l).base

/-- Single-wave equation: after adding the wave, the metric residual
changes by the slow field, to all powers in value. No taper here. -/
lemma Site.residual [WallDay] (s : Site T w l x) :
    H.Negl ((cabin w l).F ((cabin w l).G + rootWave w l) (pin w l x)
      - (cabin w l).F (cabin w l).G (pin w l x) - rootNoise w l (pin w l x)) := by
  intro b
  obtain ⟨n, hn⟩ := exists_nat_ge (-(Ep.a * b))
  have h : K.g.Dom ((rope w l).resid (spanOf l) (leaf w l) 0 (pin w l x))
      ((desk w l).s.dt (x 3) / (desk w l).s.d (x 3) * K.val ^ (-(n : ℤ))) := by
    apply (s.rig.graph.resid s.valid s.geo s.rig.incoming s.inside
      (x 0 / (spanOf l).lam) n).val.congr
    evt []
    change (rope w l).resid _ _ (x 0 / (spanOf l).lam - x 0 / (spanOf l).lam) _ = _
    rw [sub_self]
    rfl
  change H.Bd b ((rope w l).resid (spanOf l) (leaf w l) 0 (pin w l x))
  dominance only [h, s.fair.dt_mag, s.fair.d_mag, hn]

/-! ## Local auxiliary prices -/

/-- Oscillatory representative of the change of constraint
(master covector components). See `Site.cord_tension`. -/
abbrev cord (w : Trial) : ℋ (Kit.Lens → Test.Strand) :=
  fun l => (rope w l).tension (spanOf l) (leaf w l)

namespace Site
variable [WallDay] [Ladder] (s : Site T w l x)
include s

omit [Ladder] in
lemma thread {a : ℝ} {e : ℋ (ℝ → ℝ)} (he : H.Bd a (e (x 3))) :
    H.Bd (a-0.72) ((desk w l).threadPrice e x) := by
  unfold Test.threadPrice
  have p : Ev (0 < (desk w l).s.dt (x 3)) := Ev.all (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  dominance! only [s.fair.ℓ_pos, s.fair.ℓ_bd, s.fair.dt_mag, p, he]

lemma dual_blot {v : ℋ Test.Strand}
    (h : (desk w l).DualAt x v (H.val ^ c)) :
    H.Sym 2 c (v ∘ gaze l) x := by
  apply Gauge.Sym.kcost (d := 1.961) _ (by norm_num)
  exact Gauge.Sym.comp (symKH (h.sym s.valid (x 0 / (spanOf l).lam + 0))) (s.fair.gaze_fits rfl)

lemma cord_dual {c : ℝ} (hc : Tail l x c) :
    (desk w l).DualAt x (cord w l) (H.val ^ (c - 0.72)) := by
  obtain ⟨j, hj⟩ := s.tail hc
  refine (s.frayed.dual x s.inside j).mono ?_
  rw [desk_K]
  dominance only [s.thread (a := 0) (e := fun _ => 1) (by dominance only), hj]

omit [WallDay] [Ladder] s in
lemma cord_tension (w : Trial) (l : ℋ Kit.Lens) (x : ℋ (X 4)) :
    Ev (cord w l (gaze l x) =
      (cabin w l).frozen.C ((cabin w l).G + rootWave w l) (pin w l x)
        - (cabin w l).frozen.C (cabin w l).G (pin w l x)) := by
  evt []
  unfold cord Tube.tension gaze
  rw [add_zero, sub_self]
  rfl

lemma tension :
    H.Bd (-0.72) ((cabin w l).frozen.C ((cabin w l).G + rootWave w l) (pin w l x)
        - (cabin w l).frozen.C (cabin w l).G (pin w l x)) := by
  have h : H.Bd (0-0.72) (cord w l (gaze l x)) := (s.dual_blot (s.cord_dual (.inl rfl))).kval
  dominance only [h, cord_tension w l x]

end Site

/-! ## Album geometry -/

open Cyl

-- Placement in global master.

abbrev land (w : Trial) : ℋ (Kit.Lens → VecF) := xAlbum.place (rope w)

/-- Seen: reached by a tape (possibly very early outside
`quay`; on `quay` get a `Visit`). -/
def seen (w : Trial) (s : Side) : ℋ (Set (X 4)) :=
  {y | maps s y ∧ toMaster s y ∈ xAlbum.zone (rope w)}

variable {s : Side} {y : ℋ (X 4)}

/-- Site at tube coordinate `x` recorded at cylinder point `y`. -/
structure Visit (T : ℋ ℝ) (w : Trial) (s : Side) (l : ℋ Kit.Lens)
    (x y : ℋ (X 4)) : Prop extends Site T w l x, Sweep s l (x 3) y where
  place : Ev (toMaster s y = land w l x)

/-- Visit to the narrow portion (the transverse core). -/
structure AtCore (T : ℋ ℝ) (w : Trial) (s : Side) (l : ℋ Kit.Lens)
    (x y : ℋ (X 4)) : Prop extends Visit T w s l x y where
  narrow : Ev ((xAlbum l).Narrow x)

/-- Point under some tape core; elsewhere the assembly is negligible
(on `quay`). -/
def Active (T : ℋ ℝ) (w : Trial) (s : Side) (y : ℋ (X 4)) : Prop :=
  ∃ (l : ℋ Kit.Lens) (x : ℋ (X 4)), AtCore T w s l x y

lemma Visit.off (v : Visit T w s l x y) (h : ¬Active T w s y) : Tail l x c :=
  .inr (Ev.not_iff.mpr fun hn => h ⟨_, _, v, hn⟩)

omit [Epoch] in
lemma zone_ticket {a : ℋ (Album Kit.Lens)} {r : ℋ (Kit.Lens → Tube)} (h : Ev (y ∈ a.zone r)) :
    ∃ (l : ℋ Kit.Lens), Ev (l ∈ a.active) ∧
      ∃ x : ℋ (X 4), Ev (x ∈ (a l).box) ∧ Ev (y = a.place r l x) := by
  have g : Ev (∃ l ∈ a.active, ∃ x ∈ (a l).box, y = a.place r l x) := by
    evt [h]
    obtain ⟨l, h⟩ := mem_iUnion.mp h
    obtain ⟨hl, x, hx, e⟩ := mem_iUnion.mp h
    exact ⟨l, hl, x, hx, e.symm⟩
  simpa only [Ev.exists_iff, Ev.and_iff] using g

namespace TrialOK
variable [WallDay] (h : TrialOK T w)
include h

lemma footprint (hl : Ev l.Ok) (hx : Ev (x ∈ (xAlbum l).box)) :
    Footprint (xRail l) (wall.loom w) (x 3) (land w l x) :=
  (h.prod hl).footprint (box_on hl hx)

lemma halo (hl : Ev l.Ok) (hx : Ev (x ∈ (xAlbum l).box)) :
    Halo l (x 3) (land w l x) :=
  ⟨tick_of_box hl hx, (h.footprint hl hx).near⟩

lemma footprint_of (hl : Ev l.Ok) (hx : Ev (x ∈ (xAlbum l).box))
    (e : Ev (y = land w l x)) : Footprint (xRail l) (wall.loom w) (x 3) y := by
  have a := h.footprint hl hx
  refine ⟨a.range, (Fleck.of_eq e).trans a.near, fun k => Fleck.trans ?_ (a.ice k)⟩
  apply Fleck.of_eq
  evt [e]
  rw [e]

lemma visit (hy : Ev (y ∈ quay s)) (hm : Ev (maps s y))
    (hl : Ev l.Ok) (hx : Ev (x ∈ (xAlbum l).box))
    (e : Ev (toMaster s y = land w l x)) : Visit T w s l x y := by
  have d : Sweep s l (x 3) y :=
    ⟨hy, hm, tick_of_box hl hx, (h.footprint_of hl hx e).near⟩
  exact ⟨⟨h, hl, hx, d.positive.le⟩, d, e⟩

lemma entered (hy : Ev (y ∈ quay s)) (hh : Ev (y ∈ seen w s)) :
    ∃ (l : ℋ Kit.Lens) (x : ℋ (X 4)), Visit T w s l x y := by
  obtain ⟨l, hl, x, hx, e⟩ := zone_ticket (hh.mono fun h => h.2)
  exact ⟨@l, @x, h.visit hy (hh.mono fun h => h.1) hl hx e⟩

lemma spaced : Ev (xAlbum.Spaced (rope w)) := by
  have apart : Ev (∀ l : Kit.Lens, l.Ok → ∀ j : Kit.Lens, j.Ok →
      ∀ x ∈ (xAlbum l).box, ∀ y ∈ (xAlbum j).box, land w l x = land w j y → l = j) := by
    refine Ev.forall_imp.mpr fun l hl =>
      Ev.forall_imp.mpr fun j hj =>
      Ev.forall_imp.mpr fun x hx =>
      Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun e =>
      Tide.shop.xSegregated.apart hl hj (h.footprint hl hx) (h.footprint_of hj hy e) (Ev.all rfl)
  have bound : Ev (∀ l : Kit.Lens, l.Ok → ∀ x ∈ (xAlbum l).box, |pin w l x 0| < K.val) := by
    refine Ev.forall_imp.mpr fun l hl =>
      Ev.forall_imp.mpr fun x hx =>
      ((h.prod hl).short (box_on hl hx)).mono fun h => (norm_le_pi_norm (pin w l x) 0).trans_lt h
  evt [apart, bound]
  refine ⟨bound, ?_⟩
  rintro l hl j hj z ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact apart l hl j hj x hx y hy e.symm

lemma sound : Ev (xAlbum.Sound (rope w)) := by
  have p : Ev (∀ l : Kit.Lens, l.Ok →
      Album.PocketAt (xAlbum l) (fun _ => rope w l) (0 : X 0)) :=
    Ev.forall_imp.mpr fun l hl => (h.prod hl).pocket
  evt [p, h.spaced, Tide.shop.xLegit] with p a b
  have : xAlbum.SoundAt (fun _ => rope w) (0 : X 0) := ⟨b, a, p⟩
  exact this.sound

lemma seen_radius : Ev (∀ y ∈ seen w .outer, 0.1 ≤ rad y) := by
  have h : Ev (∀ l : Kit.Lens, l.Ok → ∀ x ∈ (xAlbum l).box, rad (land w l x) ≤ 1.4) :=
    Ev.forall_imp.mpr fun l hl =>
      Ev.forall_imp.mpr fun x hx => (h.halo hl hx).compact
  evt [h]
  intro y hy
  obtain ⟨l, h'⟩ := mem_iUnion.mp hy.2
  obtain ⟨hl, x, hx, e⟩ := mem_iUnion.mp h'
  have he : rad (land w l x) = 1.5 - rad y := (congrArg rad e).trans (rad_cross hy.1)
  price only [he, h l hl x hx]

end TrialOK

/-! ## To master -/

/-- Cylinder to centered master. -/
def focusAt (s : Side) : ℋ (Kit.Lens → VecF) :=
  fun l y => toMaster s y - (xAlbum l).offset

section
omit [Epoch]
variable {y : X 4}

lemma master_reg (h : maps s y) : CAt ⊤ (toMaster s) y := by
  cases s
  · exact contDiffAt_id
  exact cross_cAt h.1

lemma maps_nhds (h : maps s y) : ∀ᶠ z in 𝓝 y, maps s z := by
  cases s
  · exact Eventually.of_forall fun _ => trivial
  exact continuous_rad.continuousAt.eventually (isOpen_Ioo.eventually_mem h)

end

lemma focus_pd [Cur] (s : Side) (l : Kit.Lens) (i : Fin 4) :
    pd i (focusAt s l) = pd i (toMaster s) := by
  funext z
  unfold pd focusAt
  rw [fderiv_sub_const]

lemma focus_jac [Cur] (s : Side) (l : Kit.Lens) :
    jac (focusAt s l) = jac (toMaster s) := by
  funext y i j
  change pd j (focusAt s l) y i = pd j (toMaster s) y i
  rw [focus_pd]

lemma Visit.focus (v : Visit T w s l x y) :
    Ev (focusAt s l y = pin w l x) := by
  evt [v.place] with e
  unfold focusAt
  rw [e]
  exact add_sub_cancel_right _ _

namespace Sweep
variable [Tide] {t : ℋ ℝ} (v : Sweep s l t y)
include v

lemma slide : Slide 0 (toMaster s) y := by
  cases s
  · exact Slide.self y 0
  simp only [Slide, Scale.Wander, neg_zero, Real.rpow_zero]
  exact Fixed.cross_drift .outer (by norm_num) v.reach

lemma slide_focus : Slide 0 (focusAt s l) y :=
  v.slide.sub (.const _)

end Sweep

/-! ## Sailing in either chart -/

section
variable {F : Type} [Zero F] [MulActionWithZero ℝ F]

variable [WallDay]

lemma Visit.listen_germ (v : Visit T w s l x y) (f : ℋ (Stack F)) :
    Ev (listen w s f =ᶠ[𝓝 y]
      (((xAlbum l).record (rope w l) (f l)) ∘ focusAt s l)) := by
  evt [v.maps, v.toTrialOK.sound, v.place, v.ok, v.box] with m snd e ok box
  have h := snd.here ok box f
  change _ =ᶠ[𝓝 (land w l x)] _ at h
  rw [← e] at h
  filter_upwards [maps_nhds m, (master_reg m).continuousAt.eventually h] with z mz hz
  unfold listen
  rw [ite_eq_left mz]
  exact hz

omit [WallDay] in
lemma listen_val [Cur] (w : Trial) (snd : xAlbum.Sound (rope w)) (f : Stack F)
    {z : X 4} (h : z ∉ seen w s) :
    listen w s f z = 0 := by
  unfold listen
  split
  next m => exact (snd.absent (fun p => h ⟨m, p⟩) f).self_of_nhds
  next => rfl

lemma TrialOK.unheard (hw : TrialOK T w) (hy : Ev (y ∈ tube 1)) (h : Ev (y ∉ seen w s))
    (f : ℋ (Stack F)) :
    Ev (listen w s f =ᶠ[𝓝 y] 0) := by
  evt [hw.sound, hw.seen_radius, hy, h] with snd radius hy h
  by_cases m : maps s y
  · filter_upwards [maps_nhds m,
      (master_reg m).continuousAt.eventually (snd.absent (fun p => h ⟨m, p⟩) f)]
        with z mz hz
    unfold listen
    rw [ite_eq_left mz]
    exact hz
  cases s
  · exact (m trivial).elim
  have small : rad y < 0.1 :=
    lt_of_not_ge fun ge =>
      m ⟨(by norm_num : (0:ℝ)<0.1).trans_le ge, lt_of_le_of_lt hy (by norm_num)⟩
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds small)] with z hz
  exact listen_val w snd f fun hz' => not_lt.mpr (radius z hz') hz

end

section
variable [WallDay]

lemma TrialOK.unheard_ten (hw : TrialOK T w) (hy : Ev (y ∈ tube 1))
    (h : Ev (y ∉ seen w s)) (f : ℋ (Kit.Lens → TenF)) :
    Ev (hearTen w s f =ᶠ[𝓝 y] 0) := by
  evt [hw.unheard hy h f] with g
  filter_upwards [g] with z hz
  unfold hearTen
  rw [hz]
  exact (inFrame_linear _).map_zero

lemma TrialOK.unheard_cov (hw : TrialOK T w) (hy : Ev (y ∈ tube 1))
    (h : Ev (y ∉ seen w s)) (f : ℋ (Kit.Lens → VecF)) :
    Ev (hearCov w s f =ᶠ[𝓝 y] 0) := by
  evt [hw.unheard hy h f] with g
  filter_upwards [g] with z hz
  unfold hearCov
  rw [hz]
  exact Mat.mv_zero _

/-- Chart taper. -/
def veil (w : Trial) (s : Side) : ℋ (Kit.Lens → ScalF) :=
  fun l => mask w l ∘ focusAt s l

namespace Visit
variable (v : Visit T w s l x y)
include v

lemma ten_germ (f : ℋ (Kit.Lens → TenF)) :
    Ev (hearTen w s f =ᶠ[𝓝 y] fun z =>
      veil w s l z • pullTen (focusAt s l) (f l) z) := by
  evt [v.listen_germ f] with e
  filter_upwards [e] with z hz
  unfold hearTen
  rw [hz, ← focus_jac s l]
  exact (inFrame_linear _).map_smul _ _

lemma cov_germ (f : ℋ (Kit.Lens → VecF)) :
    Ev (hearCov w s f =ᶠ[𝓝 y] fun z =>
      veil w s l z • pullCov (focusAt s l) (f l) z) := by
  evt [v.listen_germ f] with e
  filter_upwards [e] with z hz
  unfold hearCov
  rw [hz, ← focus_jac s l]
  exact Mat.mv_smul _ _ _

variable {r : ℝ}

lemma carry_ten {f : ℋ TenF} (h : H.Sym r c f (pin w l x)) (hr : 0 ≤ r) :
    H.Sym r c (pullTen (focusAt s l) f) y :=
  let k := v.slide_focus.widen hr
  (frame_sym k.jac (k.take h v.focus)).kmono (by price only)

lemma carry_cov {f : ℋ VecF} (h : H.Sym r c f (pin w l x)) (hr : 0 ≤ r) :
    H.Sym r c (pullCov (focusAt s l) f) y :=
  (v.slide_focus.widen hr).take_cov h v.focus

lemma carry_duo {f : ℋ TenF} (h : DuoCost (pin w l x) c f) :
    DuoCost y c (pullTen (focusAt s l) f) := by
  obtain ⟨p, h, hp, hh, e⟩ := h
  refine ⟨_, _, v.carry_ten hp (by norm_num), v.carry_ten hh (by norm_num), ?_⟩
  evt [e]
  rw [e]
  exact pullTen_add ..

lemma focus_tends : Ev (Tendsto (focusAt s l) (𝓝 y) (𝓝 (pin w l x))) := by
  evt [v.slide_focus.uc.continuous, v.focus] with h e
  rwa [← e]

lemma converge : Ev (Tendsto (unpin w l ∘ focusAt s l) (𝓝 y) (𝓝 x)) := by
  evt [v.focus_tends, v.out_slide.uc.continuous, v.back] with f h e
  have b := h.tendsto
  change unpin w l (pin w l x) = x at e
  rw [e] at b
  exact b.comp f

lemma clear (gap : Gap (x 3) (xAlbum l).hi) (hn : Ev ((xAlbum l).Narrow x)) :
    Ev ((xAlbum l).Clear x) := by
  have g : Gap (spanOf l).lo (x 3) :=
    Ahead.gap (.inl (Tariff.early 0)) v.positive
  evt [hn, g.width l, gap.two_width l] with hn e e'
  exact ⟨hn, le_sub_iff_add_le.mp e, e'⟩

lemma veil_one (gap : Gap (x 3) (xAlbum l).hi) (hn : Ev ((xAlbum l).Narrow x)) :
    Ev (veil w s l =ᶠ[𝓝 y] 1) := by
  evt [v.clear gap hn, v.fair.r_pos, v.fair.width_pos, v.converge] with c r p t
  exact t.eventually (Case.tape_germ_one r p c)

variable [Ladder]

lemma veil_blot : H.Sym w.slope 0 (veil w s l) y :=
  (v.slide_focus.widen v.slope_pos.le).take v.mask_blot v.focus

lemma heard_ten {f : ℋ (Kit.Lens → TenF)} (hf : H.Sym r c (f l) (pin w l x))
    (le : w.slope ≤ r) : H.Sym r c (hearTen w s f) y :=
  ((v.veil_blot.kcost le).ksmul₀ (v.carry_ten hf (v.slope_pos.le.trans le))).congr
    (v.ten_germ f)

lemma heard_cov {f : ℋ (Kit.Lens → VecF)} (hf : H.Sym r c (f l) (pin w l x))
    (le : w.slope ≤ r) : H.Sym r c (hearCov w s f) y :=
  ((v.veil_blot.kcost le).ksmul₀ (v.carry_cov hf (v.slope_pos.le.trans le))).congr
    (v.cov_germ f)

end Visit
end

/-! ## The two assembled tensor fields -/

/-- Single-tape, chart-coordinate, *unmasked* wave. -/
def hymn (w : Trial) (s : Side) : ℋ (Kit.Lens → TenF) :=
  fun l => pullTen (focusAt s l) (rootWave w l)

namespace Visit
variable [WallDay] (v : Visit T w s l x y)
include v

lemma song_germ : Ev (song w s =ᶠ[𝓝 y] fun z => veil w s l z • hymn w s l z) :=
  v.ten_germ _

variable [Ladder]

lemma hymn_duo : DuoCost y 0 (hymn w s l) :=
  v.carry_duo (v.duo (.inl rfl))

end Visit

namespace TrialOK
variable [WallDay] (h : TrialOK T w)
include h

lemma off_song (hy : Ev (y ∈ tube 1)) (ho : Ev (y ∉ seen w s)) :
    Ev (song w s =ᶠ[𝓝 y] 0) :=
  h.unheard_ten hy ho _

variable [Ladder]

lemma prices (hy : Ev (y ∈ quay s)) (hc : c = 0 ∨ ¬ Active T w s y) :
    H.Sym 2 (c-0.798) (song w s) y ∧ H.Sym w.slope (c-0.798) (noise w s) y := by
  by_cases hv : Ev (y ∈ seen w s)
  · obtain ⟨l, x, v⟩ := h.entered hy hv
    have tail : Tail l x c := hc.elim .inl v.off
    exact ⟨v.heard_ten (f := rootWave w) (v.wave_blot tail) (by price only [v.slope_cap]),
      v.heard_ten (f := rootNoise w) (v.noise_blot tail) le_rfl⟩
  · have g := h.unheard_ten (hy.mono fun h => quay_tube s h) (Ev.not_iff.mpr hv)
    exact ⟨Gauge.Sym.zero.congr (g _), Gauge.Sym.zero.congr (g _)⟩

lemma uniform (hy : Ev (y ∈ quay s)) :
    H.Sym 2 (-0.798) (song w s) y ∧ H.Sym w.slope (-0.798) (noise w s) y := by
  simpa only [zero_sub] using h.prices hy (.inl rfl)

lemma remote (hy : Ev (y ∈ quay s)) (ho : ¬ Active T w s y) (c : ℝ) :
    H.Sym 2 c (song w s) y ∧ H.Sym w.slope c (noise w s) y := by
  simpa only [add_sub_cancel_right] using h.prices hy (c := c + 0.798) (.inr ho)

end TrialOK

/-! ## Exact overlap and periodicity -/

section
variable [Cur]
variable (w : Trial) (f : Kit.Lens → TenF)

lemma hear_inner : hearTen w .inner f = xAlbum.write (rope w) f := by
  funext y
  unfold hearTen listen
  rw [ite_eq_left (show maps .inner y from trivial)]
  exact congrFun (pullTen_id (xAlbum.write (rope w) f)) _

lemma hear_outer {y : X 4} (hm : maps .outer y) :
    hearTen w .outer f y = pullTen (cross .outer) (hearTen w .inner f) y := by
  rw [hear_inner]
  unfold hearTen listen
  rw [ite_eq_left hm]
  rfl

lemma hear_overlap (s : Side) :
    EqOn (hearTen w s f) (pullTen (cross s) (hearTen w s.other f)) over := by
  intro y hy
  cases s with
  | outer => exact hear_outer w f (over_rad hy)
  | inner =>
    refine (cross_double (s := .inner) hy _).symm.trans ?_
    exact congrArg (inFrame (jac (cross .inner) y))
      (hear_outer w f (over_rad (cross_over hy))).symm

lemma song_overlap (s : Side) :
    EqOn (song w s) (pullTen (cross s) (song w s.other)) over :=
  hear_overlap ..

end

lemma offset_shift [Cur] (l : Kit.Lens) (j : ℤ) :
    (xAlbum (l.shift j)).offset = (xAlbum l).offset + X.cons (j * Δ) 0 := by
  have e : (l.shift j).t = l.t + j * Δ := by
    let t := ((wire l.track).leg l.index).t
    change t + ((l.epoch + j : ℤ) : ℝ) * Δ = t + l.epoch * Δ + j * Δ
    rw [Int.cast_add, add_mul, ← add_assoc]
  change X.cons ((l.shift j).t) 0 = X.cons l.t 0 + _
  rw [e, ← X.cons_add, add_zero]

omit [Epoch] in
lemma master_jac_periodic (s : Side) (t : ℝ) : Periodic (jac (toMaster s)) t := by
  cases s
  · simp only [toMaster]
    intro z; rw [jac_id, jac_id]
  · exact cross_jac_tick .outer t

/-- A tape-indexed family respects the echoes at period T. -/
def Echo (T : ℋ ℝ) {F : Type} (f : ℋ (Kit.Lens → F)) : Prop :=
  Ev (∀ j : ℤ, j * Δ = T → ∀ l : Kit.Lens, l.Ok → f (l.shift j) = f l)

lemma Echo.map {F G : Type} {f : ℋ (Kit.Lens → F)} (h : Echo T f) (q : ℋ (F → G)) :
    Echo T (fun l => q (f l)) :=
  Ev.mono h fun h j hj l hl => congrArg q (h j hj l hl)

lemma Echo.ap {F G : Type} {f : ℋ (Kit.Lens → F → G)} {g : ℋ (Kit.Lens → F)}
    (h : Echo T f) (k : Echo T g) : Echo T (fun l => f l (g l)) :=
  Ev.mono (Ev.and h k) fun h j hj l hl => congr (h.1 j hj l hl) (h.2 j hj l hl)

-- Avoid defeq comparing survey data between distinct lenses during replay.

lemma span_track [Cur] (l k : Kit.Lens) (e : l.track = k.track) : spanOf l = spanOf k :=
  congrArg (ribbonSpan ∘ lensPrice) e

lemma echo_span : Echo T spanOf :=
  Ev.all fun j _ l _ => span_track (l.shift j) l rfl

namespace TrialOK
variable [WallDay] (h : TrialOK T w)
include h

lemma echo_rope : Echo T (rope w) :=
  Ev.mono h.run.echo fun e j hj l hl => (e j 1 (by simp [hj]) l hl).1

lemma echo_leaf : Echo T (leaf w) :=
  Ev.mono h.run.echo fun e j hj l hl => (e j 1 (by simp [hj]) l hl).2

lemma period_write {F : Type} [Zero F] [MulActionWithZero ℝ F] {f : ℋ (Stack F)}
    (hf : Echo T f) : Ev (Periodic (xAlbum.write (rope w) f) T) := by
  have e := h.echo_rope
  unfold Echo at e hf
  evt [h.period, e, Tide.shop.echo, h.sound, hf] with p e hi snd hf
  obtain ⟨n, _, hn⟩ := p
  let j := (n : ℤ)
  have hj : j * Δ = T := by simp only [j, Int.cast_natCast, hn]
  apply snd.periodic (fun l l' => l' = l.shift j)
  · exact fun l hl => ⟨l.shift j, hl, rfl⟩
  · exact fun l hl => ⟨l.shift (-j), hl, by simp [Kit.Lens.shift]⟩
  rintro l hl _ _ rfl
  refine ⟨span_track (l.shift j) l rfl, (hi l hl j).2.2.2, ?_, e j hj l hl, hf j hj l hl⟩
  rw [offset_shift, hj]

set_option backward.isDefEq.respectTransparency.types false in
lemma period_listen {F : Type} [Zero F] [MulActionWithZero ℝ F] {f : ℋ (Stack F)}
    (hf : Echo T f) (s : Side) : Ev (Periodic (listen w s f) T) := by
  evt [h.period_write hf] with p
  intro z
  cases s
  · simpa only [listen, maps, ite_true, toMaster] using! p z
  simp only [listen, maps, rad_add, toMaster, cross_tick, p.neg (cross .outer z)]

lemma period_hearCov {f : ℋ (Kit.Lens → VecF)} (hf : Echo T f) (s : Side) :
    Ev (Periodic (hearCov w s f) T) := by
  evt [h.period_listen hf s] with p
  intro z
  rw [hearCov, master_jac_periodic s T z, p z]
  rfl

lemma period_song (s : Side) : Ev (Periodic (song w s) T) := by
  have g : Echo T (rootWave w) :=
    ((h.echo_rope.map (fun r s m => r.wave s m 0)).ap echo_span).ap h.echo_leaf
  evt [h.period_listen g s] with p
  intro z
  unfold song hearTen
  rw [master_jac_periodic s T z, p z]

end TrialOK

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
