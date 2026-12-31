module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensKick
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdLensMates
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Stencil
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow

/-!
# Interior bundle motion

Internal implementation of the lens optics, ELens.8–9.
Here we set up core phase space and ODE, prove differentiated
solution bounds and carry along parallel transport.

We work in the `Lab` of `Kick`, with u as independent variable. Main steps:

* Explicit regular root for the null constraint; `NearFlat` comparison to flat data.
* Force estimate after applying the kick law. Interpolate to get the core ODE
  symbol estimate `Core.law_sym`.
* Add parallel transport and get short motion bounds (`Core` `run_gap`, `link_gap`).
* Return to cylinder variables (`emit` etc.) and get differentiated estimates.

Core ODE variables vs null trajectories: `trajectory_pair` for basic identities;
exact identification with rays (and transport) is in `Follow`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom
open scoped Accelerate

public section
noncomputable section

section
namespace Gauge
open Filter Topology

-- Mixed composition estimates (used again when assembling ray maps).

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Axes E ι]

variable {P : Gauge} {f : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)}
  {d : ℋ (κ → ℝ)} {s : ℋ ℝ}

/-- Absorb fixed size constants, like products of unit sizes, back into 1. -/
lemma Sym.absorb_const {a : ℝ} (h : P.Sym ⊤ f x c a) : P.Sym ⊤ f x c 1 :=
  h.mono (.const a)

/-- Reversed-argument composition to aid elaboration. -/
lemma Fits.then_sym [Axes F κ] [Fintype κ]
    (hf : P.Fits ⊤ f x c d) {g : ℋ (F → G)}
    (hg : P.Sym ⊤ g (f x) d s) :
    P.Sym ⊤ (g ∘ f) x c s :=
  hg.comp hf

lemma Fits.then_drift [Axes F κ] [Fintype κ]
    (hf : P.Fits ⊤ f x c d) {g : ℋ (F → G)}
    (hg : P.Drift ⊤ g (f x) d s) :
    P.Drift ⊤ (g ∘ f) x c s :=
  hg.comp hf

lemma Fits.pd_chain [Axes F κ] [Fintype κ] {g : ℋ (F → G)}
    (hf : P.Fits ⊤ f x c d) (hu : UCAt ⊤ g (f x))
    (hg : ∀ j, P.Sym ⊤ (pd j g) (f x) d 1) {i}
    (hi : P.Sym ⊤ (pd i f) x c s) :
    P.Sym ⊤ (pd i (g ∘ f)) x c s := by
  have a := (hf.then_sym (Sym.fderiv_of_pd hg)).eval hi
  simp only [one_mul] at a
  apply a.congr
  evt [hf.uc 1 le_top, hu 1 le_top] with b c
  filter_upwards [b.ev (by simp), b.continuousAt.eventually (c.ev (by simp))]
    with y u v using StableAttractors.pd_chain _ v.diff1 u.diff1

end Gauge
end

/-!
## Phase space in the core

Use u as independent variable and normalized coordinates y,w of
position and spatial momentum. The omitted momentum component is given
by the nearby (small) root of the null constraint. We also subtract off
the kick, making the Hamilton ODE of entirely subpower size.
A `Shot` encodes (u,y,w) here. "Spatial" means tangent to u sections,
no spacelikeness implied.
-/

namespace Lens.Lab
open scoped Dominance EvRW Price
open Ribbon Ep Filter Topology

lemma wins_sign (y : ℋ ℝ) {x : ℋ ℝ} (a : Ev (|x - y| < y)) : Ev (0 < x) :=
  a.mono fun h => by linarith only [(abs_lt.mp h).1]

-- Carry the full optical-lab context throughout.

set_option linter.unusedSectionVars false
variable [Epoch] [Ladder] [Lab] [Ready]
open Gauge
open Transmit (scr extZ)

@[expose] section
variable [Cur]

-- Spatial index i : Fin 3, corresponding to i.succ in spacetime.
-- Convert to the basis of the leg's frame.

def unitD (i : Fin 3) := if i = 2 then -aim.a0⁻¹ else 1

/-- Designed momentum kick. -/
def hit (y : X 3) := extZ (design.grad txJ (scr y))

/-- Spatial offset (before multiplying by aperture radius). -/
def pixel (y : X 3) := X.cons 0 (fun i => unitD i * y i)

/-- Fermi position. -/
def loc (p : Shot) := ax p.1 + L • pixel p.2.1

-- Cylinder position and Jacobian

def here (p : Shot) := window (loc p)
def optics (p : Shot) := jac window (loc p)

-- Reference speed

def base (p : Shot) := aim.a p.1

/-- Actual normalized variables after putting back the kick. -/
def coords (p : Shot) := design.impulse txJ (V p.1) p.2

/-- Momentum before restoring the (small) time component. -/
def pencil (p : Shot) : X 4 :=
  base p • flatM 0 +
    L • X.cons 0 (fun i => (unitD i)⁻¹ * (coords p).2 i)

-- Restore u momentum via quadratic formula (divisor in fixP positive and order 1
-- modulo subpowers; formula also works at zero uu inverse)

def cross (p : Shot) := (quad (loc p)).mv (pencil p)
def defect (p : Shot) := (quad (loc p)).bil (pencil p) (pencil p)
def disc (p : Shot) := cross p 0 ^ 2 - quad (loc p) 0 0 * defect p
def fixP (p : Shot) := -defect p / (cross p 0 + Real.sqrt (disc p))

-- Momentum, raised momentum, velocity in u parametrization

def momentum (p : Shot) := pencil p + fixP p • axis (X 4) 0
def vel (p : Shot) := (quad (loc p)).mv (momentum p)
def dir (p : Shot) := (vel p 0)⁻¹ • vel p

/-- Rate of change of spatial momentum in u parametrization. -/
def pushP (p : Shot) (i : Fin 3) :=
  (vel p 0)⁻¹ * ((pd i.succ still (loc p)).bil (vel p) (vel p) / 2)

/-- Its principal axis term. -/
def pushBase (u : ℝ) (i : Fin 3) :=
  deriv aim.a u * flatM 0 i.succ

def vy (p : Shot) : X 3 :=
  fun i => dir p i.succ / (unitD i * L)

-- Rate of normalized section momentum, minus fast kick term.
-- To give w′ in law we must also subtract the rate due to the
-- moving kick argument.

def scaled (p : Shot) (i : Fin 3) :=
  unitD i / L * (pushP p i - pushBase p.1 i) - W p.1 * hit p.2.1 i

/-- The core ODE. -/
def law (p : Shot) : Pose :=
  (vy p, scaled p - V p.1 • (fderiv ℝ hit p.2.1 (vy p)))

/-- Costs in core variables. -/
def fire := ℓ⁻¹ ^ 2
def rates := Shot.rates fire 1
end

attribute [price_unfold] fire

/-- Core domain: shutter time and subpower normalized state. -/
structure Core (p : ℋ Shot) : Prop where
  u : OpenU p.1
  state : p.2 ≲ 1

/-! ### First symbol estimates and validity of coordinate changes -/

variable {p : ℋ Shot}

lemma loc0 [Cur] (p : Shot) : loc p 0 = p.1 := by simp [loc, pixel, ax]

lemma locN [Cur] (p : Shot) (i) : loc p i.succ = L * (unitD i * p.2.1 i) := by
  simp [loc, pixel, ax]

lemma unit_size (i) : K.Mag 0 (unitD i) := by
  by_cases h : i = 2 <;> simp only [unitD, h, ↓reduceIte] <;>
    dominance only [Ready.focus.a0]

lemma unit_dom (i) : unitD i ≲ 1 := by dominance only [unit_size i]

lemma unit_inv (i) : (unitD i)⁻¹ ≲ 1 := by dominance only [unit_size i]

lemma unit_ne : Ev (∀ i, unitD i ≠ 0) := by
  have a : Ev (aim.a0 ≠ 0) := by dominance only [Ready.focus.a0]
  evt [a]; intro i; unfold unitD; split <;> simp [a]

lemma rate_bot (i) : (1 : ℋ ℝ) ≲ rates i := by
  cases i
  · change (1 : ℋ ℝ) ≲ fire; pay []
  · exact .refl

lemma OpenU.span {u : ℋ ℝ} (h : OpenU u) : u ≲ shutter := by
  have := h.active
  unfold Active at this
  dominance

lemma hit_sym {y : ℋ (X 3)} (hy : y ≲ 1) :
    K.g.Sym ⊤ hit y (fun _ => 1) 1 := by
  have d : Transmit.kickOf txJ design ≲ 1 := by
    apply Dom.pi; intro i; unfold Transmit.kickOf
    dominance only [Ready.coeff (i.val+1)]
  simpa only [Transmit.force_leg] using!
    Transmit.force_sym (Sym.const d) (Transmit.sym_id hy)

private lemma hit_unit [Cur] (i : Fin 3) (y : X 3) :
    unitD i * hit y i = hit y i := by
  fin_cases i <;> simp [unitD, hit, extZ]

lemma pixel_bd {y : ℋ (X 3)} (hy : y ≲ 1) : pixel y ≲ 1 := by
  apply Dom.cons Dom.zero
  apply Dom.pi; intro i
  dominance only [unit_size i, hy.coord i]

lemma pixel_screen [Cur] (y : X 3) : xx (pixel y) = scr y := by
  funext i; fin_cases i
  · change 1 * y 0 = y 0; rw [one_mul]
  · change 1 * y 1 = y 1; rw [one_mul]

lemma W_sym (u : ℋ ℝ) : K.g.Sym ⊤ W u (fun _ => shutter⁻¹) shutter⁻¹ :=
  (Shutter.W_sym (Ev.all shutter_pos) u).of_ordinary

lemma V_sym (u : ℋ ℝ) : K.g.Sym ⊤ V u (fun _ => shutter⁻¹) 1 :=
  (Shutter.V_sym (Ev.all shutter_pos) u).of_ordinary

lemma drift_time : K.g.Drift ⊤ Prod.fst p rates fire⁻¹ :=
  Drift.coord_self (Sum.inl ()) (by change (1 : ℋ ℝ) ≲ _ * fire; pay [])

lemma sym_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (ℝ → E)}
    {r s : ℋ ℝ} (hf : K.g.Sym ⊤ f p.1 (fun _ => r) s) (hr : r ≲ fire) :
    K.g.Sym ⊤ (fun y => f y.1) p rates s :=
  hf.comp (drift_time.fits (fun _ => by pay [hr]))

namespace Core
variable (h : Core p)
include h

/-- Valid throughout the core implies valid in a neighborhood. -/
lemma nhds {P : ℋ (Shot → Prop)}
    (hp : ∀ x : ℋ Shot, Core x → Ev (P x)) :
    Ev (∀ᶠ x in 𝓝 p, P x) := by
  have a : Ev (∀ x, ‖x-p‖ < L → P x) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun d => hp x ?_
    have b : x-p ≲ L := by dominance only [d]
    have b1 : x.1-p.1 ≲ L := b.fst
    have b2 : x.2-p.2 ≲ L := b.snd
    exact ⟨h.u.add _ (by pay [b1]), by pay [b2, h.state]⟩
  evt [a]
  filter_upwards [Metric.ball_mem_nhds p L_pos] with x d
  exact a x (by simpa [Metric.mem_ball, dist_eq_norm] using d)

lemma bd : p ≲ 1 :=
  Dom.prodMk (h.u.span.trans (by pay [])) h.state

lemma disk : Disk (loc p) := h.u.aperture (pixel_bd h.state.fst)

lemma base_sym : K.g.Sym ⊤ base p rates 1 :=
  sym_time h.u.focus.speed (by pay [])

lemma base_pos : Ev (0 < base p) := h.u.focus.a_pos

lemma base_size : K.Mag 0 (base p) := h.u.speed

lemma state_sym : K.g.Sym ⊤ Prod.snd p rates 1 :=
  ((Transmit.sym_id h.bd).cost rate_bot).snd

lemma hit_here : K.g.Sym ⊤ (fun y => Lab.hit y.2.1) p rates 1 :=
  (hit_sym h.state.fst).comp (f := fun y : Shot => y.2.1) h.state_sym.fst.drift.fits_one

lemma coords_sym : K.g.Sym ⊤ coords p rates 1 :=
  h.state_sym.fst.prodMk (h.state_sym.snd.add
    ((sym_time (V_sym p.1) (by pay [])).smul h.hit_here).absorb_const)

lemma loc_space (i : Fin 3) : K.g.Sym ⊤ (fun y => loc y i.succ) p rates L := by
  simp only [locN]
  exact ((Sym.const Dom.refl).mul
    ((Sym.const (unit_dom i)).mul (h.state_sym.fst.apply i))).mono (by dominance only)

lemma fits : K.g.Fits ⊤ loc p rates fast := by
  apply Fits.of_coord; intro i
  change ∃ t : ℋ ℝ, K.g.Drift ⊤ (fun y => loc y i) p rates t ∧ _
  cases i using Fin.cases
  · simp only [loc0]
    exact ⟨_, drift_time, by simp only [fast, X.cons_zero]; pay []⟩
  · exact ⟨_, (h.loc_space _).drift, by simp only [fast, X.cons_succ]; pay []⟩

lemma optics_sym : K.g.Sym ⊤ optics p rates 1 := h.disk.window_jac.comp h.fits

lemma here_reg : UCAt ⊤ here p := h.disk.window_reg.comp h.fits.uc

lemma loc_axis : loc p - ax p.1 ≲ L := by
  simp only [loc, add_sub_cancel_left]
  pay [pixel_bd h.state.fst]

lemma qsym : K.g.Sym ⊤ (fun y => quad (loc y)) p rates 1 := h.disk.quad_sym.comp h.fits

lemma pencil_gap :
    K.g.Sym ⊤ (fun y => pencil y - base y • flatM 0) p rates L := by
  simp only [pencil, add_sub_cancel_left]
  refine ((Sym.const Dom.refl).smul (t := 1) ?_).mono (by dominance only)
  apply Sym.pi; intro i; cases i using Fin.cases
  · exact Sym.zero
  · exact ((Sym.const (unit_inv _)).mul (h.coords_sym.snd.apply _)).absorb_const

lemma pencil_sym : K.g.Sym ⊤ pencil p rates 1 := by
  have b : K.g.Sym ⊤ (fun y => base y • flatM 0) p rates 1 :=
    (h.base_sym.smul (Sym.fixed _)).absorb_const
  simpa only [sub_add_cancel] using (h.pencil_gap.mono (by pay [])).add b

lemma cross_sym : K.g.Sym ⊤ cross p rates 1 :=
  (h.qsym.mv h.pencil_sym).absorb_const

lemma defect_sym : K.g.Sym ⊤ defect p rates 1 :=
  (h.qsym.bil h.pencil_sym h.pencil_sym).absorb_const

end Core

/-! ### Null root: precision and symbols -/

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma flatM_row : flatM 0 = flatM.mv (axis (X 4) 0) := by
  funext i
  rw [Mat.mv_axis_apply]
  exact sheetM_symm 0 0 i

omit [Epoch] [Ladder] [Lab] [Ready] in
lemma flatM_raise (b : ℝ) : flatM.mv (b • flatM 0) = b • axis (X 4) 0 := by
  rw [Mat.mv_smul, flatM_row, ← Mat.mm_mv, flatM_mm, Mat.one_mv]

/-- Inputs match flat data to precision s (for core, s=L; will reuse for sharper
entrance estimate). -/
structure NearFlat (p : ℋ Shot) (s : ℋ ℝ) : Prop where
  matrix : K.g.Mates s (quad (loc p)) flatM
  row : K.g.Mates s (pencil p) (base p • flatM 0)

variable {s : ℋ ℝ}

private lemma NearFlat.raised (n : NearFlat p s) :
    K.g.Mates s (cross p) (base p • axis (X 4) 0) := by
  simpa only [flatM_raise] using! n.matrix.mv n.row

private lemma NearFlat.defect_bd (n : NearFlat p s) : defect p ≲ s :=
  (n.matrix.bil n.row n.row).diff.congr (by
    evt []
    simp only [defect, Mat.bil_eq_dot, flatM_raise, dotProduct_smul]
    simp [dotProduct, show flatM 0 0 = 0 from sheetM_00 0])

namespace Core
variable (h : Core p)
include h

lemma near_flat : NearFlat p L where
  matrix := ⟨h.qsym.val, .const _, h.disk.qflat (by pay []) (by simpa only [loc0] using h.loc_axis)⟩
  row := .of_left h.pencil_sym.val h.pencil_gap.val (by pay [])

lemma cross0_gap : cross p 0 - base p ≲ L := by simpa using h.near_flat.raised.diff.coord 0

lemma cross0_pos : Ev (0 < cross p 0) :=
  wins_sign (base p) (by pay [h.cross0_gap, h.base_size, h.base_pos])

lemma cross0_size : K.Mag 0 (cross p 0) := by
  pay [h.cross0_gap, h.base_size]

lemma disc_gap : disc p - cross p 0 ^ 2 ≲ L := by
  simp only [disc, sub_sub_cancel_left]
  dominance! only [h.near_flat.defect_bd, (h.qsym.val.coord 0).coord 0]

lemma disc_pos : Ev (0 < disc p) :=
  wins_sign (cross p 0 ^ 2) (by pay [h.disc_gap, h.cross0_size])

lemma disc_size : K.Mag 0 (disc p) := by
  pay [h.disc_gap, h.cross0_size]

lemma disc_sym : K.g.Sym ⊤ disc p rates 1 :=
  ((h.cross_sym.apply 0).pow 2).absorb_const.sub
    (((h.qsym.apply 0).apply 0).mul h.defect_sym).absorb_const

lemma denom_size : K.Mag 0 (cross p 0 + Real.sqrt (disc p)) := by
  dominance only [h.cross0_size, h.cross0_pos, h.disc_size, h.disc_pos]

lemma fix_sym : K.g.Sym ⊤ fixP p rates 1 := by
  have b := h.disc_sym.drift.sqrt (by dominance only [h.disc_size]) h.disc_pos
  exact (h.defect_sym.neg.div ((h.cross_sym.apply 0).add
      (b.mono (by dominance only [h.disc_size, h.disc_pos])))
    (by dominance only [h.denom_size])
    (by dominance only [h.denom_size])).absorb_const

lemma momentum_sym : K.g.Sym ⊤ momentum p rates 1 :=
  h.pencil_sym.add (h.fix_sym.smul (Sym.fixed _)).absorb_const

lemma vel_sym : K.g.Sym ⊤ vel p rates 1 :=
  (h.qsym.mv h.momentum_sym).absorb_const

lemma momentum_match (n : NearFlat p s) :
    K.g.Mates s (momentum p) (base p • flatM 0) := by
  refine Mates.trans ⟨h.momentum_sym.val, n.row.left, ?_⟩ n.row
  simp only [momentum, add_sub_cancel_left]
  have b {z : ℋ ℝ} (d : K.Mag 0 z) : (-defect p / z) • axis (X 4) 0 ≲ s := by
    dominance! only [n.defect_bd, d]
  exact b h.denom_size

lemma vel_match : K.g.Mates L (vel p) (base p • axis (X 4) 0) := by
  simpa only [flatM_raise] using! h.near_flat.matrix.mv (h.momentum_match h.near_flat)

/- Root algebra. -/

omit h in
private lemma root [Cur] (p : Shot)
    (hc : 0 < cross p 0) (hd : 0 < disc p) (hs : (quad (loc p)).Symm) :
    vel p 0 = Real.sqrt (disc p) ∧ (quad (loc p)).bil (momentum p) (momentum p) = 0 := by
  have e : fixP p * (cross p 0 + Real.sqrt (disc p)) = -defect p := by
    rw [fixP, div_mul_cancel₀ _ (by positivity)]
  have v : cross p 0 + fixP p * quad (loc p) 0 0 = Real.sqrt (disc p) := by
    apply mul_right_cancel₀ (show cross p 0 + Real.sqrt (disc p) ≠ 0 by positivity)
    linear_combination (norm := (unfold disc; ring)) quad (loc p) 0 0 * e - Real.sq_sqrt hd.le
  constructor
  · simpa only [vel, momentum, Mat.mv_add, Mat.mv_smul, Pi.add_apply,
      Pi.smul_apply, Mat.mv_axis_apply] using! v
  · simp only [momentum, Mat.bil_add_left, Mat.bil_add_right,
      Mat.bil_smul_left, Mat.bil_smul_right, Mat.bil_axis_axis]
    rw [hs.bil (pencil p) (axis (X 4) 0), Mat.bil_axis_left]
    linear_combination (norm := (unfold defect cross; ring)) e + fixP p * v

lemma root_eq : Ev (vel p 0 = Real.sqrt (disc p) ∧
    (quad (loc p)).bil (momentum p) (momentum p) = 0) := by
  evt [h.cross0_pos, h.disc_pos, h.disk.still_metric] with hc hd m
  exact root p hc hd m.isMetric.inv.symm

lemma vel_pos : Ev (0 < vel p 0) := by
  evt [h.root_eq, h.disc_pos] with e hd
  rw [e.1]; exact Real.sqrt_pos.mpr hd

lemma vel_size : K.Mag 0 (vel p 0) := by
  dominance only [h.root_eq.mono And.left, h.disc_size, h.disc_pos]

lemma null_near :
    Ev (∀ᶠ y in 𝓝 p, (quad (loc y)).bil (momentum y) (momentum y) = 0) :=
  h.nhds fun _ c => c.root_eq.mono And.right

lemma tick_sym : K.g.Sym ⊤ (fun y => (vel y 0)⁻¹) p rates 1 :=
  ((h.vel_sym.apply 0).inv (by dominance only [h.vel_size])
    (by dominance only [h.vel_size])).absorb_const

lemma dir_sym : K.g.Sym ⊤ dir p rates 1 :=
  (h.tick_sym.smul h.vel_sym).absorb_const

lemma dir0 : Ev (dir p 0 = 1) :=
  h.vel_pos.mono fun d => inv_mul_cancel₀ d.ne'

lemma dir_match : K.g.Mates L (dir p) (axis (X 4) 0) := by
  have a : K.g.Mates L (vel p 0) (base p) := by simpa using h.vel_match.coord 0
  have b := a.inv (by dominance only [h.vel_size]) (by dominance only [h.base_size])
  exact (b.smul h.vel_match).congr (Ev.all rfl)
    (h.base_pos.mono fun p => inv_smul_smul₀ p.ne' _)

/-! ### Vector field

`vy` bound by flat comparison. To bound `scaled`:

1. Reduce spatial force to the low metric's uu entry differentiated
   (after correcting the chart, spatial derivative error is small enough);
2. apply recovered kick;
3. handle central term by axis_force.

Then get all derivatives by interpolation (`renew`).
-/

private lemma box {y : ℋ Shot} (hy : K.g.Box rates (y-p) 1) : Core y where
  u := h.u.add _ (by
    have d : fire * (y.1 - p.1) ≲ 1 := hy (.inl ())
    pay [d])
  state := by
    have d := (Box.iso (t := 1) (Ev.all one_ne_zero)).mp hy.snd
    change y.2 - p.2 ≲ _ at d
    dominance only [d, h.state]

lemma renew {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (Shot → F)}
    {s : ℋ ℝ} (t : ℋ ℝ)
    (hf : ∀ y : ℋ Shot, Core y → K.g.Sym ⊤ f y rates t)
    (hb : ∀ y : ℋ Shot, Core y → f y ≲ s)
    (ht : t ≲ s * K.val ^ (10 : ℝ)) :
    K.g.Sym ⊤ f p rates s :=
  renew_box (fun i => by dominance only [rate_bot i])
    ⟨10, fun y hy => (hf y (h.box hy)).mono ht⟩ (fun y hy => hb y (h.box hy))

lemma vy_sym : K.g.Sym ⊤ vy p rates 1 := by
  apply Sym.pi; intro i
  have b : K.g.Sym ⊤ (fun y => dir y i.succ) p rates L :=
    h.renew _ (fun _ d => d.dir_sym.apply i.succ)
      (fun _ d => by simpa using d.dir_match.diff.coord i.succ) (by pay [])
  simp only [vy, div_eq_mul_inv]
  exact (b.mul (Sym.const Dom.refl)).mono (by pay [unit_size i])

private lemma push_low (i : Fin 3) :
    pushP p i - base p / 2 * slope i.succ (loc p) ≲ L := by
  have d : K.g.Mates L (pd i.succ still (loc p)) (pd i.succ low (loc p)) :=
    .of_left (h.disk.still_pd i.succ).val ((h.disk.d_gain i.succ).val.trans
      (by simp only [fast, X.cons_succ]; pay [])) (by pay [])
  refine ((d.bil h.dir_match h.vel_match).mul (.std (2⁻¹ : ℝ))).diff.congr ?_
  evt []
  simp only [pushP, slope, dir, Mat.bil_smul_left, Mat.bil_smul_right, Mat.bil_axis_axis]
  ring

private lemma kick (i : Fin 3) :
    (slope i.succ (loc p) - slope i.succ (ax p.1) -
      L * (boost p.1 * hit p.2.1 i)) ≲ L := by
  have v := pixel_bd h.state.fst
  have t (j) := screen_kick h.u v (Ev.all rfl) j
  simp only [pixel_screen] at t
  fin_cases i
  · exact t 0
  · exact t 1
  · simpa [loc, hit, extZ] using ruling_kick h.u v (Ev.all rfl)

private lemma push_error (i : Fin 3) :
    (pushP p i - pushBase p.1 i -
      base p / 2 * (L * (boost p.1 * hit p.2.1 i))) ≲ L := by
  have b : base p / 2 ≲ 1 := by dominance only [h.base_size]
  have d := b.mul (h.kick i)
  simp only [one_mul] at d
  apply (((h.push_low i).add (h.u.axis_force i.succ)).add d).congr
  evt []; unfold base pushBase; ring

private lemma scaled_bd (i : Fin 3) : scaled p i ≲ 1 := by
  have nz : Ev (aim.a0 ≠ 0) := by dominance only [Ready.focus.a0]
  have e : Ev (scaled p i =
      unitD i / L * (pushP p i - pushBase p.1 i -
        base p / 2 * (L * (boost p.1 * hit p.2.1 i))) +
      (aim.a p.1 - aim.a0) / aim.a0 * W p.1 * hit p.2.1 i) := by
    evt [nz]
    unfold scaled boost base
    field_simp [L_pos.ne']
    linear_combination L * W p.1 * aim.a p.1 * hit_unit i p.2.1
  pay! [e, h.push_error i, h.u.focus.speed_diff, Ready.focus.a0, (W_sym p.1).val,
    h.hit_here.val.coord i, unit_size i]

private lemma push_sym (i) : K.g.Sym ⊤ (fun y => pushP y i) p rates soft := by
  unfold pushP; simp only [div_eq_mul_inv]
  exact (h.tick_sym.mul
      ((((h.disk.still_pd i.succ).comp h.fits).bil h.vel_sym h.vel_sym).mul
        (Sym.fixed _))).mono (by pay [])

private lemma pushBase_sym (i) :
    K.g.Sym ⊤ (fun y => pushBase y.1 i) p rates soft := by
  have d := sym_time (p := p) (h.u.focus.speed.di ()) (by pay [])
  exact (d.mul (Sym.fixed _)).mono (by unfold soft; dominance only)

private lemma scaled_crude (i) :
    K.g.Sym ⊤ (fun y => scaled y i) p rates fire :=
  (((Sym.const Dom.refl).mul ((h.push_sym i).sub (h.pushBase_sym i))).mono
    (by pay [unit_size i])).sub
    (((sym_time (W_sym p.1) (by pay [])).mul (h.hit_here.apply i)).mono (by pay []))

lemma scaled_sym : K.g.Sym ⊤ scaled p rates 1 :=
  Sym.pi fun i => h.renew _ (fun _ d => d.scaled_crude i) (fun _ d => d.scaled_bd i)
    (by pay [])

/-- Core field, all differentiated estimates. -/
lemma law_sym : K.g.Sym ⊤ law p rates 1 := by
  have j := (hit_sym h.state.fst).drift.fderiv_one (l := ⊤) le_top
  have a := h.state_sym.fst.drift.fits_one.then_sym j
  exact h.vy_sym.prodMk (h.scaled_sym.sub
    ((sym_time (V_sym p.1) (by pay [])).smul (a.eval h.vy_sym)).absorb_const)

end Core

/-! ### Differential identity -/

lemma momentum_space [Cur] (i : Fin 3) (p : Shot) :
    momentum p i.succ = aim.a p.1 * flatM 0 i.succ +
      L * ((unitD i)⁻¹ * (p.2.2 i + V p.1 * hit p.2.1 i)) := by
  simp [momentum, pencil]; rfl

/-- The normalized ODE gives the position velocity and spatial momentum force. -/
lemma trajectory_pair {t : ℋ ℝ} {z : ℋ (ℝ → Pose)} (h : Core (t, z t))
    (hz : Ev (HasDerivAt z (law (t, z t)) t)) :
    Ev (HasDerivAt (fun u => loc (u, z u)) (dir (t, z t)) t ∧
      HasDerivAt (fun u => X.tail (momentum (u, z u))) (pushP (t, z t)) t) := by
  evt [h.dir0, hz, unit_ne, h.u.focus.speed.uc.diff le_top, (hit_sym h.state.fst).uc.diff le_top]
    with e hz hu b ht
  have d : HasDerivAt (fun u => (z u).1) (vy (t, z t)) t := hz.fst
  constructor <;> apply hasDerivAt_pi.mpr <;> intro i
  · cases i using Fin.cases
    · simp only [loc0, e]; exact hasDerivAt_id' t
    rename_i i
    simp only [locN]
    refine (((hasDerivAt_pi.mp d i).const_mul (unitD i)).const_mul L).congr_deriv ?_
    unfold vy; field_simp [hu i, L_pos.ne']
  · simp only [X.tail, momentum_space]
    have chain := ht.hasFDerivAt.comp_hasDerivAt_of_eq t d rfl
    have dh := hasDerivAt_pi.mp chain i
    have dw := hasDerivAt_pi.mp hz.snd i
    have dv : HasDerivAt V (W t) t := Shutter.V_deriv ..
    have prod := (b.hasDerivAt.mul_const (flatM 0 i.succ)).add
      (((dw.add (dv.mul dh)).const_mul (unitD i)⁻¹).const_mul L)
    refine prod.congr_deriv ?_
    simp only [law, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scaled, pushBase,
      Function.comp_apply]
    field_simp [hu i, L_pos.ne']
    ring

/-!
## Ray bundle motion in the hollow

Flow in Fermi coordinates together with cylinder parallel transport.
We include the latter in Fermi variables so that all terms are subpower.
-/

variable {q : ℋ (X 4)}

lemma in_time : OpenU rin :=
  ⟨7.5, by norm_num, by evt []; unfold rin; rw [abs_mul, abs_of_pos shutter_pos]; norm_num⟩

lemma out_time : OpenU rout :=
  ⟨7.5, by norm_num, by evt []; unfold rout; rw [abs_mul, abs_of_pos shutter_pos]; norm_num⟩

lemma OpenU.span_diff {u v : ℋ ℝ} (hu : OpenU u) (hv : OpenU v) :
    v-u ≲ shutter := hv.span.sub hu.span

/-! ### Location and cylinder metric -/

namespace Disk
variable (h : Disk q)
include h

lemma wnd_pd (i) : K.g.Sym ⊤ (pd i window) q fast 1 :=
  Sym.pi fun j => (h.window_jac.apply j).apply i

lemma wnd_drift : K.g.Drift ⊤ window q fast 1 :=
  Drift.of_pd_top h.window_reg fun i => (h.wnd_pd i).mono (by pay [fast_bot i])

lemma span : q ≲ shutter := by
  evrw [Ev.all (X.cons_tail q).symm]
  exact h.time.span.cons (by pay [h.width])

end Disk

lemma in_outside [Cur] : 3*shutter < |ax rin 0| := by
  change 3*shutter < |-7.5*shutter|
  price [shutter_pos]

lemma in_window [Cur] : window =ᶠ[𝓝 (ax rin)] patch := by
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.abs.eventually
    (lt_mem_nhds in_outside)] with y hy
  simp [window, correct, veil_off hy.le]

lemma entry_wall : Ev (wall rin = Ray.event design.t approach) := by
  evt [Ready.focus.entrance] with e
  rw [wall, rin, e, Ray.event, offset, ← X.cons_add, zero_add, add_zero]
  rfl

lemma entry_pos : Ev (window (ax rin) = Ray.event design.t approach) :=
  entry_wall.mono fun e => in_window.eq_of_nhds.trans e

@[expose] def light [Cur] (q : X 4) :=
  Real.exp (2 * (window q 0 - design.t))

/-- The cylinder metric in the window chart. -/
@[expose] def cyl [Cur] (q : X 4) := light q • still q

namespace Disk
open scoped PD
variable (h : Disk q)
include h

lemma wnd_site :
    window q - Ray.event design.t approach ≲ shutter := by
  have d := h.step in_time.axis 1 fun _ m =>
    ⟨m.window_reg.diff le_top, fun i => (m.wnd_pd i).val⟩
  evrw [← entry_pos]
  exact d.trans (by dominance only [h.span, in_time.axis.span])

lemma wnd_time : window q 0 - design.t ≲ shutter :=
  h.wnd_site.coord 0

lemma light_gap : light q - 1 ≲ shutter := by
  have d : Ev (|2 * (window q 0 - design.t)| ≤ 1) := by pay [h.wnd_time]
  have e : Ev (|light q - 1| ≤ 2 * |2 * (window q 0 - design.t)|) :=
    d.mono Real.abs_exp_sub_one_le
  dominance! only [e, h.wnd_time]

lemma light_size : K.Mag 0 (light q) := by pay [h.light_gap]

lemma light_sym : K.g.Sym ⊤ light q fast 1 := by
  have d : K.g.Sym ⊤ (fun y => window y 0 - design.t) q fast 1 :=
    ((h.wnd_drift.apply 0).sub (Drift.const design.t)).sym (by pay [h.wnd_time])
  exact ((Sym.fixed 2).mul d).absorb_const.drift.exp (by
    change light q ≲ 1
    dominance only [h.light_size])

lemma cyl_sym : K.g.Sym ⊤ cyl q fast 1 :=
  (h.light_sym.smul h.still_sym).absorb_const

lemma cyl_inv : K.g.Sym ⊤ (fun y => (cyl y).inv) q fast 1 := by
  simp only [cyl, Mat.inv_smul]
  exact ((h.light_sym.inv (by dominance only [h.light_size])
    (by dominance only [h.light_size])).smul h.quad_sym).absorb_const

lemma cyl_pd (i) : K.g.Sym ⊤ (pd i cyl) q fast 1 := by
  have e : Ev (pd i cyl =ᶠ[𝓝 q] fun y =>
      light y • pd i still y + (light y * (2 * pd i window y 0)) • still y) := by
    evt [h.window_reg 1 le_top, h.still_sym.uc 1 le_top] with a b
    filter_upwards [a.ev (by simp), b.ev (by simp)] with y a b
    unfold cyl light; pdiff
    rw [sub_zero, add_comm]
  refine Sym.congr ?_ e
  apply Sym.add
  · exact (h.light_sym.smul (h.still_pd i)).absorb_const
  exact ((h.light_sym.mul ((Sym.fixed 2).mul ((h.wnd_pd i).apply 0))).smul
    h.still_sym).absorb_const

lemma cyl_christ (k i j) : K.g.Sym ⊤ (fun y => christ cyl y k i j) q fast 1 := by
  simp only [raise_lc]
  apply Sym.sum; intro a _
  have d (u v w) := ((h.cyl_pd u).apply v).apply w
  exact (((h.cyl_inv.apply k).apply a).mul ((Sym.fixed (1/2:ℝ)).mul
    (((d i j a).add (d j i a)).sub (d a i j)))).absorb_const

lemma cyl_eq : Ev (pullMetric window realG =ᶠ[𝓝 q] cyl) := by
  evt [h.window_pull] with e
  filter_upwards [e] with y ey
  unfold cyl light; rw [← ey]
  unfold pullMetric physical Transmit.physical
  rw [Mat.smul_pull, smul_smul, ← Real.exp_add,
      show 2 * (window y 0 - design.t) + 2 * (design.t - window y 0) = 0 by ring,
      Real.exp_zero, one_smul]

end Disk

/-! ### Short flow -/

@[expose] def cable [Cur] (p : Shot) := conn cyl (loc p) (dir p)

namespace Core
variable (h : Core p)
include h

lemma cable_sym : K.g.Sym ⊤ cable p rates 1 := by
  unfold cable conn
  apply Sym.pi; intro i
  apply Sym.pi; intro j
  apply Sym.sum; intro a _
  exact ((h.fits.then_sym (h.disk.cyl_christ i a j)).mul (h.dir_sym.apply a)).absorb_const

end Core

private def bundle [Cur] (t : ℝ) (v : Pose × Mat 4) :=
  (law (t, v.1), -((cable (t, v.1)).mm v.2))

/-- Solution at p.1 given initial state p.2 at rin. -/
def run [Cur] (p : Shot) : Pose :=
  (Ode.flow bundle rin p.1 (p.2, Mat.one 4)).1

/-- Cylinder parallel transport along `run`, in window chart. -/
def link [Cur] (p : Shot) : Mat 4 :=
  (Ode.flow bundle rin p.1 (p.2, Mat.one 4)).2

@[expose] def step [Cur] (p : Shot) : Shot := (p.1, run p)

section Bundle

private local instance : Axes (Mat 4) (Fin (Module.finrank ℝ (Mat 4))) :=
  Axes.ofBasis (Module.finBasis ℝ (Mat 4))

private lemma bundle_sym (t : ℋ ℝ) (ht : OpenU t) (z : ℋ (Pose × Mat 4))
    (hz : z ≲ 1) :
    K.g.Sym ⊤ (Function.uncurry bundle) (t, z)
      (Sum.elim (fun _ => fire) (fun _ => 1)) 1 := by
  have h : Core (t, z.1) := ⟨ht, hz.fst⟩
  have idf := Fits.id (m := ⊤) (x := (t, z)) (P := K.g) (k := ⊤)
    (c := Sum.elim (fun _ => fire) (fun _ => 1))
  have st := idf.snd.drift (Ev.all one_ne_zero)
  simp only [inv_one] at st
  have f := idf.fst.prodMk st.fst.fits_one
  exact (f.then_sym h.law_sym).prodMk
    ((f.then_sym h.cable_sym).mm (st.sym hz).snd).neg.absorb_const

private lemma bundle_short (h : Core p) :
    Ev (Ode.Flows bundle rin p.1 (p.2, Mat.one 4)) ∧
      K.g.Sym ⊤ (fun y => (run y, link y) - (y.2, Mat.one 4)) p rates shutter := by
  have hd := in_time.span_diff h.u
  have hv (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc rin p.1))
      (y : ℋ (Pose × Mat 4)) (hy : Ev (‖y - (p.2, Mat.one 4)‖ ≤ |(1:ℝ)|)) :=
    bundle_sym t (in_time.between h.u ht) y (by
      dominance! only [hy, h.state.prodMk (.const (Mat.one 4))])
  have b := Ode.short_flow le_top (Ev.all one_ne_zero) hv (by pay []) (by pay [hd])
    (by pay [hd])
  refine ⟨b.flows, ?_⟩
  have d := b.joint shutter (by pay [hd]) (by pay [])
  exact Fits.then_sym ((Fits.const rin).prodMk (drift_time.fits_inv.prodMk
    (h.state_sym.drift.prodMk (.const _)).fits_one)) d

end Bundle

namespace Core
variable (h : Core p)
include h

lemma run_gap : K.g.Sym ⊤ (fun y => run y - y.2) p rates shutter :=
  (bundle_short h).2.fst

lemma link_gap : K.g.Sym ⊤ (fun y => link y - Mat.one 4) p rates shutter :=
  (bundle_short h).2.snd

lemma run_sym : K.g.Sym ⊤ run p rates 1 := by
  simpa using (h.run_gap.mono (by pay [])).add h.state_sym

lemma link_sym : K.g.Sym ⊤ link p rates 1 := by
  simpa using (h.link_gap.mono (by pay [])).add (Sym.fixed (Mat.one 4))

lemma stepped : Core (step p) := ⟨h.u, h.run_sym.val⟩

lemma step_fits : K.g.Fits ⊤ step p rates rates :=
  drift_time.fits_inv.prodMk h.run_sym.drift.fits_one

lemma runs : Ev (HasDerivAt (fun u => run (u, p.2)) (law (step p)) p.1) :=
  (bundle_short h).1.mono fun b => b.hasDerivAt.fst

lemma link_rate : Ev (HasDerivAt (fun u => link (u, p.2))
    (-((cable (step p)).mm (link p))) p.1) :=
  (bundle_short h).1.mono fun b => b.hasDerivAt.snd

end Core

lemma run_in [Cur] (v : Pose) : run (rin, v) = v := by simp [run, Ode.flow_self]

lemma link_in [Cur] (v : Pose) : link (rin, v) = Mat.one 4 := by simp [link, Ode.flow_self]

/-! ## Emitted rays (maps and bounds; ray identification later) -/

@[expose] section
variable [Cur]

/-- Full momentum in cylinder chart for state p. -/
def baton (p : Shot) := (optics p).inv.tp.mv (momentum p)

/-- Convert the normalized state p to cylinder time and pose. -/
def display (p : Shot) : Shot :=
  (here p 0, X.tail (here p), X.tail (baton p))

/-- Evaluate a core ray at u, given initial core state at rin.
Input `(u,v)` comprises core time u and normalized core launch state v. -/
def emit := display ∘ step

/-- World position of emitted ray. -/
def showAt := here ∘ step

/-- Parallel transport matrix from entrance. -/
def relay (p : Shot) :=
  ((optics (step p)).mm (link p)).mm (optics (rin, p.2)).inv
end

namespace Core
variable (h : Core p)
include h

lemma optics_rank : Ev ((optics p).det ≠ 0) := by
  unfold optics
  dominance only [h.disk.window_det]

lemma optics_inv : K.g.Sym ⊤ (fun y => (optics y).inv) p rates 1 := by
  apply h.optics_sym.mat_inv h.optics_rank
  have d : K.Mag 0 (optics p).det := h.disk.window_det
  simpa using h.optics_sym.val.mat_inv (b := 1) (by dominance only [d])

lemma baton_sym : K.g.Sym ⊤ baton p rates 1 :=
  (h.optics_inv.tp.mv h.momentum_sym).absorb_const

lemma loc_drift : K.g.Drift ⊤ loc p rates L := by
  apply Drift.pi; intro i
  cases i using Fin.cases
  · simp only [loc0]; exact drift_time.mono (by pay [])
  · exact (h.loc_space _).drift

lemma here_drift : K.g.Drift ⊤ here p rates L :=
  Drift.of_pd_top h.here_reg fun i =>
    h.fits.pd_chain h.disk.window_reg h.disk.wnd_pd
      (h.loc_drift.pd i le_top)

lemma traj_drift : K.g.Drift ⊤ showAt p rates L :=
  h.stepped.here_drift.comp h.step_fits

lemma traj_vel :
    Ev (HasDerivAt (fun u => showAt (u, p.2))
      ((optics (step p)).mv (dir (step p))) p.1) := by
  have d := trajectory_pair (z := fun u => run (u, p.2)) h.stepped h.runs
  evt [d, h.stepped.disk.window_reg.diff le_top] with d r
  rw [optics, jac_mv]
  exact r.hasFDerivAt.comp_hasDerivAt _ d.1

lemma emit_cov : K.g.Sym ⊤ (fun y => (emit y).2.2) p rates 1 :=
  Sym.pi fun i => (h.step_fits.then_sym h.stepped.baton_sym).apply i.succ

lemma emit_uc : UCAt ⊤ emit p :=
  UCAt.prod (h.traj_drift.apply 0).uc
    (UCAt.prod (UCAt.pi fun i => (h.traj_drift.apply i.succ).uc) h.emit_cov.uc)

lemma start : Core (rin, p.2) := ⟨in_time, h.state⟩

lemma relay_sym : K.g.Sym ⊤ relay p rates 1 := by
  have f : K.g.Fits ⊤ (fun y => (rin, y.2)) p rates rates :=
    (Fits.const rin).prodMk h.state_sym.drift.fits_one
  exact (((h.step_fits.then_sym h.stepped.optics_sym).mm h.link_sym).mm
    (f.then_sym h.start.optics_inv)).absorb_const

lemma metric_here : K.g.Sym ⊤ (realG ∘ here) p rates 1 := by
  have e : Ev (realG ∘ here =ᶠ[𝓝 p]
      fun y => (cyl (loc y)).pull (optics y).inv) := by
    evt [h.fits.uc.continuous, h.disk.cyl_eq, h.optics_sym.uc 1 le_top, h.optics_rank]
      with f e c d
    filter_upwards [f.eventually e, c.det.continuousAt.eventually_ne d] with y ey dy
    rw [← ey]
    exact (Mat.pull_inv_cancel _ dy).symm
  exact ((h.fits.then_sym h.disk.cyl_sym).pull h.optics_inv).absorb_const.congr e

lemma traj_metric : K.g.Sym ⊤ (realG ∘ showAt) p rates 1 :=
  h.step_fits.then_sym h.stepped.metric_here

end Core

lemma emit_in [Cur] (v : Pose) : emit (rin, v) = display (rin, v) := by
  simp [emit, step, run_in]

lemma emit_event [Cur] (p : Shot) :
    Ray.event (emit p).1 (emit p).2 = showAt p := X.cons_tail (showAt p)

end Lens.Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
