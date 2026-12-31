module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensFocus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT

/-!
# Calibrated force estimate

Internal implementation of the lens optics, ELens.6–8.
The module introduces the hypotheses `Lab.Ready`, regroups
the hollow metric estimates, derives the crucial elliptic renewal,
and proves `Lab.screen_kick` and `Lab.ruling_kick`.

The metric gauge change (`Lab.window` is the corrected chart),
flux argument, and radial Taylor method are designed to keep the
kick valid throughout the aperture, not just centrally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

local infix:50 " ≲ " => StableAttractors.Ep.K.g.Dom
open scoped Accelerate

/-!
## Tidal identity in lens coordinates

Here 0 is a distinguished coordinate (not necessarily temporal).
We isolate the transverse Hessian in components R_{0i0j}, keeping
a flux term differentiated in direction 0.
-/

noncomputable section
open scoped Dominance Est EvRW PD Price
public section
open scoped TensRing

section
namespace Lens

open Topology Filter

variable {g : X 4 → Mat 4} {x : X 4}

section
variable (h : MetricAt 2 g x)
include h

lemma compat (i a b : Fin 4) :
    pd i g x a b = lc g x a i b + lc g x b i a := by
  unfold lc
  tens_ring [pd_symm h.symm]

lemma lc_sym (i a b : Fin 4) : lc g x i a b = lc g x i b a := by
  unfold lc
  tens_ring [pd_symm h.symm]

lemma pd_lc (i a b c : Fin 4) :
    pd i (lc g) x a b c = ∑ k, (pd i g x a k * christ g x k b c +
      g x a k * pd i (christ g) x k b c) := by
  have e : lc g =ᶠ[𝓝 x] fun y a' b' c' => ∑ k, g y a' k * christ g y k b' c' :=
    (h.ev (by simp)).mono fun y hy => by funext a' b' c'; exact lower_lc hy.det ..
  rw [pd_congr i e]
  have hg := h.reg
  have hc : CAt 1 (christ g) x := christ_reg h.reg h.det
  pdiff
  rfl

lemma riem_lc (a b i j : Fin 4) :
    riem g x a b i j =
    pd i (lc g) x a j b - pd j (lc g) x a i b +
    ((∑ k, lc g x k j a * christ g x k i b) -
     (∑ k, lc g x k i a * christ g x k j b)) := by
  unfold riem curvature
  tens_ring [pd_lc h, compat h, lower_lc h.det]

lemma lc_reg : CAt 1 (lc g) x := by
  unfold lc
  est [h.reg]

lemma lc_diag (i a : Fin 4) : lc g x a a i = (1/2 : ℝ) * pd i g x a a := by
  unfold lc
  tens_ring [pd_symm h.symm]

lemma tidal (i j : Fin 4) :
    riem g x 0 i 0 j =
      -(1/2 : ℝ) * pd j (pd i g) x 0 0 + pd 0 (lc g) x 0 j i +
      ((∑ k, lc g x k j 0 * christ g x k 0 i) -
       (∑ k, lc g x k 0 0 * christ g x k j i)) := by
  have e : (fun y => lc g y 0 0 i) =ᶠ[𝓝 x] fun y => (1/2 : ℝ) * pd i g y 0 0 :=
    (h.ev (by simp)).mono fun _ hy => lc_diag hy ..
  have d := pd_congr j e
  have hg := h.reg
  have hc := lc_reg h
  pdiff at d
  rw [riem_lc h, d]
  tens_ring

-- Flux per component; m will be inverse metric.

lemma flux_comp (i j : Fin 4) (m : X 4 → Mat 4) (hm : CAt 1 m x) :
    pd 0 (fun y => m y i j * lc g y 0 j i) x -
      m x i j * ((1/2 : ℝ) * pd j (pd i g) x 0 0 + riem g x 0 i 0 j) =
    pd 0 m x i j * lc g x 0 j i -
      m x i j * ((∑ k, lc g x k j 0 * christ g x k 0 i) -
        (∑ k, lc g x k 0 0 * christ g x k j i)) := by
  have hc := lc_reg h
  pdiff
  rw [tidal h]
  tens_ring

lemma ric_zero :
    ric g x 0 0 = ∑ i : Fin 3, ∑ j : Fin 3, (g x).inv i.succ j.succ *
      riem g x 0 i.succ 0 j.succ := by
  have anti := riem_skew_left h
  have skew := riem_skew_right g x
  calc
    _ = ∑ i, ∑ j, (g x).inv i j * riem g x i 0 j 0 := by
      unfold ric riem
      tens_ring [h.isMetric.inv.symm, Mat.inv_mm_sum h.det]
    _ = ∑ i, ∑ j, (g x).inv i j * riem g x 0 i 0 j := by
      tens_ring [anti, skew]
    _ = _ := by
      simp only [Fin.sum_univ_succ (n := 3)]
      tens_ring [anti, skew]

end

/-! ## Axis shape

`sheetM h` is the host metric at the waist: flat null frame with
possibly nonzero uu entry.
-/

open Ribbon

@[expose] def sheetM (h : ℝ) : Mat 4 :=
  fun i j =>
    let d (a b : Fin 4) : ℝ := if a = b then 1 else 0
    d i j + h * d i 0 * d j 0 - (d i 0 + d i 3) * (d j 0 + d j 3)

/-- Flat metric. -/
@[expose] def flatM : Mat 4 := sheetM 0

lemma flatM_mm : flatM.mm flatM = Mat.one 4 := by
  let v (i : Fin 4) : ℝ := (if i = 0 then 1 else 0) + (if i = 3 then 1 else 0)
  have n : ∑ i, v i * v i = 1 + 1 := by simp +decide [v, Fin.sum_univ_succ]
  have h (i j) : flatM i j = (if i = j then 1 else 0) - v i * v j := by
    simp [flatM, sheetM, v]
  funext i j; unfold Mat.mm Mat.one
  tens_ring [h, n]

lemma flatM_inv : flatM.inv = flatM :=
  Mat.inv_eq_left_inv flatM_mm

lemma flatM_det : flatM.det ≠ 0 :=
  Mat.det_ne_of_left_inv flatM_mm

lemma sheetM_col_last (h : ℝ) (i) : sheetM h i 3 = -(if i = 0 then 1 else 0) := by
  simp [sheetM]

lemma sheetM_00 (h : ℝ) : sheetM h 0 0 = h := by simp [sheetM]

lemma sheetM_symm (h : ℝ) : (sheetM h).Symm := by
  intro i j; unfold sheetM; tens_ring

lemma sheetM_sub (h k : ℝ) (i j) (hij : i ≠ 0 ∨ j ≠ 0) :
    sheetM h i j = sheetM k i j := by
  rcases hij with h | h <;> simp [sheetM, h]

lemma flatM_trace (z : Mat 4) :
    ∑ i : Fin 3, ∑ j : Fin 3, flatM i.succ j.succ * z i.succ j.succ =
    z (tx 0) (tx 0) + z (tx 1) (tx 1) := by
  simp +decide [Fin.sum_univ_succ, flatM, sheetM, tx]

lemma sheetM_of {g : Mat 4}
    (hs : g.Symm) (h0 : g 0 3 = -1) (h3 : g 3 3 = 0)
    (ht : ∀ i j, g i (tx j) = if i = tx j then 1 else 0) :
    g = sheetM (g 0 0) := by
  have htx (i j) : g i (tx j) = sheetM (g 0 0) i (tx j) := by
    simp [ht, sheetM, tx_ne_zero, tx_ne_last]
  funext i j
  cases j using tx_cases
  · cases i using tx_cases
    · rw [sheetM_00]
    · rw [hs, htx, sheetM_symm]
    · rw [hs, h0, sheetM_symm, sheetM_col_last, ite_eq_left rfl]
  · exact htx ..
  · cases i using tx_cases
    · rw [h0, sheetM_col_last, ite_eq_left rfl]
    · rw [hs, htx, sheetM_symm]
    · simp [h3, sheetM_col_last]

lemma turn_ax (O : Mat 2) (u : ℝ) : turn O (ax u) = ax u := by
  have h : xx (ax u) = 0 := by funext i; simp [xx, ax, tx]
  funext i
  cases i using tx_cases
  · rfl
  · rw [turn_tx, h, Mat.mv_zero]
    exact (congrFun h _).symm
  · rfl

end Lens
end

/-!
## A single leg: hypotheses

This is an internal module, defining fixed data and hypotheses
convenient for proving the single-leg optical results generally
before feeding the construction.

In particular `design` is an ideal leg in `model` (the station field),
`host` the comparable nice host, `realG` the actual nice metric at
any stage of the application. `tube` and `fields` are as in the Ribbon
construction in master coordinates centered about the bend time.
-/

@[expose] section

namespace Lens

open Ribbon
open Ep (K H waist aperture shutter diffB)
open Filter Topology

/-- Fixed data for the single-leg argument. -/
class Lab [Epoch] where
  design : ℋ Leg
  /-- station, nice host, actual field -/
  model : ℋ Field
  host : ℋ Field
  realG : ℋ Field
  priceH : ℝ
  tube : ℋ Tube
  fields : ℋ Fields
  aim : ℋ Focus
  price : priceH ∈ Set.Icc 0.80 0.98

namespace Lab

variable [Epoch] [Lab]

-- Units: waist, aperture, period-scale, entrance, exit,
-- soft derivative cap (slightly more expensive than inverse shutter).

def ℓ [Cur] := waist priceH
def L [Cur] := aperture priceH
def lam [Cur] := diffB * ℓ^2
def rin [Cur] := -7.5 * shutter
def rout [Cur] := 7.5 * shutter
def soft [Cur] := H.val ^ (0.0001 : ℝ)

section
attribute [price_unfold] ℓ L lam rin rout soft
variable [Cur]

/-- Costs on the hollow disk for p,h. -/
def pCap : X 4 := ixt soft (fun _ => ℓ⁻¹) soft
def sly : X 4 := X.cons soft (fun _ => ℓ⁻¹)
def hCap : Fin 4 ⊕ Unit → ℝ := Sum.elim sly (fun _ => 1)
/-- Fermi cost including phase derivatives -/
def fast : X 4 := X.cons (ℓ⁻¹^2) (fun _ => ℓ⁻¹)

/-- translation master → global -/
def offset := X.cons design.t (0 : X 3)
def bend := design.event model
def approach := design.before host
/-- Master optical time read in global coordinates. -/
def U (x : X 4) := aim.U (x-offset)
def wall (u : ℝ) := aim.guide tube u + offset
def sep (x : X 4) :=
  aim.Y (x-offset) - aim.Y (aim.guide tube (U x))

/-- Original Fermi chart, in global cylinder -/
def patch (q : X 4) := tube.mapX aim.O q + offset

def rawMaster := tube.base.g
def niceMaster := natural (fun x => host (x+offset))
def physical := Transmit.physical realG design.t

-- Host, mean perturbation, and oscillatory profile, pulled back;
-- low = G + P, rad = actual physical metric in this patch.

def G := tube.gX aim.O
def P := tube.pX aim.O fields
def osc := tube.hX aim.O fields
def low := aim.low tube fields
def rad := pullMetric patch physical

-- Shutter profile, cumulative profile, taper.

def W := Shutter.W shutter
def V := Shutter.V shutter
def tp := Shutter.T shutter ℓ

end

/-- Power-near any stage of the ideal leg. -/
def Halo (x : ℋ (X 4)) : Prop :=
  ∃ u θ : ℋ ℝ, Ev (design.Stage u θ) ∧
    ¬ K.Lo 0 (x - Ray.event u (design.pose model u θ))

/-- Power-near bend. -/
def Near (x : ℋ (X 4)) : Prop :=
  ¬ K.Lo 0 (x - bend)

def Hollow (q : ℋ (X 4)) : Prop :=
  Active (q 0) ∧ Ev (‖X.tail q‖ ≤ ℓ/4)

/-- Geometry and envelope information over the hollow. -/
structure Glass (q : ℋ (X 4)) : Prop where
  ambient :
    K.g.Sym ⊤ G q (fun _ => soft) 1
  gm : Ev (MetricAt 2 G q)
  rm : Ev (MetricAt 2 rad q)
  ric : K.Negl (ric rad q)
  jac_patch : K.g.Sym ⊤ (jac patch) q (fun _ => soft) 1
  uc_patch : UCAt ⊤ patch q
  back : Ev (∀ᶠ z in 𝓝 q, tube.back (tube.mapX aim.O z) = turn aim.O z)
  rank : K.Mag 0 (jac patch q).det
  p : K.g.Sym ⊤ P q pCap (soft * ℓ * tp (q 0) ^ 2)
  p_rest (i j : Fin 4) (h : i ≠ 0 ∨ j ≠ 0) :
    K.g.Sym ⊤ (fun y => P y i j) q pCap (soft * ℓ^2 * tp (q 0) ^ 2)
  p_step (i : Fin 2) :
    pd (tx i) P q 0 0 - pd (tx i) P (ax (q 0)) 0 0 ≲ 1
  mixed (i : Fin 2) :
    K.Bd 0 (pd 3 (pd (tx i) P) q 0 0)
  h (ψ : ℋ ℝ) :
    K.g.Sym ⊤ osc (q, ψ) hCap
      (soft * ℓ ^ (1.5 : ℝ) * tp (q 0))
  h_rest (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (ψ : ℋ ℝ) :
    osc (q, ψ) i j ≲ soft * ℓ ^ (2.5 : ℝ)
  mean : Ev (Cyc.mean osc q = 0)
  actual :
    K.g.Sym ⊤ (fun y => rad y - low y - osc (y, y 0 / lam)) q fast
      (ℓ ^ 10)

/-- Hypotheses on the halo. Non-agreement of actual metric with host
(as germs) can only happen near bend and inside the shutter range. -/
structure FieldsAt (x : ℋ (X 4)) : Prop where
  temporal : Ev (TemporalAt 2 realG x)
  size : ordinary.Dom (temporalSize (realG x)) 1
  actual : K.g.Sym ⊤ realG x (fun _ => H.val ^ 4) 1
  same_small : realG x - Lab.host x ≲ H.val ^ (-0.2 : ℝ)
  ric : K.Negl (ric physical x)
  host : K.g.Sym ⊤ Lab.host x (fun _ => soft) 1
  same : ¬ Ev (realG =ᶠ[𝓝 x] Lab.host) →
    Near x ∧ Ev (|U x| ≤ 7.05 * shutter)

structure PatchAt (x : ℋ (X 4)) : Prop where
  /-- Host change from master host very high order on patch. -/
  raw_nice :
    K.g.Sym ⊤ (rawMaster - niceMaster) (x-offset) (fun _ => soft)
      (ℓ ^ 30)
  raw : ordinary.Sym 3 rawMaster (x-offset) (fun _ => 1) 1
  temporal : Ev (TemporalAt 2 rawMaster (x-offset))

/-- The hypotheses for optics across the lens. -/
class Ready : Prop where
  model_regular : ∃ C : ℝ, Ev (Ray.Regular model C)
  host_regular : ∃ C : ℝ, Ev (Ray.Regular host C)
  model_low (x : ℋ (X 4)) : ordinary.Sym 3 model x (fun _ => 1) 1
  host_low (x : ℋ (X 4)) : ordinary.Sym 3 host x (fun _ => 1) 1
  host_vs (x : ℋ (X 4)) :
    K.g.Sym 3 (model - host) x (fun _ => 1) (H.val ^ (-0.2 : ℝ))
  design_ok : Ev (design.Ok model)
  span : ordinary.Dom (design.stop - design.start) 1
  span1 : K.Lo 0 (design.t - design.start)
  span2 : K.Lo 0 (design.stop - design.t)
  frame : ordinary.Dom design.F 1
  turn_speed : ordinary.Dom design.turn 1
  frame_inv : ordinary.Dom design.F.inv 1
  pose : ordinary.Dom design.z 1
  freq : ordinary.Dom (1 : ℋ ℝ) ‖design.z.2‖
  coeff (j : ℕ) : K.Bd 0 (design.kick j)
  glass {q} : Hollow q → Glass q
  env {x} : Halo x → FieldsAt x
  patch {x} : Near x → PatchAt x
  per : Ev (Cyc.Per osc)
  focus : Focused aim tube fields design approach priceH

namespace Ready
export Lab (price)
end Ready

/-- Force bound away from the core, projected tangent to U. -/
structure Force (x : ℋ (X 4)) : Prop where
  metric : realG x - host x ≲ ℓ ^ (0.99 : ℝ)
  all {v : ℋ (X 4)} : K.Bd 0 v → Ev (fderiv ℝ U x v = 0) →
    fderiv ℝ (realG - host) x v ≲
      ℓ ^ (-0.005 : ℝ) * (V (U x) + ℓ ^ (0.91 : ℝ))
  tail {v : ℋ (X 4)} : K.Bd 0 v → Ev (fderiv ℝ U x v = 0) →
    Ev (7.5 * shutter < |U x| ∨ ℓ ^ (0.95 : ℝ) ≤ ‖sep x‖) →
    fderiv ℝ (realG - host) x v ≲
      ℓ ^ (0.005 : ℝ) * (V (U x) + ℓ ^ (0.91 : ℝ))

/-- Extra hypotheses for Capture. -/
class Armed : Prop where
  force {x} : Near x → Force x
  sky {v : ℋ (X 3)} : K.Mag 0 v → (¬ K.Lo 0 (design.z.2 ⬝ᵥ v)) →
    K.Lo 0 (fderiv ℝ (Ray.flow model 0 design.start design.t) design.z (0, v)).1

end Lab
end Lens

end

/-!
## Cost arithmetic for the lens

Adds basic price parameter facts to dominance calls.
`pay [..]` uses only listed facts. `pay!` for defeq matching.
-/

section
namespace Lens.Lab
open Ep

lemma epsilon [Epoch] : 0 < apε ∧ apε ≤ 0.0001 := by
  unfold apε; price

scoped macro &"pay" : tactic =>
  `(tactic| dominance [Lab.price.1, Lab.price.2, epsilon.1, epsilon.2])

scoped macro &"pay" " [" hs:term,* "]" : tactic =>
  `(tactic| dominance only [Lab.price.1, Lab.price.2, epsilon.1, epsilon.2, $hs,*])

scoped macro &"pay!" : tactic =>
  `(tactic| dominance! [Lab.price.1, Lab.price.2, epsilon.1, epsilon.2])

scoped macro &"pay!" " [" hs:term,* "]" : tactic =>
  `(tactic| dominance! only [Lab.price.1, Lab.price.2, epsilon.1, epsilon.2, $hs,*])

end Lens.Lab
end

lemma Gauge.Sym.di {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Gauge} {f : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}
    (h : K.Sym ⊤ f x c s) (i) :
    K.Sym ⊤ (StableAttractors.pd i f) x c (s * c i) :=
  h.pd i le_top

/-!
## Bounds for the low metric in the hollow

The `Disk` is transversely smaller by a power than the available
hollow radius. In particular it has room for interpolation.
-/

namespace Lens.Lab
open Extensions
open Ribbon Ep _root_.Filter Topology

-- Throughout the single-leg estimates use a uniform package, even
-- for lemmas that don't use it all (e.g., prices may not need Ladder).

set_option linter.unusedSectionVars false
variable [Epoch] [Ladder] [Lab]

lemma ell_pos [Cur] : 0 < ℓ := Real.rpow_pos_of_pos H.pos _
lemma shutter_pos [Cur] : 0 < shutter := Real.rpow_pos_of_pos H.pos _
lemma L_pos [Cur] : 0 < L := Real.rpow_pos_of_pos H.pos _
lemma diffB_pos [Cur] : 0 < diffB := Real.rpow_pos_of_pos H.pos _

lemma ell_small : ¬ K.Lo 0 ℓ := by pay []
lemma shutter_small : ¬ K.Lo 0 shutter := by pay []

lemma pulse : Shutter.Reg K shutter ℓ where
  pos := by
    have h1 : Ev (ℓ ≤ shutter) := by pay
    have h2 : Ev (shutter ≤ 1) := by pay
    evt [h1, h2] with h1 h2
    exact ⟨ell_pos, h1, h2⟩
  small := ell_small
  modt := by pay

lemma tp_bd (u : ℋ ℝ) : tp u ≲ 1 := by
  have : Ev (|tp u| ≤ 1) := by
    evt [pulse.T_mag] with h
    rw [tp, abs_of_pos (Shutter.T_pos ell_pos _ _)]
    exact (h u).2
  dominance

lemma tp_tail {u : ℋ ℝ} (h : Ev (shutter ≤ |u|)) : tp u ≲ ℓ ^ 29 := by
  have z : Ev (Shutter.W shutter u = 0) := by
    evt [h]
    exact Shutter.W_eq_zero shutter_pos (by linarith [shutter_pos])
  unfold tp; pay [pulse.T_W u, z]

/-- Open shutter range. -/
@[expose] def OpenU (u : ℋ ℝ) : Prop :=
  ∃ c : ℝ, c < 7.7 ∧ Ev (|u| ≤ c * shutter)

structure Disk (q : ℋ (X 4)) : Prop where
  time : OpenU (q 0)
  width : ¬ K.Lo 0 (‖X.tail q‖ / ℓ)

derive_ev OpenU, Disk

variable {q : ℋ (X 4)} {u : ℋ ℝ}

lemma OpenU.active (h : OpenU u) : Active u := by
  obtain ⟨c, hc, hu⟩ := h
  exact hu.mono fun e => e.trans (mul_le_mul_of_nonneg_right hc.le shutter_pos.le)

lemma OpenU.add (h : OpenU u) (v : ℋ ℝ) (hv : ¬ K.Lo 0 ((v-u)/shutter)) :
    OpenU v := by
  obtain ⟨c, hc, hu⟩ := h
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  have hdif := sub_pos.mpr hd
  have hδ : Ev (|v-u| ≤ (d-c) * shutter) := by
    generalize d-c = t at hdif ⊢
    pay [hdif, hv]
  refine ⟨d, hd', ?_⟩
  evt [hu, hδ]; price

lemma OpenU.axis (h : OpenU u) : Disk (ax u) where
  time := h
  width := by simp only [ax, X.tail_cons, norm_zero, zero_div]; dominance

lemma Disk.hollow (h : Disk q) : Hollow q :=
  ⟨h.time.active, by pay [h.width]⟩

lemma Disk.sep (h : Disk q) :
    ¬ K.Lo 0 (‖q - ax (q 0)‖ / ℓ) := by
  have e : Ev (‖q - ax (q 0)‖ = ‖X.tail q‖) := by
    evt []
    conv_lhs => rhs; lhs; rw [← X.cons_tail q]
    rw [ax, ← X.cons_sub, X.norm_cons]
    simp
  dominance only [h.width, e]

lemma Disk.shift (h : Disk q) (y : ℋ (X 4))
    (ht : ¬ K.Lo 0 ((y 0 - q 0)/shutter))
    (hw : ¬ K.Lo 0 (‖X.tail y - X.tail q‖/ℓ)) :
    Disk y where
  time := h.time.add _ ht
  width := by dominance only [hw, h.width]

lemma Disk.add (h : Disk q) (y : ℋ (X 4))
    (hy : ¬ K.Lo 0 (‖y - q‖/ℓ)) : Disk y := by
  apply h.shift
  · have : Ev (|y 0 - q 0| ≤ ‖y - q‖) := Ev.all (norm_le_pi_norm (y-q) 0)
    pay [this, hy]
  · simp only [← X.tail_sub]
    have : Ev (‖X.tail (y-q)‖ ≤ ‖y-q‖) := Ev.all (X.norm_tail_le _)
    dominance! only [hy, this]

lemma OpenU.between {u v z : ℋ ℝ} (hu : OpenU u) (hv : OpenU v)
    (hz : Ev (z ∈ Set.uIcc u v)) : OpenU z := by
  obtain ⟨c, c', hc⟩ := hu
  obtain ⟨d, d', hd⟩ := hv
  refine ⟨max c d, max_lt c' d', ?_⟩
  evt [hc, hd, hz]
  rw [max_mul_of_nonneg _ _ shutter_pos.le]
  rw [← segment_eq_uIcc] at hz
  exact (convexOn_univ_norm.le_max_of_mem_segment trivial trivial hz).trans (max_le_max hc hd)

lemma Disk.between (h : Disk q) {y z : ℋ (X 4)} (hy : Disk y)
    (hz : Ev (z ∈ segment ℝ q y)) :
    Disk z where
  time := by
    apply h.time.between hy.time
    evt [hz]
    obtain ⟨a, b, ha, hb, e, f⟩ := hz
    rw [← segment_eq_uIcc]
    exact ⟨a, b, ha, hb, e, congrFun f 0⟩
  width := by
    have d : Ev (‖X.tail z‖ ≤ max ‖X.tail q‖ ‖X.tail y‖) := by
      evt [hz]
      obtain ⟨a, b, ha, hb, e, f⟩ := hz
      exact convexOn_univ_norm.le_max_of_mem_segment trivial trivial
        ⟨a, b, ha, hb, e, congrArg X.tail f⟩
    dominance only [d, h.width, hy.width]

lemma Disk.step (h : Disk q) {y : ℋ (X 4)} (hy : Disk y)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} (s : ℋ ℝ)
    (hf : ∀ z : ℋ (X 4), Disk z →
      Ev (DifferentiableAt ℝ f z) ∧ ∀ i, pd i f z ≲ s) :
    f q - f y ≲ s * ‖q-y‖ :=
  Gauge.dom_segment fun z hz => hf z (hy.between h hz)

/-! ### Cap comparisons -/

lemma pCap_early (i) : soft ≲ pCap i := by
  cases i using tx_cases
  · exact .refl
  · simp only [pCap, ixt_tx]; pay []
  · exact .refl

lemma pCap_top (i) : pCap i ≲ ℓ⁻¹ := by
  cases i using tx_cases <;> simp only [pCap, ixt_tx, ixt_zero, ixt_last] <;> pay []

lemma pCap_sly (i) : pCap i ≲ sly i := by
  cases i using Fin.cases
  · exact .refl
  · simp only [sly, X.cons_succ]; exact pCap_top _

lemma sly_fast (i) : sly i ≲ fast i := by
  cases i using Fin.cases
  · change soft ≲ ℓ⁻¹^2; pay []
  · exact .refl

lemma pCap_fast (i) : pCap i ≲ fast i :=
  (pCap_sly i).trans (sly_fast i)

lemma fast_bot (i) : ℓ⁻¹ ≲ fast i := by
  cases i using Fin.cases <;> simp only [fast, X.cons_zero, X.cons_succ] <;> pay []

lemma fast_top (i) : fast i ≲ ℓ⁻¹^2 := by
  cases i using Fin.cases <;> simp only [fast, X.cons_zero, X.cons_succ] <;> pay []

lemma sly_bot (i) : soft ≲ sly i :=
  (pCap_early i).trans (pCap_sly i)

lemma sly_top (i) : sly i ≲ ℓ⁻¹ := by
  cases i using Fin.cases <;> simp only [sly, X.cons_zero, X.cons_succ] <;> pay []

lemma Disk.renew (hq : Disk q)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X 4 → F)}
    {c : ℋ (X 4)} {s : ℋ ℝ}
    (hc : ∀ i, sly i ≲ c i) (t : ℋ ℝ)
    (hf : ∀ y : ℋ (X 4), Disk y → K.g.Sym ⊤ f y c t)
    (hb : ∀ y : ℋ (X 4), Disk y → f y ≲ s)
    (ht : t ≲ s * K.val ^ (10 : ℝ)) :
    K.g.Sym ⊤ f q c s := by
  let S : Set (ℋ (X 4)) := Disk
  rw [← show (fun [Cur] => 1 * s) = (s : ℋ ℝ) by funext; simp]
  apply Gauge.renew (S := S) (wt := fun _ => 1) _ _ _ hq
  · intro ε he
    apply Gauge.rich_width
    · intro i; pay [sly_bot i, hc i]
    intro y hy v hv
    change Disk y at hy
    refine ⟨hy.shift _ ?_ ?_, .refl⟩
    · have : c 0 * K.val ^ ε * v 0 ≲ 1 := hv 0
      simp only [Pi.add_apply, add_sub_cancel_left]
      pay [sly_bot 0, hc 0, this, he]
    · simp only [X.tail_add, add_sub_cancel_left]
      obtain ⟨i, hi⟩ : ∃ i, Ev (‖X.tail v i‖ = ‖X.tail v‖) :=
        Ev.exists_finite.mp (.all (IsGreatest.pi_norm (X.tail v)).1)
      have : c i.succ * K.val ^ ε * X.tail v i ≲ 1 := hv i.succ
      have h := hc i.succ
      simp only [sly, X.cons_succ] at h
      pay [hi, this, h, he]
  · simp only [one_mul]; exact ⟨10, fun y h => (hf y h).mono ht⟩
  · simpa

/-! ### The low metric. First, symbol bounds directly from inputs -/

variable [Ready]

lemma OpenU.focus (h : OpenU u) :
    FocusedAt aim tube fields design priceH u :=
  Ready.focus.at_shutter h.active

lemma Disk.gc (h : Disk q) : Glass q := Ready.glass h.hollow

namespace Disk
variable (h : Disk q)
include h

lemma Gsym : K.g.Sym ⊤ G q (fun _ => soft) 1 := h.gc.ambient

lemma Psym : K.g.Sym ⊤ P q pCap (soft * ℓ) :=
  h.gc.p.mono (by pay [tp_bd (q 0)])

lemma low_sym : K.g.Sym ⊤ low q pCap 1 :=
  (h.Gsym.cost pCap_early).add (h.Psym.mono (by pay []))

lemma dl_split : Ev (∀ i, pd i low q = pd i G q + pd i P q) := by
  evt [h.Gsym.uc 2 le_top, h.Psym.uc 2 le_top] with hg hp
  intro i
  change pd i (fun y => G y + P y) q = _
  pdiff
  rfl

lemma hess_split : Ev (∀ i j,
    pd j (pd i low) q = pd j (pd i G) q + pd j (pd i P) q) := by
  evt [h.Gsym.uc 2 le_top, h.Psym.uc 2 le_top] with hg hp
  intro i j
  change pd j (pd i (fun y => G y + P y)) q = _
  pdiff
  rfl

lemma dP_rest (i j k : Fin 4) (hij : i ≠ 0 ∨ j ≠ 0) :
    pd k P q i j ≲ soft * ℓ^2 * pCap k := by
  have e : Ev (pd k P q i j = pd k (fun z => P z i j) q) := by
    evt [h.Psym.uc 1 le_top] with hp
    pdiff
    rfl
  pay! [e, ((h.gc.p_rest i j hij).di k).val, tp_bd (q 0)]

end Disk

/-! ### On axis

* Host: only uu derivatives can be large. We also address Hessian entries
  with one ruling index (`space_mixed`).
* Low: close to flat. The guide geodesic condition sharply calibrates
  its uu gradient (`axis_force`).
-/

private lemma inv_flat {A : ℋ (Mat 4)} (ha : Ev (A.det ≠ 0)) (hi : A.inv ≲ 1)
    {s : ℋ ℝ} (hf : A - flatM ≲ s) :
    A.inv - flatM ≲ s := by
  simpa only [flatM_inv, one_mul, mul_one] using
    hi.mat_inv_sub (.const flatM.inv) ha (Ev.all flatM_det) hf

lemma near_flat (A : ℋ (Mat 4)) (ha : A - flatM ≲ soft * ℓ) :
    K.Mag 0 A.det ∧ A.inv ≲ 1 ∧ A.inv - flatM ≲ soft * ℓ := by
  have b : A ≲ 1 := by pay [ha]
  have c : flatM ≲ 1 := .const _
  have e : K.Mag 0 A.det := by
    pay [K.const_mag flatM_det, b.det_sub c ha]
  have i := b.mat_inv (b := 1) (by dominance only [e])
  simp only [one_pow, mul_one] at i
  exact ⟨e, i, inv_flat (by dominance only [e]) i ha⟩

@[expose] def slope [Cur] (i : Fin 4) (y : X 4) := pd i low y 0 0

namespace OpenU
variable (h : OpenU u)
include h

lemma sheet : Sheet aim tube u := Ready.focus.sheet h.active

lemma shape : Ev (G (ax u) = sheetM (G (ax u) 0 0)) := by
  evt [h.axis.gc.gm, h.sheet.waist] with hg hw
  exact sheetM_of hg.isMetric.symm hw.1 hw.2.1 hw.2.2.1

lemma conn : Ev (∀ k i j, i ≠ 0 → j ≠ 0 → christ G (ax u) k i j = 0) :=
  h.sheet.waist.mono fun w => w.2.2.2

/-- Property throughout OpenU also holds on a neighborhood. -/
lemma nhds {p : ℋ (ℝ → Prop)}
    (hp : ∀ v : ℋ ℝ, OpenU v → Ev (p v)) : Ev (∀ᶠ v in 𝓝 u, p v) := by
  obtain ⟨c, hc, hu⟩ := h
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  have hall : Ev (∀ v, |v| ≤ d * shutter → p v) :=
    Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => hp v ⟨d, hd', hv⟩
  evt [hu, hall]
  have hu' := hu.trans_lt (mul_lt_mul_of_pos_right hd shutter_pos)
  exact ((continuous_abs.tendsto _).eventually (gt_mem_nhds hu')).mono
    fun v hv => hall v hv.le

lemma time_zero (i j : Fin 4) (hij : i ≠ 0 ∨ j ≠ 0) :
    Ev (pd 0 G (ax u) i j = 0) := by
  evt [h.axis.Gsym.uc.diff le_top,
    h.nhds (p := fun v => G (ax v) = sheetM (G (ax v) 0 0)) (fun _ hv => hv.shape)]
    with g e
  have d := hasDerivAt_pi.mp (hasDerivAt_pi.mp (DifferentiableAt.along_time g) i) j
  refine d.unique ((hasDerivAt_const u (flatM i j)).congr_of_eventuallyEq ?_)
  exact e.mono fun v hv => (congrFun (congrFun hv i) j).trans (sheetM_sub _ 0 i j hij)

lemma space_lc (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    Ev (lc G (ax u) k i j = 0) := by
  evt [h.axis.gc.gm, h.conn] with hg hc
  rw [lower_lc hg.det]
  exact Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (hc _ _ _ hi hj)

lemma spin (i k : Fin 4) (hi : i ≠ 0) (hk : k ≠ 3 ∨ i = 3) :
    christ G (ax u) k 0 i ≲ 1 :=
  Scale.Bd.zero_iff.mp (h.sheet.spin i k hi hk)

lemma lc_spins (i k : Fin 4) (hi : i ≠ 0) (hk : k ≠ 0 ∨ i = 3) :
    lc G (ax u) k 0 i ≲ 1 := by
  evrw [h.axis.gc.gm.mono fun h => lower_lc h.det k 0 i]
  apply Gauge.Dom.sum; intro j _
  by_cases hj : j ≠ 3 ∨ i = 3
  · dominance! only [h.spin i j hi hj, (h.axis.Gsym.val.coord k).coord j]
  push Not at hj
  have kne := hk.resolve_right hj.2
  evrw [h.shape]
  simp only [hj.1, sheetM_col_last, ite_eq_right kne, neg_zero, zero_mul]
  exact .zero

lemma space_single (i j k : Fin 4) (hi : i ≠ 0 ∨ j ≠ 0) :
    pd k G (ax u) i j ≲ 1 := by
  by_cases hk : k = 0
  · subst k; dominance! only [h.time_zero i j hi]
  have bd (a b : Fin 4) (ha : a ≠ 0 ∨ b ≠ 0) :
      lc G (ax u) a k b ≲ 1 := by
    by_cases hb : b ≠ 0
    · dominance only [h.space_lc k b a hk hb]
    push Not at hb
    subst b
    evrw [h.axis.gc.gm.mono fun h => lc_sym h a k 0]
    exact h.lc_spins k a hk (.inl (ha.resolve_right (not_not.mpr rfl)))
  dominance only [bd i j hi, bd j i hi.symm,
    h.axis.gc.gm.mono fun h => compat h k i j]

lemma space_mixed (i : Fin 4) (hi : i ≠ 0) :
    pd 3 (pd i G) (ax u) 0 0 ≲ 1 := by
  -- Tidal identity; the unbounded connection component is along
  -- the null ruling. The factor paired with it vanishes exactly.
  have t : pd 3 (pd i G) (ax u) 0 0 -
      2 * (∑ k, lc G (ax u) k 0 3 * christ G (ax u) k 0 i) ≲ 1 := by
    refine (Scale.Bd.zero_iff.mp (h.sheet.tide i 3 hi (by decide))).congr ?_
    evt [h.axis.gc.gm] with hg
    unfold Mat.bil
    unfold G at hg ⊢
    tens_ring [lower_lc hg.det]
  suffices b : (∑ k, lc G (ax u) k 0 3 * christ G (ax u) k 0 i) ≲ 1 by
    dominance only [b, t]
  apply Gauge.Dom.sum; intro k _
  by_cases hk : k = 3
  · subst k
    have e : Ev (lc G (ax u) 3 0 3 = 0) := by
      evt [h.axis.gc.gm, h.time_zero 3 3 (.inl (by decide))] with gm tz
      rw [lc_sym gm, lc_diag gm, tz, mul_zero]
    dominance only [e]
  dominance only [h.lc_spins 3 k (by decide) (.inr rfl), h.spin i k hi (.inl hk)]

-- Now low:

lemma null : H.Bd (-4) (low (ax u) 0 0) := h.focus.null

lemma good_flat : low (ax u) - flatM ≲ L ^ (1.8:ℝ) := by
  apply Gauge.Dom.tuple; intro i
  apply Gauge.Dom.tuple; intro j
  simp only [Pi.sub_apply]
  by_cases hij : i ≠ 0 ∨ j ≠ 0
  · have e : Ev (low (ax u) i j - flatM i j = P (ax u) i j) := by
      evt [h.shape] with hs
      change G (ax u) i j + P (ax u) i j - sheetM 0 i j = _
      rw [hs, sheetM_sub _ 0 i j hij]
      abel
    pay! [e, (h.axis.gc.p_rest i j hij).val, tp_bd (ax u 0)]
  · push Not at hij
    obtain ⟨rfl, rfl⟩ := hij
    rw [flatM, sheetM_00]
    simp only [sub_zero]
    pay [h.null]

lemma speed : K.Mag 0 (aim.a u) := by
  pay [h.focus.speed_diff, Ready.focus.a0]

private lemma row_force (k) :
    aim.a u * lc low (ax u) k 0 0 + deriv aim.a u * flatM 0 k ≲ L := by
  have d : aim.a u * lc low (ax u) k 0 0 + deriv aim.a u * low (ax u) k 0 ≲ L := by
    unfold low; pay [h.focus.geod k]
  have g : deriv aim.a u * (low (ax u) - flatM) k 0 ≲ L := by
    pay! [h.focus.speed_deriv, (h.good_flat.coord k).coord 0]
  apply (d.sub g).congr
  evt []
  simp only [Pi.sub_apply, flatM]
  rw [sheetM_symm 0 k 0]
  ring

/-- Calibrate central momentum push to aperture error. -/
lemma axis_force (k) :
    aim.a u / 2 * slope k (ax u) - deriv aim.a u * flatM 0 k ≲ L := by
  by_cases hk : k = 0
  · subst k; apply (h.row_force 0).congr
    evt []
    simp only [slope, lc, flatM, sheetM_00]
    ring
  have b : aim.a u * pd 0 low (ax u) 0 k ≲ L := by
    evrw [h.axis.dl_split.mono fun d => d 0]
    have d := h.axis.dP_rest 0 k 0 (.inr hk)
    simp only [pCap, ixt_zero] at d
    simp only [Pi.add_apply]
    pay! [d, h.time_zero 0 k (.inr hk), h.speed]
  apply (b.sub (h.row_force k)).congr
  evt []; unfold slope lc; ring

lemma slope_bd (k) : pd k low (ax u) 0 0 ≲ 1 := by
  change slope k (ax u) ≲ 1
  pay [h.axis_force k, h.speed, h.focus.speed_deriv]

end OpenU

/-! ### Propagate this control off axis -/

namespace Disk
variable (h : Disk q)
include h

lemma dP_end : pd 3 P q ≲ soft^2 * ℓ :=
  (h.Psym.di 3).val.trans (by change _ * soft ≲ _; pay [])

lemma dP_time : pd 0 P q ≲ soft^2 * ℓ :=
  (h.Psym.di 0).val.trans (by change _ * soft ≲ _; pay [])

lemma dG_step (i) :
    pd i G q - pd i G (ax (q 0)) ≲ ℓ * soft^2 := by
  refine (h.step h.time.axis (soft^2) ?_).trans (by pay [h.sep])
  intro z hz
  refine ⟨(hz.Gsym.di i).uc.diff le_top, fun j => ?_⟩
  pay [((hz.Gsym.di i).di j).val]

lemma dP_step (i) :
    pd i P q 0 0 - pd i P (ax (q 0)) 0 0 ≲ 1 := by
  cases i using tx_cases with
  | zero =>
    pay! [(h.dP_time.coord 0).coord 0, (h.time.axis.dP_time.coord 0).coord 0]
  | last =>
    pay! [(h.dP_end.coord 0).coord 0, (h.time.axis.dP_end.coord 0).coord 0]
  | tx i => exact h.gc.p_step i

lemma dl_step (k) (i j) (hij : i ≠ 0 ∨ j ≠ 0) :
    pd k low q i j - pd k G (ax (q 0)) i j ≲ ℓ * soft^2 := by
  have e : Ev (pd k low q i j - pd k G (ax (q 0)) i j =
      (pd k G q - pd k G (ax (q 0))) i j + pd k P q i j) := by
    evt [h.dl_split] with s
    simp only [s, Pi.add_apply, Pi.sub_apply]; abel
  pay! [e, h.dP_rest i j k hij, pCap_top k, ((h.dG_step k).coord i).coord j]

/-- All first derivatives are subpower, including transverse
derivatives of the uu entry. -/
lemma dl (k) : pd k low q ≲ 1 := by
  apply Gauge.Dom.tuple; intro i
  apply Gauge.Dom.tuple; intro j
  by_cases hij : i ≠ 0 ∨ j ≠ 0
  · pay! [h.dl_step k i j hij, h.time.space_single i j k hij]
  push Not at hij
  obtain ⟨rfl, rfl⟩ := hij
  have e : Ev (pd k low q 0 0 - pd k low (ax (q 0)) 0 0 =
      (pd k G q - pd k G (ax (q 0))) 0 0 +
      (pd k P q 0 0 - pd k P (ax (q 0)) 0 0)) := by
    evt [h.dl_split, h.time.axis.dl_split] with sq sa
    rw [sq, sa]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  pay! [e, h.time.slope_bd k, h.dP_step k, ((h.dG_step k).coord 0).coord 0]

lemma mixed (i : Fin 4) (hi : i ≠ 0) :
    pd 3 (pd i low) q 0 0 ≲ 1 := by
  have d : pd 3 (pd i G) q - pd 3 (pd i G) (ax (q 0)) ≲ ℓ * soft^3 := by
    refine (h.step h.time.axis (soft^3) ?_).trans (by pay [h.sep])
    intro z hz
    refine ⟨((hz.Gsym.di i).di 3).uc.diff le_top, fun j => ?_⟩
    pay! [(((hz.Gsym.di i).di 3).di j).val]
  have g : pd 3 (pd i G) q 0 0 ≲ 1 := by
    have d' := (d.coord 0).coord 0
    simp only [Pi.sub_apply] at d'
    pay! [d', h.time.space_mixed i hi]
  evrw [h.hess_split.mono fun e => e i 3]
  simp only [Pi.add_apply]
  apply g.add
  cases i using tx_cases with
  | zero => contradiction
  | tx j => dominance! only [h.gc.mixed j]
  | last =>
    have := (((h.Psym.di 3).di 3).val.coord 0).coord 0
    simp only [pCap, ixt_last] at this
    pay! [this]

private lemma flat {s : ℋ ℝ} (hs : L ^ (1.8:ℝ) ≲ s) (hd : q - ax (q 0) ≲ s) :
    low q - flatM ≲ s := by
  have d := h.step h.time.axis 1 fun _ d => ⟨d.low_sym.uc.diff le_top, d.dl⟩
  simpa only [sub_add_sub_cancel] using (d.trans (by dominance only [hd])).add
    (h.time.good_flat.trans hs)

lemma low_inv_flat : (low q).inv - flatM ≲ soft * ℓ :=
  (near_flat _ (h.flat (by pay []) (by pay [h.sep]))).2.2

end Disk

/-!
## Removing the leading fast metric oscillation

Change Fermi chart by a tiny primitive gauge shift along the hollow.
In its new entries (`still`) the physical metric agrees with `low`
to order 2.49 in the waist.
-/

-- Cancel the oscillatory u-row: phase-primitive vector field and cutoff.

private def rowFactor (i : Fin 4) : ℝ := if i = 0 then 1/2 else 1

/-- Extract the u-row (half weight on uu), then raise by flat. -/
private def liftRow : Mat 4 →L[ℝ] X 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => flatM.mv (fun i => rowFactor i * A 0 i)
    map_add' := by
      intro A B; funext i
      simp [Mat.mv, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r A; funext i
      simp only [Mat.mv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring
  }

section
variable [Cur]

private def veil (q : X 4) :=
  V (q 0 + 2*shutter) - V (q 0 - 2*shutter)

@[expose] def phase (q : X 4) := (q, q 0 / lam)

private def textile (z : X 4 × ℝ) :=
  veil z.1 • liftRow (Cyc.prim osc z)

def nudge (q : X 4) := (-lam) • textile (phase q)

@[expose] def correct (q : X 4) := q + nudge q
@[expose] def still := pullMetric correct rad
@[expose] def window := patch ∘ correct

end

section
omit [Ready]
lemma veil_off {q} [Cur] (h : 3*shutter ≤ |q 0|) : nudge q = 0 := by
  unfold nudge textile phase veil V
  rcases le_abs.mp h with h|h
  · rw [Shutter.V_eq_one shutter_pos, Shutter.V_eq_one shutter_pos, sub_self,
        zero_smul, smul_zero] <;> linarith [shutter_pos]
  · rw [Shutter.V_eq_zero shutter_pos, Shutter.V_eq_zero shutter_pos, sub_self,
        zero_smul, smul_zero] <;> linarith [shutter_pos]

open Gauge

private lemma veil_sym (p : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => veil z.1) (q, p) hCap 1 := by
  have b (v : ℋ ℝ) :
      K.g.Sym ⊤ (fun z => V (z.1 0 + v)) (q, p) hCap 1 := by
    have d : K.g.Drift ⊤ (fun z => z.1 0) (q, p) hCap shutter :=
      .coord_self (Sum.inl 0) (by change (1 : ℋ ℝ) ≲ shutter * soft; pay [])
    exact Sym.comp ((Shutter.V_sym (Ev.all shutter_pos) _).of_ordinary)
      ((d.add (.const v)).fits fun _ => by pay [])
  exact (b _).sub (b _)

lemma phase_fits : K.g.Fits ⊤ phase q fast hCap := by
  apply Fits.of_inv
  rintro (i | j)
  · change K.g.Drift ⊤ (fun y => y i) q fast (sly i)⁻¹
    exact .coord_self i (by pay [sly_bot i, sly_fast i])
  · change K.g.Drift ⊤ (fun y => y 0 / lam) q fast 1⁻¹
    simp only [div_eq_inv_mul]
    apply Drift.of_linear (L := lam⁻¹ • Axes.coord 0)
    intro i
    by_cases h : 0 = i
    · subst i
      simp only [smul_apply, Axes.coord_axis, ite_true, smul_eq_mul, mul_one, fast, X.cons_zero]
      pay []
    · simpa [h] using Dom.zero

end

open Gauge

namespace Disk
variable (h : Disk q)
include h

lemma os_sym (ψ : ℋ ℝ) :
    K.g.Sym ⊤ osc (q, ψ) hCap (ℓ ^ (1.499 : ℝ)) :=
  (h.gc.h ψ).mono (by pay [tp_bd (q 0)])

lemma os : K.g.Sym ⊤ (osc ∘ phase) q fast (ℓ ^ (1.499 : ℝ)) :=
  Sym.comp (h.os_sym _) phase_fits

private lemma textile_sym (ψ : ℋ ℝ) :
    K.g.Sym ⊤ textile (q, ψ) hCap (ℓ ^ (1.499 : ℝ)) := by
  simpa only [one_mul] using!
    (veil_sym ψ).smul ((Cyc.sym_prim h.os_sym ψ).clm liftRow)

lemma tiny : K.g.Sym ⊤ nudge q fast (ℓ ^ (3.498 : ℝ)) :=
  ((Sym.const (Dom.refl (a := -lam))).smul
    (Sym.comp (f := phase) (x := q) (h.textile_sym _) phase_fits)).mono (by pay [])

lemma gap : correct q - q ≲ ℓ ^ (3.498:ℝ) := by
  simpa only [correct, add_sub_cancel_left] using h.tiny.val

lemma corrected : Disk (correct q) := h.add _ (by pay [h.gap])

lemma fits : K.g.Fits ⊤ correct q fast fast := by
  apply Fits.of_inv; intro i
  have d : K.g.Drift ⊤ (fun y => y i) q fast (fast i)⁻¹ :=
    .coord_self i (by pay [fast_bot i])
  exact d.add ((h.tiny.apply i).drift.mono (by pay [fast_bot i, fast_top i]))

private lemma textile_phase (ψ : ℋ ℝ) : Ev (
    pd (Sum.inr ()) textile (q, ψ) = veil q • liftRow (osc (q, ψ))) := by
  have c : Ev (∀ p, ContinuousAt osc (q, p)) :=
    Ev.forall_iff.mpr fun p => (h.os_sym p).uc.continuous
  evt [c, (h.textile_sym ψ).uc.diff le_top, h.gc.mean, Ready.per] with c d m hp
  have co : Continuous (fun p => osc (q, p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (c p).comp (continuous_const.prodMk continuous_id).continuousAt
  have hp' := Cyc.prim_deriv co (hp.at_x q) ψ
  rw [Cyc.osc, m, sub_zero] at hp'
  have d1 := (liftRow.hasFDerivAt.comp_hasDerivAt ψ hp').const_smul (veil q)
  have d2 := d.hasFDerivAt.comp_hasDerivAt ψ ((hasDerivAt_const ψ q).prodMk (hasDerivAt_id ψ))
  exact d2.unique d1

private lemma phase_pd : Ev (pd 0 nudge q =
    -(veil q • liftRow (osc (phase q))) +
    (-lam) • pd (Sum.inl (0:Fin 4)) textile (phase q)) := by
  evt [(h.textile_sym (q 0/lam)).uc 1 le_top, h.textile_phase (q 0/lam)] with d hp
  unfold nudge phase
  pdiff
  have l : lam ≠ 0 := mul_ne_zero diffB_pos.ne' (pow_ne_zero _ ell_pos.ne')
  simp [Fintype.sum_sum_type, hp, smul_inv_smul₀ l, add_comm]

-- The u-column of the nudge Jacobian absorbs oscillation in the u-row.

private lemma pull_phase :
    pd 0 nudge q + liftRow (osc (phase q)) ≲ ℓ ^ (2.49:ℝ) := by
  have v : (1-veil q) • liftRow (osc (phase q)) ≲ ℓ ^ (2.49:ℝ) := by
    by_cases ht : Ev (shutter ≤ |q 0|)
    · unfold phase; pay! [(veil_sym (q := q) 0).val, (h.gc.h (q 0/lam)).val.clm liftRow, tp_tail ht]
    · have e : Ev (1-veil q = 0) := by
        evt [Ev.not_iff.mpr ht] with h0
        obtain ⟨hl, hr⟩ := abs_lt.mp (not_le.mp h0)
        unfold veil V
        rw [Shutter.V_eq_one shutter_pos, Shutter.V_eq_zero shutter_pos] <;>
          linarith [shutter_pos]
      dominance only [e]
  evrw [h.phase_pd]
  have reorder {a : ℝ} {x y : X 4} : -(a • x) + y + x = (1-a) • x + y := by
    rw [sub_smul, one_smul]; abel
  simp only [reorder]
  apply v.add
  have d := ((h.textile_sym (q 0/lam)).di (Sum.inl 0)).val
  simp only [hCap, Sum.elim_inl, sly, X.cons_zero] at d
  unfold phase; pay! [d]

private lemma col0 (i : Fin 4) :
    flatM.mm (jac nudge q) i 0 + rowFactor i * osc (phase q) 0 i ≲ ℓ ^ (2.49:ℝ) := by
  have d := ((Dom.const flatM).mv h.pull_phase).coord i
  have b (A : Mat 4) : flatM.mv (liftRow A) i = rowFactor i * A 0 i := by
    change flatM.mv (flatM.mv (fun j => rowFactor j * A 0 j)) i = _
    rw [← Mat.mm_mv, flatM_mm, Mat.one_mv]
  simpa only [Mat.mv_add, Pi.add_apply, b, one_mul] using! d

private lemma colN (i j : Fin 4) (hj : j ≠ 0) :
    flatM.mm (jac nudge q) i j ≲ ℓ ^ (2.49:ℝ) := by
  cases j using Fin.cases
  · contradiction
  rename_i j
  exact (((Dom.const flatM).mv (h.tiny.di j.succ).val).coord i).trans
    (by simp only [fast, X.cons_succ]; pay [])

omit h in
private lemma os_symm [Cur] (z : X 4 × ℝ) : (osc z).Symm :=
  ((show Mat.Symm _ from ER.unpack_swap _).smul _).pull _

private lemma cancel :
    flatM.mm (jac nudge q) + (flatM.mm (jac nudge q)).tp + osc (phase q) ≲
      ℓ ^ (2.49:ℝ) := by
  apply Dom.pi; intro i
  apply Dom.pi; intro j
  simp only [Pi.add_apply, Mat.tp_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst i j
    apply ((h.col0 0).add (h.col0 0)).congr
    evt []
    rw [rowFactor, ite_eq_left rfl]
    ring
  · subst i; apply ((h.colN 0 j hj).add (h.col0 j)).congr
    evt []; rw [rowFactor, ite_eq_right hj, one_mul, add_assoc]
  · subst j; apply ((h.col0 i).add (h.colN 0 i hi)).congr
    evt []; rw [rowFactor, ite_eq_right hi, one_mul, os_symm _ 0 i]; abel
  · exact ((h.colN i j hj).add (h.colN j i hi)).add
      ((h.gc.h_rest i j hi hj _).trans (by pay []))

-- Remaining errors: e.g., composing the raw metric with the shift.

lemma raw_gap : K.g.Sym ⊤ (fun y => rad y - low y) q fast (ℓ ^ (1.499:ℝ)) := by
  simpa only [Function.comp, phase, sub_add_cancel] using!
    (h.gc.actual.mono (t := ℓ ^ (1.499:ℝ)) (by pay [])).add h.os

lemma raw_sym : K.g.Sym ⊤ rad q fast 1 := by
  simpa only [sub_add_cancel] using!
    (h.raw_gap.mono (t := 1) (by pay [])).add (h.low_sym.cost pCap_fast)

lemma raw_flat : rad q - flatM ≲ ℓ := by
  simpa only [sub_add_sub_cancel] using!
    (h.raw_gap.val.trans (by pay [])).add (h.flat (by pay []) (by pay [h.sep]))

lemma raw_deriv (i) : pd i rad q ≲ ℓ ^ (-0.51:ℝ) := by
  have e : Ev (pd i rad q = pd i (fun y => rad y - low y) q + pd i low q) := by
    evt [h.raw_sym.uc 1 le_top, h.low_sym.uc 1 le_top] with hr hl
    pdiff; abel
  pay! [e, (h.raw_gap.di i).val, h.dl i, fast_top i]

lemma raw_move : rad (correct q) - rad q ≲ ℓ ^ (2.49:ℝ) := by
  refine (h.corrected.step h (ℓ ^ (-0.51:ℝ)) ?_).trans (by pay [h.gap])
  exact fun _ d => ⟨d.raw_sym.uc.diff le_top, d.raw_deriv⟩

lemma jac_nudge : K.g.Sym ⊤ (jac nudge) q fast (ℓ ^ (1.498:ℝ)) := by
  apply Sym.pi; intro i
  apply Sym.pi; intro j
  exact ((h.tiny.di j).apply i).mono (by pay [fast_top j])

lemma jac_good :
    Ev (jac correct =ᶠ[𝓝 q] fun y => Mat.one 4 + jac nudge y) := by
  evt [h.tiny.uc 1 le_top] with d
  filter_upwards [d.ev (by simp)] with y hy
  funext i j
  unfold correct
  simp only [Pi.add_apply, jac_apply]
  pdiff
  simp [Mat.one_apply]

lemma jac_correct : K.g.Sym ⊤ (jac correct) q fast 1 :=
  ((Sym.fixed _).add (h.jac_nudge.mono (by pay []))).congr
    h.jac_good

lemma jac_gap : jac correct q - Mat.one 4 ≲ ℓ ^ (1.498:ℝ) := by
  evrw [h.jac_good.mono fun e => e.eq_of_nhds]
  simpa using h.jac_nudge.val

lemma jac_det : K.Mag 0 (jac correct q).det := by
  have b := h.jac_correct.val.det_sub (.const _) h.jac_gap
  rw [Mat.det_one] at b; pay [b]

lemma still_sym : K.g.Sym ⊤ still q fast 1 :=
  ((h.corrected.raw_sym.comp h.fits).pull h.jac_correct).mono (by dominance only)

omit [Epoch] [Ladder] [Lab] [Ready] h in
private lemma algebra (R L J g O : Mat 4) (hs : R.Symm) :
    R.pull (Mat.one 4 + J) - L =
      R.pull J + ((R-flatM).mm J + ((R-flatM).mm J).tp) +
      (flatM.mm J + (flatM.mm J).tp + O) + (R-g) + (g-L-O) := by
  simp only [Mat.pull, Mat.tp_add, Mat.tp_one, Mat.mm_add, Mat.add_mm,
    Mat.mm_one, Mat.one_mm, Mat.sub_mm, Mat.tp_sub, Mat.tp_mm, hs.tp_eq]
  abel

lemma still_good :
    still q - low q ≲ ℓ ^ (2.49:ℝ) := by
  change (rad (correct q)).pull (jac correct q) - low q ≲ _
  evrw [h.jac_good.mono fun e => e.eq_of_nhds,
    h.corrected.gc.rm.mono fun m =>
      algebra _ (low q) (jac nudge q) (rad q) (osc (phase q)) m.symm.self_of_nhds]
  have c := h.corrected.raw_flat.mm h.jac_nudge.val
  refine ((((Dom.add ?_ ?_).add h.cancel).add h.raw_move).add
    (h.gc.actual.val.trans (by pay [])))
  · exact (h.corrected.raw_sym.val.pull h.jac_nudge.val).trans (by pay [])
  · pay [c, c.tp]

/-- Metric closeness at the natural derivative costs of the chart. -/
lemma gain : K.g.Sym ⊤ (fun y => still y - low y) q fast (ℓ ^ (2.49:ℝ)) :=
  h.renew sly_fast 1 (fun _ d => d.still_sym.sub (d.low_sym.cost pCap_fast))
    (fun _ d => d.still_good) (by pay [])

-- Finish bookkeeping of the new chart, in particular record that
-- its Ricci is subpower (in fact negligible).

lemma correct_rank : Ev ((jac correct q).det ≠ 0) := by dominance only [h.jac_det]

lemma still_metric : Ev (MetricAt 2 still q) := by
  evt [h.corrected.gc.rm, h.fits.uc 3 le_top, h.correct_rank] with m c d
  exact m.pull c d

lemma still_ric : ric still q ≲ 1 := by
  have e : Ev (ric still q = (ric rad (correct q)).pull (jac correct q)) := by
    evt [h.corrected.gc.rm, h.fits.uc 3 le_top, h.correct_rank] with m c d
    exact ric_pull m c d
  evrw [e]
  have b : ric rad (correct q) ≲ 1 := by
    dominance only [h.corrected.gc.ric]
  simpa using b.pull h.jac_correct.val

lemma window_reg : UCAt ⊤ window q :=
  h.corrected.gc.uc_patch.comp h.fits.uc

lemma window_jac_eq :
    Ev (jac window =ᶠ[𝓝 q] fun y => (jac patch (correct y)).mm (jac correct y)) := by
  evt [h.corrected.gc.uc_patch 1 le_top, h.fits.uc 1 le_top] with p c
  filter_upwards [c.continuousAt.eventually (p.ev (by simp)), c.ev (by simp)] with y p' c'
  exact jac_comp p'.diff1 c'.diff1

lemma window_pull : Ev (pullMetric window physical =ᶠ[𝓝 q] still) := by
  evt [h.window_jac_eq] with e
  filter_upwards [e] with y hy
  rw [pullMetric, hy, Mat.pull_mm]
  rfl

lemma window_det : K.Mag 0 (jac window q).det := by
  evrw [h.window_jac_eq.mono fun e => e.eq_of_nhds]
  simp only [Mat.det_mm]
  dominance only [h.corrected.gc.rank, h.jac_det]

lemma window_jac : K.g.Sym ⊤ (jac window) q fast 1 :=
  ((((h.corrected.gc.jac_patch.cost
      (fun i => (sly_bot i).trans (sly_fast i))).comp h.fits).mm h.jac_correct).mono
      (by dominance only)).congr h.window_jac_eq

private lemma still_flat {s : ℋ ℝ} (hs : L ^ (1.8:ℝ) ≲ s)
    (hd : q - ax (q 0) ≲ s) : still q - flatM ≲ s := by
  simpa only [sub_add_sub_cancel] using
    (h.still_good.trans (by pay [hs])).add (h.flat hs hd)

lemma still_inv_val : (still q).inv ≲ 1 :=
  (near_flat _ (h.still_flat (by pay []) (by pay [h.sep]))).2.1

end Disk

/-!
## The elliptic renewal via Ricci

The trace of transverse Hessian of the low metric must be subpower
in the hollow. We derive this from approximate vacuum of the actual
metric, writing all fast-time terms as a flux.
-/

section
variable [Cur]
@[expose] def Hess (i j : Fin 4) (y : X 4) := pd j (pd i low) y 0 0

/-- Transverse Laplacian (summed only over the two screen indices). -/
@[expose] def trace (y : X 4) :=
  Hess (tx 0) (tx 0) y + Hess (tx 1) (tx 1) y

@[expose] def quad (y : X 4) := (still y).inv

private def flux1 (i j : Fin 4) (y : X 4) :=
  quad y i j * lc still y 0 j i

private def flux (y : X 4) :=
  ∑ i : Fin 3, ∑ j : Fin 3, flux1 i.succ j.succ y

end

namespace Disk
variable (h : Disk q)
include h

-- Preparatory bounds using interpolation.

lemma dl_sym (i) : K.g.Sym ⊤ (pd i low) q sly 1 :=
  h.renew (fun _ => .refl) (1 * pCap i)
    (fun _ d => (d.low_sym.di i).cost pCap_sly)
    (fun _ d => d.dl i) (by pay [pCap_top i])

lemma slope_sym (i) : K.g.Sym ⊤ (slope i) q sly 1 :=
  ((h.dl_sym i).apply 0).apply 0

lemma hess_sym (i j) : K.g.Sym ⊤ (Hess i j) q sly ℓ⁻¹ :=
  ((((h.dl_sym i).di j).apply 0).apply 0).mono (by pay [sly_top j])

lemma qflat {s : ℋ ℝ} (hs : L ^ (1.8:ℝ) ≲ s) (hd : q - ax (q 0) ≲ s) :
    quad q - flatM ≲ s :=
  inv_flat (h.still_metric.mono fun m => m.det) h.still_inv_val (h.still_flat hs hd)

lemma d_gain (i) :
    K.g.Sym ⊤ (fun y => pd i still y - pd i low y) q fast (ℓ ^ (2.49:ℝ) * fast i) := by
  apply (h.gain.di i).congr
  evt [h.still_sym.uc 1 le_top, h.low_sym.uc 1 le_top] with r s
  filter_upwards [r.ev (by simp), s.ev (by simp)] with y r' s'
  pdiff; rfl

lemma still_pd (i) : K.g.Sym ⊤ (pd i still) q fast 1 := by
  simpa only [sub_add_cancel] using
    ((h.d_gain i).mono (by pay [fast_top i])).add ((h.dl_sym i).cost sly_fast)

lemma quad_sym : K.g.Sym ⊤ quad q fast 1 :=
  h.still_sym.mat_inv (h.still_metric.mono fun m => m.det) h.still_inv_val

private lemma quad_pd (i) : pd i quad q ≲ 1 := by
  unfold quad
  evrw [h.still_metric.mono fun m => pd_mat_inv i (m.reg.diff (by norm_num)) m.det]
  simpa only [one_mul] using!
    (h.still_inv_val.mm ((h.still_pd i).val.mm h.still_inv_val)).neg

lemma still_lc (k i j) : lc still q k i j ≲ 1 := by
  have b (u v w) := (((h.still_pd u).apply v).apply w).val
  unfold lc
  dominance! only [b i j k, b j i k, b k i j]

lemma still_lc_space (k i j) (hi : i ≠ 0) (hj : j ≠ 0) :
    lc still q k i j ≲ ℓ ^ (0.49:ℝ) := by
  have e : Ev (lc still q k i j =
      (1/2 : ℝ) * ((pd i still q j k - pd i G (ax (q 0)) j k) +
        (pd j still q i k - pd j G (ax (q 0)) i k) -
        (pd k still q i j - pd k G (ax (q 0)) i j))) := by
    evt [h.time.space_lc i j k hi hj] with z
    rw [← sub_zero (lc still q k i j), ← z]
    unfold lc; ring
  have b (a i j : Fin 4) (hij : i ≠ 0 ∨ j ≠ 0) :
      pd a still q i j - pd a G (ax (q 0)) i j ≲ ℓ ^ (0.49:ℝ) := by
    have d := ((h.d_gain a).val.coord i).coord j
    simp only [Pi.sub_apply] at d
    simpa only [sub_add_sub_cancel] using
      (d.trans (by pay [fast_top a])).add ((h.dl_step a i j hij).trans (by pay []))
  dominance! only [e, b i j k (.inl hj), b j i k (.inl hi), b k i j (.inl hi)]

lemma still_chr (k i j) : christ still q k i j ≲ 1 := by
  simp only [raise_lc]
  apply Dom.sum; intro b _
  dominance only [h.still_lc b i j, (h.still_inv_val.coord k).coord b]

/-! ### Trace equation

Via the tidal identity for `still` obtain `∂u flux − trace/2 ≲ 1`, with flux small.
Critical point in identifying the Hessian term as Laplacian: `ℓ` inverse-metric
accuracy offsets `ℓ⁻¹` Hessian size. -/

private lemma tidal_hess (i j : Fin 3) :
    (quad q i.succ j.succ * pd j.succ (pd i.succ still) q 0 0 -
      flatM i.succ j.succ * Hess i.succ j.succ q) ≲ 1 := by
  have d := ((((h.d_gain i.succ).di j.succ).apply 0).apply 0).val
  simp only [fast, X.cons_succ] at d
  have a := ((h.quad_sym.val.coord i.succ).coord j.succ).mul d
  have e : quad q - flatM ≲ ℓ := h.qflat (by pay []) (by pay [h.sep])
  have b := ((e.coord i.succ).coord j.succ).mul (h.hess_sym i.succ j.succ).val
  apply ((a.trans (by pay [])).add (b.trans (by pay []))).congr
  evt [h.still_sym.uc 2 le_top, h.low_sym.uc 2 le_top] with r s
  pdiff
  simp only [Pi.sub_apply, Hess]
  ring

private lemma flux1_err (i j) :
    (pd 0 (flux1 i j) q - quad q i j *
      (1/2 * pd j (pd i still) q 0 0 + riem still q 0 i 0 j)) ≲ 1 := by
  unfold flux1
  evrw [(h.still_metric.and (h.quad_sym.uc 1 le_top)).mono
    fun ⟨m, d⟩ => flux_comp m i j quad d]
  have b (u v w z) :
      (∑ k, lc still q k u v * christ still q k w z) ≲ 1 := by
    apply Dom.sum; intro k _
    dominance only [h.still_lc k u v, h.still_chr k w z]
  dominance! only [b j 0 0 i, b 0 0 j i, ((h.quad_pd 0).coord i).coord j,
    h.still_lc 0 j i, (h.quad_sym.val.coord i).coord j]

private lemma flux_ct : Ev (CAt 1 flux q) := by
  evt [h.still_metric.mono lc_reg, h.quad_sym.uc 1 le_top] with b c
  unfold flux flux1; est

private lemma flux_pd :
    Ev (pd 0 flux q = ∑ i : Fin 3, ∑ j : Fin 3, pd 0 (flux1 i.succ j.succ) q) := by
  evt [h.still_metric.mono lc_reg, h.quad_sym.uc 1 le_top] with b c
  unfold flux flux1
  pdiff
  rfl

private lemma flux_bd : flux q ≲ ℓ ^ (0.49:ℝ) := by
  apply Dom.sum; intro i _
  apply Dom.sum; intro j _
  unfold flux1
  dominance! only [h.still_lc_space 0 j.succ i.succ (by simp) (by simp),
    (h.quad_sym.val.coord i.succ).coord j.succ]

private lemma flux_err : pd 0 flux q - 1/2 * trace q ≲ 1 := by
  have t : Ev (trace q = ∑ i : Fin 3, ∑ j : Fin 3, flatM i.succ j.succ *
      Hess i.succ j.succ q) :=
    Ev.all (flatM_trace (fun i j => Hess i j q)).symm
  suffices b : pd 0 flux q - 1/2 * trace q - ric still q 0 0 ≲ 1 by
    dominance! only [b, (h.still_ric.coord 0).coord 0]
  evrw [h.flux_pd, t, h.still_metric.mono ric_zero]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Dom.sum; intro i _
  apply Dom.sum; intro j _
  have d := (Dom.const (1/2:ℝ)).mul (h.tidal_hess i j)
  simp only [one_mul] at d
  apply ((h.flux1_err _ _).add d).congr
  evt []; unfold quad; ring

/-! ### Bootstrap to subpower trace and all derivatives

Over short u-length t, MVT gets controlled flux derivative, hence trace,
at some point. MVT again, with the old trace derivative bound, transfers
this back. Interpolate the improved bound. -/

private lemma trace_crude : K.g.Sym ⊤ trace q sly ℓ⁻¹ :=
  (h.hess_sym _ _).add (h.hess_sym _ _)

private lemma trace_gain {p r : ℋ ℝ}
    (hp : ∀ y : ℋ (X 4), Disk y → K.g.Sym ⊤ trace y sly p)
    (t : ℋ ℝ) (ht : Ev (0 < t)) (hs : ¬ K.Lo 0 (t / shutter))
    (hr : (1 : ℋ ℝ) ≲ r)
    (hp' : p * soft * t ≲ r)
    (hf : ℓ ^ (0.49:ℝ) / t ≲ r) :
    K.g.Sym ⊤ trace q sly r := by
  apply h.renew (fun _ => .refl) _ (fun _ d => d.trace_crude) _ (by pay [hr])
  intro y g
  let atU : ℋ (ℝ → X 4) := fun v => X.cons v (X.tail y)
  have disk (v : ℋ ℝ) (hv : v - y 0 ≲ t) : Disk (atU v) :=
    ⟨g.time.add v (by dominance only [hv, hs]), by simpa only [atU, X.tail_cons] using g.width⟩
  have sub {v x : ℋ ℝ} (hv : v - y 0 ≲ t) (hx : Ev (x ∈ Set.uIcc (y 0) v)) :
      x - y 0 ≲ t := hv.segment_left (by simpa only [segment_eq_uIcc])
  have drift (v : ℋ ℝ) (hv : v - y 0 ≲ t) : trace (atU v) - trace y ≲ r := by
    have d := Dom.mvt_gap (f := fun u => trace (atU u)) (s := y 0) (t := v)
      (G := K.g) (r := p * soft) fun x hx =>
        let b := hp _ (disk x (sub hv hx))
        ⟨_, (b.uc.diff le_top).mono fun g => g.along_time, (b.di 0).val⟩
    simpa [atU] using d.trans (by dominance only [hp', hv])
  have one : y 0 + t - y 0 ≲ t := by simpa using Dom.refl
  have d : Ev (∀ v ∈ Set.uIcc (y 0) (y 0 + t),
      HasDerivAt (fun x => flux (atU x)) (pd 0 flux (atU v)) v) :=
    Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv =>
      (disk v (sub one hv)).flux_ct.mono fun b => b.diff1.along_time
  obtain ⟨v, e⟩ := Ev.exists_iff.mp (d.mono fun d => mvt_uIcc d)
  obtain ⟨hv, eq⟩ := Ev.and_iff.mp e
  have b := sub one hv
  simp only [atU, X.cons_tail, add_sub_cancel_left] at eq
  have small : trace (atU v) ≲ r := by
    dominance! only [eq, ht, hf, g.flux_bd, (disk _ one).flux_bd, (disk v b).flux_err, hr]
  dominance only [small, drift v b]

private lemma trace_mid : K.g.Sym ⊤ trace q sly (ℓ ^ (-0.3:ℝ)) := by
  apply h.trace_gain (fun _ d => d.trace_crude) (ℓ ^ (0.72:ℝ)) <;> pay []

lemma trace_sym : K.g.Sym ⊤ trace q sly 1 := by
  apply h.trace_gain (fun _ d => d.trace_mid) (ℓ ^ (0.4:ℝ)) <;> pay []

lemma mixed_sym (i) (hi : i ≠ 0) : K.g.Sym ⊤ (Hess i 3) q sly 1 :=
  h.renew (fun _ => .refl) _ (fun _ d => d.hess_sym i 3)
    (fun _ d => d.mixed i hi) (by pay [])

end Disk

end Lens.Lab

end

/-!
## Radial Taylor formula for the tidal gradient

Complexify the two screen components. Differentiation along a radius
is modeled by conjugate multiplication and one more pure first-screen
derivative, up to derivatives of only two types of error: the screen
trace and the mixed Hessian with one final coordinate.

We use a Taylor flux (a quantity to control by its first derivative),
so that no local coordinate neighborhoods larger than the hollow itself
are required.
-/

namespace Lens.Lab
open Ep Ribbon Gauge Filter

/-! ### Approximate Taylor recurrence -/

/-- Taylor factor for the n-th pure derivative along a line. -/
def factor (z : ℂ) (n : ℕ) (s : ℝ) : ℂ := (z * (1 - ↑s)) ^ n / n.factorial

lemma factor_zero (z : ℂ) (s : ℝ) : factor z 0 s = 1 := by simp [factor]

lemma factor_deriv (z : ℂ) (n : ℕ) (s : ℝ) :
    HasDerivAt (factor z (n+1)) (factor z n s * (-z)) s := by
  have h : HasDerivAt (fun s : ℝ => z * (1 - ↑s)) (-z) s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt.const_sub 1).const_mul z)
  convert! (h.pow (n+1)).div_const ((n+1).factorial : ℂ) using 1
  rw [factor, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_assoc,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega)), div_mul_eq_mul_div]

section
variable {z : ℋ ℂ} (hz : z ≲ 1) {r : ℋ ℝ} {f : ℕ → ℋ (ℝ → ℂ)}
include hz

lemma factor_bd (n : ℕ) {s : ℋ ℝ} (hs : s ≲ 1) : factor z n s ≲ 1 := by
  unfold factor; dominance only [hz, hs]

/-- Taylor flux. -/
def radial (z : ℋ ℂ) (f : ℕ → ℋ (ℝ → ℂ)) (n : ℕ) [Cur] (s : ℝ) :=
  ∑ j ∈ Finset.range (n+1), factor z j s * f j s

lemma radial_deriv {s : ℋ ℝ} (hs : s ≲ 1)
    (d : ∀ n, ∃ e : ℋ ℂ, e ≲ r ∧ Ev (HasDerivAt (f n) (z * f (n+1) s + e) s))
    (n : ℕ) :
    ∃ e : ℋ ℂ, e ≲ r ∧
      Ev (HasDerivAt (radial z f n) (factor z n s * z * f (n+1) s + e) s) := by
  induction n with
  | zero => unfold radial; simpa [factor_zero] using d 0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb, h'⟩ := d (n+1)
    refine ⟨a + factor z (n+1) s * b, by dominance only [ha, hb, factor_bd hz (n+1) hs], ?_⟩
    evt [h, h']
    rw [show radial z f (n+1) = fun t => radial z f n t + factor z (n+1) t * f (n+1) t from
      funext fun t => Finset.sum_range_succ _ _]
    convert! h.add ((factor_deriv z n s).mul h') using 1
    ring

/-- If the f's form an approximate differential chain along a radius, with
multiplier z, use this to approximate endpoint change by weighted pure jets. -/
lemma radial_taylor (f : ℕ → ℋ (ℝ → ℂ)) (N : ℕ) (c : ℕ → ℋ ℂ)
    (d : ∀ (s : ℋ ℝ), s ≲ 1 → ∀ n,
      ∃ e : ℋ ℂ, e ≲ r ∧ Ev (HasDerivAt (f n) (z * f (n+1) s + e) s))
    (tail : ∀ (s : ℋ ℝ), s ≲ 1 → f (N+1) s ≲ r)
    (coeff : ∀ j, j < N → f (j+1) 0 - c j ≲ r) :
    f 0 1 - f 0 0 - ∑ j ∈ Finset.range N, factor z (j+1) 0 * c j ≲ r := by
  have h : radial z f N 1 - radial z f N 0 ≲ r := by
    refine (Dom.mvt_gap (r := r) ?_).trans (by dominance)
    intro s hs
    simp only [Set.uIcc_of_le zero_le_one] at hs
    have b : s ≲ 1 := by dominance only [hs.mono (fun h => h.1), hs.mono (fun h => h.2)]
    obtain ⟨e, he, hd⟩ := radial_deriv hz b (d _ b) N
    exact ⟨_, hd, by dominance only [he, tail s b, hz, factor_bd hz N b]⟩
  have e : (∑ j ∈ Finset.range N, factor z (j+1) 0 * (f (j+1) 0 - c j)) ≲ r := by
    apply Dom.sum; intro j hj
    simpa only [one_mul] using
      (factor_bd hz (j+1) (.const 0)).mul (coeff j (Finset.mem_range.mp hj))
  apply (h.add e).congr
  evt []
  have endpt : radial z f N 1 = f 0 1 := by
    rw [radial, Finset.sum_range_succ', factor_zero]
    simp [factor]
  rw [endpt, radial, Finset.sum_range_succ', factor_zero, one_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  abel

end

/-! ### Complexified tidal gradient

Derive the approximate anti-holomorphic recurrence, first exactly
(`derivative_test`), then estimating its error. -/

/-- Pure word. -/
def wr (n : ℕ) := List.replicate n (1 : Fin 4)

def conjZ (v : X 4) : ℂ := ↑(v 1) - Complex.I * ↑(v 2)

lemma conjZ_eq (v : X 4) : conjZ v = star (Leg.toC (xx v)) := by
  apply Complex.ext <;> simp [Leg.toC, conjZ, xx, tx]

variable [Epoch]

section
open scoped EO
variable [Lab] [Cur]

/-- Pure jet of complexified screen gradient. -/
def test (n : ℕ) (x : X 4) : ℂ :=
  ↑(pds (wr n) (pd 1 low) x 0 0) + Complex.I * ↑(pds (wr n) (pd 2 low) x 0 0)

def err (v : X 4) (n : ℕ) (x : X 4) : ℂ :=
  ↑(v 2) * Complex.I * ↑(pds (wr n) trace x) +
  ↑(v 3) * (↑(pds (wr n) (Hess 1 3) x) + Complex.I * ↑(pds (wr n) (Hess 2 3) x))

variable {x : X 4}

lemma hes_comm (hg : CAt 2 low x) (i j : Fin 4) :
    Hess i j x = Hess j i x := by unfold Hess; rw [pd_comm j i hg]

variable (n : ℕ) (hg : CAt ((wr n).length + 2) low x)
include hg

lemma pd_pds_low (i j : Fin 4) :
    pd j (pds (wr n) (pd i low)) x 0 0 = pds (wr n) (Hess i j) x := by
  have e : pds (j :: wr n) (pd i low) x = pds (wr n ++ [j]) (pd i low) x := by
    apply pds_perm (u := j :: wr n) (List.perm_append_comm (l₁ := [j]))
    simp only [List.length_cons]; est
  rw [pds_cons, pds_append, pds_cons, pds_nil] at e
  unfold Hess
  rw [e, pds_apply, pds_apply] <;> est

lemma test_succ :
    test (n+1) x =
      ↑(pds (wr n) (Hess 1 1) x) + Complex.I * ↑(pds (wr n) (Hess 2 1) x) := by
  unfold test
  rw [show wr (n+1) = 1 :: wr n from List.replicate_succ]
  simp only [pds_cons, pd_pds_low n hg]

lemma pd_test (i : Fin 4) :
    pd i (test n) x =
      ↑(pds (wr n) (Hess 1 i) x) + Complex.I * ↑(pds (wr n) (Hess 2 i) x) := by
  unfold test
  pdiff
  simp only [pd_pds_low n hg]

lemma test_reg : CAt 1 (test n) x := by
  unfold test; est

lemma derivative_test {v : X 4} (hv : v 0 = 0) :
    fderiv ℝ (test n) x v = conjZ v * test (n+1) x + err v n x := by
  have hc : pds (wr n) (Hess 1 2) x = pds (wr n) (Hess 2 1) x := by
    apply pds_congr
    filter_upwards [hg.ev (by simp)] with y hy using hes_comm (hy.lower (by enat_omega)) 1 2
  have hr (i) : CAt (wr n).length (Hess i i) x := by unfold Hess; est
  rw [fderiv_eq_sum, Fin.sum_univ_four, test_succ n hg]
  unfold err conjZ
  rw [show trace = fun y => Hess 1 1 y + Hess 2 2 y from rfl]
  simp only [pd_test n hg, pds_add (wr n) (hr 1) (hr 2), hc]
  simp only [Axes.coord_pi, Complex.real_smul, hv, Complex.ofReal_zero, Complex.ofReal_add]
  linear_combination (↑(v 2) * ↑(pds (wr n) (Hess 2 1) x)) * Complex.I_sq

end

lemma grad_expand (l : Leg) (v : X 4) :
    Leg.toC (l.grad Ep.txJ (xx v)) =
    ∑ j ∈ Finset.range modes, factor (conjZ v) (j+1) 0 * Leg.toC (harmonic l j) := by
  have tc (z : ℂ) : Leg.toC (Leg.fromC z) = z := rfl
  have ts (r : ℝ) (z : X 2) : Leg.toC (r • z) = ↑r * Leg.toC z := by
    apply Complex.ext <;> simp [Leg.toC]
  rw [Leg.grad, tc, star_sum]
  refine Eq.trans ?_ (Finset.sum_subset (s₁ := Finset.range Ep.txJ) ?_ ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    rw [harmonic, ite_eq_left (Finset.mem_range.mp hj), ts, tc, conjZ_eq, factor,
      Complex.ofReal_zero, sub_zero, mul_one, Complex.ofReal_natCast, star_mul, star_pow]
    rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · apply Finset.range_mono
    rw [modes_eq]; omega
  · intro j _ hj
    rw [harmonic, ite_eq_right (mt Finset.mem_range.mpr hj), show Leg.toC 0 = 0 from rfl, mul_zero]

/-!
## The calibrated kick

Here we assemble the radial flux estimate on the aperture disk, giving
the low metric's forcing up to subpower after normalization by L.
-/

variable [Lab]
variable {u : ℋ ℝ} {q v : ℋ (X 4)}

lemma wr_bound {f : ℋ (X 4 → ℝ)} {r : ℋ ℝ}
    (hf : K.g.Sym ⊤ f q sly r) (n : ℕ) :
    pds (wr n) f q ≲ r * ℓ⁻¹ ^ n := by
  simpa only [wr, List.map_replicate, List.prod_replicate] using!
    hf.bound (wr n) le_top

lemma aperture_power (n : ℕ) :
    L ^ n * ℓ⁻¹ ^ n ≲ 1 := by pay []

variable [Ladder]

lemma aperture_many :
    L ^ modes * ℓ⁻¹ ^ modes * ℓ⁻¹ ≲ 1 := by
  have h : apε * (modes : ℝ) = 100 := by
    rw [modes_eq, apε]; price
  pay [h]

variable [Ready]

lemma reg_low (h : Disk q) (n : ℕ) : Ev (CAt ((wr n).length + 2) low q) := by
  simpa using h.low_sym.uc ((wr n).length + 2) le_top

lemma top_test (h : Disk q) :
    (L:ℂ)^(modes+1) * test (modes+1) q ≲ L := by
  evrw [(reg_low h modes).mono (test_succ modes)]
  simp only [pow_succ]
  pay! [wr_bound (h.hess_sym 1 1) modes, wr_bound (h.hess_sym 2 1) modes, aperture_many]

lemma err_bd (h : Disk q) (hv : v ≲ 1) (n : ℕ) :
    (L:ℂ)^n * err v n q ≲ 1 := by
  have t : pds (wr n) trace q ≲ _ := wr_bound h.trace_sym n
  have m (i) (hi : i ≠ 0) : pds (wr n) (Hess i 3) q ≲ _ :=
    wr_bound (h.mixed_sym i hi) n
  unfold err
  pay! [t, m 1 (by decide), m 2 (by decide), hv.coord 2, hv.coord 3, aperture_power n]

omit [Ready] in
public lemma OpenU.aperture (h : OpenU u) (hv : v ≲ 1) :
    Disk (ax u + L • v) := by
  apply h.axis.add
  simp only [add_sub_cancel_left]
  pay [hv]

@[expose] public def boost [Cur] (u : ℝ) := 2 / aim.a0 * W u

lemma axis_scaled (h : OpenU u) (j : ℕ) (hj : j < modes) (i : Fin 2) :
    L^j * aim.Hess tube fields j i u - boost u * harmonic design j i ≲ 1 := by
  have d : (ℓ^j * aim.Hess tube fields j i u -
      (boost u * (ℓ/L)^j) * harmonic design j i) ≲ 1 := by
    change waist priceH ^ j * _ - goal aim design priceH j u i ≲ _
    dominance! only [h.focus.calibration j i hj]
  have b : (L/ℓ)^j * (ℓ^j * aim.Hess tube fields j i u -
      (boost u * (ℓ/L)^j) * harmonic design j i) ≲ 1 := by pay [d]
  apply b.congr
  evt []
  rw [mul_sub, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ell_pos.ne',
    ← mul_assoc _ _ (harmonic design j i), mul_left_comm _ (boost u), ← mul_pow,
    div_mul_div_cancel₀ ell_pos.ne', div_self L_pos.ne', one_pow, mul_one]

lemma axis_test (h : OpenU u) (j : ℕ) (hj : j < modes) :
    ((L:ℂ)^(j+1) * test (j+1) (ax u) -
      ↑L * (↑(boost u) * Leg.toC (harmonic design j))) ≲ L := by
  have d :
      (↑L * ((L^j * aim.Hess tube fields j 0 u - boost u * harmonic design j 0 : ℝ) +
       Complex.I * (L^j * aim.Hess tube fields j 1 u - boost u * harmonic design j 1 : ℝ))) ≲ L :=
    by dominance! only [axis_scaled h j hj 0, axis_scaled h j hj 1]
  apply d.congr
  evt []
  rw [pow_succ', mul_assoc, ← mul_sub]
  congr 1
  rw [test, show Leg.toC (harmonic design j) =
      ↑(harmonic design j 0) + Complex.I * ↑(harmonic design j 1) by
    apply Complex.ext <;> simp [Leg.toC]]
  change _ = (L:ℂ)^j * (↑(aim.Hess tube fields j 0 u) +
    Complex.I * ↑(aim.Hess tube fields j 1 u)) - _
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

def along [Cur] (u : ℝ) (v : X 4) (s : ℝ) := ax u + s • L • v

def probe [Cur] (u : ℝ) (v : X 4) (n : ℕ) (s : ℝ) :=
  (L:ℂ)^n * test n (along u v s)

lemma probe_deriv (hv : v ≲ 1) (hv0 : Ev (v 0 = 0)) {s : ℋ ℝ}
    (h : Disk (along u v s)) (n : ℕ) :
    ∃ e : ℋ ℂ, e ≲ L ∧ Ev (HasDerivAt (probe u v n)
      (conjZ v * probe u v (n+1) s + e) s) := by
  refine ⟨↑L * ((L:ℂ)^n * err v n (along u v s)), by dominance only [err_bd h hv n], ?_⟩
  evt [reg_low h n, hv0] with hg hv0
  have d : HasDerivAt (along u v) (L • v) s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (L • v)).const_add (ax u)
  convert! ((test_reg n hg).diff1.hasFDerivAt.comp_hasDerivAt s d).const_mul ((L:ℂ)^n) using 1
  rw [map_smul, derivative_test n hg hv0, Complex.real_smul, probe, pow_succ]
  ring

lemma radial_kick (h : OpenU u) (hv : v ≲ 1) (hv0 : Ev (v 0 = 0)) :
    test 0 (ax u + L • v) - test 0 (ax u) -
      ↑L * (↑(boost u) * Leg.toC (design.grad txJ (xx v))) ≲ L := by
  have hz : conjZ v ≲ 1 := by unfold conjZ; dominance! only [hv.coord 1, hv.coord 2]
  have hd (s : ℋ ℝ) (hs : s ≲ 1) : Disk (along u v s) := by
    apply h.axis.add; simp only [along, add_sub_cancel_left]; pay [hv, hs]
  apply (radial_taylor hz (fun n => probe u v n) modes
    (fun j => ↑L * (↑(boost u) * Leg.toC (harmonic design j)))
    (fun s hs => probe_deriv hv hv0 (hd s hs))
    (fun s hs => top_test (hd s hs))
    (fun j hj => by simpa [probe, along] using axis_test h j hj)).congr
  evt []
  rw [grad_expand]
  simp only [probe, along, one_smul, zero_smul, add_zero, pow_zero, one_mul, Finset.mul_sum]
  simp only [mul_left_comm]

/-- Kick throughout aperture: change in screen gradient, scaled by aperture,
matches amplified designed kick up to subpower. -/
public lemma screen_kick (h : OpenU u) (hv : v ≲ 1) (hv0 : Ev (v 0 = 0)) (i : Fin 2) :
    (slope (tx i) (ax u + L • v) - slope (tx i) (ax u) -
      L * (boost u * design.grad txJ (xx v) i)) ≲ L := by
  have k := radial_kick h hv hv0
  fin_cases i
  · simpa [test, Leg.toC] using! k.clm Complex.reCLM
  · simpa [test, Leg.toC] using! k.clm Complex.imCLM

/-- Same for ruling direction (designed kick component zero). -/
public lemma ruling_kick (h : OpenU u) (hv : v ≲ 1) (hv0 : Ev (v 0 = 0)) :
    slope 3 (ax u + L • v) - slope 3 (ax u) ≲ L := by
  apply dom_segment_coord; intro z hz
  have d := h.axis.between (h.aperture hv) hz
  refine ⟨(d.slope_sym 3).uc.diff le_top, fun i => ?_⟩
  simp only [add_sub_cancel_left]
  change (L * v i) * _ ≲ _
  by_cases hi : i = 0
  · subst i; dominance! only [hv0]
  have e : Ev (pd i (slope 3) z = Hess i 3 z) :=
    (d.low_sym.uc 2 le_top).mono fun r => by rw [hes_comm r]; unfold slope Hess; pdiff; rfl
  dominance! only [e, (d.mixed_sym i hi).val, hv.coord i]

end Lens.Lab

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
