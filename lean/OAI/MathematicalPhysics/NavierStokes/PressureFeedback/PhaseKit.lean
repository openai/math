module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Ticket
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Badge
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback
open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

namespace PolarPhase
open NonlinearStack

/-!
## Numerical auction margins

Paper III §§RE, RP; chosen log-prices in `Schedule`. These are
based on separated parameters so each condition
at a single fixed slot is easy to check. Here we provide a
convenient API to check costs collectively, without needing to
repeatedly enumerate slots. For example `trop [E.rungs i]`
will recognize margins between successive budget entries even
though `i` is variable.

This section is just the numerical schedule, not wave covectors,
apertures or clocks. Includes `Terms.OK`.
-/

section
variable [p : Params]

/-- Edge with clearance on the log-price scale. Bundled as an `exp` inequality for `trop`. -/
abbrev Wide (lo hi : ℝ) := Real.exp (1000000000000000 * lo) ≤ Real.exp hi

namespace E

variable [Separated p]

/-- All strict margins in a row. -/
theorem rungs (i : ES) :
    Wide (p.B 366.1) (p.B (row i).da) ∧
    Wide (p.B (row i).da) (p.B (row i).crew) ∧
    Wide (p.B (row i).crew) (p.B (row i).pay) ∧
    Wide (p.B (row i).pay) (p.B (row i).rel) ∧
    Wide (p.B (row i).rel) (p.B (row i).gap) ∧
    Wide (p.B (row i).gap) (p.B 399.9) := by
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Real.exp_le_exp.mpr <;> separate

private theorem step_one (i : Fin 10) :
    Wide (p.B (row i.succ).gap) (p.B (row i.castSucc).da) := by
  fin_cases i <;> apply Real.exp_le_exp.mpr <;> separate

/-- Full clearance between any two rows. -/
theorem step {i j : ES} (h : i < j) :
    Wide (p.B (row j).gap) (p.B (row i).da) := by
  induction j using Fin.induction with
  | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
  | succ j ih =>
    obtain h | rfl := lt_or_eq_of_le (show i ≤ j.castSucc from Nat.le_of_lt_succ h)
    · exact (step_one j).trans (by trop [ih h, rungs j.castSucc])
    · exact step_one j

end E

namespace P

variable [Separated p]

/-- All endpoint bounds for a P node, including gap at that node
in each schedule. -/
theorem rungs (i : Node 5) :
    pr 480 ≤ Real.exp (w i) ∧
    Real.exp (w i) ≤ Real.exp (p.B 480 + 6 * p.B 470) ∧
    pr 465.5 ≤ Real.exp (gap i) ∧
    Real.exp (gap i) ≤ Real.exp (7 * p.B 465.5) ∧
    pr 364.01 ≤ Real.exp (EP.pGap i) ∧
    Real.exp (EP.pGap i) ≤ pr 366 := by
  unfold gap w EP.pGap
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Real.exp_le_exp.mpr <;> separate

/-- Decrements along P slots. -/
theorem step_one (i : PS) :
    pr 470 ≤ Real.exp (w i.succ - w i.castSucc) ∧
    pr 465.5 ≤ Real.exp (gap i.castSucc - gap i.succ) ∧
    pr 364.01 ≤ Real.exp (EP.pGap i.castSucc - EP.pGap i.succ) := by
  unfold gap w EP.pGap
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    apply Real.exp_le_exp.mpr <;> separate

/-- Clearance between any two P wavelengths. -/
theorem step {i j : Node 5} (h : i < j) :
    pr 470 ≤ Real.exp (w j - w i) := by
  induction j using Fin.induction with
  | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
  | succ j ih =>
    obtain h | rfl := lt_or_eq_of_le (show i ≤ j.castSucc from Nat.le_of_lt_succ h)
    · trop [step_one j, ih h]
    · exact (step_one j).1

end P

/-! ## Rounded quantities -/

variable [Scale]

section
omit p

lemma wavelength_pos {a : 𝓡} (ha : 0 < a) (w) : 0 < wavelength a w :=
  div_pos (mul_pos (mul_pos zero_lt_two cpi_pos) ha)
    ((mul_pos ha (cpowN_pos _)).trans_le (le_cceil _))

lemma norm_wavelength {a : 𝓡} (ha : 0 < a) (w)
    (h : 1 ≤ ‖a‖ * Real.exp w) :
    ‖wavelength a w‖ = Real.exp (-w) := by
  rw [wavelength, norm_div, norm_cceil_eq (mul_pos ha (cpowN_pos _)).le] <;> trop [h, norm_cpi]

end

private lemma norm_round (r) : ‖cceil (cpowN (p.B r))‖ = pr r := by
  rw [norm_cceil_eq (cpowN_pos _).le, norm_cpowN]
  rw [norm_cpowN]
  exact Real.one_le_exp (p.B_pos _).le

namespace E

lemma meshInv_pos : 0 < meshInv := (cpowN_pos _).trans_le (le_cceil _)
lemma meshInv_int : meshInv ∈ cInt := cceil_mem _
lemma ell_pos (i) : 0 < ell i := wavelength_pos (inv_pos.mpr (cpowN_pos _)) _

lemma norm_meshInv : ‖meshInv‖ = pr 329.5 := norm_round _

lemma norm_ell [Separated p] (i) : ‖ell i‖ = Real.exp (-w i) := by
  apply norm_wavelength (inv_pos.mpr (cpowN_pos _))
  trop [rungs i]

end E

namespace P

lemma B_pos : 0 < B := (cpowN_pos _).trans_le (le_cceil _)
lemma B_int : B ∈ cInt := cceil_mem _
lemma Δ_pos : 0 < Δ := div_pos ((cpowN_pos _).trans_le (le_cceil _)) B_pos

lemma Δ_int : Δ * B ∈ cInt := by
  rw [Δ, div_mul_cancel₀ _ B_pos.ne']
  exact cceil_mem _

lemma ell_pos (i) : 0 < ell i := wavelength_pos (inv_pos.mpr (pow_pos B_pos _)) _

lemma norm_B : ‖B‖ = pr 360 := norm_round _

variable [Separated p]

lemma norm_Δ : ‖Δ‖ = Real.exp (-0.02 * p.B 360) := by
  rw [Δ, norm_div, norm_cceil_eq (cpowN_pos _).le] <;> trop [norm_B]

lemma norm_ell (i) : ‖ell i‖ = Real.exp (-w i) := by
  apply norm_wavelength (inv_pos.mpr (pow_pos B_pos _))
  trop [norm_B, rungs i]

theorem terms_ok : terms.OK where
  norm_ell := norm_ell
  p_pos _ := p.B_pos _
  q_pos := p.B_pos _
  floor j := by
    unfold Terms.total
    change 100000 * ((((5 : ℕ) : ℝ) + 2) * p.B 462) ≤ gap j
    apply Real.exp_le_exp.mp
    trop [rungs j]
  amp_lo i := by
    change gap i.succ + 50 * tax (p.B 462) ≤ gap i.castSucc
    unfold tax
    apply Real.exp_le_exp.mp
    trop [step_one i]
  amp_hi _ := le_rfl
  gap i := by
    change gap i.succ + 100 * tax (p.B 462) ≤ w i.succ - w i.castSucc
    unfold tax
    apply Real.exp_le_exp.mp
    trop [step_one i, rungs i.succ]

end P

namespace EP

lemma ell_pos (i) : 0 < terms.ell i := by
  induction i using nodeCases with
  | e => rw [ell_E]; apply E.ell_pos
  | p => rw [ell_P]; apply P.ell_pos

lemma h_eq (i) : terms.h i = terms.a i.castSucc := rfl
lemma q_eq : terms.q = p.B 363 := rfl

variable [Separated p]

lemma norm_ell (i) : ‖terms.ell i‖ = Real.exp (-terms.w i) := by
  induction i using nodeCases with
  | e => rw [ell_E, w_E, E.norm_ell]
  | p => rw [ell_P, w_P, P.norm_ell]

/-- Node values in both tracts of EP. -/
theorem rungs (j : Node 16) :
    pr 364.01 ≤ Real.exp (terms.a j) ∧
    Real.exp (terms.a j) ≤ pr 399.9 ∧
    Real.exp (p.B 430 - p.B 399.9) ≤ Real.exp (terms.w j) ∧
    Real.exp (terms.w j) ≤ Real.exp (p.B 480 + 6 * p.B 470) := by
  induction j using nodeCases with
  | e i =>
    rw [a_E, w_E]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> trop [E.rungs i]
  | p i =>
    rw [a_P, w_P]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> trop [P.rungs i]

/-- Slot margins. -/
theorem step (i : Slot 16) :
    pr 363 ≤ Real.exp (terms.p i) ∧
    Wide (terms.p i / 2) (terms.a i.castSucc - terms.a i.succ) ∧
    Wide (terms.p i / 2) (terms.w i.succ - terms.w i.castSucc - terms.a i.succ) := by
  induction i using cases with
  | e i =>
    rw [p_E, a_E, w_E]
    induction i using Fin.lastCases with
    | last =>
      let k : ES := Fin.last 10
      rw [show (embE k).succ = pNode 0 from rfl, a_P, w_P]
      refine ⟨?_, ?_, ?_⟩ <;> trop [E.rungs k, P.rungs 0]
    | cast i =>
      rw [show (embE i.castSucc).succ = (embE i.succ).castSucc from rfl, a_E, w_E]
      refine ⟨?_, ?_, ?_⟩ <;>
        trop [E.rungs i.castSucc, E.step_one i, E.rungs i.succ]
  | p i =>
    rw [p_P, succ_embP, node_embP, a_P, a_P, w_P, w_P]
    refine ⟨le_rfl, ?_, ?_⟩ <;> trop [P.step_one i, P.rungs i.succ]

theorem terms_ok : terms.OK where
  norm_ell := norm_ell
  p_pos i := by
    apply Real.exp_lt_exp.mp
    trop [step i]
  q_pos := p.B_pos _
  floor j := by
    rw [Terms.total, q_eq]
    apply Real.exp_le_exp.mp
    trop [rungs j]
  amp_lo i := by
    rw [tax, h_eq]
    apply Real.exp_le_exp.mp
    trop [step i]
  amp_hi _ := le_rfl
  gap i := by
    rw [tax]
    apply Real.exp_le_exp.mp
    trop [step i]

end EP

end

/-! ## Patch certificates -/

section

variable [Scale] [p : Params]

open Metric Polar

/-! ## Axes and the emissions' covectors -/

namespace E

/-- Target covector on an E emission mode. -/
def signal (i : ES) (j c : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  let t := frame x
  t.ky - (if i = 0 then 0 else (j / meshInv) • (t.kx + ε • t.ky)) +
    (if i = 10 then (c * α) • t.kd else 0)

end E

namespace P

/-- Frame index of the mode in P. I-clock/probe and clear #1
fixed at 0, clear #2 fixed at −1, and O-clock/probe use c. -/
def select (i : PS) (c : 𝓡) :=
  if i = 4 ∨ i = 5 then c else if i = 3 then -1 else 0

/-- Target covector on a P emission mode. -/
def signal (i : PS) (j c : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  let t := frame (select i c) x
  if i = 1 ∨ i = 5 then t.kx + (j * Δ) • t.ky else t.ky

end P

/-- Direction budget for axis jets. -/
def elbow := closedBall (0 : AsymptoticVector3) (pr 291)⁻¹

/-- Availability of an axis throughout the annulus. -/
structure Priced (a : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn a zone
  jet : ∀ x ∈ zone, JetBound elbow a x (pr 291)

/-- Frame and coframe identities on the polar zone; local price guarantees. -/
structure Axes : Prop where
  zone_open : IsOpen zone
  R_price : Priced R
  D_price : Priced D
  dr_price : Priced dr
  phi_price : Priced dφ
  dual : ∀ x ∈ zone, ∀ u v, cov x u ⬝ᵥ vec x v = u ⬝ᵥ v
  frameE : ∀ x ∈ zone,
    let t := E.frame x
    t.Ω = -1 ∧ t.kx = Z ∧ t.ky = -dr x ∧ t.kd = dφ x
  frameP : ∀ x ∈ zone, ∀ c,
    let t := P.frame c x
    t.Ω = -1 ∧ t.kx = dr x - c • t.kd ∧ t.ky = Z - P.α • t.kx ∧ t.kd = dφ x - dr x

/-- Local Fast cost common to P in either schedule. -/
abbrev P.localCost : ℝ := p.B 361

/-- Per-slot local cost on EP. -/
def EP.localCost : Slot 16 → ℝ :=
  append (fun i => p.B (E.row i).crew) (fun _ => P.localCost)

/-! ## General pitch/price certificate -/

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

/-- Basic patch certificates and license to the reach (polarization) theorem. -/
structure Quote (b : Banner I J) (t : Terms J)
    (localCost : Slot J → ℝ) (H minH maxDa : ℝ) : Prop where
  ok : b.OK
  dx (j) : ‖b.dx j‖ ∈ Icc minH H
  da (k) : ‖b.da k‖ ∈ Icc 1 maxDa
  grad (k) : ∀ x ∈ b.W, JetBound elbow (b.grad k) x (pr 291 / ‖b.ell (b.slot k).castSucc‖)
  fast {d} : 1 ≤ ‖d‖ → ∀ i, b.Fast d i (t.p i)
  fast_local {d} : 1 ≤ ‖d‖ → ∀ i c, localCost i ≤ c → b.Fast d i c
  slow {dx : AsymptoticVector3} {d} : 1 ≤ ‖d‖ → (∀ j, ‖Banner.diag d j * dx j‖ ≤ H) →
    ∀ i, b.Slow dx d i (t.a i.castSucc)
  reach {d H'} : pr 402 ≤ d → H' ∈ Icc minH H → SupplementaryPaths.Ticket b d H'

/-- License test: every nonzero legal mode in E has nonzero
coefficient of the *main* angle. -/
def EP.License (b : Banner K 16) : Prop :=
  ∀ i x θ m, x ∈ b.W → LayerMatching.Licensed b (embE i) m x θ →
    (∀ k, b.slot k ≠ embE i → m k = 0) → m ≠ 0 → m (.inl (.main i)) ≠ 0

/-- EP patch certificate, including the emitted pitch and deep-solver test. -/
structure EP.Facts (b : Banner K 16) : Prop extends
    Quote b EP.terms EP.localCost (pr 429) (pr 407) (pr 400) where
  signalE (i j c) : ∀ x ∈ b.W,
    LayerMatching.pitch b (embE i) (eAngles (E.mode i j c)) x = E.signal i j c x
  signalP (i j c) : ∀ x ∈ b.W,
    LayerMatching.pitch b (embP i) (pAngles (P.mode i j c)) x = P.signal i j c x
  warrant {D g v} : 1 ≤ D → g ≤ p.B 361 → p.B 400 ≤ v →
    EP.License b → LayerMatching.Warrant b D g v

namespace P

/-- Frequency bounds and stability, in units of the last nonzero
contributing slot, throughout P-only. -/
structure StablePitch (b : Banner KP 5) (i : PS) (m : KP → 𝓡) : Prop where
  high : ∀ x ∈ b.W, (pr 361)⁻¹ ≤ ‖hor (LayerMatching.pitch b i m x)‖
  axial : ∃ a, ∀ x ∈ b.W, LayerMatching.pitch b i m x 2 = a
  jet : ∀ x ∈ b.W, JetBound elbow (LayerMatching.pitch b i m) x (pr 361)
  lip : ∀ x ∈ b.W, ∀ y ∈ b.W,
    ‖LayerMatching.pitch b i m y - LayerMatching.pitch b i m x‖ ≤ pr 361 * ‖y - x‖

/-- P patch certificate, including StablePitch for multi-slot modes. -/
structure Facts (b : Banner KP 5) : Prop extends
    Quote b terms (fun _ => localCost) (pr 479) (pr 435) (pr 361) where
  signalP (i j c) : ∀ x ∈ b.W, LayerMatching.pitch b i (mode i j c) x = signal i j c x
  warrant {D g v} : 1 ≤ D → g ≤ p.B 361 → p.B 362 ≤ v → LayerMatching.Warrant b D g v
  pitch (i : PS) (m : KP → 𝓡) : (∀ k, m k ∈ cInt) →
    (∀ k, ‖m k‖ ≤ Real.exp (2.56 * p.B 360)) →
    (∀ k, i < slot k → m k = 0) → (∃ k, slot k = i ∧ m k ≠ 0) →
    StablePitch b i m
  rx : b.Stable (pr 443)⁻¹ → VorticityClearance.Ticket b

end P
end

/-- Axes and patch certificates for both schedules. -/
class Kit : Prop where
  axes [Scale] [p : Params] [Separated p] : Axes
  ep [Scale] [p : Params] [Separated p] {b : NonlinearStack.Banner K 16} :
    Surface EP.plan b → EP.Facts b
  rp [Scale] [p : Params] [Separated p] {b : NonlinearStack.Banner KP 5} :
    Surface P.plan b → P.Facts b

end PolarPhase

/-!
## Banner certificates

Needed early in the construction — notably for the yaw and
projection to the P-only convention. Does not use the solver
calendars or even the reference desks for pricing.
-/

open PressureFeedback

variable [Scale] [p : Params]
open Material (Farm)

/-- Certificates for the chosen E+P banner. -/
class CoupledStages.HasStageBounds [Material.Farm] [CoupledStages.StageGeometry] : Prop where
  W : CoupledStages.banner.W = yard 8
  core : CoupledStages.banner.core = yard 6.28
  surface : PolarPhase.Surface PolarPhase.EP.plan CoupledStages.banner
  facts : PolarPhase.EP.Facts CoupledStages.banner
  license : PolarPhase.EP.License CoupledStages.banner

/-- Certificates for the P-only banner. -/
class RP.Ink [Material.Farm] [RP.BannerID] : Prop where
  W : RP.banner.W = yard 8
  core : RP.banner.core = yard 7
  surface : PolarPhase.Surface PolarPhase.P.plan RP.banner
  facts : PolarPhase.P.Facts RP.banner
  stable : RP.banner.Stable (PolarPhase.pr 443)⁻¹

/-- Projection license between the chosen banners. -/
class CoupledStages.Coupled [CoupledStages.StageGeometry] [RP.BannerID] : Prop where
  paired : PolarPhase.Paired CoupledStages.banner RP.banner

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
