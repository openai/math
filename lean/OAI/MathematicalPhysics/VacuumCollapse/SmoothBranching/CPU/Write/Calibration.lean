module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.ArenaAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.PilotFlag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Shape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic

/-!
# Calibrating the writing amplitude

Establish `InkCalibrated` of `ArenaAPI` and `InkOK` of `TonesAPI`.

The ink multiplier goes on slot zero. It cancels
* emission/normalization factors (`hingeZ`),
* the universal dark factor in dark lanes,
* the coefficient of the kick, from the axis rule with flag-good pilot.
All the factors needed for this division are well-conditioned and feasible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Calibration

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra Code Stab Param Cal Feas EAlg WJ Low Bridge
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "YB" => level YY
local notation "lp" => plan Precision.low

lemma orth_bound (U : Mat 2 2) (h : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  have e := congrArg (fun M => M j j) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at e
  have b : (U i j) * (U i j) ≤ 1 := by
    rw [← e]
    exact Finset.single_le_sum (f := fun k => U k j * U k j)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rwa [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, one_pow]

lemma proj_real (P : Matrix TT SymIx ℝ) (y : Ten ℂ) :
    P *ᵥ real2 y = fun i => 2 * ((P.map Complex.ofReal *ᵥ y) i).re := by
  ext
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, real2,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Finset.mul_sum, mul_left_comm _ (2 : ℝ)]

lemma unit (z : Hy ℝ) (hz : Std YY z) (hne : Ev (z ≠ 0)) : z ≐[YB] 1 := by
  refine ⟨hz.level_bound, ?_⟩
  ugrow [hne, (hz.map Inv.inv).level_bound]

section
variable [Spec.Shapes]

def zeta : Hy (Lane → ℂ) :=
  fun l => if l.2 = none then 1 else Complex.I * Spec.ratio

lemma zeta_unit [Spec.ShapesOK] (l : Hy Lane) : ‖zeta l‖ ≐[YB] 1 := by
  by_cases e : Ev (l.2 = none)
  · have h : Ev (‖zeta l‖ = 1) := e.mono (by simp +contextual [zeta])
    ugrow [h]
  · have hu : ‖Spec.ratio‖ ≐[YB] 1 :=
      unit _ ((Spec.ShapesOK.std_ratio.mono (by decide)).map _) (by
        simpa using Spec.ShapesOK.ratio_ne)
    have h : Ev (‖zeta l‖ = ‖Spec.ratio‖) :=
      (ev_not.mpr e).mono (by simp +contextual [zeta])
    ugrow [h, hu]

lemma zeta_comp [Spec.ShapesExec] [Session] {W : Work} (l : Hy Lane) :
    Comp lp W (zeta l) := by
  by_cases e : Ev (l.2 = none)
  · exact Comp.one_complex.congr (here_all (ite_eq_left ¡e).symm)
  · exact (Comp.I.mul_complex Spec.ShapesExec.comp_ratio).congr
      (here_all (ite_eq_right (¡(ev_not.mpr e))).symm)

end

section

variable [Spec.Pilot]

def glow : Hy ℂ := (Spec.boost : ℂ) ^ 4

lemma quad [UIdx] : Spec.quad (fun _ => Spec.boost) = glow := by
  simp [Spec.quad, glow, pow_succ]

variable [Built] [Device] [Schedule] [Spec.PilotOK]

lemma glow_unit : ‖glow‖ ≐[YB] 1 := by
  refine unit _ (Spec.PilotOK.std_boost.map fun b => ‖(b : ℂ) ^ 4‖) ?_
  exact Spec.PilotOK.pos_boost.mono fun h => by simp [glow, h.ne']

lemma glow_comp [Session] {W : Work} : Comp lp W glow := by
  simp only [glow, ← Complex.ofReal_natCast]
  exact (Comp.nat_std (Spec.PilotOK.std_boost.mono YY_le_TicketLvl)).ofReal.pow_complex 4

end

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
variable [Playback] [RedRead] [Projector]
variable [Scope] [Built] [Schedule] [Spec.Shapes] [Spec.Pilot] [Flags] [Axis]

def den : Hy (ℤ → Lane → ℂ) :=
  fun k l => 2 * hingeZ k l * zeta l * (Axis.coef k l * glow)

@[instance_reducible]
def inkData : Ink := ⟨fun k l => (den k l)⁻¹⟩

attribute [local instance] inkData

-- Keep common contexts for ink proofs.

set_option linter.unusedSectionVars false

/-! ### Bounds and feasibility -/

variable [MarkReady] [RedOK] [StencilOK] [Spec.ShapesOK] [Spec.PilotOK] [AxisOK]

section
variable [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

lemma mixed_unit : gateMixed k l 0 ≐[YB] 1 :=
  (RedOK.geom (AliveStack.plate j.year)).mixed _

lemma D_unit : ‖hingeD k l‖ ≐[YB] 1 := by
  simp only [hingeD, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
  ugrow [(MarkReady.known j).a, (StencilOK.laws j).pmark_unit]

lemma Z_unit : ‖hingeZ k l‖ ≐[YB] 1 := by
  simp only [hingeZ, norm_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  ugrow [D_unit j, (StencilOK.laws j).rmark_unit, mixed_unit j]

lemma den_unit : ‖den k l‖ ≐[YB] 1 := by
  simp only [den, norm_mul, Complex.norm_ofNat]
  ugrow [Z_unit j, zeta_unit l, AxisOK.bound j, glow_unit]

lemma den_ne : Ev (den k l ≠ 0) := by
  simpa only [ne_eq, norm_eq_zero] using (den_unit j).2.nz (.of_forall one_ne_zero)

lemma ink_unit : ‖ink k l‖ ≐[YB] 1 := by
  change ‖(den k l)⁻¹‖ ≐[YB] 1
  simp only [norm_inv]
  ugrow [den_unit j]

end

section
variable [Spec.ShapesExec] [ArenaSlot] [Session] {W : Work} {b : Hy Bool} {s : Hy ℕ}
variable {k : Var ℤ} {l : Hy Lane} (w : WriteHere W k b s) (hl : Ev (l ∈ active))
include w hl

lemma mixed_comp : Comp lp W (gateMixed k l 0) :=
  (ArenaSlot.comp w hl).mixed .zero (fun _ => by ugrow [])

lemma D_comp : Comp lp W (hingeD k l) :=
  (Comp.I.mul_complex (MarkReady.comp w hl).a.ofReal).mul_complex
    (StencilOK.comp w hl).pmark.ofReal

lemma Z_comp : Comp lp W (hingeZ k l) := by
  have hd : Comp lp W (hingeD k l)⁻¹ :=
    (D_comp w hl).inv_complex (fun e =>
      (D_unit (w.job hl e)).2.mono (level_le_sub.trans Precision.low.sub_le))
  refine (hd.mul_complex (StencilOK.comp w hl).rmark.ofReal).div_complex
    (mixed_comp w hl).ofReal ?_
  intro _ e
  simp only [Complex.norm_real, Real.norm_eq_abs]
  ugrow [mixed_unit (w.job hl e), level_le_sub, Precision.low.sub_le]

lemma ink_comp : Comp lp W (ink k l) := by
  have hd : Comp lp W (den k l) :=
    ((Comp.ofNat_complex.mul_complex (Z_comp w hl)).mul_complex (zeta_comp l)).mul_complex
      ((AxisOK.comp w hl).mul_complex glow_comp)
  exact hd.inv_complex (fun e =>
    (den_unit (w.job hl e)).2.mono (level_le_sub.trans Precision.low.sub_le))

end

theorem ink_ok [Spec.ShapesExec] [ArenaSlot] : InkOK where
  norm := ink_unit
  comp w := ink_comp w

/-! ### Calibration -/

def motifs : Hy (ℤ → Lane → Fin 4 → Ten ℂ) :=
  fun k l i => Spec.tagVec (cal.write k) ⟨jobGate k l, i⟩

lemma swatches_kick [UIdx] (k : ℤ) (l : Lane) (st : Station) (g : Gate) :
    Quad.kick st g (swatches k l) =
      (ink k l * zeta l) • Quad.kick st g (signSlots (motifs k l)) := by
  let c : Fin 4 → ℂ := ![ink k l, zeta l, 1, 1]
  have e : swatches k l = fun i => c i • signSlots (motifs k l) i := by
    funext i j
    fin_cases i
    · rfl
    · rfl
    · change _ = (1 : ℂ) * _
      rw [one_mul]; rfl
    · change _ = (1 : ℂ) * _
      rw [one_mul]; rfl
  have p : ∏ i, c i = ink k l * zeta l := by simp [c, Fin.prod_univ_four]
  rw [e, Quad.kick_smul, p]

variable [WriterOK] [Spec.PilotFlag]

lemma flags [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l) :
    Ev (∀ i, let f := inFlag (ticket (cal.labelStack k)) (jobGate k l) i
             f.good *ᵥ motifs k l i = motifs k l i ∧ f.see *ᵥ motifs k l i = ![↑Spec.boost,0]) := by
  have e [UIdx] : cal.label (cal.write k) = cal.labelStack k := by
    rw [Calendar.label, Calendar.macroOfCycle, Calendar.stackOfCycle_write]; rfl
  refine ev_forall.mpr fun i => ?_
  simp only [← e]
  refine Spec.PilotFlag.write j.write ?_ ?_
  · exact filter_all _ => ⟨layout.mem_terms.mpr ¡j.gate_mem, ¡j.kind⟩
  · exact filter_all _ => ⟨cal.yearOfStack k, ¡j.bank, Or.inl (cal.year_write k)⟩

theorem calibrated : InkCalibrated where
  columns {inst k} hk := by
    obtain ⟨U, orth, kicks⟩ := AxisOK.write hk
    have b : Lim ‖U‖ := .of_le (.of_forall (norm_nonneg _)) (orth.mono (orth_bound _))
    refine ⟨U, Uᵀ, b, by simpa only [Matrix.norm_transpose] using b, orth, ?_⟩
    intro l j
    filter_upwards [kicks j, flags j, den_ne j] with _ kick f nz
    dsimp only at kick f ⊢
    specialize kick (motifs k l) (fun _ => Spec.boost) (fun i => (f i).1) (fun i => (f i).2)
    rw [quad] at kick
    have h : hingeZ k l * ((ink k l * zeta l) * (Axis.coef k l * glow)) = (2 : ℂ)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      convert mul_inv_cancel₀ nz using 1
      change _ = den k l * ink k l
      unfold den
      ring
    rw [swatches_kick, proj_real, gateTime, gateMark, Matrix.mulVec_smul,
      Matrix.mulVec_smul, kick]
    rw [smul_smul (ink k l * zeta l), smul_smul, h]
    funext i
    simp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Write.Calibration.inkData SmoothBranching.CPU.Write.Calibration.ink_ok
  SmoothBranching.CPU.Write.Calibration.calibrated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Calibration
