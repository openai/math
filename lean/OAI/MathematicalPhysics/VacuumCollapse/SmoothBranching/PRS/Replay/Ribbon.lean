module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Ribbon data

Fields in chamber coordinates for solving the PRS phase feedback equation
(PRS III.E, IV.C). Low definitions; full interface in `Replay/ABI`. The finite
windows in `veil` allow exact use of finite feedback kernels, with negligible wave
residual at the window tails. Fields themselves will have exact twist.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay

set_option autoImplicit false

public section

noncomputable section

open EAlg Stab.Laser Ultra
open MeasureTheory Set
open scoped ContDiff

@[expose] section

/-- Reduced chamber field (or force in acceleration normalization). -/
abbrev Wave := V 4 → Ten ℝ

def Confined (f : Wave) : Prop :=
  ∀ x, f x ≠ 0 → rad (sp x) ≤ 0.12

/-! ## Switch -/

/-- Taper, one through the indicated tick. -/
def veil (k : ℤ) (t : ℝ) : ℝ :=
  Real.smoothTransition (1 - 100 * (t - Cyl.shift k))

/-- All taper transitions fit within these periodic stripes, which avoid
the lens diamonds. -/
def Stripe (t : ℝ) : Prop :=
  ∃ k : ℤ, t ∈ Icc (Cyl.shift k) (Cyl.shift k + 0.01)

theorem veil_one {k : ℤ} {t : ℝ} (h : t ≤ Cyl.shift k) :
    veil k t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

theorem veil_zero {k : ℤ} {t : ℝ} (h : Cyl.shift k + 0.01 ≤ t) :
    veil k t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith only [h]

theorem veil_cd (k : ℤ) : ContDiff ℝ ∞ (veil k) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem veil_add (k l : ℤ) (t : ℝ) :
    veil (k + l) (t + Cyl.shift l) = veil k t := by
  rw [veil, veil, Cyl.shift_add, add_sub_add_right_eq_sub]

theorem Stripe.add {t : ℝ} (h : Stripe t) (l : ℤ) : Stripe (t + Cyl.shift l) := by
  obtain ⟨k, hlo, hhi⟩ := h
  refine ⟨k + l, ?_⟩
  rw [Cyl.shift_add, add_right_comm _ _ 0.01]
  exact ⟨add_le_add_left hlo _, add_le_add_left hhi _⟩

/-! ## Border -/

/-- One-column border data (or unbordered). -/
structure Band where
  active : Bool
  column : Wave
  sense : Wave

namespace Band

def blank : Band := ⟨false, 0, 0⟩

/-- Field supported spatially near the core and temporally in the fundamental period,
zero at its ends. -/
structure Patch (d : ℝ) (w : Wave) : Prop where
  cd : ContDiff ℝ ∞ w
  support : Confined w
  span : ∀ x, w x ≠ 0 → x 0 ∈ Ioo 0 d

structure Nice (b : Band) (d : ℝ) : Prop where
  blank : b.active = false → b = Band.blank
  column : Patch d b.column
  sense : Patch d b.sense

end Band
end

theorem Confined.compact {w : Wave} (h : Confined w) (a b : ℝ)
    (ht : ∀ x, w x ≠ 0 → x 0 ∈ Icc a b) :
    HasCompactSupport w :=
  .of_support_subset_isCompact
    (((isCompact_Icc (a := a) (b := b)).prod (isCompact_rad_le 0.12)).image
      (txCLE 3).continuous)
    fun x hx => ⟨(x 0, sp x), ⟨ht x hx, h x hx⟩, tx_sp x⟩

namespace Band

theorem Patch.compact {d : ℝ} {w : Wave} (h : Patch d w) : HasCompactSupport w :=
  h.support.compact 0 d fun x hx => Ioo_subset_Icc_self (h.span x hx)

theorem Patch.zero (d : ℝ) : Patch d 0 :=
  ⟨contDiff_const, fun _ e => (e rfl).elim, fun _ e => (e rfl).elim⟩

theorem blank_nice (d : ℝ) : blank.Nice d :=
  ⟨fun _ => rfl, Patch.zero d, Patch.zero d⟩

private theorem exists_integrator :
    ∃ L : (V 4 → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f → L f = ∫ x, f x := by
  let S : Submodule ℝ (V 4 → ℝ) :=
    { carrier := {f | Integrable f volume}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun hf hg => Integrable.add hf hg
      smul_mem' := fun c _ h => Integrable.smul c h }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f.val x
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨L', h⟩ := L.exists_extend
  exact ⟨L', fun f hf => DFunLike.congr_fun h ⟨f, hf⟩⟩

private def probeDot (b : Band) : Wave →ₗ[ℝ] (V 4 → ℝ) where
  toFun w x := b.sense x ⬝ᵥ w x
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' a w := funext fun x => dotProduct_smul a (b.sense x) (w x)

/-- Border functional, using a linear extension of Lebesgue integration.
Thus can be used in pure linear algebra without carrying integrability assumptions.
Use as actual integral e.g. for a nice band and a field continuous near its support. -/
def peek (b : Band) : Wave →ₗ[ℝ] ℝ :=
  exists_integrator.choose.comp (probeDot b)

theorem peek_eq (b : Band) {w : Wave} (h : Integrable fun x => b.sense x ⬝ᵥ w x) :
    b.peek w = ∫ x, b.sense x ⬝ᵥ w x :=
  exists_integrator.choose_spec _ h

theorem peek_congr (b : Band) {w w' : Wave}
    (h : EqOn w w' (Function.support b.sense)) : b.peek w = b.peek w' := by
  apply congrArg exists_integrator.choose
  funext x
  change b.sense x ⬝ᵥ _ = b.sense x ⬝ᵥ _
  by_cases hx : b.sense x = 0
  · rw [hx, zero_dotProduct, zero_dotProduct]
  · exact congrArg (b.sense x ⬝ᵥ ·) (h hx)

theorem blank_peek : blank.peek = 0 :=
  LinearMap.ext fun _ =>
    (blank.peek_congr (w' := 0) fun _ hx => (hx rfl).elim).trans (map_zero _)

end Band

theorem integrable_dot {o w : Wave} (hc : Continuous o)
    (hs : HasCompactSupport o)
    (hw : ∀ x ∈ tsupport o, ContinuousAt w x) :
    Integrable fun x => o x ⬝ᵥ w x := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport o
    · have cd : Continuous fun p : Ten ℝ × Ten ℝ => p.1 ⬝ᵥ p.2 :=
        continuous_fst.dotProduct continuous_snd
      exact cd.continuousAt.comp (hc.continuousAt.prodMk_nhds (hw x hx))
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      rw [hy, Pi.zero_apply, zero_dotProduct]
  · refine hs.mono fun x hx he => hx ?_
    change o x ⬝ᵥ w x = 0
    rw [he, zero_dotProduct]

theorem Band.Nice.integrable {d : ℝ} {b : Band} (h : b.Nice d)
    {w : Wave} (hw : ∀ x ∈ tsupport b.sense, ContinuousAt w x) :
    Integrable fun x => b.sense x ⬝ᵥ w x :=
  integrable_dot h.sense.cd.continuous h.sense.compact hw

/-! ## Twisted fields -/

@[expose] section

abbrev CF := Cx Wave

/-- Probes for the real and imaginary channels. -/
def probe : Bool → ℂ
  | false => 1
  | true => -Complex.I

theorem norm_probe (i : Bool) : ‖probe i‖ = 1 := by
  cases i <;> simp only [probe, norm_one, norm_neg, Complex.norm_I]

/-- Twist through a period in chamber time, keeping probes real-valued as fields. -/
structure Interlace (d : ℝ) (z : ℂ) (f : CF) : Prop where
  cd (v : ℂ) : ContDiff ℝ ∞ (f v)
  support (v : ℂ) : Confined (f v)
  twist (v : ℂ) (x : V 4) : f v (x + tx d 0) = f (v * z) x

/-- Twisted with jets controlled to subpower losses in a fundamental slab. -/
structure Twined (Ω : Scale) (d : Hy ℝ) (z : Hy ℂ) (f : Hy CF) : Prop where
  interlace : Ev (Interlace d z f)
  jets (j : ℕ) (v : Hy ℂ) (x : Hy (V 4)) :
    Ev (‖v‖ ≤ 1) → Ev (x 0 ∈ Icc 0 d) → jnorm j (f v) x ≲[Ω.sub] 1

/-- As `Twined`, with jets negligible there. -/
structure Vanishing (Ω : Scale) (d : Hy ℝ) (z : Hy ℂ) (f : Hy CF) : Prop
    extends Twined Ω d z f where
  negl (j : ℕ) (v : Hy ℂ) (x : Hy (V 4)) :
    Ev (‖v‖ ≤ 1) → Ev (x 0 ∈ Icc 0 d) → jnorm j (f v) x ≺[Ω.poly] 1

/-- Periodize a real pulse with complex weights. For use with pulses compactly
supported in time, so the sums are locally finite. -/
def roll (d : ℝ) (z : ℂ) (w : Wave) : CF :=
  let a (v : ℂ) (x : V 4) :=
    ∑' l : ℤ, (v * z ^ (-l)).re • w (x + tx (l * d) 0)
  Cx.pair (a 1) (a (-Complex.I))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay
