module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Zoom lemmas for Lipschitz estimates

Along the line from `y` through `x`, magnified by `K ^ max z 0`.
We recover `y` at zero, `x` at the tiny point.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth
open Ep

variable {V : Type*} [MulAction ℝ V] [Cur]

theorem circuit_cancel (r : ℝ) (v : V) :
    K.val ^ (-r) • K.val ^ r • v = v := by
  rw [smul_smul, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_smul]

theorem circuit_cancel' (r : ℝ) (v : V) :
    K.val ^ r • K.val ^ (-r) • v = v := by
  rw [smul_smul, ← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero, one_smul]

end Fifth
end

namespace Ep
namespace Zoom
open scoped Price

@[expose] section

def line {A : Type*} [Sub A] [Add A] [SMul ℝ A] [Cur] (z : ℝ) (x y : A) (t : ℝ) : A :=
  y + t • K.val ^ max z 0 • (x - y)

def tiny [Cur] (z : ℝ) : ℝ := K.val ^ (-max z 0)

/-- Convenience abbreviation. -/
abbrev UnitArg (t : ℋ ℝ) : Prop := K.Bd 0 t

end

open Fifth

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [Cur]

theorem line_zero (z : ℝ) (x y : A) : line z x y 0 = y := by
  rw [line, zero_smul, add_zero]

theorem line_tiny (z : ℝ) (x y : A) : line z x y (tiny z) = x := by
  rw [line, tiny, circuit_cancel, add_sub_cancel]

end

theorem tiny_arg {z : ℝ} : UnitArg (tiny z) :=
  (K.pow_mag _).1.mono (by price)

variable {z p : ℝ}

theorem difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℋ (ℝ → E)} (h : K.Plot .arc u)
    (b : ∀ t : ℋ ℝ, UnitArg t → K.Bd p (u t)) :
    K.Bd (p - z) (u (tiny z) - u 0) := by
  have ht : K.Bd (-z) (tiny z - 0) := by
    simp only [sub_zero]
    exact (K.pow_mag _).1.mono (by price)
  exact h.lip b tiny_arg .zero ht

/-- View regularity available on LF disk. -/
class LFReg [Epoch] : Prop where
  reg (x : ℝ) : lfView.Reg x

theorem difference_view {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : View K E) {u : ℋ (ℝ → E → F)} (h : d.Plot .arc u)
    (b : ∀ t : ℋ ℝ, UnitArg t → d.bare.Bd p (u t)) :
    d.bare.Bd (p - z) (u (tiny z) - u 0) :=
  View.bd_bare.mpr fun x hx =>
    (difference (z := z) (p := p) (h x hx) (fun t ht => View.bd_bare.mp (b t ht) x hx) :)

theorem difference_trace {u : ℋ (ℝ → HTrace)} (h : K.TrPlots .arc u)
    (b : ∀ t : ℋ ℝ, UnitArg t → K.TrPays p (u t)) :
    K.TrPays (p + z) (u (tiny z) - u 0) := by
  intro n x
  exact (difference (z := z) (h n x) (fun t ht => b t ht n x)).mono (by price)

variable [Epoch] {x : ℝ}

theorem line_lf [LFReg] {f g : ℋ LF} (hf : LFGood x p f) (hg : LFGood x p g)
    (h : lfView.Bd (-p - z) (f - g))
    {t : ℋ ℝ} (ht : UnitArg t) : LFGood x p (line z f g t) := by
  have k := (LFReg.reg x).renew_bd ((View.Band.sub hf hg).cap) h
  have diff : LFGood x (p + max z 0) (f - g) := by
    rcases le_total 0 z with e | e
    · exact k.mono le_rfl le_rfl (by price only [e])
    · rw [max_eq_right e, add_zero]
      exact View.Band.sub hf hg
  have sc := (View.Band.const_smul diff (K.pow_mag (max z 0)).1).const_smul ht
  exact View.Band.add hg (sc.mono le_rfl le_rfl (by price))

theorem plot_lf {f g : ℋ LF} (hf : LFGood x p f) (hg : LFGood x p g) (z : ℝ) :
    lfView.Plot .arc (line z f g) := by
  intro y hy
  have bf := (View.bd_bare (d := lfView)).mp (View.Band.bd hf) y hy
  have bg := (View.bd_bare (d := lfView)).mp (View.Band.bd hg) y hy
  exact Scale.Plot.add (.const_bd bg)
    (Scale.Plot.smul (K.plot_id _) (.const_bd ((K.pow_mag (max z 0)).1.smul (bf.sub bg))))

variable {f g : ℋ HTrace}

theorem line_safe (hf : Safe x p f) (hg : Safe x p g)
    (h : K.TrPays (p + z) (f - g))
    {t : ℋ ℝ} (ht : UnitArg t) : Safe x p (line z f g t) := by
  have diff : Safe x (p + max z 0) (f - g) := by
    rcases le_total 0 z with e | e
    · rw [max_eq_left e]
      exact (hf.sub hg).renew h
    · rw [max_eq_right e, add_zero]
      exact hf.sub hg
  exact hg.add (((diff.smul (K.pow_mag (max z 0)).1).smul_zero ht).mono le_rfl (by price))

theorem line_trace (hf : TraceOK x p f) (hg : TraceOK x p g)
    (h : K.TrPays (p + z) (f - g))
    {t : ℋ ℝ} (ht : UnitArg t) : TraceOK x p (line z f g t) :=
  ⟨line_safe hf.safe hg.safe h ht, hg.real.add
    (((hf.real.sub hg.real).smul (K.pow_mag (max z 0)).1.modt).smul ht.modt)⟩

theorem plot_trace (hf : Safe x p f) (hg : Safe x p g) (z : ℝ) :
    K.TrPlots .arc (line z f g) :=
  Scale.TrPlots.add (.const hg.pays)
    (Scale.TrPlots.smul (.const ((hf.pays.sub hg.pays).smul (K.pow_mag (max z 0)).1))
      (K.plot_id _))

end Zoom
end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
