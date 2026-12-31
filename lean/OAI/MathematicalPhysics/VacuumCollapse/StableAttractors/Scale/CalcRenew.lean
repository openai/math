module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Power-symbol renewal on a box

Power versions of `Gauge.renew_box` in Calc.Interpolate. Isotropic and anisotropic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

public section

variable (K : Scale) {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bd_of_box {d : ℝ} {x : ℋ E} (h : K.g.Box (fun _ => K.val ^ d) x 1) :
    K.Bd (-d) x := /-impl-/ by
  let := Fintype.ofFinite ι
  have hn : Ev (K.val ^ d ≠ 0) := .all (Real.rpow_pos_of_pos K.pos _).ne'
  simp only [bd_iff_dom, fun [Cur] => Real.rpow_neg K.pos.le]
  simpa only [mul_one] using (Gauge.Box.iso hn).mp h

/-- Interpolate on the box dual to the differentiation costs. Starting with
a symbol of any size `a`, improve to size `b` if the values have this size. -/
theorem renew_costs {a b : ℝ} {c : ι → ℝ} {f : ℋ (E → F)} {x : ℋ E}
    (h : ∀ y : ℋ E, K.g.Box (fun i => K.val ^ c i) (y-x) 1 →
      K.ASym c a f y ∧ K.Bd b (f y)) :
    K.ASym c b f x := /-impl-/ by
  let := Fintype.ofFinite ι
  refine Gauge.renew_box (fun _ => Ev.all (Real.rpow_pos_of_pos K.pos _).ne')
    ⟨a-b, fun y hy => ?_⟩ (fun y hy => (h y hy).2.dom)
  simp only [← fun [Cur] => Real.rpow_add K.pos, add_sub_cancel]
  exact (h y hy).1

/-- Isotropic version, on the power ball. -/
theorem renew_ball {a b d : ℝ} {f : ℋ (E → F)} {x : ℋ E}
    (h : ∀ y : ℋ E, K.Bd (-d) (y-x) → K.Sym d a f y ∧ K.Bd b (f y)) :
    K.Sym d b f x :=
  K.renew_costs fun y hy => h y (K.bd_of_box hy)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
