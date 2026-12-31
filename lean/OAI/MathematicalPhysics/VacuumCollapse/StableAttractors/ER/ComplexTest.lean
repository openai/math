module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.JustLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondConicBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw

/-!
# Testing complex leading terms

Taking a real component commutes with polarization constraints,
pairing with a real polarization, and WKB transport.
The relation is also useful for other Einstein polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.ComplexTest

set_option autoImplicit false

open scoped PolyRel.Tactic

variable (f : ℂ →L[ℝ] ℝ)

def rel : PolyRel Unit ℂ ℝ := JustLinear.poly {
  base g a := g () = Complex.ofReal a
  linear g a := f (g ()) = a
  zero := by simp
  zero_linear := by simp
  rat _ := by simp
  add h k := by simp [h, k]
  add_linear h k := by simp [h, k]
  mul h k := by simp [h, k]
  mul_linear h k := by
    rw [Pi.mul_apply, h, ← Complex.real_smul, map_smul, k, smul_eq_mul]
}

def lift {ι : Type} [Fintype ι] : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => f.comp (.proj i)

theorem grad4_map {ι : Type} [Fintype ι] {A : X 4 → ι → ℂ} {x : X 4}
    (hx : DifferentiableAt ℝ A x) :
    grad4 (fun y => lift f (A y)) x = fun i => lift f (grad4 A x i) :=
  funext fun i => pd_clm i _ hx

local notation "ι" v:max => (fun i => Complex.ofReal (v i))

theorem symC (u : Ten ℝ) (ξ : X 4) (v : Ten ℂ) :
    lift f (Raw.symC (ι u) (ι ξ) v) = Raw.symC u ξ (lift f v) :=
  funext fun i => without_expected_type Raw.symC.polyrel (rel f) 0 0 1
    (fun _ => ι u) u (fun _ => rfl)
    (fun _ => ι ξ) ξ (fun _ => rfl)
    (fun _ => v) (lift f v) (fun _ => rfl) i

theorem deWitt (u v : Ten ℝ) (w : Ten ℂ) :
    f (Raw.deWitt (ι u) (ι v) w) = Raw.deWitt u v (lift f w) :=
  without_expected_type Raw.deWitt.polyrel (rel f) 0 0 1
    (fun _ => ι u) u (fun _ => rfl)
    (fun _ => ι v) v (fun _ => rfl)
    (fun _ => w) (lift f w) (fun _ => rfl)

theorem cfront (s : Frozen) (g : TenF) (φ : ScalF) {A : X 4 → Ten ℂ} {x : X 4}
    (hx : DifferentiableAt ℝ A x) :
    lift f (s.cfront g φ A x) = s.front g φ (fun y => lift f (A y)) x := by
  have hr (a : ℝ) : (rel f).rel 0 (fun _ => Complex.ofReal a) a := rfl
  funext i
  change (rel f).rel 1 (fun _ => s.cfront g φ A x i)
    (s.front g φ (fun y => lift f (A y)) x i)
  simp only [Frozen.cfront, Frozen.front, grad4_map f hx]
  unfold Raw.front
  polyrel <;> rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.ComplexTest
