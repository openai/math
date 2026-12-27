module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc.Calculation

/-!
# Fourier computation: interface

Fixing a label and base point, differentiate the elliptic unit
and express via the two components V, H.
`cold` evaluates V on a negative offset via weight-one series.
`conv` evaluates a convolution via a weight-(t+2) series.
The residue computations are in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc.Calculation`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open MeasureTheory Complex Polar
open scoped Real

variable {D : ℕ} [NeZero D]

structure Gradient (h : Tile D) (M : Label D) (W : ℂ → Tor → ℂ) (z : ℂ) where
  V : Tor → ℂ
  H : Tor → ℂ
  diff : ∀ (a : Row ℝ),
    let p := spot M h
    ord p (proj a) = 0 → ord p (proj a - p) = 0 →
      DifferentiableAt ℝ (ratio W p) (z,a) ∧
      ∀ b, fderiv ℝ (ratio W p) (z,a) b = ratio W p (z,a) *
          (V (proj a) * coord z b.2 + H (proj a) * b.1)
  cold : ∀ R, Off h R → HasFlurry (wintry h R M z) (V (-spot M R))
  conv : ∀ (t : ℕ) (R : Tile D), Off h R →
    let f := fun y : Fin t → Tor => H (-spot M R - ∑ i, y i) * ∏ i, V (y i)
    Integrable f ∧
    HasFlurry (crystal t h R M z) (- (2*π*I) * ∫ y, f y)

theorem gradients {h : Tile D} (hh : h + h ≠ 0)
    {M W} (fw : Frame (spot M h) W) {z} (hz : 0 < z.im) :
    Nonempty (Gradient h M W z) := by
  exact ⟨⟨_,_,FiberCalc.ratio_diff fw hz,FiberCalc.cold hh fw hz,FiberCalc.conv hh fw hz⟩⟩

omit [NeZero D] in
theorem axis_twice (hD : 4 ≤ D) (k : Fin 2) :
    axis D k + axis D k ≠ 0 := by
  intro e
  have he := congrFun e k
  simp only [Pi.add_apply,axis_at,one_add_one_eq_two,Pi.zero_apply] at he
  have hd := (ZMod.natCast_eq_zero_iff 2 D).mp (by simpa using he)
  have := Nat.le_of_dvd (by decide) hd
  omega

theorem gradients_axis (hD : 4 ≤ D) {k : Fin 2} {M W}
    (fw : Frame (spot M (axis D k)) W) {z} (hz : 0 < z.im) :
    Nonempty (Gradient (axis D k) M W z) :=
  gradients (axis_twice hD k) fw hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
