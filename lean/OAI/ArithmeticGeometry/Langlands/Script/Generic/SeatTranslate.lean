module

public import OAI.NumberTheory.Langlands.ED.Code.Shift
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat.SeatPush
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeatCoprime

/-!
# Translate framed points
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable [TorsionLaws] {R : Type} [CommRing R] [Algebra K0 R]
variable [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

open scoped Matrix

private theorem sq_coprime (x : Seat d R) (c v : Param d) :
    let W := (2:ℕ) • Width.sq v
    IsCoprime
      (x.read W (shift W c (fun p => thetaFn (v ⬝ᵥ p)^2)))
      (x.read W (shift W c (fun p => thetaX (v ⬝ᵥ p)))) := by
  dsimp only
  let T : Matrix Unit d P := Matrix.of (fun _ => v)
  let w := (2:ℚ) • (1 : Width Unit)
  have we : w.pull T = (2:ℕ) • Width.sq v := by
    have : Width.pull 1 T = Width.sq v := by
      apply Width.ext
      simp [T, Width.pull_val, Matrix.mul_apply]
    simp [w, this, two_smul]
  have he (f : P → K0) :
      x.read (w.pull T) (shift (w.pull T) c (fun p => f (v ⬝ᵥ p))) =
        (x.push T).read w (fun p => ushift 2 (v ⬝ᵥ c) f (p ())) := by
    rw [Seat.push_read]
    apply congrArg
    funext p
    exact (shift_pull w T c (fun y => f (y ())) p).trans (shift_unit _ _ f _)
  rw [← we]
  exact (he (thetaFn^2)).symm ▸ (he thetaX).symm ▸ (x.push T).shift_coprime _

variable [Division.Laws]

@[no_expose] def Seat.translate (x : Seat d R) (c : Param d) : Seat d R where
  read W := (x.read W).comp (shift W c)
  one := by
    have h : shift 0 c 1 = 1 := by
      funext p
      simp [shift_apply, hol]
    rw [LinearMap.comp_apply, h, x.one]
  mul W V hw hv := by
    obtain ⟨u, hu⟩ := x.mul _ _ hw hv
    refine ⟨u, fun f hf g hg => ?_⟩
    rw [LinearMap.comp_apply, shift_mul]
    exact hu _ (gamma_shift hf c) _ (gamma_shift hg c)
  coprime := sq_coprime x c

theorem Seat.translate_read (x : Seat d R) (c : Param d) (W : Width d) (f) :
    (x.translate c).read W f = x.read W (shift W c f) := (rfl)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
