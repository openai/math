module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Linear image of a framed point
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable [TorsionLaws] {R : Type} [CommRing R] [Algebra K0 R]

open scoped Matrix

def Seat.push {e : Type} [Fintype e] (x : Seat d R) (T : Matrix e d P) : Seat e R where
  read W := (x.read (W.pull T)).comp ({
    toFun := fun f p => f (T *ᵥ p)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : (Param e → K0) →ₗ[K0] (Param d → K0))
  one := by
    change x.read ((0 : Width e).pull T) 1 = 1
    rw [Width.zero_pull, x.one]
  mul W V hw hv := by
    obtain ⟨u, hu⟩ := x.mul _ _ (hw.pull T) (hv.pull T)
    refine ⟨u, fun f hf g hg => ?_⟩
    rw [Width.add_pull]
    exact hu _ (gamma_pull hf T) _ (gamma_pull hg T)
  coprime v := by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.dotProduct_mulVec]
    simpa only [two_smul, Width.add_pull, Width.sq_pull] using x.coprime (v ᵥ* T)

theorem Seat.push_read {e : Type} [Fintype e] (x : Seat d R) (T : Matrix e d P)
    (W : Width e) (f) :
    (x.push T).read W f = x.read (W.pull T) (fun p => f (T *ᵥ p)) := rfl

end OAI.ArithmeticGeometry.Langlands.Script.Generic
