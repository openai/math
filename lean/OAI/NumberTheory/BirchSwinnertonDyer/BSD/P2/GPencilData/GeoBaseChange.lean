module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI

/-!
# Base change of geometric pencils

Vanishing orders of homogeneous sections, including after base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GPencilData

open Common
open scoped PowerSeries

variable {X : Curve (AlgebraicClosure ℚ)} {L : LineBundle X.toSch}
  {x y : L.Section} (G : GPencilData X L x y)

local notation "𝕂" => AlgebraicClosure ℚ

theorem order_eq (d : ℕ) (s : (L^d).Section) (p : X.pts 𝕂) :
    s.order p = (G.taylor p d s).order :=
  s.order_param (G.param p) _

theorem order_sections (d : ℕ) (a : G.P.HMon d → 𝕂) (p : X.pts 𝕂) :
    (G.sections d a).order p =
      (G.P.expansion (G.points p) (G.P.inflate d a)).order := by
  rw [G.order_eq, G.taylor_sections]

variable {F : Type} [Field F] (i : AlgebraicClosure ℚ →+* F)

def basisBC (d : ℕ) :
    Module.Basis (G.P.HMon d) F ((L.bc i)^d).Section :=
  LineBundle.basisBC i (G.basis d)

@[simp] theorem basisBC_apply (d : ℕ) (m : G.P.HMon d) :
    G.basisBC i d m = (G.basis d m).bc i := LineBundle.basisBC_apply ..

def frameBC (p : X.pts 𝕂) :
    ((L.bc i).fiber ((G.param p).bc i).arc).Frame :=
  LineBundle.bcFrame i (G.frame p)

def taylorBC (p : X.pts 𝕂) (d : ℕ) : ((L.bc i)^d).Section →ₗ[F] F⟦X⟧ :=
  ((L.bc i)^d).taylor ((G.param p).bc i).arc ((G.frameBC i p).pow d)

theorem order_eq_bc (d : ℕ) (s : ((L.bc i)^d).Section) (p : X.pts 𝕂) :
    s.order (X.bcPoint i p) = (G.taylorBC i p d s).order :=
  s.order_param ((G.param p).bc i) _

theorem taylorBC_bc (p : X.pts 𝕂) (d : ℕ) (s : (L^d).Section) :
    G.taylorBC i p d (s.bc i) = PowerSeries.map i (G.taylor p d s) := by
  have h := LineBundle.taylor_bc i (G.param p).arc ((G.frame p).pow d) s
  rw [LineBundle.bcFrame_pow] at h
  exact h

theorem taylorBC_basisBC (p : X.pts 𝕂) (d : ℕ) (m : G.P.HMon d) :
    G.taylorBC i p d (G.basisBC i d m) = PowerSeries.map i (G.P.term (G.points p) m.1) := by
  rw [basisBC_apply, taylorBC_bc, taylor_basis]

def sectionsBC (d : ℕ) : (G.P.HMon d → F) ≃ₗ[F] ((L.bc i)^d).Section :=
  (G.basisBC i d).equivFun.symm

theorem sectionsBC_apply (d : ℕ) (a : G.P.HMon d → F) :
    G.sectionsBC i d a = ∑ m, a m • G.basisBC i d m :=
  (G.basisBC i d).equivFun_symm_apply _

theorem taylorBC_sectionsBC (p : X.pts 𝕂) (d : ℕ) (a : G.P.HMon d → F) :
    G.taylorBC i p d (G.sectionsBC i d a) =
      ∑ m, a m • PowerSeries.map i (G.P.term (G.points p) m.1) := by
  simp only [sectionsBC_apply, map_sum, map_smul, taylorBC_basisBC]

theorem coeff_taylorBC_sectionsBC (p : X.pts 𝕂) (d : ℕ)
    (a : G.P.HMon d → F) (m : ℕ) (j : Fin m) :
    PowerSeries.coeff j (G.taylorBC i p d (G.sectionsBC i d a)) =
      ((G.P.taylor (G.points p) d m).map i).mulVec a j := by
  simp [taylorBC_sectionsBC, Matrix.mulVec, Pencil.taylor, dotProduct, mul_comm]

theorem le_order_sectionsBC_iff (p : X.pts 𝕂) (d : ℕ)
    (a : G.P.HMon d → F) (m : ℕ) :
    (m : ℕ∞) ≤ (G.sectionsBC i d a).order (X.bcPoint i p) ↔
      ((G.P.taylor (G.points p) d m).map i).mulVec a = 0 := by
  rw [G.order_eq_bc i, funext_iff]
  simp only [← coeff_taylorBC_sectionsBC, Pi.zero_apply, Fin.forall_iff]
  exact ⟨fun h j hj => PowerSeries.coeff_of_lt_order j
    (lt_of_lt_of_le (by exact_mod_cast hj) h), PowerSeries.nat_le_order _ _⟩

theorem sectionsBC_map (d : ℕ) (a : G.P.HMon d → 𝕂) :
    G.sectionsBC i d (i ∘ a) = (G.sections d a).bc i := by
  rw [sectionsBC_apply, sections_apply]
  change _ = ((L^d).bcSection i) (∑ m, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.map_smulₛₗ, basisBC_apply]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GPencilData
