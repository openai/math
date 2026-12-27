module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
public import OAI.NumberTheory.BirchSwinnertonDyer.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Tickets

/-!
# Customs in primary induction

Propagation lemmas: bound the test leak and realize every integral
vector by an individual parcel. Used in Polaris.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

variable {A B C : Coeff}
variable {V : Submodule ℂ (A.ι → ℂ)} {W : Submodule ℂ (B.ι → ℂ)}

theorem Customs.of_ki (h : A.Customs V) (e : KIso A B)
    (le : ∀ x ∈ V, e.matrix.val.castInt ℂ *ᵥ x ∈ W) :
    B.Customs W := by
  exact Customs.of_ki_proof h e le

theorem cof_customs {Y : GS ℚ} [Y.IsSemiAV] {s : Shape} (M : OneMotive Y s) :
    M.cof.Customs (LinearMap.ker M.per) := by
  exact cof_customs_proof M

theorem Customs.twist (h : A.Customs V) : A.twist.Customs ⊥ := by
  exact Customs.twist_proof h

theorem Customs.sum (h : A.Customs V) (k : B.Customs W)
    {U : Submodule ℂ ((A.sum B).ι → ℂ)}
    (left : ∀ x ∈ V, (inl A B).matrix.castInt ℂ *ᵥ x ∈ U)
    (right : ∀ x ∈ W, (inr A B).matrix.castInt ℂ *ᵥ x ∈ U) :
    (A.sum B).Customs U := by
  exact Customs.sum_proof h k left right

theorem Coupon.customs {i : A ⟶ B} {p : B ⟶ C}
    (c : Coupon i p) (spl : Matrix.Splitting i.matrix p.matrix)
    (h : A.Customs V) (le : c.F ≤ W) (sub : ∀ x ∈ V, i.matrix.castInt ℂ *ᵥ x ∈ W) :
    B.Customs W := by
  exact Coupon.customs_proof c spl h le sub

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
