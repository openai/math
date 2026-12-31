module

public import OAI.ArithmeticGeometry.Langlands.UnramifiedConstants
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Completed unramified field

The closure in Cp of the subfield generated over ℚp by prime-to-p roots of unity.
Used for Lang periods.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]

namespace periodUnram

def toCp : periodUnram p →ₐ[ℚ_[p]] Cp p :=
  (IsScalarTower.toAlgHom _ (QpBar p) _).comp (periodUnram p).val

end periodUnram

/-- Closure of the unramified field. -/
def completeUnram : IntermediateField ℚ_[p] (Cp p) :=
  { (periodUnram.toCp p).fieldRange.toSubfield.topologicalClosure with
    algebraMap_mem' := fun x => subset_closure
      ((periodUnram.toCp p).fieldRange.algebraMap_mem x) }

namespace completeUnram


def ofUnram : periodUnram p →ₐ[ℚ_[p]] completeUnram p :=
  (periodUnram.toCp p).codRestrict (completeUnram p).toSubalgebra
    (fun x => subset_closure (Set.mem_range_self x))

theorem coe_ofUnram (x : periodUnram p) :
    (ofUnram p x : Cp p) = algebraMap (QpBar p) _ x := rfl

theorem denseRange : DenseRange (ofUnram p) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.property

instance : CompleteSpace (completeUnram p) :=
  isClosed_closure.completeSpace_coe

variable {p}

theorem smul_mem (g : Gp p) {x : Cp p} (hx : x ∈ completeUnram p) :
    g • x ∈ completeUnram p := by
  let h : Set.MapsTo (g • ·) (Set.range (periodUnram.toCp p))
      (Set.range (periodUnram.toCp p)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨periodUnram.restrict g y, ?_⟩
    change algebraMap (QpBar p) _ (periodUnram.restrict g y) = g • algebraMap (QpBar p) _ y
    rw [periodUnram.coe_restrict, Cp.smul_algebraMap]
    rfl
  exact h.closure (continuous_const_smul _) hx

instance : MulSemiringAction (Gp p) (completeUnram p) where
  smul g x := ⟨_, smul_mem g x.2⟩
  one_smul x := Subtype.ext (one_smul _ (x : Cp p))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : Cp p))
  smul_zero g := Subtype.ext (smul_zero g : _ = (0 : Cp p))
  smul_add g x y := Subtype.ext (smul_add g (x : Cp p) y)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g (x : Cp p) y)

theorem coe_smul (g : Gp p) (x : completeUnram p) :
    (↑(g • x) : Cp p) = g • (x : Cp p) := rfl

theorem smul_ofUnram (g : Gp p) (x : periodUnram p) :
    g • ofUnram p x = ofUnram p (periodUnram.restrict g x) := by
  apply Subtype.ext
  rw [coe_smul, coe_ofUnram, coe_ofUnram, periodUnram.coe_restrict, Cp.smul_algebraMap]
  rfl

instance : ContinuousSMul (Gp p) (completeUnram p) where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

instance : IsIsometricSMul (Gp p) (completeUnram p) where
  isometry_smul g x y := isometry_smul _ g (x : Cp p) y

instance : SMulCommClass (Gp p) ℚ_[p] (completeUnram p) where
  smul_comm g a x := Subtype.ext (smul_comm g a (x : Cp p))

instance : SMulCommClass ℚ_[p] (Gp p) (completeUnram p) := .symm ..

theorem norm_ofUnram (x : periodUnram p) : ‖ofUnram p x‖ = ‖x‖ :=
  norm_algebraMap' (Cp p) (x : QpBar p)

theorem smul_eq_of_root {g h : Gp p}
    (H : ∀ (x : QpBar p) n, p.Coprime n → x ^ n = 1 → g x = h x)
    (x : completeUnram p) : g • x = h • x := by
  refine denseRange p |>.induction_on x
    (isClosed_eq (continuous_const_smul _) (continuous_const_smul _)) ?_
  intro y
  rw [smul_ofUnram, smul_ofUnram]
  have : (periodUnram.restrict g).toAlgHom = (periodUnram.restrict h).toAlgHom := by
    apply periodUnram.hom_ext
    intro z n hn hz
    change periodUnram.restrict g z = periodUnram.restrict h z
    apply Subtype.ext
    rw [periodUnram.coe_restrict, periodUnram.coe_restrict]
    exact H _ n hn (congrArg Subtype.val hz)
  exact congrArg _ (DFunLike.congr_fun this y)

end completeUnram
end OAI.ArithmeticGeometry.Langlands
