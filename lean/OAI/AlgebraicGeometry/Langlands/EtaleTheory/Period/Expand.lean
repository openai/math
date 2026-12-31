module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.JetFil
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Miniature

import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-! Agreement on constants after passing to the limit. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open scoped TensorProduct
open _root_.CategoryTheory HTheory

variable {p : ℕ} [Fact p.Prime]

lemma single {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] {x : V}
    (h : Function.Bijective (fun a : ℚ_[p] => a • x))
    (B : Type) [CommRing B] [Algebra ℚ_[p] B] :
    Function.Bijective (fun b : B => b ⊗ₜ[ℚ_[p]] x) := by
  let f := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ_[p] V x) h
  have ef : f 1 = x := one_smul ℚ_[p] x
  have ee : (f.baseChange _ B _ _) ∘ (TensorProduct.rid ℚ_[p] B).symm =
      (fun b => b ⊗ₜ[ℚ_[p]] x) := by
    ext b
    rw [Function.comp_apply,TensorProduct.rid_symm_apply,LinearEquiv.baseChange_tmul,ef]
  rw [← ee]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

open AG Space in
lemma origin_sp : SP (origin p) where
  smooth := BaseStable.of_iso Smooth (𝟙 _)
  proper := BaseStable.of_iso Proper (𝟙 _)

variable [PeriodRings] [PeriodRingModel]

namespace Miniature

variable (m : Miniature p) (r : (E p (origin p).left).Connected)
include r

private lemma born (h : SP (origin p)) (x : QpBar p) :
    m.whole h 0 (x • DR.unit _) = algebraMap _ _ x ⊗ₜ (E p _).one := by
  choose f hf using (fun z : QpBar p => (single r (BdRPlus p)).2
    (m.whole h 0 (z • DR.unit _)))
  beta_reduce at hf
  have inj := (single r (BdRPlus p)).1
  have hc (z : ℤ_[p]) :
      f (algebraMap ℚ_[p] _ z) = algebraMap ℚ_[p] _ z :=
    inj ((hf _).trans (m.whole_constant h z))
  let g : QpBar p →+* BdRPlus p :=
    { toFun := f
      map_zero' := by simpa using hc 0
      map_one' := by simpa using hc 1
      map_add' := fun a b => inj (by beta_reduce; rw [TensorProduct.add_tmul,hf,hf,hf,add_smul,map_add])
      map_mul' := fun a b => inj (by
        have eq : (a*b) • DR.unit (origin p) =
            DR.cup (DR.self DR.full) (origin p) (Nat.zero_add 0) (a • DR.unit _) (b • DR.unit _) := by
          erw [mul_smul,map_smul,DR.cup_unit,smul_comm]
        beta_reduce
        rw [hf, eq, whole_cup, ← hf, ← hf, baseChange₂_tmul,GAlg.one_cup]) }
  have hr (z : Inte p) :
      BdRPlus.theta p (f z) = algebraMap (QpBar p) _ z := by
    apply (single r (Cp p)).1
    have h' := m.residue h z
    rw [← cut_whole, ← hf, J.cut, same_tmul, same_tmul, J.res_mk] at h'
    exact h'
  rw [← canonical g hc hr x, ← hf]
  rfl

variable {X : PageBase p} (h : SP X)

lemma whole_scalar (z : QpBar p) :
    m.whole h 0 (z • DR.unit _) = algebraMap _ _ z ⊗ₜ (E p _).one := by
  let f : X ⟶ origin p := toBase X
  rw [← DR.pull_unit f, ← map_smul]
  erw [← m.whole_natural origin_sp h 1 f.left (Over.w f)]
  rw [m.born r, across_tmul,GAlg.Hom.map_one]
  exact congrArg (· ⊗ₜ _) (one_smul _ _)

lemma whole_smul (z : QpBar p) (i x) :
    m.whole h i (z • x) = algebraMap _ (BdRPlus p) z • m.whole h i x := by
  have eq : z • x = DR.cup (DR.self DR.full) X (Nat.zero_add i) (z • DR.unit _) x := by
    erw [map_smul,LinearMap.smul_apply,DR.unit_cup]
  rw [eq,whole_cup,m.whole_scalar r]
  induction m.whole h i x with
  | add _ _ hx hy => simp only [map_add,hx,hy,smul_add]
  | tmul => rw [baseChange₂_tmul,GAlg.one_cup,TensorProduct.smul_tmul', smul_eq_mul]

end Miniature
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
