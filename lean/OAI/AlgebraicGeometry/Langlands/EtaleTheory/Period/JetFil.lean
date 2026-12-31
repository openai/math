module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Jet
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.BaseDense
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.EtaleAPI

/-! Filtration facts used in passing from a jet-valued map to a comparison. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open scoped TensorProduct
open BdRPlus HTheory

variable [PeriodRings] [PeriodRingModel] {p : ℕ} [Fact p.Prime]

abbrev includePlus (p : ℕ) [Fact p.Prime] :=
  IsScalarTower.toAlgHom ℚ_[p] (BdRPlus p) (BdR p)

omit [PeriodRingModel] in
lemma mem_cut {r : ℤ} {x : BdR p} :
    x ∈ cutFil p r ↔ ∃ y, BdR.t p ^ r * includePlus p y = x := Iff.rfl

omit [PeriodRingModel] in
lemma include_mem (x) : includePlus p x ∈ cutFil p 0 :=
  mem_cut.mpr ⟨_, by rw [zpow_zero, one_mul]⟩

lemma coeffFil : CoeffFil (cutFil p) where
  one := by simpa using include_mem (p := p) 1
  mul := by
    simp only [mem_cut]
    rintro i j _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x*y, by rw [map_mul,zpow_add₀ (BdR.t_ne_zero p),mul_mul_mul_comm]⟩
  anti := by
    intro i j h x hx
    obtain ⟨y,rfl⟩ := mem_cut.mp hx
    refine mem_cut.mpr ⟨t p ^ (j-i).toNat * y, ?_⟩
    rw [map_mul, map_pow]
    change _ * (BdR.t p ^ _ * _) = _
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (BdR.t_ne_zero p)]
    congr 2; omega

lemma assocInclude {τ} (h : Associated (t p) τ) :
    includePlus p τ ≠ 0 ∧ includePlus p τ ∈ cutFil p 1 ∧ (includePlus p τ)⁻¹ ∈ cutFil p (-1) := by
  obtain ⟨u,rfl⟩ := h
  rw [map_mul]
  refine ⟨mul_ne_zero (BdR.t_ne_zero p) ((u.isUnit.map _).ne_zero),
    mem_cut.mpr ⟨u, by rw [zpow_one];rfl⟩, mem_cut.mpr ⟨(u⁻¹ : (BdRPlus p)ˣ), ?_⟩⟩
  rw [zpow_neg,zpow_one,mul_inv]
  refine congrArg _ (eq_inv_of_mul_eq_one_left ?_)
  rw [← map_mul, Units.inv_mul, map_one]

lemma assoc_of_calibrate {μ} (h : Associated μ (t p))
    {τ} (a : QpBar p) (e : J.mk p 2 (algebraMap _ _ a * τ) = J.mk p 2 μ) :
    Associated (t p) τ := by
  obtain ⟨u,rfl⟩ := h.symm
  rw [← sub_eq_zero, ← map_sub, J.mk_zero] at e
  obtain ⟨c,hc⟩ := e
  rw [sub_eq_iff_eq_add',sq,mul_assoc,← mul_add] at hc
  have hu : IsUnit (u.val + t p * c) := by
    apply (dvr p).isUnit
    simpa using (u.isUnit.map (theta p)).ne_zero
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hc
    exact mul_ne_zero (t_ne_zero p) hu.ne_zero hc.symm
  have has : Associated τ (algebraMap _ _ a * τ) :=
    ⟨((isUnit_iff_ne_zero.mpr ha).map _).unit, mul_comm ..⟩
  exact (show Associated _ _ from ⟨hu.unit,hc.symm⟩).trans has.symm

omit [PeriodRingModel] in
lemma cut_mem {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module.Finite ℚ_[p] V]
    (d : ℕ) {x : BdRPlus p ⊗[ℚ_[p]] V} (h : J.cut p d x = 0) :
    same (includePlus p) x ∈ filScalar ℚ_[p] (cutFil p) V d := by
  let b := Module.Free.chooseBasis ℚ_[p] V
  rw [← (b.baseChange _).sum_repr x,map_sum]
  apply sum_mem
  intro i _
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, same_tmul]
  apply tmul_filScalar
  have hd : t p ^ d ∣ (b.baseChange _).repr x i := by
    rw [← J.mk_zero, ← same_repr, show same _ x = _ from h, map_zero]
    rfl
  obtain ⟨y,hy⟩ := hd
  exact mem_cut.mpr ⟨y, by rw [hy,map_mul,map_pow,zpow_natCast];rfl⟩

lemma canonical (f : QpBar p →+* BdRPlus p)
    (c : ∀ z : ℤ_[p], f (algebraMap ℚ_[p] _ z) = algebraMap ℚ_[p] _ z)
    (r : ∀ x : Inte p, theta p (f x) = algebraMap (QpBar p) _ x)
    (x : QpBar p) :
    f x = algebraMap _ _ x := by
  have hc : f.comp (algebraMap ℚ_[p] _) = algebraMap _ _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext c)
  let a : QpBar p →ₐ[ℚ_[p]] BdRPlus p := ⟨f,DFunLike.congr_fun hc⟩
  let b := IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (BdRPlus p)
  have hr : (theta p).toRingHom.comp f = algebraMap _ _ := by
    refine RingHom.ext fun y => ?_
    rcases le_total ‖y‖ 1 with h|h
    · exact r ⟨y,h⟩
    apply inv_injective
    rw [← map_inv₀, ← map_inv₀]
    exact r ⟨_, by rw [mem_unitBall, norm_inv]; exact inv_le_one_of_one_le₀ h⟩
  have h : IsAlgebraic ℚ_[p] (a x - b x) :=
    ((Algebra.IsAlgebraic.isAlgebraic x).algHom a).sub ((Algebra.IsAlgebraic.isAlgebraic x).algHom b)
  by_contra hn
  exact ((h.isIntegral.isUnit (sub_ne_zero.mpr hn)).map (theta p)).ne_zero (by
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hr x).trans (theta_bar x).symm)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
