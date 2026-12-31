module

public import OAI.NumberTheory.Langlands.BdR.Filtration

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HodgeActual
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Compare
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Comparison

/-!
# From geometric comparison to panels
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Filter

set_option autoImplicit false

open HTheory Function
open scoped TensorProduct

section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {D : Layers K} {E : Layers L}

private lemma part_bc (f : D.Arrow (algebraMap K L) E) (a : ℤ)
    (inj : Function.Injective (HTheory.extendSL f.fn))
    (span : Submodule.span L (f.fn '' (D.fil a : Set D.V)) = E.fil a) :
    Bijective (HTheory.extendSL (f.part a)) := by
  let g := (E.fil a).subtype.comp (HTheory.extendSL (f.part a))
  constructor
  · have h : g = HTheory.extendSL f.fn ∘ₗ (D.fil a).subtype.baseChange L := by
      refine LinearMap.ext fun x => ?_
      induction x with
      | add x y hx hy => simp only [map_add, hx,hy]
      | tmul => rfl
    have hin : Function.Injective g := by
      rw [h]
      exact inj.comp (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
    exact fun _ _ e => hin (congrArg (E.fil a).subtype e)
  · have h : E.fil a ≤ LinearMap.range g := by
      rw [← span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨1 ⊗ₜ[K] (⟨x,hx⟩ : D.fil a), one_smul L (f.fn x)⟩
    intro y
    obtain ⟨x,hx⟩ := h y.2
    exact ⟨x,Subtype.ext hx⟩

end

abbrev deRhamHodge [DR.API] : Hodge where
  dR X i := DR.layers X.obj i
  bound _ i := DR.Fil_bot _ (show i < ((i:ℤ)+1).toNat by omega)
  pull _ _ i τ f e := DR.layersArrow i τ f e
  comp _ _ _ _ τ f e υ g d _ _ _ he hf x := by
    subst he hf
    exact DR.map_comp τ f e υ g d x
  base {K L} _ _ _ _ X Y i τ f sq := by
    let := τ.toAlgebra
    let a := DR.layersArrow (X := X.obj) (Y := Y.obj) i (algebraMap K L) f sq.w
    have bc := DR.API.bc (L:=L) (Y:=Y.obj) (sp_var X) sq i
    intro n
    exact ⟨LinearEquiv.ofBijective _ (part_bc a n bc.1.injective (bc.2 n.toNat)),
      fun x => one_smul L (a.part n x)⟩

variable [PeriodRings] [PeriodRingModel] (p : ℕ) [Fact p.Prime]

private lemma stable (c : QpBar p) {b : BdR p} {r : ℤ} (hb : b ∈ BdR.fil p r) :
    c • b ∈ BdR.fil p r := by
  rw [Algebra.smul_def]
  simpa only [zero_add] using BdR.mul_mem_fil (BdR.bar_mem_fil c) hb

private lemma section_fil :
    ∃ f : BdR p →ₗ[QpBar p] QpBar p, f 1 = 1 ∧ ∀ b ∈ BdR.fil p 1, f b = 0 := by
  let S : Submodule (QpBar p) (BdR p) := {
    (BdR.fil p 1).toAddSubmonoid with
    smul_mem' := fun c _ h => stable p c h }
  have ne : S.mkQ 1 ≠ 0 := by
    intro e
    have hm : (1: BdR p) ∈ BdR.fil p (0+1) := (Submodule.Quotient.mk_eq_zero S).mp e
    have := (BdR.coeff_eq_zero BdR.one_mem_fil).mpr hm
    rw [← zpow_zero (BdR.t p), BdR.coeff_t_zpow] at this
    exact one_ne_zero this
  obtain ⟨f,h⟩ := Module.Projective.exists_dual_eq_one (QpBar p) ne
  refine ⟨f ∘ₗ S.mkQ,h,fun b hb => ?_⟩
  rw [LinearMap.comp_apply, show S.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hb,
    map_zero]

abbrev addFil (p : ℕ) [Fact p.Prime] (i : ℤ) := (BdR.fil p i).toAddSubgroup

private lemma tensor_mem (D : Layers (QpBar p)) (F : ℕ → Submodule (QpBar p) D.V)
    (eq : ∀ n, F n = D.fil n) (r : ℤ) (x : D.V) :
    (1 : BdR p) ⊗ₜ[QpBar p] x ∈
      filTensor (addFil p) F r ↔ x ∈ D.fil r := by
  constructor
  · obtain ⟨f,h,e⟩ := section_fil p
    let g := (TensorProduct.lid (QpBar p) D.V).toLinearMap ∘ₗ LinearMap.rTensor D.V f
    intro hx
    have h' : g ((1 : BdR p) ⊗ₜ x) ∈ D.fil r := by
      refine filTensor_induction (motive := fun z => g z ∈ D.fil r)
        (by simp) (fun _ _ u v => by rw [map_add]; exact Submodule.add_mem _ u v) ?_ hx
      intro a b hb y hy
      rw [eq] at hy
      change f b • y ∈ _
      rcases le_or_gt r (a:ℤ) with l|l
      · exact Submodule.smul_mem _ _ (D.anti l hy)
      rw [e b (BdR.fil_anti p (by omega) hb),zero_smul]
      exact Submodule.zero_mem _
    change f 1 • x ∈ _ at h'
    rwa [h,one_smul] at h'
  · intro hx
    refine tmul_filTensor (a:=r.toNat)
      (BdR.fil_anti p (by omega) BdR.one_mem_fil) ?_
    rw [eq]
    rcases le_or_gt 0 r with l|l
    · rwa [Int.toNat_of_nonneg l]
    · rw [show (r.toNat:ℤ)=0 by omega, D.zero]
      trivial

variable (D : Layers (QpBar p)) (V : Type 1) [AddCommGroup V] [Module ℚ_[p] V]

private lemma hull_fil (r : ℤ) (z : Hull p V) :
    z ∈ filScalar ℚ_[p] (addFil p) V r ↔ z ∈ Hull.fil p V r := by
  constructor
  · exact filScalar_induction (motive := fun z => z ∈ Hull.fil p V r)
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      (fun _ hb y => Hull.tmul_mem hb y)
  · intro hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨_,hb,_,rfl⟩ := h
      exact tmul_filScalar hb _
    | zero => exact AddSubgroup.zero_mem _
    | add _ _ _ _ u v => exact AddSubgroup.add_mem _ u v
    | smul c _ _ ih =>
      refine filScalar_induction
        (motive := fun z => c • z ∈ filScalar ℚ_[p] (addFil p) V r)
        (by simp) (fun _ _ u v => by rw [smul_add]; exact AddSubgroup.add_mem _ u v) ?_ ih
      intro b hb y
      rw [TensorProduct.smul_tmul']
      exact tmul_filScalar (show c • b ∈ addFil p r from stable p c hb) y

lemma panel_of_extended
    (f : D.V →ₛₗ[algebraMap (QpBar p) (BdR p)] Hull p V)
    (bij : Bijective (HTheory.extendSL f))
    (fd : FiniteDimensional (QpBar p) D.V)
    (F : ℕ → Submodule (QpBar p) D.V)
    (eq : ∀ n, F n = D.fil n)
    (fil : ∀ r z, HTheory.extendSL f z ∈ filScalar ℚ_[p] (addFil p) V r ↔
      z ∈ filTensor (addFil p) F r) :
    ∃ P : Panel V D, ∀ x, P.φ x = f x := by
  let m : D.V →ₗ[QpBar p] Hull p V := {
    f with
    map_smul' := fun c x => by
      change f (c • x) = _
      rw [LinearMap.map_smulₛₗ]
      exact IsScalarTower.algebraMap_smul (BdR p) c (f x)
  }
  refine ⟨{
    φ := m
    inj := ?_
    finite := fd
    dim := ?_
    strict := ?_
    span := ?_
  }, fun _ => rfl⟩
  · intro x y e
    apply Module.Flat.tensorProduct_mk_injective (QpBar p) D.V (BdR p)
    apply bij.injective
    exact congrArg ((1: BdR p) • ·) e
  · have t := (LinearEquiv.ofBijective _ bij).finrank_eq
    unfold Hull at t
    rwa [Module.finrank_baseChange,Module.finrank_baseChange] at t
  · intro r x
    rw [← hull_fil, ← tensor_mem p D F eq, ← fil, HTheory.extendSL_tmul, one_smul]
    rfl
  · refine top_unique fun x _ => ?_
    obtain ⟨z,rfl⟩ := bij.surjective x
    induction z with
    | add _ _ u v => rw [map_add]; exact Submodule.add_mem _ (u trivial) (v trivial)
    | tmul _ x =>
      rw [HTheory.extendSL_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
