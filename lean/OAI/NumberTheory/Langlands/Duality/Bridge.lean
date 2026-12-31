module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.ResScalar
public import OAI.NumberTheory.Langlands.FRep.Dagger
public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
import OAI.NumberTheory.Langlands.Baire
import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.RestrictAdj
import OAI.NumberTheory.Langlands.FRep.RestrictContinuous
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Bridge between algebraic and rational coefficients
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open Module

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G]

/-- A span via finite coefficients, recording the multiplier on dimensions. -/
def Bridge (d : ℕ) (X : FRep (QpBar p) G) (Y : FRep ℚ_[p] G) : Prop :=
  ∃ (E : IntermediateField ℚ_[p] (QpBar p)) (_ : FiniteDimensional ℚ_[p] E)
    (Z : FRep E G), finrank ℚ_[p] E = d ∧
      (Z.baseChange (QpBar p)).Iso X ∧ (Z.restrictScalars ℚ_[p]).Iso Y

variable {d : ℕ} {X : FRep (QpBar p) G} {Y : FRep ℚ_[p] G}

theorem exists_bridge [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hc : X.IsContinuous) : ∃ d Y, Bridge d X Y := by
  let b := finBasis (QpBar p) X
  obtain ⟨E,hE,he⟩ := hc.exists_finite_matrix ℚ_[p] b
  obtain ⟨Z,i⟩ := X.exists_map_iso_of_toMatrix b (algebraMap E (QpBar p))
    (fun g j k => ⟨⟨_,he g j k⟩,rfl⟩)
  rw [FRep.map_algebraMap] at i
  exact ⟨_,_,E,hE,Z,rfl,i,.refl _⟩

theorem cont_model [TopologicalSpace G] (hc : X.IsContinuous)
    {E : IntermediateField ℚ_[p] (QpBar p)} {Z : FRep E G}
    (i : (Z.baseChange (QpBar p)).Iso X) : Z.IsContinuous :=
  (FRep.isContinuous_baseChange_iff (Topology.IsInducing.subtypeVal)).mp
    (i.isContinuous_iff.mpr hc)

namespace Bridge

theorem pos (h : Bridge d X Y) : 0 < d := by
  obtain ⟨E,hE,Z,rfl,_⟩ := h
  exact finrank_pos

theorem continuous [TopologicalSpace G] (h : Bridge d X Y) (hc : X.IsContinuous) :
    Y.IsContinuous := by
  obtain ⟨E,hE,Z,_,i,j⟩ := h
  have : IsModuleTopology ℚ_[p] E := isModuleTopologyOfFiniteDimensional
  exact j.isContinuous_iff.mp ((cont_model hc i).restrictScalars _)

theorem comp (h : Bridge d X Y) {H : Type} [Group H] (f : H →* G) :
    Bridge d (X.comp f) (Y.comp f) := by
  obtain ⟨E,hE,Z,rfl,i,j⟩ := h
  exact ⟨E,hE,Z.comp f,rfl,i.comp f,j.comp f⟩

theorem h0 (h : Bridge d X Y) : Y.h0 = d * X.h0 := by
  obtain ⟨E,hE,Z,rfl,i,j⟩ := h
  have hx := (FRep.baseChange_one (k := E) (QpBar p)).homDim i
  have hy := (FRep.baseChange_one (k := ℚ_[p]) E).homDim (.refl Z)
  rw [FRep.homDim_baseChange] at hx
  rw [← j.h0,FRep.h0,FRep.homDim_restrictScalars_right,hy,hx]

private theorem ker_iso {k : Type} [Field k] {X Y : FRep k G} (i : X.Iso Y) :
    X.ρ.ker = Y.ρ.ker := by
  obtain ⟨e⟩ := i
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← e.conj_apply_self]
  have h : e.toLinearEquiv.conj 1 = 1 := by ext x; exact e.toLinearEquiv.apply_symm_apply x
  exact (e.toLinearEquiv.conj.injective.eq_iff).symm.trans (by rw [h])

theorem ker (h : Bridge d X Y) : Y.ρ.ker = X.ρ.ker := by
  obtain ⟨E,hE,Z,rfl,i,j⟩ := h
  rw [← ker_iso i, ← ker_iso j,FRep.ker_restrictScalars,FRep.ker_baseChange]

section

variable {F : Type} [Field F] [NumberField F] {X : FRep (QpBar p) (AbsGal F)} {Y : FRep ℚ_[p] (AbsGal F)}

theorem loc (h : Bridge d X Y) (v : FinPlace F) :
    Bridge d (X.loc v) (Y.loc v) := h.comp _

theorem finitelyRamified (h : Bridge d X Y) (hr : X.FinitelyRamified) :
    Y.FinitelyRamified := by
  refine Filter.Eventually.mono hr fun v hv g hg => ?_
  rw [← MonoidHom.mem_ker, (h.loc v).ker]
  exact hv g hg

theorem dPlus (h : Bridge d X Y) : Y.dPlus = d * X.dPlus := by
  rw [FRep.dPlus,FRep.dPlus,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (h.comp _).h0

end

variable {F : Type} [Field F]

private theorem twist_comp
    {k l : Type} [Field k] [Field l] [Algebra ℚ_[p] k] [Algebra ℚ_[p] l] [Algebra k l]
    [IsScalarTower ℚ_[p] k l] :
    (algebraMap k l).toMonoidHom.comp (cycloPowOver F p k 1) = cycloPowOver F p l 1 := by
  apply MonoidHom.ext
  intro g
  change algebraMap k l (cycloPowOver F p k 1 g) = _
  rw [cycloPowOver_apply,cycloPowOver_apply,zpow_one,zpow_one,← IsScalarTower.algebraMap_apply]

theorem dagger {X : FRep (QpBar p) (AbsGal F)} {Y : FRep ℚ_[p] (AbsGal F)}
    (h : Bridge d X Y) : Bridge d X.dagger (Y.daggerOver p) := by
  obtain ⟨E,hE,Z,rfl,i,j⟩ := h
  refine ⟨E,hE,Z.daggerOver p,rfl,?_,?_⟩
  · refine (FRep.baseChange_twist ..).trans ?_
    rw [twist_comp]
    exact ((FRep.baseChange_dual ..).trans i.dual).twist _
  · rw [FRep.daggerOver, ← twist_comp (k := ℚ_[p]), FRep.restrictScalars_twist]
    exact ((FRep.restrictScalars_dual ..).trans j.dual).twist _

end Bridge

section

open scoped TensorProduct

/-- Dimension comparison on auxiliary spaces. -/
structure Ratio (p : ℕ) [Fact p.Prime] (d : ℕ) (A B : Type)
    [AddCommGroup A] [Module (QpBar p) A] [AddCommGroup B] [Module ℚ_[p] B] : Prop where
  finite : FiniteDimensional ℚ_[p] B → FiniteDimensional (QpBar p) A
  dim : finrank ℚ_[p] B = d * finrank (QpBar p) A

theorem Ratio.make {A B : Type} [AddCommGroup A] [Module (QpBar p) A]
    [AddCommGroup B] [Module ℚ_[p] B]
    {E : Type} [Field E] [Algebra ℚ_[p] E] [Algebra E (QpBar p)] [FiniteDimensional ℚ_[p] E]
    {C : Type} [AddCommGroup C] [Module E C]
    (e : QpBar p ⊗[E] C ≃ₗ[QpBar p] A) (f : B ≃ₗ[ℚ_[p]] ResScalar ℚ_[p] E C) :
    Ratio p (finrank ℚ_[p] E) A B where
  finite _ := by
    have := (ResScalar.finiteDimensional_iff ..).mp f.finiteDimensional
    exact e.finiteDimensional
  dim := by rw [f.finrank_eq, ← e.finrank_eq, ResScalar.finrank, finrank_baseChange]

end

end OAI.NumberTheory.Langlands.Duality
