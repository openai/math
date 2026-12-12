import OAI.Geometry.ExoticSphere.JetCharts.InvariantSections
import OAI.RepresentationTheory.Graded.CofreeComparison

/-!
For the trivial gauge group every section is horizontal and the differential comes from the
coefficients.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open Function

namespace TrivialGauge

lemma form (a : DilationGroup.unit.Form True) :
    DilationGroup.unit.aug True a • 1 = a := by
  have h :
      (Algebra.ofId ℂ (DilationGroup.unit.Form True)).comp (DilationGroup.unit.aug True) =
        .id .. := by
    apply (DilationGroup.unit.tau_gen True).ext
    intro f
    rw [AlgHom.comp_apply, DilationGroup.aug_tau, map_zero, AlgHom.id_apply]
    have e : f = ev 1 f • (1 : DilationGroup.unit.O) := ev_ext fun _ => by rw [map_smul,map_one,smul_eq_mul,mul_one]
    rw [e, map_smul, DilationGroup.tau_one, smul_zero]
  rw [←Algebra.algebraMap_eq_smul_one]
  exact DFunLike.congr_fun h a

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma mem (ρ : RationalRep DilationGroup.unit.O V) (v : V) : v ∈ ρ.invariants := fun _ => ρ.one _

def up (ρ : RationalRep DilationGroup.unit.O V) : V →ₗ[ℂ] SemidirectProduct.unit.sections ρ :=
  (HorizontalForms.hold SemidirectProduct.unit ρ).comp (LinearMap.id.codRestrict _ (mem ρ))

lemma up_val (ρ : RationalRep DilationGroup.unit.O V) (v : V) :
    (up ρ v).val = 1 ⊗ₜ[ℂ] v := rfl

lemma bij_up (ρ : RationalRep DilationGroup.unit.O V) : Bijective (up ρ) := by
  let l := contractLeft (V := V) (DilationGroup.unit.aug True).toLinearMap
  have e : ∀ v, l (1 ⊗ₜ[ℂ] v) = v := by simp [l]
  refine ⟨LeftInverse.injective (g := fun x : SemidirectProduct.unit.sections ρ => l x.val) e,
    fun x => ⟨l x.val, Subtype.ext ?_⟩⟩
  rw [up_val]
  induction x.val with
  | add => simp [TensorProduct.tmul_add, *]
  | tmul a v => simp [l,TensorProduct.tmul_smul,TensorProduct.smul_tmul',form]

variable {ρ : RationalRep DilationGroup.unit.O V} {D : Complex ℂ V}

lemma link_up (h : DilationGroup.unit.CompatibleAction D ρ) :
    ChainCompatible D (SemidirectProduct.unit.ce h) (up ρ) where
  grade _ _ hv := HorizontalForms.hold_grade (v := ⟨_, mem ρ _⟩) h hv
  d v := Subtype.ext (by
    rw [SemidirectProduct.unit.ce_d, up_val, up_val]
    have e :=
      (DilationGroup.unit.twistingCochain_tau True).d_tmul_inv
        (SemidirectProduct.unit.compatibleAction h) 1 (mem _ v)
    rw [(derives_d _).unit, TensorProduct.zero_tmul, zero_add,
      flipSign_on (DilationGroup.unit.form True).one_mem] at e
    simpa using! e.symm)

variable (X : ParameterSpace DilationGroup.unit)

lemma d_zero (a : CESections SemidirectProduct.unit X) :
    (ceDifferential SemidirectProduct.unit X).d a = 0 := by
  obtain ⟨f, e⟩ := (bij_up X.inducedAction).2 a
  rw [←e]
  exact invariantMap_cycle (B := SemidirectProduct.unit) (X := X) ⟨f, mem _ _⟩

lemma bij_low : Bijective (invariantClass SemidirectProduct.unit X) := by
  constructor
  · intro f g h
    obtain ⟨a, e⟩ := ((ceAlgebra SemidirectProduct.unit X).complex.cl_eq
      (invariantMap_cycle (B := SemidirectProduct.unit) f) (invariantMap_cycle (B := SemidirectProduct.unit) g)).mp h
    exact Subtype.ext ((bij_up X.inducedAction).1 (sub_eq_zero.mp (e.symm.trans (d_zero _ a))))
  · intro y
    obtain ⟨x, h, rfl⟩ := ceClass_surj y
    obtain ⟨f, e⟩ := (bij_up X.inducedAction).2 x
    exact ⟨⟨f, mem _ _⟩, ceClass_congr e⟩

def low : X.O →ₐ[ℂ] Morita.AlgebraCohomology (ceAlgebra SemidirectProduct.unit X) :=
  (invariantClass SemidirectProduct.unit X).comp (X.toCoordinateRing.toAlgHom.codRestrict _
      fun _ => mem _ _)

lemma bij (X : ParameterSpace DilationGroup.unit) : Bijective (low X) :=
  (bij_low X).comp (f := fun f => (⟨X.toCoordinateRing f, mem _ _⟩ : invariantAlgebra X))
    ⟨fun _ _ e => congrArg Subtype.val e, fun f => ⟨f.val, rfl⟩⟩

end TrivialGauge

end JetCharts

end

end OAI.Geometry.ExoticSphere
