module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Ratio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Rectangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Monomial.Monomial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Recovery and ratio independence (05)

The field generators and ranks; relative leading coefficients
(before absolute Lie descent); final result.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

open Set Cardinal IntermediateField Abelian NumberField
open scoped Classical

namespace Curve

variable {K : Type} [Field K] [NumberField K] (A : Curve K)

/-! ## The fields -/

def untwisted (L : Type) [Field L] [NumberField L] [Algebra K L] : Sample A.spec where
  L := L
  a := 1
  D := A.spec.over L
  twist := A.twist_base L

lemma quadratic_le : quadratic A.spec ≤ relatives A.spec := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨L,_,_,_,_,rfl⟩
  exact subset_adjoin Qbar (range Sample.relative) ⟨A.untwisted L,rfl⟩

lemma shape_quadratic (u : RealPlace K) : CShape A u ∈ quadratic A.spec := by
  obtain ⟨L,_,_,_,h⟩ := singleQuadratic_exists u
  let z : ℂ := q A.spec (A.spec.over L)
  have gen : Generator A.spec u z := .inr
    ⟨L,inferInstance,inferInstance,inferInstance,h,rfl⟩
  have hz : z ∈ quadratic A.spec :=
    subset_adjoin _ _ ⟨L,inferInstance,inferInstance,inferInstance,h.1,rfl⟩
  exact (A.generator_scaled u z gen).symm.mem _ hz

lemma quadratic_eq : quadratic A.spec = relatives A.spec := by
  refine le_antisymm A.quadratic_le (adjoin_le_iff.mpr ?_)
  rintro _ ⟨x,rfl⟩
  exact (A.relative_scaled x).mem _ (prod_mem fun u _ => pow_mem (A.shape_quadratic u) _)

variable {S : Set (RealPlace K)}

abbrev tuple (u : S) := CShape A u

lemma relatives_eq (h : Representatives A.spec S)
    (z : S → ℂ) (hz : ∀ u, Scaled Qbar (z u) (A.tuple u)) :
    relatives A.spec = adjoin Qbar (range z) := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact (A.relative_reduced h x).mem _ (prod_mem fun u _ =>
      zpow_mem ((hz u).symm.mem _ (subset_adjoin _ _ (mem_range_self u))) _)
  · apply adjoin_le_iff.mpr
    rintro _ ⟨u,rfl⟩
    exact (hz u).mem _ (A.quadratic_le (A.shape_quadratic u))

lemma relatives_tuple (h : Representatives A.spec S) :
    relatives A.spec = adjoin Qbar (range (A.tuple (S := S))) :=
  A.relatives_eq h _ (fun _ => .refl _)

lemma trdeg (h : Representatives A.spec S) :
    Algebra.trdeg Qbar (relatives A.spec) = #S := by
  rw [A.relatives_tuple h]
  exact Monomial.trdeg_ai (A.rep_independent h)

abbrev baseValue : ℂ := v A.spec

lemma relative_eq (x : Sample A.spec) :
    x.relative = x.value / A.baseValue ^ Module.finrank K x.L := by
  simp [Sample.relative,Sample.value,baseValue,q]

lemma value_eq (x : Sample A.spec) :
    x.value = A.baseValue ^ Module.finrank K x.L * x.relative := by
  have ne : A.baseValue ≠ 0 := Complex.ofReal_ne_zero.mpr A.reportValues.pos.ne'
  rw [relative_eq, mul_div_cancel₀ _ (pow_ne_zero _ ne)]

lemma values_eq :
    values A.spec = relatives A.spec ⊔ adjoin Qbar {A.baseValue} := by
  let L := relatives A.spec ⊔ adjoin Qbar {A.baseValue}
  have hv : A.baseValue ∈ values A.spec := subset_adjoin _ _ ⟨A.untwisted K,rfl⟩
  refine le_antisymm (adjoin_le_iff.mpr ?_) (sup_le (adjoin_le_iff.mpr ?_)
    (adjoin_le_iff.mpr (singleton_subset_iff.mpr hv)))
  · rintro _ ⟨x,rfl⟩
    rw [A.value_eq x]
    have le : relatives A.spec ≤ L := le_sup_left
    have re : adjoin Qbar {A.baseValue} ≤ L := le_sup_right
    exact L.mul_mem (pow_mem (re (subset_adjoin _ _ rfl)) _)
      (le (subset_adjoin _ _ (mem_range_self x)))
  · rintro _ ⟨x,rfl⟩
    rw [A.relative_eq x]
    exact div_mem (subset_adjoin _ _ (mem_range_self x)) (pow_mem hv _)

/-! ## Ranks -/

def extended : Option S → ℂ
  | some u => A.tuple u
  | none => A.baseValue

lemma extended_ai (h : Representatives A.spec S) :
    AlgebraicIndependent Qbar (A.extended (S := S)) := by
  let e : Option S ≃ Unit ⊕ S := (Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm ..)
  let y (_ : Unit) := A.baseValue
  rw [show A.extended = Sum.elim y A.tuple ∘ e by funext i; cases i <;> rfl,
    algebraicIndependent_equiv e]
  apply AlgebraicIndependent.sumElim (A.rep_independent h)
  apply algebraicIndependent_unique_type_iff.mpr
  apply IntermediateField.transcendental_adjoin_iff.mp
  rw [← A.relatives_tuple h]
  exact A.transcendence

lemma rankings (h : Representatives A.spec S) : Rankings A.spec S where
  generate z hz := by
    have e := A.relatives_eq h z (fun u => A.generator_scaled _ _ (hz u))
    refine ⟨Monomial.ai_of_trdeg ?_,e⟩
    rw [← e]
    exact A.trdeg h
  trdeg := by rw [A.trdeg h, mk_fintype, Nat.card_eq_fintype_card]
  relative x := Monomial.rank_rule (A.rep_independent h)
    (fun i => A.intRow (x i) S) (fun i => A.row (x i) S) (fun i => A.relative_reduced h (x i))
  absolute {I} _ x := by
    let m (i : I) : Option S → ℤ
      | some u => A.intRow (x i) S u
      | none => Module.finrank K (x i).L
    refine Monomial.rank_rule (A.extended_ai h) m ?_ ?_
    · rintro i (_|u)
      · simp [m,Sample.valueRow]
      · exact A.row _ _ _
    · intro i
      rw [value_eq,Fintype.prod_option,show m i none = (Module.finrank K (x i).L : ℤ) from rfl,
        extended,zpow_natCast]
      exact (A.relative_reduced h _).mul_left _

/-! ## The relative leading coefficient formula -/

section
open BSD BSD.Common BSD.P4

lemma foot : Footing A.spec :=
  letI := Places.canonical K
  Abelian.footing A.toAV

def charge (B : Basin) : ℝ := B.degree (A.toAV.res ℚ).toGS

lemma value (B : Basin) :
    PositiveValue A.spec (v A.spec * Real.exp (A.charge B)) := by
  let := Places.canonical K
  let i : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  refine ⟨mul_pos A.reportValues.pos (Real.exp_pos _), fun X D hD => ?_⟩
  obtain ⟨e,h⟩ := A.reportValues.value X
  rw [mul_right_comm, e, div_mul_cancel₀ _ h.ne', X.B_eq A.toAV,
    rank_eq A.toAV, (isEuler_iff A.toAV _).mp hD]
  rw [charge, ← B.δ_bc _ i.toRingHom]
  exact hasLeading_ofCovariant _ (BSD.P7.leading_rel ..)

lemma charge_twist (B : Basin)
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    (C : Curve L) {a : L} (h : Twist (A.spec.over L) C.spec a) :
    C.charge B = Module.finrank K L * A.charge B := by
  let i := algebraMap K L
  let X := A.bc i
  have hg : X.toGS.GeomIsogenous C.toGS := by
    obtain ⟨_,_,_,f,_,hf,_⟩ := h
    exact GS.Isogenous.of_iso (GS.isoOfBijective
      (Points.homEquiv X.omega.toGS C.omega.toGS f) hf)
  let j := (IsAlgClosed.lift : L →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  have he : B.δ (A.toAV.bc (j.comp i)) = B.δ (C.toAV.bc j) :=
    B.δ_eq_of_isogenous (hg.isogenous j)
  rw [charge, charge, ← B.δ_bc _ j, ← B.δ_bc _ (j.comp i), he,
    ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  ring

lemma relative : ∃ c : ℝ, PositiveValue A.spec c ∧ ∀ x : Sample A.spec,
    PositiveValue x.D (q A.spec x.D * c ^ Module.finrank K x.L) := by
  obtain ⟨B⟩ := Basin.nonempty
  refine ⟨_,A.value B,fun x => ?_⟩
  let C := Curve.of x.D x.twist.1.1 x.twist.1.2.some
  rw [q, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ A.reportValues.pos.ne'),
    ← Real.exp_nat_mul, ← A.charge_twist B C x.twist]
  exact C.value B

end

/-! ## Assembly -/

lemma report : Report A.spec where
  footing := A.foot
  relative := A.relative
  positive := A.reportValues.pos
  value := A.reportValues.value
  base := A.twist_base
  real_curve w := (A.realFiber w).elliptic
  twist := A.twist_exists
  single := single_exists
  singleQuadratic := singleQuadratic_exists
  recover w := A.recover w
  cm := A.cm
  related := A.rel_equivalence
  signs := A.signs
  representatives := A.representatives
  ranking _ := A.rankings
  quadratic_eq := A.quadratic_eq
  transcendence := A.transcendence
  values_eq := A.values_eq

end Curve

public theorem theorem_proved : Theorem where
  hom := homReport
  rectangle := rectangle
  curves h := (Curve.of _ h.1 h.2.some).report

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio
