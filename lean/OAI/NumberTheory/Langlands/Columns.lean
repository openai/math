module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Strings
public import OAI.NumberTheory.Langlands.HarmonicCoeff

/-!
# Column description of coefficient flows and eigenspaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.TensorProduct TensorProduct FundamentalCurve.Via

variable {K : Type*} [Group K] [TopologicalSpace K]
    (V E : HilbRep (TimeGroup K))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)

/-- Action matrices. -/
abbrev mat (z : TimeGroup K) : Matrix ι ι ℂ :=
  LinearMap.toMatrix b.toBasis b.toBasis (E.ρ z).toLinearMap

theorem mat_mul (z w : TimeGroup K) : E.mat b (z*w) = E.mat b z * E.mat b w := by
  unfold mat
  rw [map_mul, ← LinearMap.toMatrix_mul]
  rfl

theorem mat_one : E.mat b 1 = 1 := by
  unfold mat
  rw [map_one]
  exact LinearMap.toMatrix_id b.toBasis

abbrev fieldKnot : Submodule ℂ (Col ι V) :=
  knot (fun k : K => V.ρ (1, k)⁻¹) (fun k => E.mat b (1, k))

abbrev fullKnot : Submodule ℂ (Col ι V) :=
  knot (fun z => V.ρ z⁻¹) (E.mat b)

variable [FiniteDimensional ℂ E]

theorem columns_ρ (z : TimeGroup K) (x : V ⊗[ℂ] E) :
    columns V b ((V.tensorFin E).ρ z x) =
      mix (E.mat b z) (lines (V.ρ z) (columns V b x)) := by
  obtain ⟨v, rfl⟩ := (columns V b).symm.surjective x
  rw [LinearIsometryEquiv.apply_symm_apply, columns_symm_apply, map_sum]
  simp_rw [tensorFin_tmul]
  rw [map_sum]
  refine PiLp.ext fun i => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, mix_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [columns_tmul, mat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  simp [lines_apply]

theorem columns_fixed_iff (z : TimeGroup K) (x : V ⊗[ℂ] E) :
    (V.tensorFin E).ρ z⁻¹ x = x ↔
      lines (V.ρ z⁻¹) (columns V b x) = mix (E.mat b z) (columns V b x) := by
  rw [← (columns V b).injective.eq_iff, columns_ρ]
  constructor
  · intro h
    nth_rw 2 [← h]
    rw [← mix_mul, ← mat_mul, mul_inv_cancel, mat_one, mix_one]
  · intro h
    rw [h, ← mix_mul, ← mat_mul, inv_mul_cancel, mat_one, mix_one]

def onSub {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [Module ℂ A] [Module ℂ B] {S : Submodule ℂ A} {T : Submodule ℂ B}
    (e : A ≃ₗᵢ[ℂ] B) (h : ∀ x, x ∈ S ↔ e x ∈ T) : S ≃ₗᵢ[ℂ] T where
  toFun x := ⟨e x, (h _).mp x.property⟩
  invFun y := ⟨e.symm y, (h _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul e a x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  norm_map' x := e.norm_map x

def fieldColumns : (V.tensorFin E).flow ≃ₗᵢ[ℂ] V.fieldKnot E b :=
  onSub (S := (V.tensorFin E).field) (columns V b) (fun x => by
    rw [mem_field, ← (Equiv.inv K).forall_congr_right]
    apply forall_congr'
    intro k
    simpa using V.columns_fixed_iff E b (1, k) x)

theorem fieldColumns_apply (x) :
    (V.fieldColumns E b x).1 = columns V b x.1 := rfl

theorem fieldColumns_flow (z : TimeGroup K) (x) :
    (V.fieldColumns E b ((V.tensorFin E).flow.ρ z.1 x)).1 =
      mix (E.mat b z⁻¹) (lines (V.ρ z⁻¹) (V.fieldColumns E b x).1) := by
  rw [fieldColumns_apply, flow_eq]
  exact columns_ρ V E b z⁻¹ _

def fullColumns : (V.tensorFin E).orbifold ≃ₗᵢ[ℂ] V.fullKnot E b :=
  onSub (columns V b) (fun x => by
    rw [mem_orbifold, ← (Equiv.inv (TimeGroup K)).forall_congr_right]
    exact forall_congr' (fun z => columns_fixed_iff V E b z x))

theorem fullColumns_apply (x) :
    (V.fullColumns E b x).1 = columns V b x.1 := rfl

def subexpIso (s : ℂ) : V.flow.exponent s ≃ₗᵢ[ℂ] V.subexp s :=
  ⟨Submodule.equivMapOfInjective _ V.field.subtype_injective _, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.HilbRep

namespace OAI.NumberTheory.Langlands.Harmonic

open _root_.TensorProduct TensorProduct FundamentalCurve.Via

variable {K : Type*} [Group K] [TopologicalSpace K]
    (H : Harmonic K) (d : Fin 3) (B : OpenSubgroup K) (E : HilbRep (TimeGroup B))
    [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (s : ℂ)

def exponentColumns :
    (H.flow d B E).exponent s ≃ₗᵢ[ℂ] ((H.grade d).resTime B).fullKnot (E.timeTwist s) b :=
  ((H.coeff d B E).subexpIso s).trans
    ((LinearIsometryEquiv.ofEq _ _ (H.exponent_eq_orbifold d B E s)).trans
      (((H.grade d).resTime B).fullColumns (E.timeTwist s) b))

theorem exponentColumns_apply (x) :
    (H.exponentColumns d B E b s x).1 = columns _ b x.1.1 := rfl

/-- In degree one, an isometry of flow with knots in pullback convention. -/
theorem exists_flow_knot (p : TimeGroup B → (H →L[ℂ] H))
    (m : TimeGroup B → Matrix ι ι ℂ)
    (hp : ∀ z, p z = H.pull (TimeGroup.incl B z))
    (hm : ∀ z, m z = E.mat b z) :
    ∃ e : H.flow 1 B E ≃ₗᵢ[ℂ] knot (fun k => p (1,k)) (fun k => m (1,k)),
      (∀ x, (e x).1 = columns H b x.1) ∧ ∀ z : TimeGroup B, ∀ x,
        (e ((H.flow 1 B E).ρ z.1 x)).1 = mix (m z⁻¹) (lines (p z) (e x).1) := by
  let V := (H.grade 1).resTime B
  have h : p = fun z => V.ρ z⁻¹ := by
    funext z
    change _ = (H.grade 1).ρ (TimeGroup.incl B z⁻¹)
    rw [map_inv, grade_one_pull, hp]
  rw [h, funext hm]
  exact ⟨V.fieldColumns E b, fun _ => rfl, V.fieldColumns_flow E b⟩

end OAI.NumberTheory.Langlands.Harmonic
