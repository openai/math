module

public import OAI.Analysis.Langlands.PontryaginAPI
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OAI.Analysis.Langlands.Pontryagin.PontryaginSpectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Apply the spectral lemmas to the double commutant of a representation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Set Function Filter

namespace OAI.Analysis.Langlands.Pontryagin

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℂ] H)

local notation "B" => H →L[ℂ] H

def repOp : G →* (B) where
  toFun x := U x
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

structure Smooth (a : B) : Prop where
  comm (b : B) (h : ∀ x, repOp U x * b = b * repOp U x) : b * a = a * b
  cont : Continuous (fun x => repOp U x * a)

section
omit [TopologicalSpace G]

private lemma starOp (x : G) : star (repOp U x) = repOp U x⁻¹ := by
  change _ = ((U x⁻¹) : B)
  rw [map_inv]
  exact (U x).adjoint_eq_symm

private def commutant : StarSubalgebra ℂ (B) :=
  StarSubalgebra.centralizer ℂ (range (repOp U))

private lemma mem_commutant (a : B) :
    a ∈ commutant U ↔ ∀ x, repOp U x * a = a * repOp U x := by
  simp [commutant, StarSubalgebra.mem_centralizer_iff, starOp, forall_and]
  exact fun h _ => h _

private def dbl : StarSubalgebra ℂ (B) :=
  StarSubalgebra.centralizer ℂ (commutant U : Set (B))

private lemma mem_dbl (a : B) :
    a ∈ dbl U ↔ ∀ b ∈ commutant U, b * a = a * b := by
  rw [dbl, StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h b hb => (h b hb).1, fun h b hb => ⟨h b hb, h _ (star_mem hb)⟩⟩

private def dblRep : G →* dbl U :=
  (repOp U).codRestrict _ (fun x => (mem_dbl U _).mpr
    (fun _ ha => ((mem_commutant U _).mp ha x).symm))

private lemma starDbl (x : G) : star (dblRep U x) = dblRep U x⁻¹ :=
  Subtype.ext (starOp U x)

@[instance_reducible] private def instDbl : CommCStarAlgebra (dbl U) := by
  haveI : IsClosed (dbl U : Set (B)) := by
    have heq : (dbl U : Set (B)) = Set.centralizer (commutant U : Set (B)) :=
      Set.ext (mem_dbl U)
    exact heq ▸ isClosed_centralizer _
  have h : ∀ x, repOp U x ∈ commutant U := by
    intro x
    rw [mem_commutant]
    intro y
    rw [← map_mul, ← map_mul, mul_comm]
  exact {
    (inferInstance : CStarAlgebra (dbl U)) with
    mul_comm := fun a b => Subtype.ext <| (mem_dbl U _).mp b.2 _
      ((mem_commutant U _).mpr fun x => (mem_dbl U _).mp a.2 _ (h x))
  }

end

private lemma Smooth.inDbl {a : B} (ha : Smooth U a) : a ∈ dbl U :=
  (mem_dbl U _).mpr (fun b hb => ha.comm b ((mem_commutant U _).mp hb))

lemma Smooth.tendsto [LocallyCompactSpace G] {a : B} (ha : Smooth U a)
    {ι : Type*} {l : Filter ι} {x : ι → G}
    (hx : Tendsto (fun i => bidual G (x i)) l (𝓝 1)) :
    Tendsto (fun i => repOp U (x i) * a) l (𝓝 a) := by
  let := instDbl U
  let b : dbl U := ⟨a, ha.inDbl U⟩
  have hb : Continuous (fun x => dblRep U x * b) := continuous_induced_rng.mpr ha.cont
  exact (continuous_subtype_val.tendsto b).comp
    (tendsto_mul_of_bidual (dblRep U) (starDbl U) hb hx)

private lemma twist (c : PontryaginDual G) (φ : (B) ≃⋆ₐ[ℂ] (B))
    (hφ : ∀ x, (c x : ℂ) • φ (repOp U x) = repOp U x) :
    ∃ ψ : dbl U →⋆ₐ[ℂ] dbl U, (∀ x, (c x : ℂ) • ψ (dblRep U x) = dblRep U x) ∧
      ∀ a : dbl U, (ψ a : B) = φ a := by
  have hinv (b : B) (hb : b ∈ commutant U) : φ.symm b ∈ commutant U := by
    rw [mem_commutant] at hb ⊢
    intro x
    apply (show Injective φ from φ.injective)
    rw [map_mul, map_mul, φ.apply_symm_apply]
    apply smul_right_injective _ (c x).coe_ne_zero
    change (c x : ℂ) • _ = (c x : ℂ) • _
    rw [← smul_mul_assoc, hφ, ← mul_smul_comm, hφ, hb]
  have hdbl (a : dbl U) : φ a ∈ dbl U := by
    rw [mem_dbl]
    intro b hb
    apply (show Injective φ.symm from φ.symm.injective)
    rw [map_mul, map_mul, φ.symm_apply_apply]
    exact (mem_dbl U _).mp a.2 _ (hinv b hb)
  exact ⟨(φ.toStarAlgHom.comp (dbl U).subtype).codRestrict _ hdbl,
    fun x => Subtype.ext (hφ x), fun _ => rfl⟩

lemma Smooth.exists_vec {a : B} (ha : Smooth U a) (ha₀ : a ≠ 0)
    {V : Set (PontryaginDual G)} (hV : V ∈ 𝓝 1) :
    ∃ v : H, v ≠ 0 ∧ ∀ c : PontryaginDual G, c ∉ V →
      ∀ M : H ≃ₗᵢ[ℂ] H, (∀ x w, U x (M w) = (c x : ℂ) • M (U x w)) → ⟪v, M v⟫_ℂ = 0 := by
  let := instDbl U
  let d : dbl U := ⟨a, ha.inDbl U⟩
  have hd : Continuous (fun x => dblRep U x * d) := continuous_induced_rng.mpr ha.cont
  obtain ⟨b, hb₀, hb⟩ := exists_spectral_localized (dblRep U) (starDbl U) hd
    (fun h => ha₀ (congrArg Subtype.val h)) hV
  have hv : ∃ v, b.val v ≠ 0 := by
    by_contra! h
    exact hb₀ (Subtype.ext (ContinuousLinearMap.ext h))
  obtain ⟨v, hv⟩ := hv
  refine ⟨_, hv, fun c hc M hM => ?_⟩
  let φ := M.conjStarAlgEquiv
  have hφ (x) : (c x : ℂ) • φ (repOp U x) = repOp U x := by
    refine ContinuousLinearMap.ext (fun w => ?_)
    change (c x : ℂ) • M (U x (M.symm w)) = U x w
    rw [← hM, M.apply_symm_apply]
  obtain ⟨ψ, hψ, hψ'⟩ := twist U c φ hφ
  have hzero : star b.val * φ b.val = 0 := by
    rw [← hψ']
    exact congrArg Subtype.val (hb c hc ψ hψ)
  have hzv : (star b.val) (M (b.val v)) = 0 := by
    have hz := DFunLike.congr_fun hzero (M v)
    change (star b.val) (M (b.val (M.symm (M v)))) = 0 at hz
    rwa [M.symm_apply_apply] at hz
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪v, (star b.val) _⟫_ℂ = 0
  rw [hzv, inner_zero_right]

end OAI.Analysis.Langlands.Pontryagin
