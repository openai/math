module

public import OAI.Analysis.Langlands.PSquare.SquareHilbert
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor

/-! # The trace tensor of a finite-dimensional subspace -/

public section
noncomputable section

namespace OAI.Analysis.Langlands.PSquare

open InnerProductSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Canonical tensor. -/
def round : PSquare ℝ E :=
  algebraicAux (canonicalCovariantTensor E)
where
  algebraicAux := (Square.mapP LinearMap.id).comp (Square.symm (E := E))

theorem round_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    round E = ∑ i, sq ℝ (b i) := by
  rw [round, canonicalCovariantTensor_eq_sum _ b, map_sum]
  simp [round.algebraicAux, sq]

theorem trace_round : trace (round E) = Module.finrank ℝ E := by
  rw [round_eq E (stdOrthonormalBasis ℝ E), map_sum]
  simp

theorem map_round (f : E →L[ℝ] E) (hf : Isometry f) :
    map f (round E) = round E := by
  let g : E →ₗᵢ[ℝ] E := ⟨f.toLinearMap, fun x => hf.norm_map_of_map_zero (map_zero f) x⟩
  let e := LinearIsometryEquiv.ofSurjective g
    (LinearMap.surjective_of_injective (f := g.toLinearMap) hf.injective)
  let b := stdOrthonormalBasis ℝ E
  conv_lhs => rw [round_eq E b]
  rw [map_sum, round_eq E (b.map e)]
  simp only [map_sq]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_trace_one (S : Submodule ℝ H) [FiniteDimensional ℝ S] [Nontrivial S] :
    ∃ t : PSquare ℝ H, trace t = 1 ∧
      (∃ (c : ℝ) (n : ℕ) (x : Fin n → H), 0 < c ∧ t = c • ∑ i, sq ℝ (x i)) ∧
      ∀ f : H →L[ℝ] H, Isometry f →
      (∀ x ∈ S, f x ∈ S) → map f t = t := by
  have hp : 0 < (Module.finrank ℝ S : ℝ) := by exact_mod_cast Module.finrank_pos
  refine ⟨(Module.finrank ℝ S : ℝ)⁻¹ • map S.subtypeL (round S), ?_, ?_, ?_⟩
  · rw [map_smul, trace_map_of_isometry S.subtypeL (fun _ _ => rfl),
      trace_round, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  · let b := stdOrthonormalBasis ℝ S
    refine ⟨_, _, fun i => b i, inv_pos.mpr hp, ?_⟩
    rw [round_eq S b, map_sum]
    simp only [map_sq]
    rfl
  · intro f hf hS
    let g := (f.comp S.subtypeL).codRestrict S (fun x => hS _ x.property)
    have hg : Isometry g := fun x y => hf x y
    rw [map_smul, ← ContinuousLinearMap.comp_apply, ← map_comp,
      show f.comp S.subtypeL = S.subtypeL.comp g by rfl,
      map_comp, ContinuousLinearMap.comp_apply, map_round S g hg]

end OAI.Analysis.Langlands.PSquare
