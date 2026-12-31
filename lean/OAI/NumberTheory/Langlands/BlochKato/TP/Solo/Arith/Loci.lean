module

public import OAI.NumberTheory.Langlands.BlochKato.TP.PortFamily
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Dynamics

/-!
# First-column projection for captured bases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

namespace Arith

open Ports Matrix _root_.NumberField Module Topology

variable {E : Type} [Field E] [NumberField E] [DecidableEq (Line E)]

section
variable {S : Type}
  {R k : Type} [Field R] [Field k] [Algebra R k]
  {a : Basis (Twin E) R (S → k)} {τ : S → E →+* k}

lemma project (ha : Captures a τ) (z : 𝓞 E) :
    pr R E * Algebra.leftMulMatrix a (fun s => τ s z) =
      (L z).map (Int.cast : ℤ → R) * pr R E := by
  rw [ha]
  ext i ⟨u,j⟩
  simp only [pr, Matrix.mul_apply, submatrix_apply, Matrix.one_apply, id_eq,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [map_apply, integerMatrix, of_apply, Prod.mk.injEq]
  by_cases h : 0 = u
  · simp only [h, ite_true, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, L, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  · simp [h]

end

variable {p : ℕ} [Fact p.Prime]

local notation "Col" => Matrix (Line E) (Twin E)

variable {S : Type} [Fintype S]
  {σ : S ≃ (E →ₐ[ℚ] QpBar p)} {b : Basis (Twin E) (QpBar p) (Fin 2 × S → QpBar p)}

/-- First projection meets the locus condition for any integral tuple. -/
lemma meets_locus (hb : Captures b (fun t => (σ t.2).toRingHom))
    (s : S) {y : S → QpBar p}
    (hy : y ∈ closure (Set.range (fun (z : 𝓞 E) s => σ s z)))
    (P : Matrix (Twin E) (Twin E) ℤ_[p])
    (hp : P.map (into p) = Algebra.leftMulMatrix b (fun t => y t.2)) :
    (y s, pr ℤ_[p] E * P) ∈ closure (loci (σ s)) := by
  let i (M : Col ℤ_[p]) := M.map (into p)
  have hi : IsEmbedding (Prod.map (id : QpBar p → _) i) :=
    IsEmbedding.id.prodMap (isometry_into p).isEmbedding.matrix_map
  have e : (pr ℤ_[p] E).map (into p) = pr (QpBar p) E := by
    rw [pr, ← Matrix.submatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  rw [hi.isInducing.closure_eq_preimage_closure_image]
  change (y s, (pr ℤ_[p] E * P).map (into p)) ∈ closure _
  rw [Matrix.map_mul, e, hp]
  let f (v : S → QpBar p) := (v s,
    pr (QpBar p) E * Algebra.leftMulMatrix b (fun t => v t.2))
  have hf : Continuous f :=
    (continuous_apply s).prodMk (continuous_const.matrix_mul
      ((continuous_left b).comp (continuous_pi fun t => continuous_apply t.2)))
  refine Set.MapsTo.closure ?_ hf hy
  rintro _ ⟨z,rfl⟩
  refine ⟨_,⟨z,rfl⟩, Prod.ext rfl ?_⟩
  change ((L z).map (Int.cast : ℤ → ℤ_[p]) * pr _ _).map (into p) =
    pr (QpBar p) E * Algebra.leftMulMatrix b (fun t => (σ t.2).toRingHom z)
  rw [project hb, Matrix.map_mul, e]
  congr 1
  ext
  simp

end Arith

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
