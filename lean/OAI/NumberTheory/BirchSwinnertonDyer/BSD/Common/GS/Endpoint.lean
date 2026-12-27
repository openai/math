module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeNTors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFiber

/-!
# Dividing logarithms of algebraic points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {R K : Type} [CommRing R] [Algebra R ℂ]
  [Field K] [Algebra R K]
  (G : GS R) [G.IsSmooth] [G.GeomConnected]

lemma finite_ntors_of_complex (i : K →ₐ[R] ℂ) {n : ℕ} (hn : n ≠ 0) :
    Finite (ntors (G.pts K) n) := by
  have : Finite (ntors (G.pts ℂ) n) :=
    (G.bc (algebraMap R ℂ)).finite_ntors_complex hn
  exact Finite.of_injective (ntors.map n (G.mapPts i))
    (fun _ _ h => Subtype.ext (G.mapPts_injective i (congrArg Subtype.val h)))

theorem exists_endpoint [IsAlgClosed K] (i : K →ₐ[R] ℂ)
    (x : G.LieOver ℂ) (h : G.expOver ℂ x ∈ (G.mapPts i).range) (n : ℕ) :
    ∃ y, G.mapPts i y = G.expOver ℂ ((n : ℂ)⁻¹ • x) := by
  by_cases hn : n = 0
  · exact ⟨0, by simp [hn]⟩
  have := G.finite_ntors_of_complex i hn
  apply G.mem_range_map_division _ i.comp_algebraMap n
  rwa [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
