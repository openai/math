module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
public import Mathlib.GroupTheory.IndexNSmul

/-!
# Torsion via periods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable (G : GS ℂ)

/-- Endpoint map from periods to torsion. -/
def latticeToNTors (n : ℕ) : G.lattice →+ ntors (G.pt (.id ℂ)) n where
  toFun x :=
    ⟨G.exp ((n : ℂ)⁻¹ • (x : G.Lie)), by
      rw [ntors.mem_iff]
      by_cases h : n = 0
      · simp [h]
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_inv_smul₀ (Nat.cast_ne_zero.mpr h)]
      exact x.property⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] lemma latticeToNTors_val (n : ℕ) (x : G.lattice) :
    (G.latticeToNTors n x : G.pt (.id ℂ)) = G.exp ((n : ℂ)⁻¹ • (x : G.Lie)) :=
  rfl

lemma ker_latticeToNTors {n : ℕ} (hn : n ≠ 0) :
    (G.latticeToNTors n).ker = (nsmulAddMonoidHom n).range := by
  ext x
  constructor
  · intro h
    refine ⟨⟨(n : ℂ)⁻¹ • (x : G.Lie), congrArg Subtype.val h⟩, Subtype.ext ?_⟩
    change n • ((n : ℂ)⁻¹ • (x : G.Lie)) = _
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]
  · rintro ⟨y,rfl⟩
    change G.latticeToNTors n (n • y) = 0
    rw [map_nsmul, ntors.smul]

variable [G.IsSmooth] [G.GeomConnected]

lemma surjective_latticeToNTors {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (G.latticeToNTors n) := by
  intro x
  obtain ⟨y,hy⟩ := G.surjective_exp_complex x
  refine ⟨⟨n • y, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_lattice, map_nsmul, hy, ntors.smul_val]
  · change G.exp ((n : ℂ)⁻¹ • (n • y)) = _
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn), hy]

lemma card_ntors_complex {n : ℕ} (hn : n ≠ 0) :
    Nat.card (ntors (G.pt (.id ℂ)) n) = n ^ Module.finrank ℤ G.lattice := by
  rw [← AddSubgroup.index_range_nsmul, ← G.ker_latticeToNTors hn]
  exact (Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (G.surjective_latticeToNTors hn)).toEquiv).symm

lemma finite_ntors_complex {n : ℕ} (hn : n ≠ 0) :
    Finite (ntors (G.pt (.id ℂ)) n) :=
  Nat.finite_of_card_ne_zero (by rw [G.card_ntors_complex hn]; exact pow_ne_zero _ hn)

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
