module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-! Removing an axis from a diagonal positive width. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.HMat
variable {A : HMat ℕ} {s : Finset ℕ} {i : ℕ}

lemma DP.single (ha : A.DP s) (hi : i ∈ s) :
    (A.diagonal i • HMat.diagId {i}).DP {i} := by
  obtain ⟨q,hq⟩ := ha.rat i
  have pos := ha.pos hi
  rw [← hq] at pos
  rw [← hq, Rat.cast_smul_eq_qsmul]
  exact (DP.diagId _).rat_smul (Rat.cast_pos.mp pos)

lemma DP.erase (ha : A.DP s) (hi : i ∈ s) :
    (A - A.diagonal i • HMat.diagId {i}).DP (s.erase i) := by
  have hb := ha.piece (Finset.erase_subset i s)
  have h := hb.add_union (ha.single hi)
  rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hi] at h
  have e : A - A.diagonal i • HMat.diagId {i} = HMat.diagOn (s.erase i) A.diagonal := by
    rw [sub_eq_iff_eq_add]
    apply ha.ext h
    intro j hj
    rw [diagonal_add, diagonal_diagOn, diagonal_smul, diagonal_diagId]
    by_cases eq : j = i
    · subst j
      simp
    · simp [eq, hj]
  rwa [e]

end OAI.NumberTheory.BSD.RADCOM.HMat
