module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.ArtinCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey
import OAI.NumberTheory.BirchSwinnertonDyer.WeilCoind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv

/-!
# Dimensions at infinity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module BSD BSD.Common

namespace Representation
open _root_.Representation

variable {G : Type} [Group G] {I : Type} {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i))


private def archPiInv :
    (pi ρ).invariants ≃ₗ[ℂ] (∀ i, (ρ i).invariants) where
  toFun x i := ⟨x.val i, fun g ↦ congrFun (x.2 g) i⟩
  invFun x := ⟨fun i ↦ x i, fun g ↦ funext fun i ↦ (x i).2 g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Representation

namespace BSD.Common.ArtinRep

variable {K : Type} [Field K] [NumberField K] [Places K] (A : ArtinRep K) (w : IPlace K)

def dPlusAt : ℕ := finrank ℂ (1 - A.ρ w.conj).ker

/-- Number of shifted real gamma factors; at a complex place,
both dPlusAt and dMinusAt equal the dimension. -/
def dMinusAt : ℕ := w.localDegree * A.dim - A.dPlusAt w

lemma dPlusAt_le : A.dPlusAt w ≤ A.dim := Submodule.finrank_le _

lemma dPlusAt_add_dMinusAt : A.dPlusAt w + A.dMinusAt w = w.localDegree * A.dim :=
  Nat.add_sub_of_le ((A.dPlusAt_le w).trans (Nat.le_mul_of_pos_left _ w.localDegree_pos))

lemma dPlusAt_eq :
    (A.dPlusAt w : ℂ) = (A.dim + A.character w.conj) / 2 :=
  even_dim _ (by rw [← map_pow, w.conj_sq, map_one])

lemma dPlusAt_complex (h : ¬w.IsReal) : A.dPlusAt w = A.dim := by
  apply Nat.cast_injective (R := ℂ)
  rw [dPlusAt_eq, w.conj_eq_one_iff.mpr h, character_one]
  ring

lemma dMinusAt_complex (h : ¬w.IsReal) : A.dMinusAt w = A.dim := by
  rw [dMinusAt, w.localDegree_eq_two_iff.mpr h, dPlusAt_complex _ _ h, two_mul,
    Nat.add_sub_cancel]

lemma dMinusAt_real (h : w.IsReal) :
    (A.dMinusAt w : ℂ) = (A.dim - A.character w.conj) / 2 := by
  rw [dMinusAt, w.localDegree_eq_one_iff.mpr h, one_mul,
    Nat.cast_sub (A.dPlusAt_le w), dPlusAt_eq]
  ring

lemma dPlusAt_rat (B : ArtinRep ℚ) : B.dPlusAt ratInf = B.dPlus := by
  rw [dPlusAt, dPlus, IPlace.ratInf_conj]

lemma dPlusAt_fixed :
    A.dPlusAt w = finrank ℂ (A.ρ.pull w.loc.toMonoidHom).invariants := by
  unfold dPlusAt
  apply congrArg (fun S : Submodule ℂ A ↦ finrank ℂ S)
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, End.one_apply]
  constructor
  · intro h g
    rcases w.local_eq_or g with rfl|rfl
    · rw [map_one, End.one_apply]
    · exact h.symm
  · intro h
    exact (h w.localConj).symm

variable [Fintype (IPlace K)]

open _root_.Representation Representation

theorem dPlus_coind :
    (A.coind ℚ).dPlus = ∑ w : IPlace K, A.dPlusAt w := by
  rw [← dPlusAt_rat]
  simp_rw [dPlusAt_fixed]
  rw [← Module.finrank_pi_fintype]
  have h : Above (.infinite ratInf) (fun w : IPlace K ↦ Place.infinite w) := by
    refine ⟨fun v ↦ congrArg Place.infinite (Subsingleton.elim ..),
      fun _ _ ↦ Place.infinite.inj, ?_⟩
    rintro (v|v) hv
    · cases hv
    · exact ⟨v,rfl⟩
  let m := h.mackey (GalAbs.lift ℚ K) (Ref.canon _) (Ref.canon _)
  exact ((IsMackey.repEquiv m A.ρ).invariantsEquiv.trans
    ((archPiInv _).trans (LinearEquiv.piCongrRight fun w ↦ coindInvariantsEquiv _ _))).finrank_eq

lemma sum_arch_degree :
    ∑ w : IPlace K, w.localDegree = finrank ℚ K := by
  let := Fintype.ofFinite {w : IPlace K // w.below ℚ = ratInf}
  have h := ratInf.sum_localDegree K
  rw [ratInf.localDegree_eq_one_iff.mpr ratInf.isReal_rat, one_mul] at h
  rw [← h]
  exact (Equiv.subtypeUnivEquiv
    (show ∀ w : IPlace K, w.below ℚ = ratInf from fun _ ↦ Subsingleton.elim ..)).sum_comp IPlace.localDegree |>.symm

theorem dMinus_coind :
    (A.coind ℚ).dMinus = ∑ w : IPlace K, A.dMinusAt w := by
  apply add_left_cancel (a := (A.coind ℚ).dPlus)
  rw [dPlus_add_dMinus, dim_coind, dPlus_coind, ← Finset.sum_add_distrib]
  simp only [dPlusAt_add_dMinusAt, ← Finset.sum_mul, sum_arch_degree]

omit [Fintype (IPlace K)] in
lemma sign_even_odd (h : w.IsReal) (hd : A.dim = 1) :
    (A.character w.conj = 1 ∧ A.dPlusAt w = 1 ∧ A.dMinusAt w = 0) ∨
    (A.character w.conj = -1 ∧ A.dPlusAt w = 0 ∧ A.dMinusAt w = 1) := by
  have hs := A.dPlusAt_add_dMinusAt w
  have hc := A.dPlusAt_eq w
  rw [hd, w.localDegree_eq_one_iff.mpr h, one_mul] at hs
  rw [hd, Nat.cast_one] at hc
  by_cases hp : A.dPlusAt w = 1
  · refine .inl ⟨?_,hp,by omega⟩
    rw [hp, Nat.cast_one] at hc
    linear_combination -2 * hc
  · have he : A.dPlusAt w = 0 := by omega
    refine .inr ⟨?_,he,by omega⟩
    rw [he, Nat.cast_zero] at hc
    linear_combination -2 * hc

end BSD.Common.ArtinRep

end OAI.NumberTheory.BirchSwinnertonDyer
