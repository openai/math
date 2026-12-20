module

public import OAI.NumberTheory.BSD.C04.Face.Eff
import OAI.NumberTheory.BSD.C04.Herm.Schur

/-!
# Positivity and basis invariance of capacity

Also includes point and curve computations.
-/

public section

namespace OAI.NumberTheory.BSD.Face

open Matrix

variable {ι κ R K : Type*}

section PD

variable [Finite ι] [Zero R] [LE R]
    [Field K] [StarRing K] [CharZero K] [PartialOrder K]
    {F G : Face ι R} {A B : Herm ι K}

omit [CharZero K] in
lemma pd_push_indep [Finite κ] (h : A.PD)
    {T : Matrix κ ι K} (hT : LinearIndependent K T.row) : (A.push T).PD := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [Herm.pd_iff, Herm.mat_push]
  exact (Herm.pd_iff.mp h).mul_mul_conjTranspose_same (vecMul_injective_iff.mpr hT)

lemma pd_of_pd (F : Face ι R) (h : A.PD) : F.PD A :=
  pd_push_indep h (F.isTangent_tangent K).indep

lemma PD.of_subset (h : F.PD A) (hFG : F.support ⊆ G.support) :
    G.PD A := by
  obtain ⟨_, hu, he⟩ := eff_factor (K := K) hFG
  rw [PD, he]
  exact pd_push_indep h hu

lemma PD.of_le (h : F.PD A) (hFG : F ≤ G) : G.PD A := h.of_subset (support_subset hFG)

lemma IsTangent.pd_iff [Finite κ] {T : Matrix κ ι K} (h : F.IsTangent T) :
    F.PD A ↔ (A.push T).PD := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [PD, eff]
  constructor
  · obtain ⟨_,hu,he⟩ := (F.isTangent_tangent K).factor h
    rw [← he, ← Herm.push_push]
    exact fun ha => pd_push_indep ha hu
  · obtain ⟨_,hu,he⟩ := h.factor (F.isTangent_tangent K)
    rw [← he, ← Herm.push_push]
    exact fun ha => pd_push_indep ha hu

lemma eff_nonneg (F : Face ι R) (ha : 0 ≤ A) : 0 ≤ F.eff A :=
  Herm.push_nonneg ha _

lemma PD.eff (h : F.PD A) : (F.eff A).PD := h

lemma PD.nonneg (h : F.PD A) : 0 ≤ F.eff A := h.eff.nonneg

section
variable [IsOrderedAddMonoid K]

lemma eff_mono (F : Face ι R) : Monotone (F.eff (K := K)) := fun _ _ hab =>
  Herm.push_mono hab _

lemma PD.mono (h : F.PD A) (hk : A ≤ B) : F.PD B :=
  h.eff.mono (F.eff_mono hk)

lemma PD.add_nonneg (h : F.PD A) (hk : 0 ≤ B) : F.PD (A + B) :=
  h.mono (le_add_of_nonneg_right hk)

lemma PD.add (h : F.PD A) (k : F.PD B) : F.PD (A + B) := by
  rw [PD, eff_add]
  exact h.eff.add k.eff

end

lemma pd_dim_zero (h : F.dim = 0) (A : Herm ι K) : F.PD A := by
  have : IsEmpty (Fin F.dim) := h.symm ▸ Fin.isEmpty
  exact Herm.pd_of_empty _

variable [StarOrderedRing K]

lemma pd_one (F : Face ι R) : F.PD (1 : Herm ι K) :=
  pd_of_pd _ Herm.pd_one

omit [CharZero K] in
lemma gramDet_pos [Finite κ] {T : Matrix κ ι K} (h : LinearIndependent K T.row) :
    0 < gramDet T := (pd_push_indep Herm.pd_one h).det_pos

lemma pd_smul_iff [TrivialStar K] {t : K} (ht : 0 < t) :
    F.PD (t • A) ↔ F.PD A := by rw [PD, eff_smul, Herm.pd_smul_iff ht, PD]

end PD

lemma bot_pd_iff [Finite ι] [Zero R] [PartialOrder R]
    [Field K] [StarRing K] [CharZero K] [PartialOrder K] {A : Herm ι K} :
    (⊥ : Face ι R).PD A ↔ A.PD := by
  classical
  rw [(isTangent_bot K).pd_iff, Herm.push_one]

variable [Field R] [StarRing R]
    [LinearOrder R] [StarOrderedRing R]
    {F G : Face ι R} {A B : Herm ι R}

section
variable [Finite ι]

section Pos

lemma b_pos (F : Face ι R) : 0 < F.b :=
  mul_pos F.prodThick_pos (gramDet_pos (F.normals_indep R))

lemma coeff_pos (F : Face ι R) : 0 < F.b / gramDet (F.tangent R) :=
  div_pos F.b_pos (gramDet_pos (F.isTangent_tangent R).indep)

lemma cap_nonneg (F : Face ι R) (A : Herm ι R) : 0 ≤ F.cap A :=
  mul_nonneg F.coeff_pos.le (Herm.delta_nonneg _)

lemma cap_pos_iff : 0 < F.cap A ↔ F.PD A := by
  rw [cap, mul_pos_iff_of_pos_left F.coeff_pos, Herm.delta_pos_iff, PD]

lemma PD.cap_pos (h : F.PD A) : 0 < F.cap A := cap_pos_iff.mpr h
lemma PD.val_pos (h : F.PD A) : 0 < F.val A := h.cap_eq_val ▸ h.cap_pos

lemma cap_eq_val_of_nonneg (h : 0 ≤ F.eff A) : F.cap A = F.val A := by
  rw [cap, val, Herm.delta_of_nonneg h]

lemma cap_mono_eff (h : F.eff A ≤ F.eff B) : F.cap A ≤ F.cap B :=
  mul_le_mul_of_nonneg_left (Herm.delta_mono h) F.coeff_pos.le

lemma cap_mono (F : Face ι R) : Monotone F.cap := fun _ _ h =>
  cap_mono_eff (F.eff_mono h)

lemma cap_eq_zero_iff : F.cap A = 0 ↔ ¬ F.PD A := by
  rw [← cap_pos_iff, not_lt, (F.cap_nonneg A).ge_iff_eq, eq_comm]

lemma val_one (F : Face ι R) : F.val 1 = F.b :=
  div_mul_cancel₀ _ (gramDet_pos (F.isTangent_tangent R).indep).ne'

lemma cap_one (F : Face ι R) : F.cap 1 = F.b :=
  (F.pd_one (K := R)).cap_eq_val.trans F.val_one

lemma val_smul (F : Face ι R) (t : R) (A : Herm ι R) :
    F.val (t • A) = t ^ F.dim * F.val A := by
  rw [val, eff_smul, Herm.det_smul, Nat.card_fin, val, mul_left_comm]

lemma cap_smul (F : Face ι R) {t} (ht : 0 ≤ t) (A : Herm ι R) :
    F.cap (t • A) = t ^ F.dim * F.cap A := by
  rw [cap, eff_smul, Herm.delta_smul ht, Nat.card_fin, cap, mul_left_comm]

end Pos

section Basis

variable [Finite κ] {T : Matrix κ ι R}

lemma IsTangent.val_eq (h : F.IsTangent T) (A : Herm ι R) :
    F.val A = F.b / gramDet T * (A.push T).det := by
  let := Fintype.ofFinite ι
  obtain ⟨e⟩ := Finite.card_eq.mp (h.card.trans (Nat.card_fin _).symm)
  obtain ⟨V,_,he⟩ := (F.isTangent_tangent R).factor (h.reindex e)
  have key (B : Herm ι R) :
      (B.push T).det = star V.det * V.det * (F.eff B).det := by
    rw [← Herm.det_reindex _ e, Herm.reindex_push, ← he, ← Herm.push_push, Herm.det_push]
    rfl
  rw [val, ← mul_div_right_comm, ← mul_div_right_comm,
      div_eq_div_iff (gramDet_pos (F.isTangent_tangent R).indep).ne' (gramDet_pos h.indep).ne']
  rw [gramDet, key, key A]
  change _ = _ * (F.eff (1 : Herm ι R)).det
  ring

lemma IsTangent.cap_eq (h : F.IsTangent T) (A : Herm ι R) :
    F.cap A = F.b / gramDet T * (A.push T).delta := by
  by_cases ha : F.PD A
  · rw [ha.cap_eq_val, h.val_eq, (h.pd_iff.mp ha).delta]
  · rw [cap_of_not ha, Herm.delta_of_not (h.pd_iff.not.mp ha), mul_zero]

end Basis

lemma pd_support_congr (h : F.support = G.support) : F.PD A ↔ G.PD A :=
  ⟨fun ha => ha.of_subset h.le, fun ha => ha.of_subset h.ge⟩

lemma val_support_congr (h : F.support = G.support) (A : Herm ι R) :
    F.val A / F.b = G.val A / G.b := by
  have ht := F.isTangent_tangent R
  rw [ht.val_eq, (ht.congr h).val_eq,
      div_eq_div_iff F.b_pos.ne' G.b_pos.ne']
  ring

lemma cap_support_congr (h : F.support = G.support) (A : Herm ι R) :
    F.cap A / F.b = G.cap A / G.b := by
  have ht := F.isTangent_tangent R
  rw [ht.cap_eq, (ht.congr h).cap_eq,
      div_eq_div_iff F.b_pos.ne' G.b_pos.ne']
  ring

lemma b_div_prodThick (F : Face ι R) :
    F.b / F.prodThick = gramDet (F.normals R) := by
  rw [b, mul_div_cancel_left₀ _ F.prodThick_pos.ne']

lemma b_support_congr (h : F.support = G.support) :
    F.b / F.prodThick = G.b / G.prodThick := by
  rw [b_div_prodThick, b_div_prodThick, normals, normals, h]

section Bot

omit [StarOrderedRing R] in
lemma b_bot : (⊥ : Face ι R).b = 1 := by
  rw [b, prodThick_bot, one_mul, gramDet]
  have : IsEmpty ((⊥ : Face ι R).support) := ⟨fun i => Finset.notMem_empty _ i.prop⟩
  rw [Herm.det_of_empty]

@[simp] lemma val_bot (A : Herm ι R) : (⊥ : Face ι R).val A = A.det := by
  classical
  rw [(isTangent_bot R).val_eq, b_bot, gramDet, Herm.push_one, Herm.det_one,
      div_one, one_mul, Herm.push_one]

@[simp] lemma cap_bot (A : Herm ι R) : (⊥ : Face ι R).cap A = A.delta := by
  classical
  rw [(isTangent_bot R).cap_eq, b_bot, gramDet, Herm.push_one, Herm.det_one,
      div_one, one_mul, Herm.push_one]

end Bot

lemma val_dim_zero (h : F.dim = 0) (A : Herm ι R) : F.val A = F.b := by
  rw [← F.val_one]
  have : IsEmpty (Fin F.dim) := h.symm ▸ Fin.isEmpty
  exact val_congr (Subsingleton.elim ..)

lemma cap_dim_zero (h : F.dim = 0) (A : Herm ι R) : F.cap A = F.b :=
  (pd_dim_zero h A).cap_eq_val.trans (val_dim_zero h A)

lemma pd_iff_val_pos (h : F.dim = 1) : F.PD A ↔ 0 < F.val A := by
  let : Unique (Fin F.dim) := h.symm ▸ inferInstanceAs (Unique (Fin 1))
  rw [PD, Herm.pd_iff_unique, val, mul_pos_iff_of_pos_left F.coeff_pos]

lemma cap_dim_one (h : F.dim = 1) (A : Herm ι R) : F.cap A = max (F.val A) 0 := by
  by_cases ha : F.PD A
  · rw [ha.cap_eq_val, max_eq_left ha.val_pos.le]
  · rw [cap_of_not ha, max_eq_right (not_lt.mp ((pd_iff_val_pos h).not.mp ha))]

lemma val_add_dim_one (h : F.dim = 1) (A B : Herm ι R) :
    F.val (A+B) = F.val A + F.val B := by
  let : Unique (Fin F.dim) := h.symm ▸ inferInstanceAs (Unique (Fin 1))
  simp only [val, Herm.det_of_unique, eff_add, Herm.add_apply, mul_add]

lemma val_smul_dim_one (h : F.dim = 1) (t : R) (A : Herm ι R) :
    F.val (t • A) = t * F.val A := by rw [val_smul, h, pow_one]

end

lemma val_dim_one [Fintype ι] (h : F.dim = 1) (A : Herm ι R)
    {v : ι → R} (hv : v ≠ 0) (ho : ∀ w ∈ F.support, v ⬝ᵥ w.col.vec R = 0) :
    F.val A = F.b / (v ⬝ᵥ v) * A.quad v := by
  let T : Matrix Unit ι R := .of fun _ => v
  have ht : F.IsTangent T :=
    (isTangent_iff ..).mpr
      ⟨linearIndependent_unique_iff.mpr hv, fun w hw => funext fun _ => ho w hw, by simp [h]⟩
  have key (B : Herm ι R) : (B.push T).det = B.quad v := by
    rw [Herm.det_of_unique, ← Herm.quad_single, Herm.quad_push, mulVec_single_one,
        conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [ht.val_eq, gramDet, key, key A, Herm.quad_one, star_trivial]

end OAI.NumberTheory.BSD.Face
