module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.Sum

/-!
# Products of realized motives

The marked motive on a product, with marks given by those on each
factor, realizes the sum of the two coefficients. This gives closure
under sums in the image theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD.Common.OneMotive

open P4

variable {Y Z : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV]
variable {a b : Shape} (M : OneMotive Y a) (N : OneMotive Z b)

/-- Product motive. -/
def prod : OneMotive (Y.prod Z) (a.sum b) where
  point := Sum.elim (M.push (Y.prodInl Z)).point (N.push (Y.prodInr Z)).point
  log := Sum.elim (M.push (Y.prodInl Z)).log (N.push (Y.prodInr Z)).log
  exp_log
    | .inl i => (M.push (Y.prodInl Z)).exp_log i
    | .inr i => (N.push (Y.prodInr Z)).exp_log i

@[simp] lemma prod_point_inl (i : a) :
    (M.prod N).point (.inl i) = (M.point i,0) := rfl

@[simp] lemma prod_point_inr (i : b) :
    (M.prod N).point (.inr i) = (0,N.point i) := rfl

@[simp] lemma prod_log_inl (i : a) :
    (M.prod N).log (.inl i) = (Y.prodInl Z).lieOver ℂ (M.log i) := rfl

@[simp] lemma prod_log_inr (i : b) :
    (M.prod N).log (.inr i) = (Y.prodInr Z).lieOver ℂ (N.log i) := rfl

lemma isMap_prodInl : M.IsMap (M.prod N) (Y.prodInl Z) (fromRows 1 0) := by
  rw [isMap_iff]
  intro i
  have h : (fromRows 1 0 : Matrix (a.sum b) a ℤ).col i = Pi.single (.inl i) 1 := by
    ext j
    cases j <;> simp [Pi.single_apply,one_apply]
  rw [h, points_single, one_smul]
  rfl

lemma isMap_prodFst : (M.prod N).IsMap M (Y.prodFst Z) (fromCols 1 0) := by
  rw [isMap_iff]
  rintro (i|i)
  · have h : (fromCols 1 0 : Matrix a (a.sum b) ℤ).col (.inl i) = Pi.single i 1 := by
      ext j; simp [Pi.single_apply,one_apply]
    rw [h, points_single, one_smul]
    rfl
  · change (0 : Y.pts ℚ) = M.points 0
    rw [map_zero]

lemma isMap_prodInr : N.IsMap (M.prod N) (Y.prodInr Z) (fromRows 0 1) := by
  rw [isMap_iff]
  intro i
  have h : (fromRows 0 1 : Matrix (a.sum b) b ℤ).col i = Pi.single (.inr i) 1 := by
    ext j
    cases j <;> simp [Pi.single_apply,one_apply]
  rw [h, points_single, one_smul]
  rfl

lemma isMap_prodSnd : (M.prod N).IsMap N (Y.prodSnd Z) (fromCols 0 1) := by
  rw [isMap_iff]
  rintro (i|i)
  · change (0 : Z.pts ℚ) = N.points 0
    rw [map_zero]
  · have h : (fromCols 0 1 : Matrix b (a.sum b) ℤ).col (.inr i) = Pi.single i 1 := by
      ext j; simp [Pi.single_apply,one_apply]
    rw [h, points_single, one_smul]
    rfl

def prodInl : M.cof ⟶ (M.prod N).cof :=
  M.map _ _ _ (M.isMap_prodInl N)

def prodInr : N.cof ⟶ (M.prod N).cof :=
  N.map _ _ _ (M.isMap_prodInr N)

def prodFst : (M.prod N).cof ⟶ M.cof :=
  (M.prod N).map _ _ _ (M.isMap_prodFst N)

def prodSnd : (M.prod N).cof ⟶ N.cof :=
  (M.prod N).map _ _ _ (M.isMap_prodSnd N)

lemma prodInl_Fst : M.prodInl N ≫ M.prodFst N = 𝟙 _ := by
  apply comp_map_id
  · rfl
  · rw [fromCols_mul_fromRows]
    simp

lemma prodInr_Snd : M.prodInr N ≫ M.prodSnd N = 𝟙 _ := by
  apply comp_map_id
  · rfl
  · rw [fromCols_mul_fromRows]
    simp

lemma prodInl_Snd : M.prodInl N ≫ M.prodSnd N = 0 := by
  apply comp_map_zero
  · rfl
  · rw [fromCols_mul_fromRows]
    simp

lemma prodInr_Fst : M.prodInr N ≫ M.prodFst N = 0 := by
  apply comp_map_zero
  · rfl
  · rw [fromCols_mul_fromRows]
    simp

lemma prod_total :
    M.prodFst N ≫ M.prodInl N + M.prodSnd N ≫ M.prodInr N = 𝟙 _ := by
  rw [prodFst,prodInl,prodSnd,prodInr, ← comp_map_cof, ← comp_map_cof, ← add_map_cof]
  refine (map_congr _ (M.prod N).isMap_id (Y.prod_total Z) ?_).trans id_map_cof
  rw [fromRows_mul_fromCols,fromRows_mul_fromCols,fromBlocks_add]
  simp [fromBlocks_one]

/-- Compatibility of realization with sums. -/
def prodIso : M.cof.sum N.cof ≅ (M.prod N).cof where
  hom := Coeff.desc (M.prodInl N) (M.prodInr N)
  inv := Coeff.lift (M.prodFst N) (M.prodSnd N)
  hom_inv_id := by
    apply Coeff.sum_hom_ext' <;> apply Coeff.sum_hom_ext <;>
      simp [prodInl_Fst, prodInl_Snd, prodInr_Fst, prodInr_Snd]
  inv_hom_id := by rw [Coeff.lift_desc, prod_total]

lemma inl_prodIso_hom : Coeff.inl _ _ ≫ (M.prodIso N).hom = M.prodInl N :=
  Coeff.inl_desc ..

lemma inr_prodIso_hom : Coeff.inr _ _ ≫ (M.prodIso N).hom = M.prodInr N :=
  Coeff.inr_desc ..

lemma prodIso_inv_fst : (M.prodIso N).inv ≫ Coeff.fst _ _ = M.prodFst N :=
  Coeff.lift_fst ..

lemma prodIso_inv_snd : (M.prodIso N).inv ≫ Coeff.snd _ _ = M.prodSnd N :=
  Coeff.lift_snd ..

end BSD.Common.OneMotive

namespace BSD.Common.OneMotive.ImageImpl

open P4

theorem cof_triv (a : Shape) :
    ∃ (Y : GS ℚ) (M : OneMotive Y a),
      Y.IsSplitSemiAV ∧ Nonempty (Coeff.triv a ≅ M.cof) := by
  let M : OneMotive (GS.trivial ℚ) a := 0
  exact ⟨_, M, inferInstance, ⟨(M.πIso (GS.hom_ext (fun _ _ => rfl))).symm⟩⟩

variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
variable {a b : Shape} (M : OneMotive Y a) (N : OneMotive Z b)

theorem cof_sum :
    ∃ (W : GS ℚ) (c : Shape) (P : OneMotive W c),
      W.IsSplitSemiAV ∧ Nonempty (M.cof.sum N.cof ≅ P.cof) :=
  ⟨_, _, M.prod N, inferInstance, ⟨M.prodIso N⟩⟩

end BSD.Common.OneMotive.ImageImpl

end OAI.NumberTheory.BirchSwinnertonDyer
