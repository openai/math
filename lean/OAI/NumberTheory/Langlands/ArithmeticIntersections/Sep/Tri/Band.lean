module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Free

/-!
# Bands (finite block direct sums)

Band with all blocks equal reduces to repetitions, with *two* blocks reduces
to the binary pairing. We record how they respect free domination and split into
two parts for index set decompositions. Also the compatibility of repetitions
with taking powers, needed for the bare lower bound in the coupon.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri

open scoped Classical

variable {F R D C C' I I' I'' : Type} [Field F]

def band (T : I → Tri F R D C) : Tri F (I × R) D (I × C) where
  mat := Matrix.of fun p j ↦
    if p.1.1 = j.1 then (T j.1).mat (p.1.2,p.2) j.2 else 0
  score j := (T j.1).score j.2

theorem band_const (I : Type) (X : Tri F R D C) :
    band (fun _ : I ↦ X) = X.reps I := rfl

variable {T : I → Tri F R D C} {T' : I → Tri F R D C'}

theorem shift_band (s : ℝ) : (band T).shift s = band (fun i ↦ (T i).shift s) := rfl

theorem bump_band (f : I × C → ℝ) :
    (band T).bump f = band (fun i ↦ (T i).bump (fun j ↦ f (i,j))) := rfl

theorem move_band (e : Equiv.Perm R) :
    (band T).move ((Equiv.refl I).prodCongr e) = band (fun i ↦ (T i).move e) := rfl


theorem band_free [Fintype I] [Fintype C']
    (h : ∀ i, (T i).Free (T' i)) : (band T).Free (band T') := by
  choose M hm hm' using h
  let N : Matrix (I × C') (I × C) F := Matrix.of fun i j ↦
    if i.1 = j.1 then M j.1 i.2 j.2 else 0
  refine ⟨N, Matrix.ext ?_, ?_⟩
  · rintro ⟨⟨i,r⟩,d⟩ ⟨j,c⟩
    simp only [band, N, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · by_cases e : i = j <;> simp [e, hm, Matrix.mul_apply]
    · intro k _ hk
      simp [hk]
    · simp
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp [N] at h
    rcases h with ⟨rfl,h⟩
    exact hm' i a b h


theorem band_full [Fintype I] [Fintype C] [Fintype R] [Fintype D]
    (h : ∀ i, (T i).Full) : (band T).Full := by
  let U i : Tri F R D C := ⟨(T i).mat, fun _ ↦ 0⟩
  have f (i) : (base F R D).Free (U i) := by
    obtain ⟨M,hM⟩ := Full.iff.mp (h i)
    refine ⟨M, ?_, fun _ _ _ ↦ le_rfl⟩
    change _ = (T i).mat * M
    rw [hM]
    ext
    simp [base, Matrix.one_apply]
  change (band U).Full
  refine (band_free f).full ?_
  exact (Full.base ..).reps I

/-- Block reindexing. -/
theorem reindex_band (T : I → Tri F R D C) (e : I' ≃ I) :
    (band T).reindex (e.symm.prodCongr (.refl _)) (.refl _)
      (e.symm.prodCongr (.refl _)) = band (T ∘ e) := by
  refine Tri.ext (Matrix.ext ?_) rfl
  intro i j
  simp [reindex, band]


def splitBand (R : Type) (e : I' ⊕ I'' ≃ I) : I × R ≃ (I' × R) ⊕ (I'' × R) :=
  (e.symm.prodCongr (.refl _)).trans (.sumProdDistrib ..)

theorem split_band (T : I → Tri F R D C) (e : I' ⊕ I'' ≃ I) :
    (band T).reindex (splitBand R e) (.refl _) (splitBand C e) =
      (band (T ∘ e ∘ Sum.inl)).pair (band (T ∘ e ∘ Sum.inr)) := by
  refine Tri.ext (Matrix.ext ?_) (funext fun j ↦ by cases j <;> rfl)
  rintro ⟨i,d⟩ j
  cases i <;> cases j <;> simp [splitBand, band, reindex, pair]

theorem band_unit (T : Unit → Tri F R D C) :
    (band T).reindex (Equiv.punitProd R) (.refl _) (Equiv.punitProd C) = T () := by
  refine Tri.ext (Matrix.ext ?_) rfl
  intro i j
  simp [band, reindex]


theorem reps_pow (X : Tri F R D C) (I J : Type) [Fintype J] :
    ((X.reps I).pow J).reindex (Equiv.arrowProdEquivProdArrow ..) (.refl _)
      (Equiv.arrowProdEquivProdArrow ..) = (X.pow J).reps (J → I) := by
  refine Tri.ext (Matrix.ext ?_) rfl
  rintro ⟨⟨i,r⟩,d⟩ ⟨j,c⟩
  change (∏ k, if i k = j k then X.mat (r k,d k) (c k) else 0) =
    @ite _ (i = j) (Classical.propDecidable _) (∏ k, X.mat (r k,d k) (c k)) 0
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨k,hk⟩ : ∃ k, i k ≠ j k := by simpa [Function.ne_iff] using h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem reps_cat (X : Tri F R D C) (Y : Tri F R D C') (I : Type) :
    ((X.cat Y).reps I).reindex (.refl _) (.refl _) (.prodSumDistrib ..) =
      (X.reps I).cat (Y.reps I) :=
  Tri.ext (Matrix.ext fun _ j ↦ by cases j <;> rfl) (funext fun j ↦ by cases j <;> rfl)


section
variable {U V A B : Type} (X : Tri F R D C)

omit [Field F] in
theorem reindex_cat (Y : Tri F R D C') (r : R ≃ U) (d : D ≃ V) (a : C ≃ A) (b : C' ≃ B) :
    (X.cat Y).reindex r d (a.sumCongr b) = (X.reindex r d a).cat (Y.reindex r d b) :=
  Tri.ext (Matrix.ext fun _ j ↦ by cases j <;> rfl) (funext fun j ↦ by cases j <;> rfl)

omit [Field F] in
theorem reindex_shift (t : ℝ) (r : R ≃ U) (d : D ≃ V) (a : C ≃ A) :
    (X.shift t).reindex r d a = (X.reindex r d a).shift t := rfl

theorem shift_reps (t : ℝ) (I : Type) : (X.reps I).shift t = (X.shift t).reps I := rfl

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri
