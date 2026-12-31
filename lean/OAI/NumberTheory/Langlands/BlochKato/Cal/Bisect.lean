module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Complement

/-!
# Adding compatible covariance rays

In an adapted frame, two independent rows point in orthogonal directions,
so stacking is given by a midpoint. Similarly columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open Filter _root_.Matrix EN Cov


variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
  {H K : Herm m}

omit [DecidableEq m] in
lemma commute_of_mul_zero (h : H.val * K.val = 0) : Commute H.val K.val := by
  have h' : K.val * H.val = 0 := by simpa using congrArg Matrix.conjTranspose h
  exact h.trans h'.symm

open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
private lemma mul_exp (h : Commute H.val K.val) :
    (Cov.exp H).val * (Cov.exp K).val = (Cov.exp (H+K)).val := by
  rw [val_exp,val_exp,val_exp,Herm.val_add, smul_add]
  exact (NormedSpace.exp_add_of_commute ((h.smul_left _).smul_right _)).symm

lemma bisect (F : Frame m) (s : ℝ) (h : Commute H.val K.val) :
    line (ray F H (2*s)) (ray F K (2*s)) (1/2) =
      ray F (H+K) s := by
  rw [ray,ray,ray,line_smul]
  congr 1
  symm
  rw [← Cov.mid, eq_mid_iff, ← Point.val_inv, ← Cov.exp_neg]

  have e : Commute (s • (H+K)).val (-((2*s) • H)).val :=
    ((((Commute.refl H.val).add_left h.symm).smul_left s).smul_right (2*s)).neg_right
  rw [mul_exp e, mul_exp (show Commute (_ + _ : Herm m).val _ from
    (Commute.refl _).add_left e.symm)]
  rw [show s • (H+K) + -((2*s) • H) + s • (H+K) = (2*s) • K by
    rw [smul_add,two_mul,add_smul,add_smul]; abel]

omit [Fintype k] [DecidableEq m] in
lemma proj_mul_zero_right {M : Matrix n m ℂ} {T : Matrix m k ℂ} (h : M * T = 0) :
    (proj M).val * T = 0 := by
  obtain ⟨L,hL⟩ := (rowProj_proj M).2
  rw [hL, Matrix.mul_assoc, h, Matrix.mul_zero]

omit [Fintype n] [DecidableEq m] in
lemma mul_proj_zero {M : Matrix n m ℂ} {N : Matrix k m ℂ} (h : M * Nᴴ = 0) :
    M * (proj N).val = 0 := by
  obtain ⟨L,hL⟩ := (rowProj_proj N).2
  rw [← (proj N).conjTranspose_val, hL, conjTranspose_mul,
    ← Matrix.mul_assoc, h, Matrix.zero_mul]

omit [DecidableEq m] in
lemma proj_rows {M : Matrix n m ℂ} {N : Matrix k m ℂ} (h : M * Nᴴ = 0) :
    proj (fromRows M N) = proj M + proj N := by
  symm
  apply RowProj.eq_proj
  constructor
  · have h' : N * Mᴴ = 0 := by simpa using congrArg Matrix.conjTranspose h
    rw [fromRows_mul,Herm.val_add,Matrix.mul_add,Matrix.mul_add,mul_proj_zero h,
      mul_proj_zero h',add_zero,zero_add,(rowProj_proj _).1,(rowProj_proj _).1]
  · obtain ⟨L,hL⟩ := (rowProj_proj M).2
    obtain ⟨K,hK⟩ := (rowProj_proj N).2
    exact ⟨fromCols L K, by rw [fromCols_mul_fromRows,Herm.val_add,hL,hK]⟩

omit [DecidableEq m] [Fintype n] [Fintype k] in
lemma On.factor {R : Type} [CommRing R] {M : Matrix n m R} (h : On M) (U : Matrix n k R) :
    ∃ X : Matrix m k R, M * X = U := by
  choose x hx using fun j => h (fun i => U i j)
  exact ⟨Matrix.of (fun i j => x j i), Matrix.ext (fun i j => congrFun (hx j) i)⟩

omit [DecidableEq m] in
lemma on_of_rank {M : Matrix n m ℂ} (h : M.rank = Fintype.card n) : On M := by
  change Function.Surjective M.mulVecLin
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact h

open scoped ComplexOrder in
omit [DecidableEq m] in
lemma Into.star {N : Matrix m n ℂ} (h : Into N) : On Nᴴ :=
  on_of_rank (by rw [rank_conjTranspose,h.rank])

lemma adapted {M : Matrix n m ℂ} {N : Matrix k m ℂ} (h : On (fromRows M N)) :
    ∃ F : Frame m, (M * (F : Matrix m m ℂ)) * (N * (F : Matrix m m ℂ))ᴴ = 0 := by
  classical
  obtain ⟨T,hT⟩ := h.factor (fromRows 0 (1 : Matrix k k ℂ))
  rw [fromRows_mul] at hT
  obtain ⟨hm,hn⟩ := fromRows_inj hT
  let U := T * (N * (proj M).val)
  have hU : U * U = 0 := by
    unfold U
    rw [Matrix.mul_assoc,Matrix.mul_assoc N, ← Matrix.mul_assoc _ T _, proj_mul_zero_right hm]
    simp
  refine ⟨⟨1-U,1+U,?_,?_⟩,?_⟩
  · simp [sub_mul,mul_add,hU]
  · simp [add_mul,mul_sub,hU]
  · change (M * (1-U)) * (N * (1-U))ᴴ = 0
    unfold U
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_one,
      ← Matrix.mul_assoc M T,hm,Matrix.zero_mul,sub_zero,
      ← Matrix.mul_assoc N T,hn,Matrix.one_mul,conjTranspose_sub,conjTranspose_mul,
      Herm.conjTranspose_val,Matrix.mul_sub, ← Matrix.mul_assoc, (rowProj_proj _).1,sub_self]

lemma hot_stack {M : Matrix n m ℂ} {N : Matrix k m ℂ} (h : On (fromRows M N)) :
    ∃ x : Point m, ∀ s, line (hot x M (2*s)) (hot x N (2*s)) (1/2) =
      hot x (fromRows M N) s := by
  obtain ⟨F,hF⟩ := adapted h
  refine ⟨F • 1, fun s => ?_⟩
  rw [hot_frame,hot_frame,bisect,hot_frame,fromRows_mul,proj_rows hF,neg_add]
  apply commute_of_mul_zero
  rw [Herm.val_neg,Herm.val_neg,neg_mul_neg]
  simpa using proj_mul_zero hF

lemma cold_stack {M : Matrix m n ℂ} {N : Matrix m k ℂ} (h : Into (fromCols M N)) :
    ∃ x : Point m, ∀ s, line (cold x M (2*s)) (cold x N (2*s)) (1/2) =
      cold x (fromCols M N) s := by
  have e : (fromCols M N)ᴴ = fromRows Mᴴ Nᴴ := by ext (_|_) <;> rfl
  have h' := h.star
  rw [e] at h'
  obtain ⟨x,hx⟩ := hot_stack h'
  exact ⟨x⁻¹, fun s => by simp [cold,e,hx,-one_div]⟩

end OAI.NumberTheory.Langlands.BlochKato.Cal
