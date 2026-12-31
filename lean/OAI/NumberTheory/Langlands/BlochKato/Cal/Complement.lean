module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Saturation

/-!
# Saturation duality

Heating a row is cooling a complementary column plus a total heating.
Thus if the chart is saturated on the total heating ray and on that
complementary column, the support bounds for these rays applied to the
physical row imply saturation on the row; and dually.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open Filter _root_.Matrix EN Cov


variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

variable {M : Matrix n m ℂ} {N : Matrix m k ℂ}

lemma proj_mul_zero (h : M * N = 0) : (proj M).val * (proj Nᴴ).val = 0 := by
  obtain ⟨L,hL⟩ := (rowProj_proj M).2
  obtain ⟨K,hK⟩ := (rowProj_proj Nᴴ).2
  rw [hL, ← (proj Nᴴ).conjTranspose_val, hK, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc M, h,
    Matrix.zero_mul, Matrix.mul_zero]

lemma inner_proj_zero (h : M * N = 0) : inner ℝ (proj M) (proj Nᴴ) = 0 := by
  simp [Herm.inner_eq_trace,proj_mul_zero h]

variable [DecidableEq m]

open scoped ComplexOrder in
lemma Complement.proj_add (h : Complement M N) : proj M + proj Nᴴ = 1 := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  rw [norm_sub_sq_real, Cov.norm_one_sq, norm_add_sq_real, inner_proj_zero h.mul,
    norm_proj_sq,norm_proj_sq,inner_add_left,Herm.inner_one,Herm.inner_one,
    tr_proj,tr_proj,rank_conjTranspose,h.onto.rank,h.into.rank,← h.dim,Nat.cast_add]
  ring

omit [Fintype n] [Fintype k] in
lemma whiten_mul (M : Matrix n m ℂ) (N : Matrix m k ℂ) (F : Frame m) :
    (M * (F : Matrix m m ℂ)) * ((F : Matrix m m ℂ)⁻¹ * N) = M * N := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ N, ← GeneralLinearGroup.coe_inv,
    Units.mul_inv, Matrix.one_mul]

omit [Fintype n] in
lemma On.whiten (h : On M) (F : Frame m) : On (M * (F : Matrix m m ℂ)) := by
  intro y
  obtain ⟨x,rfl⟩ := h y
  refine ⟨(F⁻¹ : Frame m).val *ᵥ x, ?_⟩
  rw [mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma Into.whiten (h : Into N) (F : Frame m) :
    Into ((F : Matrix m m ℂ)⁻¹ * N) := by
  intro x y hxy
  apply h
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, ← GeneralLinearGroup.coe_inv,
    Units.mul_inv, Matrix.one_mul] using congrArg (F : Matrix m m ℂ).mulVec hxy

lemma Complement.whiten (h : Complement M N) (F : Frame m) :
    Complement (M * (F : Matrix m m ℂ)) ((F : Matrix m m ℂ)⁻¹ * N) :=
  ⟨h.onto.whiten F,h.into.whiten F,h.dim, (whiten_mul ..).trans h.mul⟩

lemma Complement.cold_eq (h : Complement M N) (x : Point m) (s : ℝ) :
    cold x N s = Cov.scale s (hot x M s) := by
  rw [← x.frame_smul_one, cold_frame, hot_frame, ray, ray, scale_smul, ← exp_add_one,
    ← smul_add]
  rw [neg_add_eq_iff_eq_add.mpr (h.whiten x.frame).proj_add.symm]

lemma Complement.hot_eq (h : Complement M N) (x : Point m) (s : ℝ) :
    hot x M s = Cov.scale (-s) (cold x N s) := by rw [h.cold_eq, scale_neg_scale]

lemma hot_one_scale (x : Point m) (s : ℝ) :
    hot x (1 : Matrix m m ℂ) s = Cov.scale (-s) x := by
  have h : RowProj (x.frame : Matrix m m ℂ) 1 :=
    ⟨Matrix.mul_one _, (x.frame⁻¹ : Frame m).val, (Units.inv_mul x.frame).symm⟩
  rw [← x.frame_smul_one, hot_frame, Matrix.one_mul, ← h.eq_proj,
    ray, scale_smul, smul_neg, ← neg_smul]
  simpa only [zero_add,exp_zero] using congrArg (x.frame • ·) (exp_add_one (-s) (0 : Herm m))

lemma cold_one_scale (x : Point m) (s : ℝ) :
    cold x (1 : Matrix m m ℂ) s = Cov.scale s x := by
  rw [cold, conjTranspose_one, hot_one_scale, inv_scale, neg_neg, inv_inv]

variable {I : Type} {q : Filter I} [q.NeBot] {G : I → Geo finiteKit} {r : ℝ}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {L : I → Lab finiteKit} {j : Reward L m} {p : Ports L m W}
  {A : ∀ i, Matrix n m (W i)} {B : ∀ i, Matrix m k (W i)}

lemma SatCold.to_hot (h : SatCold j p B N)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    (hAB : ∀ᶠ i in q, Complement (A i) (B i)) (hMN : Complement M N)
    (h1 : SatHot j p 1 (1 : Matrix m m ℂ)) : SatHot j p A M := by
  rw [satHot_iff]
  intro a ha x s hs
  rw [hMN.hot_eq, ← hot_one_scale]
  have hA := hAB.mono fun _ hi => hi.onto
  have ht := hr.moderate_heat p hA ha
  have h₁ := h.support hj hr (hAB.mono fun _ hi => hi.into) hMN.into ht (b := 0) (by
    intro b hb
    simp only [mul_zero,zero_mul]
    exact hAB.mono fun _ hi => (hi.beam _ ha hb).symm) x hs
  have h₂ := h1.support hj hr (.of_forall fun _ => on_one) on_one ht (b := a * Fintype.card n) (by
    intro b hb
    filter_upwards [hA,hr.reg (n := n)] with i hi hi'
    rw [mul_left_comm b, ← mul_assoc, mul_assoc (a*b), ← hi']
    exact (hi.beam_unit _ ha hb).symm) (cold x N s) hs
  linarith only [h₁,h₂]

lemma SatHot.to_cold (h : SatHot j p A M)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    (hAB : ∀ᶠ i in q, Complement (A i) (B i)) (hMN : Complement M N)
    (h1 : SatCold j p 1 (1 : Matrix m m ℂ)) : SatCold j p B N := by
  rw [satCold_iff]
  intro a ha x s hs
  rw [hMN.cold_eq, ← cold_one_scale]
  have hB := hAB.mono fun _ hi => hi.into
  have ht := hr.moderate_cool p hB ha
  have h₁ := h.support hj hr (hAB.mono fun _ hi => hi.onto) hMN.onto ht (b := 0) (by
    intro b hb
    simp only [mul_zero,zero_mul]
    exact hAB.mono fun _ hi => hi.beam _ hb ha) x hs
  have h₂ := h1.support hj hr (.of_forall fun _ => into_one) into_one ht (b := a * Fintype.card k) (by
    intro b hb
    filter_upwards [hB,hr.reg (n := k)] with i hi hi'
    rw [mul_left_comm b, ← mul_assoc, mul_assoc (a*b), ← hi']
    exact (hi.beam_unit _ ha hb).symm) (hot x M s) hs
  linarith only [h₁,h₂]

end OAI.NumberTheory.Langlands.BlochKato.Cal
