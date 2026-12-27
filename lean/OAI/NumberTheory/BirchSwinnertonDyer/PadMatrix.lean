module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.DyMat

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Matrix tools for linear changes
-/

open Filter Topology Matrix

variable {α β γ δ : Type*}

section Blocks

variable {K ι κ : Type*} [Field K]

lemma blockSum_zero : blockSum (0 : Matrix α β K) (0 : Matrix γ δ K) = 0 := by
  ext (i|i) (j|j) <;> rfl

lemma neg_blockSum (f : Matrix α β K) (g : Matrix γ δ K) :
    -blockSum f g = blockSum (-f) (-g) := by simp [blockSum, fromBlocks_neg]

lemma blockSum_swap (f : Matrix α β K) (g : Matrix γ δ K) :
    reindex (Equiv.sumComm α γ) (Equiv.sumComm β δ) (blockSum f g) =
      blockSum g f :=
  fromBlocks_submatrix_sum_swap_sum_swap ..

lemma blockSum_shuffleBlocks
    (f : Matrix α α K) (u : Matrix α β K) (v : Matrix β α K) (g : Matrix β β K)
    (f' : Matrix γ γ K) (u' : Matrix γ δ K) (v' : Matrix δ γ K) (g' : Matrix δ δ K) :
    reindex (Equiv.sumSumSumComm α β γ δ) (Equiv.sumSumSumComm α β γ δ)
      (blockSum (fromBlocks f u v g) (fromBlocks f' u' v' g')) =
      fromBlocks (blockSum f f') (blockSum u u') (blockSum v v') (blockSum g g') := by
  ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

lemma blockSum_shuffle (f : Matrix α α K) (g : Matrix β β K)
    (f' : Matrix γ γ K) (g' : Matrix δ δ K) :
    reindex (Equiv.sumSumSumComm α β γ δ) (Equiv.sumSumSumComm α β γ δ)
      (blockSum (blockSum f g) (blockSum f' g')) =
      blockSum (blockSum f f') (blockSum g g') := by
  simpa only [blockSum_zero] using! blockSum_shuffleBlocks f 0 0 g f' 0 0 g'

omit [Field K] in
lemma reindex_blockSquare (e : α ≃ γ) (e' : β ≃ δ)
    (f : Matrix α α K) (u : Matrix α β K) (v : Matrix β α K) (g : Matrix β β K) :
    reindex (e.sumCongr e') (e.sumCongr e') (fromBlocks f u v g) =
      fromBlocks (reindex e e f) (reindex e e' u) (reindex e' e v) (reindex e' e' g) := by
  ext (i|i) (j|j) <;> rfl

lemma reindex_blockSum (e : α ≃ γ) (e' : β ≃ δ)
    (f : Matrix α α K) (g : Matrix β β K) :
    reindex (e.sumCongr e') (e.sumCongr e') (blockSum f g) =
      blockSum (reindex e e f) (reindex e' e' g) :=
  reindex_blockSquare e e' _ 0 0 _

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma mat_reindex_one (e : α ≃ β) :
    reindex e e (1 : Matrix α α K) = 1 :=
  submatrix_one _ e.symm.injective

lemma reindex_shearMatrix (e : α ≃ γ) (e' : β ≃ δ) (f : Matrix β α K) :
    reindex (e.sumCongr e') (e.sumCongr e') (shearMatrix f) =
      shearMatrix (reindex e' e f) := by
  rw [shearMatrix, reindex_blockSquare, mat_reindex_one, mat_reindex_one]
  rfl

lemma reindex_upperMatrix (e : α ≃ γ) (e' : β ≃ δ) (f : Matrix α β K) :
    reindex (e.sumCongr e') (e.sumCongr e') (upperMatrix f) =
      upperMatrix (reindex e e' f) := by
  rw [upperMatrix, reindex_blockSquare, mat_reindex_one, mat_reindex_one]
  rfl

lemma shearMatrix_swap (f : Matrix β α K) :
    reindex (Equiv.sumComm α β) (Equiv.sumComm α β) (shearMatrix f) = upperMatrix f :=
  fromBlocks_submatrix_sum_swap_sum_swap ..

lemma upperMatrix_swap (f : Matrix α β K) :
    reindex (Equiv.sumComm α β) (Equiv.sumComm α β) (upperMatrix f) = shearMatrix f :=
  fromBlocks_submatrix_sum_swap_sum_swap ..

lemma shearMatrix_shuffle (f : Matrix β α K) (g : Matrix δ γ K) :
    reindex (Equiv.sumSumSumComm α β γ δ) (Equiv.sumSumSumComm α β γ δ)
      (blockSum (shearMatrix f) (shearMatrix g)) = shearMatrix (blockSum f g) := by
  simp only [shearMatrix, blockSum_shuffleBlocks, blockSum_zero, blockSum_one]

lemma upperMatrix_shuffle (f : Matrix α β K) (g : Matrix γ δ K) :
    reindex (Equiv.sumSumSumComm α β γ δ) (Equiv.sumSumSumComm α β γ δ)
      (blockSum (upperMatrix f) (upperMatrix g)) = upperMatrix (blockSum f g) := by
  simp only [upperMatrix, blockSum_shuffleBlocks, blockSum_zero, blockSum_one]

variable [Fintype α] [Fintype β]

lemma shearMatrix_natural (a : Matrix α α K) (b : Matrix β β K) (f : Matrix β α K) :
    shearMatrix (b*f) * blockSum a b = blockSum a b * shearMatrix (f*a) := by
  simp [shearMatrix,blockSum,fromBlocks_multiply,Matrix.mul_assoc]

lemma lower_factor (a : Matrix α α K) (b : Matrix β β K)
    (f : Matrix β α K) (ha : a.det ≠ 0) :
    fromBlocks a 0 f b = shearMatrix (f*a⁻¹) * blockSum a b := by
  simp [shearMatrix,blockSum,fromBlocks_multiply,Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha)]

lemma weyl_one_matrix :
    upperMatrix (1 : Matrix α α K) * (shearMatrix (-1) * upperMatrix 1) =
      blockSum 1 (-1) * (1 : Matrix (α ⊕ α) (α ⊕ α) K).submatrix id (Equiv.sumComm α α) := by
  have h : (1 : Matrix (α ⊕ α) (α ⊕ α) K).submatrix id (Equiv.sumComm α α) =
      fromBlocks 0 1 1 0 := by
    ext (i|i) (j|j) <;> simp [one_apply]
  rw [h]
  simp [upperMatrix,shearMatrix,blockSum,fromBlocks_multiply]

end Blocks

section Grid

variable [Fintype α] [Fintype β]

lemma DyMat.align {f : Matrix β α ℝ} (h : DyMat f)
    (r : α → ℤ) (s : β → ℤ) :
    ∃ k : ℤ, GridMap f r (fun i => s i + k) := by
  obtain ⟨l,hl⟩ := (h.send r).exists
  have hs : ∀ᶠ k in atBot, ∀ i, s i + k ≤ l := by
    apply eventually_all.mpr; intro i
    filter_upwards [eventually_le_atBot (l - s i)] with k hk
    omega
  obtain ⟨k,hk⟩ := hs.exists
  exact ⟨k,hl.mono le_rfl hk⟩

variable [DecidableEq α] [DecidableEq β]

lemma DyMat.natural {f : Matrix β α ℝ} (h : DyMat f)
    {a : Matrix α α ℝ} {b : Matrix β β ℝ}
    (ha : StaggerIso a) (hb : StaggerIso b) :
    ∃ r s,
      GridIso (blockSum a b) r s ∧
      GridIso (shearMatrix (b*f)) s s ∧
      GridIso (shearMatrix (f*a)) r r := by
  obtain ⟨u,v,h1⟩ := ha
  obtain ⟨x,y,h2⟩ := hb
  obtain ⟨k,hk⟩ := h.align v x
  exact ⟨Sum.elim u (fun i => x i + k), Sum.elim v (fun i => y i + k),
    GridIso.block h1 (h2.shift k), GridIso.shear ((h2.shift k).fwd.mul hk),
    GridIso.shear (hk.mul h1.fwd)⟩

lemma GridIso.negOne (r : α → ℤ) : GridIso (-1) r r :=
  .ofLeftInv (GridMap.one r).neg (GridMap.one r).neg (by simp)

end Grid

section Bounds

/-- Entry bound (no choice of matrix norm). -/
def EntryBound (f : Matrix β α ℝ) (B : ℝ) : Prop :=
  ∀ i j, |f i j| ≤ B

namespace EntryBound

lemma mono {f : Matrix β α ℝ} {A B} (h : EntryBound f A) (le : A ≤ B) :
    EntryBound f B := fun i j => (h i j).trans le

lemma zero : EntryBound (0 : Matrix β α ℝ) 0 := fun _ _ => by simp

lemma neg {f : Matrix β α ℝ} {B} (h : EntryBound f B) : EntryBound (-f) B :=
  fun i j => by simpa using h i j

lemma scalar [DecidableEq α] (a : ℝ) :
    EntryBound (a • (1 : Matrix α α ℝ)) |a| := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, one_apply]
  split <;> simp

lemma one [DecidableEq α] : EntryBound (1 : Matrix α α ℝ) 1 := by
  simpa using scalar (α:=α) 1

lemma shear [DecidableEq α] [DecidableEq β] {f : Matrix β α ℝ} {B}
    (h : EntryBound f B) : EntryBound (shearMatrix f) (max 1 B) := by
  rintro (i|i) (j|j)
  · exact (one i j).trans (le_max_left ..)
  · exact (zero i j).trans (zero_le_one.trans (le_max_left ..))
  · exact (h i j).trans (le_max_right ..)
  · exact (one i j).trans (le_max_left ..)

lemma exists_bound [Finite α] [Finite β] (f : Matrix β α ℝ) :
    ∃ B, EntryBound f B := by
  obtain ⟨B,h⟩ := (Set.finite_range fun i : β × α => |f i.1 i.2|).bddAbove
  exact ⟨B,fun i j => h ⟨(i,j),rfl⟩⟩

lemma eventually [Finite α] [Finite β] {f : Matrix β α ℝ} {B}
    (h : EntryBound f B) :
    ∀ᶠ g in 𝓝 f, EntryBound g (B+1) := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  have hc : Continuous (fun g : Matrix β α ℝ => |g i j|) := by fun_prop
  exact (hc.tendsto f).eventually (ge_mem_nhds (by linarith [h i j]))

end EntryBound

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.ad_inv [Fintype α] [DecidableEq α]
    {ι : Type*} {l : Filter ι} {f : ι → Matrix α α ℝ} {a}
    (h : Tendsto f l (𝓝 a)) (ha : a.det ≠ 0) :
    Tendsto (fun i => (f i)⁻¹) l (𝓝 a⁻¹) := by
  refine (continuousAt_matrix_inv a ?_).tendsto.comp h
  rw [funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ha

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.blockSum {ι : Type*} {l : Filter ι}
    {f : ι → Matrix α β ℝ} {g : ι → Matrix γ δ ℝ} {a b}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => blockSum (f i) (g i)) l (𝓝 (blockSum a b)) :=
  ((continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).tendsto
    (a,b)).comp (hf.prodMk_nhds hg)

variable [Fintype α] [DecidableEq α]

lemma eventually_bound_both (a : Matrix α α ℝ) (ha : a.det ≠ 0) :
    ∃ B, ∀ᶠ g in 𝓝 a, EntryBound g B ∧ EntryBound g⁻¹ B := by
  obtain ⟨A,h⟩ := EntryBound.exists_bound a
  obtain ⟨B,k⟩ := EntryBound.exists_bound a⁻¹
  exact ⟨max A B + 1,(h.mono (le_max_left _ _)).eventually.and
    ((Filter.Tendsto.ad_inv tendsto_id ha).eventually (k.mono (le_max_right _ _)).eventually)⟩

lemma factor_scalar (t : ℝ) :
    ∃ (k : ℤ) (g : Matrix α α ℝ),
      |t / Real.log 2 - k| ≤ 1 ∧
      Real.exp t • (1 : Matrix α α ℝ) = ((2 : ℝ)^k • (1 : Matrix α α ℝ)) * g ∧
      g.det ≠ 0 ∧ EntryBound g 2 ∧ EntryBound g⁻¹ 2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k := ⌊t / Real.log 2⌋
  let d := t - k * Real.log 2
  have h1 : (k : ℝ) ≤ t / Real.log 2 := Int.floor_le _
  have h2 : t / Real.log 2 < k + 1 := Int.lt_floor_add_one _
  have hlo : 0 ≤ d := sub_nonneg.mpr ((le_div_iff₀ hp).mp h1)
  have hhi : d ≤ Real.log 2 := by dsimp [d]; linarith [(div_lt_iff₀ hp).mp h2]
  refine ⟨k, Real.exp d • (1 : Matrix α α ℝ), abs_le.mpr ⟨by linarith,by linarith⟩, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, one_mul, smul_smul]
    congr 1
    rw [← Real.exp_log (by positivity : (0:ℝ) < 2^k), ← Real.exp_add, Real.log_zpow]
    simp [d]
  · simp [Real.exp_ne_zero]
  · apply (EntryBound.scalar _).mono
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mp hhi
  · have he : (Real.exp d • (1 : Matrix α α ℝ))⁻¹ = Real.exp (-d) • 1 := by
      apply Matrix.inv_eq_left_inv
      rw [smul_mul_assoc, one_mul, smul_smul, ← Real.exp_add]
      simp
    rw [he]
    apply (EntryBound.scalar _).mono
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith)

end Bounds

variable [Fintype α] [DecidableEq α]

lemma balanced_det {g : Matrix α α ℝ} (h : g.det ≠ 0) :
    |(blockSum g g⁻¹).det| = 1 := by simp [det_nonsing_inv,h]

lemma det_ne_of_abs_one {g : Matrix α α ℝ} (h : |g.det| = 1) : g.det ≠ 0 := by
  intro hg; simp [hg] at h

/-- A continuous additive character on GL vanishing on the absolute
determinant-one subgroup and on doubling is trivial. -/
lemma vanish_gl_character (χ : Matrix α α ℝ → ℝ)
    (hc : ∀ g, g.det ≠ 0 → ContinuousAt χ g)
    (hm : ∀ g h, g.det ≠ 0 → h.det ≠ 0 → χ (g*h) = χ g + χ h)
    (hu : ∀ g, |g.det| = 1 → χ g = 0)
    (hd : χ ((2:ℝ) • 1) = 0)
    (g : Matrix α α ℝ) (hg : g.det ≠ 0) :
    χ g = 0 := by
  cases isEmpty_or_nonempty α
  · exact hu _ (by simp)
  let s (t : ℝ) := Real.exp t • (1 : Matrix α α ℝ)
  have dets t : (s t).det = Real.exp (Fintype.card α * t) := by
    rw [Real.exp_nat_mul,det_smul,det_one,mul_one]
  have hs t : (s t).det ≠ 0 := by rw [dets]; exact Real.exp_ne_zero _
  let f : ℝ →+ ℝ := {
    toFun := fun t => χ (s t)
    map_zero' := hu _ (by simp [s])
    map_add' := fun x y => by
      rw [← hm _ _ (hs _) (hs _)]
      simp [s,Real.exp_add,smul_smul,mul_comm] }
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hc _ (hs x)).comp ((show Continuous s by unfold s; fun_prop).continuousAt)
  have fd : f (Real.log 2) = 0 := by
    change χ (s _) = 0
    simp only [s, Real.exp_log (by norm_num : (0:ℝ) < 2), hd]
  let t := -Real.log |g.det| / Fintype.card α
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ft : χ (s t) = 0 := by
    change f t = 0
    have := map_real_smul f fc (t / Real.log 2) (Real.log 2)
    rwa [smul_eq_mul, div_mul_cancel₀ _ hp.ne', fd, smul_zero] at this
  have ht : (Fintype.card α : ℝ) * t = -Real.log |g.det| :=
    mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := α)).ne')
  have := hu (s t * g) (by
    rw [det_mul,abs_mul,dets,abs_of_pos (Real.exp_pos _),ht,
      Real.exp_neg, Real.exp_log (abs_pos.mpr hg), inv_mul_cancel₀ (abs_ne_zero.mpr hg)])
  rwa [hm _ _ (hs _) hg, ft, zero_add] at this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
