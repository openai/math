module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Compatible

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Reindexing and blocks of bands

`Labels.bundle b` goes **from** product to joint labels; uses band assignment
on the joint wires as parameter (e.g. constant, or `Sum.elim`).
-/

open Matrix
variable {α β γ δ : Type*}

namespace Labels

def bundle (b : α ⊕ β → Band) :
    Labels (b ∘ Sum.inl) × Labels (b ∘ Sum.inr) ≃+ Labels b where
  toFun x := Sum.rec x.1 x.2
  invFun x := ((fun i ↦ x (.inl i)),(fun i ↦ x (.inr i)))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ | .inr _ => rfl
  map_add' _ _ := funext fun | .inl _ | .inr _ => rfl

section
variable (b : α ⊕ β → Band)

@[simp] lemma bundle_inl (x) (i : α) : bundle b x (.inl i) = x.1 i := rfl
@[simp] lemma bundle_inr (x) (i : β) : bundle b x (.inr i) = x.2 i := rfl
@[simp] lemma symm_bundle_left (x) (i : α) : ((bundle b).symm x).1 i = x (.inl i) := rfl
@[simp] lemma symm_bundle_right (x) (i : β) : ((bundle b).symm x).2 i = x (.inr i) := rfl

lemma extract_bundle (c : α ⊕ β → Band) (x) :
    extract b c (bundle c x) = bundle b
      (extract (b ∘ Sum.inl) (c ∘ Sum.inl) x.1, extract (b ∘ Sum.inr) (c ∘ Sum.inr) x.2) :=
  funext fun | .inl _ | .inr _ => rfl

lemma encode_bundle (x : α → ℝ) (y : β → ℝ) :
    encode b (Sum.elim x y) = bundle b (encode (b ∘ Sum.inl) x, encode (b ∘ Sum.inr) y) :=
  funext fun | .inl _ | .inr _ => rfl

lemma decode_bundle (x) :
    decode b (bundle b x) =
      Sum.elim (decode (b ∘ Sum.inl) x.1) (decode (b ∘ Sum.inr) x.2) :=
  funext fun | .inl _ | .inr _ => rfl

end

section
variable (e : α ≃ β) (b : β → Band)

def relabel : Labels (b ∘ e) ≃+ Labels b where
  __ := Equiv.piCongrLeft (fun i ↦ (b i).Label) e
  map_add' x y := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [Equiv.piCongrLeft_apply_apply]

@[simp] lemma relabel_apply (x) (i : α) : relabel e b x (e i) = x i :=
  Equiv.piCongrLeft_apply_apply (fun i ↦ (b i).Label) e x i

@[simp] lemma symm_relabel_apply (x) (i : α) : (relabel e b).symm x i = x (e i) := rfl

lemma extract_relabel (c : β → Band) (x) :
    extract b c (relabel e c x) = relabel e b (extract (b ∘ e) (c ∘ e) x) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [extract_apply, relabel_apply, relabel_apply]
  rfl

lemma relabel_encode (x : α → ℝ) :
    relabel e b (encode (b ∘ e) x) = encode b (x ∘ e.symm) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp only [relabel_apply, encode_apply, Function.comp_apply, Equiv.symm_apply_apply]

lemma decode_relabel (x) :
    decode b (relabel e b x) = decode (b ∘ e) x ∘ e.symm := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [decode_apply, relabel_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end

end Labels

open Labels

section Reindex
variable (e : α ≃ γ) (e' : β ≃ δ)

lemma GridMap.reindex {r : γ → ℤ} {s : δ → ℤ} {M : Matrix β α ℝ}
    (h : GridMap M (r ∘ e) (s ∘ e')) : GridMap (reindex e' e M) r s := by
  intro i j
  simpa [reindex_apply] using h (e'.symm i) (e.symm j)

lemma GridIso.reindex [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {r s : γ → ℤ} {g : Matrix α α ℝ} (h : GridIso g (r ∘ e) (s ∘ e)) :
    GridIso (reindex e e g) r s :=
  ⟨by rw [det_reindex_self]; exact h.det, h.fwd.reindex e e,
    by rw [inv_reindex]; exact h.bwd.reindex e e⟩

lemma PassBands.reindex {b : γ → Band} {c : δ → Band} {M : Matrix β α ℝ}
    (h : PassBands M (b ∘ e) (c ∘ e')) : PassBands (reindex e' e M) b c :=
  ⟨.reindex _ _ h.low,.reindex _ _ h.high⟩

lemma FitsBands.reindex [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {b c : γ → Band} {g : Matrix α α ℝ} (h : FitsBands g (b ∘ e) (c ∘ e)) :
    FitsBands (reindex e e g) b c :=
  ⟨.reindex _ h.low,.reindex _ h.high⟩

lemma Labels.run_reindex [Fintype α] [Fintype γ] (b : γ → Band) (c : δ → Band)
    (M : Matrix β α ℝ) (x : Labels (b ∘ e)) :
    run b c (reindex e' e M) (relabel e b x) = relabel e' c (run (b ∘ e) (c ∘ e') M x) := by
  rw [run, decode_relabel, reindex_apply, submatrix_mulVec_equiv, run, relabel_encode]
  rw [show (decode (b ∘ e) x ∘ e.symm) ∘ e.symm.symm = decode (b ∘ e) x from funext fun _ ↦ by simp]

end Reindex

section Matrices
variable {K : Type*} [Field K] [DecidableEq α] [DecidableEq β]

def shearMatrix (f : Matrix β α K) : Matrix (α ⊕ β) (α ⊕ β) K :=
  fromBlocks 1 0 f 1

def upperMatrix (f : Matrix α β K) : Matrix (α ⊕ β) (α ⊕ β) K :=
  fromBlocks 1 f 0 1

@[simp] lemma shearMatrix_zero : shearMatrix (0 : Matrix β α K) = 1 := fromBlocks_one

@[simp] lemma upperMatrix_zero : upperMatrix (0 : Matrix α β K) = 1 := fromBlocks_one

variable [Fintype α] [Fintype β]

lemma shearMatrix_add (f g : Matrix β α K) : shearMatrix (f+g) = shearMatrix f * shearMatrix g := by
  simp [shearMatrix,fromBlocks_multiply]

lemma upperMatrix_add (f g : Matrix α β K) : upperMatrix (f+g) = upperMatrix f * upperMatrix g := by
  simp [upperMatrix,fromBlocks_multiply,add_comm]

@[simp] lemma inv_shearMatrix (f : Matrix β α K) : (shearMatrix f)⁻¹ = shearMatrix (-f) :=
  inv_eq_left_inv (by rw [← shearMatrix_add, neg_add_cancel, shearMatrix_zero])

@[simp] lemma inv_upperMatrix (f : Matrix α β K) : (upperMatrix f)⁻¹ = upperMatrix (-f) :=
  inv_eq_left_inv (by rw [← upperMatrix_add, neg_add_cancel, upperMatrix_zero])

@[simp] lemma det_shearMatrix (f : Matrix β α K) : (shearMatrix f).det = 1 := by
  simp [shearMatrix, det_fromBlocks_zero₁₂]

@[simp] lemma det_upperMatrix (f : Matrix α β K) : (upperMatrix f).det = 1 := by
  simp [upperMatrix, det_fromBlocks_zero₂₁]

end Matrices

section
variable {K : Type*} [Field K]

def blockSum (f : Matrix α β K) (g : Matrix γ δ K) :
    Matrix (α ⊕ γ) (β ⊕ δ) K :=
  fromBlocks f 0 0 g

lemma blockSum_mul {ι κ : Type*} [Fintype β] [Fintype δ]
    (f : Matrix α β K) (g : Matrix γ δ K) (f' : Matrix β ι K) (g' : Matrix δ κ K) :
    blockSum f g * blockSum f' g' = blockSum (f*f') (g*g') := by
  simp [blockSum,fromBlocks_multiply]

variable [DecidableEq α] [DecidableEq β]

@[simp] lemma blockSum_one : blockSum (1 : Matrix α α K) (1 : Matrix β β K) = 1 :=
  fromBlocks_one

variable [Fintype α] [Fintype β]

@[simp] lemma det_blockSum (f : Matrix α α K) (g : Matrix β β K) :
    (blockSum f g).det = f.det * g.det :=
  det_fromBlocks_zero₂₁ ..

lemma inv_blockSum {f : Matrix α α K} {g : Matrix β β K}
    (hf : f.det ≠ 0) (hg : g.det ≠ 0) : (blockSum f g)⁻¹ = blockSum f⁻¹ g⁻¹ :=
  inv_eq_left_inv (by
    rw [blockSum_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hf),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), blockSum_one])

end

lemma GridMap.from_blocks {r : α ⊕ β → ℤ} {s : γ ⊕ δ → ℤ}
    {f : Matrix γ α ℝ} {g : Matrix δ β ℝ} {f' : Matrix γ β ℝ} {g' : Matrix δ α ℝ}
    (hf : GridMap f (r ∘ Sum.inl) (s ∘ Sum.inl))
    (hf' : GridMap f' (r ∘ Sum.inr) (s ∘ Sum.inl))
    (hg' : GridMap g' (r ∘ Sum.inl) (s ∘ Sum.inr))
    (hg : GridMap g (r ∘ Sum.inr) (s ∘ Sum.inr)) :
    GridMap (fromBlocks f f' g' g) r s
  | .inl i, .inl j => hf i j
  | .inl i, .inr j => hf' i j
  | .inr i, .inl j => hg' i j
  | .inr i, .inr j => hg i j

section
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma GridIso.shear {r : α ⊕ β → ℤ} {f : Matrix β α ℝ}
    (hf : GridMap f (r ∘ Sum.inl) (r ∘ Sum.inr)) :
    GridIso (shearMatrix f) r r := by
  refine ⟨by simp, .from_blocks (.one _) (.zero _ _) hf (.one _), ?_⟩
  rw [inv_shearMatrix]
  exact .from_blocks (.one _) (.zero _ _) hf.neg (.one _)

lemma GridIso.upper {r : α ⊕ β → ℤ} {f : Matrix α β ℝ}
    (hf : GridMap f (r ∘ Sum.inr) (r ∘ Sum.inl)) :
    GridIso (upperMatrix f) r r := by
  refine ⟨by simp, .from_blocks (.one _) hf (.zero _ _) (.one _), ?_⟩
  rw [inv_upperMatrix]
  exact .from_blocks (.one _) hf.neg (.zero _ _) (.one _)

lemma GridIso.block {r s : α ⊕ β → ℤ} {f : Matrix α α ℝ} {g : Matrix β β ℝ}
    (hf : GridIso f (r ∘ Sum.inl) (s ∘ Sum.inl))
    (hg : GridIso g (r ∘ Sum.inr) (s ∘ Sum.inr)) :
    GridIso (blockSum f g) r s := by
  constructor
  · rw [det_blockSum]
    exact mul_ne_zero hf.det hg.det
  · exact .from_blocks hf.fwd (.zero _ _) (.zero _ _) hg.fwd
  · rw [inv_blockSum hf.det hg.det]
    exact .from_blocks hf.bwd (.zero _ _) (.zero _ _) hg.bwd

variable {b : α ⊕ β → Band}

lemma FitsBands.shear {f : Matrix β α ℝ}
    (hf : PassBands f (b ∘ Sum.inl) (b ∘ Sum.inr)) :
    FitsBands (shearMatrix f) b b :=
  ⟨.shear hf.low,.shear hf.high⟩

lemma FitsBands.upper {f : Matrix α β ℝ}
    (hf : PassBands f (b ∘ Sum.inr) (b ∘ Sum.inl)) :
    FitsBands (upperMatrix f) b b :=
  ⟨.upper hf.low,.upper hf.high⟩

lemma FitsBands.block {c : α ⊕ β → Band} {f : Matrix α α ℝ} {g : Matrix β β ℝ}
    (hf : FitsBands f (b ∘ Sum.inl) (c ∘ Sum.inl))
    (hg : FitsBands g (b ∘ Sum.inr) (c ∘ Sum.inr)) :
    FitsBands (blockSum f g) b c :=
  ⟨.block hf.low hg.low,.block hf.high hg.high⟩

end

namespace Labels

private lemma run_combo [Fintype α] [Fintype β]
    (b : α ⊕ β → Band) (c : γ ⊕ δ → Band)
    (f : Matrix γ α ℝ) (g : Matrix γ β ℝ)
    (u : Matrix δ α ℝ) (v : Matrix δ β ℝ) (x) :
    run b c (fromBlocks f g u v) (bundle b x) =
      let y := decode (b ∘ Sum.inl) x.1
      let z := decode (b ∘ Sum.inr) x.2
      bundle c (encode (c ∘ Sum.inl) (f *ᵥ y + g *ᵥ z),
        encode (c ∘ Sum.inr) (u *ᵥ y + v *ᵥ z)) := by
  rw [run, fromBlocks_mulVec, decode_bundle, encode_bundle]
  rfl

lemma run_block [Fintype α] [Fintype β]
    (b : α ⊕ β → Band) (c : γ ⊕ δ → Band)
    (f : Matrix γ α ℝ) (g : Matrix δ β ℝ) (x) :
    run b c (blockSum f g) (bundle b x) =
      bundle c (run (b ∘ Sum.inl) (c ∘ Sum.inl) f x.1,
        run (b ∘ Sum.inr) (c ∘ Sum.inr) g x.2) := by
  rw [blockSum, run_combo]
  simp [run]

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma run_shear (b : α ⊕ β → Band) (f : Matrix β α ℝ) (x) :
    run b b (shearMatrix f) (bundle b x) =
      bundle b (x.1, x.2 + run (b ∘ Sum.inl) (b ∘ Sum.inr) f x.1) := by
  rw [shearMatrix, run_combo]
  simp only [one_mulVec, zero_mulVec, add_zero,
    encode_add _ _ (low (b ∘ Sum.inr) x.2), encode_decode]
  rw [add_comm,run]

lemma run_upper (b : α ⊕ β → Band) (f : Matrix α β ℝ) (x) :
    run b b (upperMatrix f) (bundle b x) =
      bundle b (x.1 + run (b ∘ Sum.inr) (b ∘ Sum.inl) f x.2, x.2) := by
  rw [upperMatrix, run_combo]
  simp only [one_mulVec, zero_mulVec, zero_add,encode_decode]
  rw [add_comm, encode_add _ _ (low (b ∘ Sum.inl) x.1), encode_decode,add_comm,run]

end Labels

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
