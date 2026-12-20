module
public import OAI.NumberTheory.BSD.C09.Quaternion.SchurDefs
public import OAI.NumberTheory.BSD.C09.Spread.ExitLength

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

variable {ι κ η σ : Type*}

namespace OAI.NumberTheory.BSD

open Sum Function C09

/-- Rows up to and including the current `k`th copy of index `b`, and
all rows at the other spread indices. -/
abbrev C09.SpreadExit.Upto (b : κ) {n : ℕ} (k : Fin n) :=
  {p : κ × Fin n // p.1 = b → p.2 ≤ k}

def C09.SpreadExit.Upto.last (b : κ) {n : ℕ} (k : Fin n) : Upto b k :=
  ⟨(b, k), fun _ => le_rfl⟩

namespace QHerm

/-! ### Diagonal helpers not requiring decidable equality on the index set -/

def spike (b : κ) (r : ℝ) : QHerm κ := by
  classical exact diagonal (Pi.single b r)

def spreadDiag (c : κ → ℝ) : QHerm (ι ⊕ κ) := by
  classical exact diagonal (Sum.elim 0 c)

theorem spike_eq [DecidableEq κ] (b : κ) (r : ℝ) :
    spike b r = diagonal (Pi.single b r) := by
  unfold spike
  congr!

theorem spreadDiag_eq [DecidableEq ι] [DecidableEq κ] (c : κ → ℝ) :
    spreadDiag c = (diagonal (Sum.elim 0 c) : QHerm (ι ⊕ κ)) := by
  unfold spreadDiag
  congr!

theorem spike_apply [DecidableEq κ] (b : κ) (r : ℝ) (x y : κ) :
    spike b r x y = if x = b ∧ y = b then (r : ℍ) else 0 := by
  rw [spike_eq]
  by_cases h : x = y
  · subst y
    by_cases hx : x = b <;> simp [hx]
  · simp [h, show ¬ (x = b ∧ y = b) from fun ⟨hx, hy⟩ => h (hx.trans hy.symm)]

@[simp] theorem spreadDiag_inl (c : κ → ℝ) (i : ι) (j) :
    spreadDiag c (inl i) j = 0 := by
  classical
  rw [spreadDiag_eq]
  simp [Matrix.diagonal_apply]

@[simp] theorem spreadDiag_inl' (c : κ → ℝ) (i) (j : ι) :
    spreadDiag c i (inl j) = 0 := by rw [← star_apply, spreadDiag_inl, star_zero]

theorem spreadDiag_inr [DecidableEq κ] (c : κ → ℝ) (i j : κ) :
    (spreadDiag c : QHerm (ι ⊕ κ)) (inr i) (inr j) =
      if i = j then (c i : ℍ) else 0 := by
  classical
  rw [spreadDiag_eq]
  simp [Matrix.diagonal_apply]

/-! ### Transfer -/

/-- Row-disjoint transfer of spread coordinates. The input spread baseline
is one. The output vector of baselines (`c`) will be `1/a` at ordinary
indices and one at indices kept as spread.
-/
def transfer (D : QHerm (ι ⊕ κ)) (f : η → κ) (w c : η → ℝ) : QHerm (ι ⊕ η) :=
  ((D - spreadDiag 1).submatrix (Sum.map id f)).weight (Sum.elim 1 w) + spreadDiag c

/-- Uniform expansion of all spread coordinates to ordinary coordinates.
`n` may be zero (principal restriction to the ordinary part). -/
def expand (D : QHerm (ι ⊕ κ)) (a n : ℕ) : QHerm (ι ⊕ (κ × Fin n)) :=
  D.transfer Prod.fst (fun _ => 1 / Real.sqrt n) (fun _ => (a : ℝ)⁻¹)

/-- Transfer with a mixture of ordinary and spread output coordinates. -/
def transferMixed (D : QHerm (ι ⊕ κ)) (a : ℕ) (f : η ⊕ σ → κ) (w : η ⊕ σ → ℝ) :
    QHerm ((ι ⊕ η) ⊕ σ) :=
  (D.transfer f w (Sum.elim (fun _ => (a : ℝ)⁻¹) 1)).submatrix (Equiv.sumAssoc _ _ _)

/-- Expand a chosen set of spread coordinates, keeping the rest.
The two index maps specify which coordinates (usually a partition). -/
def expandMixed (D : QHerm (ι ⊕ κ)) (a n : ℕ) (f : η → κ) (g : σ → κ) :
    QHerm ((ι ⊕ (η × Fin n)) ⊕ σ) :=
  D.transferMixed a (Sum.elim (f ∘ Prod.fst) g) (Sum.elim (fun _ => 1 / Real.sqrt n) 1)

section
variable (D : QHerm (ι ⊕ κ)) (f : η → κ) (w c : η → ℝ)

theorem transfer_ll (x y : ι) :
    D.transfer f w c (inl x) (inl y) = D (inl x) (inl y) := by simp [transfer]

theorem transfer_lr (x : ι) (y : η) :
    D.transfer f w c (inl x) (inr y) = w y • D (inl x) (inr (f y)) := by simp [transfer]

theorem transfer_rl (x : η) (y : ι) :
    D.transfer f w c (inr x) (inl y) = w x • D (inr (f x)) (inl y) := by simp [transfer]

theorem transfer_rr [DecidableEq κ] [DecidableEq η] (x y : η) :
    D.transfer f w c (inr x) (inr y) =
      (w x * w y) • (D (inr (f x)) (inr (f y)) - if f x = f y then 1 else 0)
      + if x = y then (c x : ℍ) else 0 := by simp [transfer, spreadDiag_inr]

theorem transfer_diag_l (x : ι) :
    (D.transfer f w c).diag (inl x) = D.diag (inl x) := by rw [diag, transfer_ll]; rfl

theorem transfer_diag_r (x : η) :
    (D.transfer f w c).diag (inr x) =
      w x ^ 2 * (D.diag (inr (f x)) - 1) + c x := by
  classical
  simp [diag, transfer_rr, sq]

theorem transfer_submatrix {ι' κ' : Type*} (u : ι' → ι) {v : κ' → κ}
    (hv : Injective v) (g : η → κ') :
    (D.submatrix (Sum.map u v)).transfer g w c =
      (D.transfer (v ∘ g) w c).submatrix (Sum.map u id) := by
  classical
  ext (x|x) (y|y) : 2 <;>
    simp [transfer_ll, transfer_lr, transfer_rl, transfer_rr, hv.eq_iff]

theorem submatrix_transfer {ι' η' : Type*} (u : ι' → ι) {v : η' → η} (hv : Injective v) :
    (D.transfer f w c).submatrix (Sum.map u v) =
      (D.submatrix (Sum.map u id)).transfer (f ∘ v) (w ∘ v) (c ∘ v) := by
  classical
  ext (x|x) (y|y) : 2 <;>
    simp [transfer_ll, transfer_lr, transfer_rl, transfer_rr, hv.eq_iff]

theorem transfer_one (hf : Injective f) :
    D.transfer f 1 1 = D.submatrix (Sum.map id f) := by
  classical
  ext (x|x) (y|y) : 2 <;>
    simp [transfer_ll, transfer_lr, transfer_rl, transfer_rr, hf.eq_iff]

@[simp] theorem transfer_id : D.transfer id 1 1 = D := by
  rw [transfer_one _ _ injective_id]
  ext : 2; simp

theorem transfer_transfer (g : σ → η) (w' c' : σ → ℝ) :
    (D.transfer f w 1).transfer g w' c' =
      D.transfer (f ∘ g) (fun x => w' x * w (g x)) c' := by
  classical
  ext (x|x) (y|y) : 2 <;> simp [transfer_ll, transfer_lr, transfer_rl, transfer_rr, smul_smul]
  ring_nf

end

section
variable (D : QHerm (ι ⊕ κ)) (a n : ℕ)

theorem expand_ll (x y : ι) :
    D.expand a n (inl x) (inl y) = D (inl x) (inl y) := transfer_ll ..

theorem expand_lr (x : ι) (y) :
    D.expand a n (inl x) (inr y) = (1 / Real.sqrt n) • D (inl x) (inr y.1) := transfer_lr ..

theorem expand_rl (x) (y : ι) :
    D.expand a n (inr x) (inl y) = (1 / Real.sqrt n) • D (inr x.1) (inl y) := transfer_rl ..

theorem expand_rr [DecidableEq κ] (x y) :
    D.expand a n (inr x) (inr y) =
      (n : ℝ)⁻¹ • (D (inr x.1) (inr y.1) - if x.1 = y.1 then 1 else 0)
      + if x = y then (((a : ℝ)⁻¹ : ℝ) : ℍ) else 0 := by
  rw [expand, transfer_rr, ← pow_two, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem expand_diag_l (x) :
    (D.expand a n).diag (inl x) = D.diag (inl x) := transfer_diag_l ..

theorem expand_diag_r (x) :
    (D.expand a n).diag (inr x) = (D.diag (inr x.1) - 1) / n + (a:ℝ)⁻¹ := by
  rw [expand, transfer_diag_r, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]

theorem expand_submatrix {ι' κ' : Type*} (u : ι' → ι) {v : κ' → κ} (hv : Injective v) :
    (D.submatrix (Sum.map u v)).expand a n =
      (D.expand a n).submatrix (Sum.map u (Prod.map v id)) := by
  classical
  have hinj : Injective (Prod.map v (id : Fin n → Fin n)) := hv.prodMap injective_id
  ext (x|x) (y|y) : 2 <;> simp [expand_ll, expand_lr, expand_rl, expand_rr,
    hv.eq_iff, hinj.eq_iff]

end

/-! ### Exit test -/

def dupIndex (b : κ) : (ι ⊕ Unit) ⊕ κ → ι ⊕ κ :=
  Sum.elim (Sum.elim inl (fun _ => inr b)) inr

def dupWeight (b : κ) (s t : ℝ) : (ι ⊕ Unit) ⊕ κ → ℝ := by
  classical
  exact Sum.elim (Sum.elim (fun _ => 1) (fun _ => s)) (fun j => if j = b then t else 1)

theorem dupWeight_eq [DecidableEq κ] (b : κ) (s t : ℝ) :
    (dupWeight b s t : (ι ⊕ Unit) ⊕ κ → ℝ) =
      Sum.elim (Sum.elim (fun _ => 1) (fun _ => s)) (fun j => if j = b then t else 1) := by
  ext ((x|x)|x) : 1
  · rfl
  · rfl
  · by_cases h : x = b <;> simp [dupWeight, h]

def exitTest (D : QHerm (ι ⊕ κ)) (b : κ) (r x : ℝ) : QHerm ((ι ⊕ Unit) ⊕ κ) :=
  ((D - spike (inr b) r).submatrix (dupIndex b)).weight
    (dupWeight b (Real.sqrt r)⁻¹ (Real.sqrt x / Real.sqrt r)) + spike (inr b) 1

theorem exitTest_submatrix (D : QHerm (ι ⊕ κ)) {ι' κ' : Type*} (u : ι' → ι)
    {v : κ' → κ} (hv : Injective v) (b : κ') (r x : ℝ) :
    (D.submatrix (Sum.map u v)).exitTest b r x =
      (D.exitTest (v b) r x).submatrix (Sum.map (Sum.map u id) v) := by
  classical
  ext ((i|i)|i) ((j|j)|j) : 2 <;>
    simp [exitTest, dupIndex, dupWeight, spike_apply, hv.eq_iff]

/-- Expanded matrix just after shortening at `k`, for an exit on a group.
Matches removal of copies with index higher than `k` and shortening the
current copy by its exit length. -/
def shorten (D : QHerm (ι ⊕ κ)) (a : ℕ) (b : κ) (r : ℝ) {n : ℕ} (k : Fin n) :
    QHerm (ι ⊕ SpreadExit.Upto b k) :=
  (D.expand a n).submatrix (Sum.map id Subtype.val) -
    spike (inr (SpreadExit.Upto.last b k)) (exitLength a r k / a)

end QHerm
end OAI.NumberTheory.BSD
