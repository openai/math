module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.API

/-!
# Tensor by a Gaussian Artin lattice

Steps not requiring the arch theorem (see also Combo).
Includes permutation lattices for induction. For stamps we use the Gaussian-equivariance of
individual column inclusions, and an argument on the actual real structure
(not in general columnwise).

-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

open scoped Kronecker

variable {A B C T : Coeff}

lemma KTrivial.tensor (h : A.KTrivial) (k : B.KTrivial) : (A.tensor B).KTrivial := by
  intro ℓ g hg
  rw [tensor_act, h ℓ g hg, k ℓ g hg, Matrix.one_kronecker_one]

lemma DRWeights.tensorK {a b : ℤ} (h : A.DRWeights a b) (ht : T.KTrivial) :
    (A.tensor T).DRWeights a b := by simpa using h.tensor ht.drWeights

lemma shift_tensor_eq (A B : Coeff) (n : ℕ) :
    (A.shift n).tensor B = (A.tensor B).shift n := by
  refine ext rfl (heq_of_eq (funext fun ℓ => MonoidHom.ext fun g => ?_))
  erw [tensor_act, shift_act, shift_act, tensor_act, Matrix.smul_kronecker]

def sumTensorIso (A B C : Coeff) :
    (A.tensor C).sum (B.tensor C) ≅ (A.sum B).tensor C :=
  permIso (Equiv.sumProdDistrib ..) (by
    intro ℓ g
    rw [tensor_act, sum_act, sum_act, tensor_act, tensor_act]
    rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> simp <;> rfl)

private def trivIso {s t : Shape} (e : s ≃ t) : triv s ≅ triv t :=
  permIso e.symm (by simp [Matrix.one_apply])

private lemma sum_triv (s t : Shape) : (triv s).sum (triv t) = triv (s.sum t) := by
  refine ext rfl (heq_of_eq (funext fun ℓ => MonoidHom.ext fun g => ?_))
  erw [sum_act, triv_act, triv_act, triv_act, Matrix.fromBlocks_one]

private lemma low_triv_tensor (h : A.IsLow) (s : Shape) : ((triv s).tensor A).IsLow := by
  suffices ∀ n : ℕ, ((triv (.fin n)).tensor A).IsLow from
    (this _).of_iso (tensorCongr (trivIso (Fintype.equivFin s).symm) (Iso.refl A))
  intro n
  induction n with
  | zero =>
    have e : (triv (.fin 0)).tensor A = triv ((Shape.fin 0).prod A.ι) := by
      refine ext rfl (heq_of_eq (funext fun _ => MonoidHom.ext fun _ => Matrix.ext fun i => ?_))
      exact Fin.elim0 i.1
    rw [e]
    exact isLow_triv _
  | succ n ih =>
    have ht : (((triv (.fin n)).sum unit).tensor A).IsLow :=
      (ih.sum (h.of_iso A.unitTensorIso.symm)).of_iso (sumTensorIso _ _ _)
    rw [sum_triv] at ht
    have hc : Fintype.card ((Shape.fin n).sum .one) = n + 1 := by
      change Fintype.card (Fin n ⊕ Unit) = _
      simp
    exact ht.of_iso (tensorCongr (trivIso (Fintype.equivFinOfCardEq hc)) (Iso.refl A))

lemma IsLow.tensorK (h : A.IsLow) (ht : T.KTrivial) : (A.tensor T).IsLow := by
  have hs := h.sound.tensor ht.isPrimary.sound
  obtain ⟨Y, s, M, hY, ⟨e⟩⟩ :=
    ((low_triv_tensor h T.ι).of_iso (tensorComm ..)).geometric
  exact isLow_iff.mpr ⟨⟨h.effective.drWeights.tensorK ht, hs.eventually_goodAt, hs.ramBounded⟩,
    Y, s, M, hY, ⟨((KIso.refl A).tensor ht.kIso).trans e⟩⟩

lemma Sticker.tensorK (h : A.Sticker) (ht : T.KTrivial) : (A.tensor T).Sticker := by
  obtain ⟨B, n, hb, hn, ⟨e⟩⟩ := h
  refine ⟨_, n, hb.tensorK ht, hn, ?_⟩
  rw [← shift_tensor_eq]
  exact ⟨tensorCongr e (Iso.refl T)⟩

namespace Column

section
variable {R m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [CommRing R]

variable (R m) in
/-- Injection into the j-th tensor column. -/
@[expose] def inj (j : k) : Matrix (m × k) m R :=
  Matrix.of fun i a => if i.2 = j then if i.1 = a then 1 else 0 else 0

lemma inj_nat (M : Matrix n m R) (j : k) :
    (M ⊗ₖ (1 : Matrix k k R)) * inj R m j = inj R n j * M := by
  ext ⟨i, b⟩ a
  simp [inj, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype k] in
lemma inj_mulVec (j : k) (x : m → R) (a : m) (b : k) :
    (inj R m j *ᵥ x) (a, b) = if b = j then x a else 0 := by
  simp [inj, Matrix.mulVec, dotProduct]

omit [Fintype k] [Fintype m] in
lemma inj_castInt (j : k) :
    (inj ℤ m j).castInt R = inj R m j := by
  ext; simp [inj]

lemma decompose (x : m × k → R) :
    ∑ j : k, inj R m j *ᵥ (fun a => x (a, j)) = x := by
  ext ⟨a, b⟩; simp [Finset.sum_apply, inj_mulVec]

lemma project_nat (M : Matrix n m R) (j : k) :
    M * (inj R m j)ᵀ = (inj R n j)ᵀ * (M ⊗ₖ (1 : Matrix k k R)) := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]
  change _ = (Mᵀ ⊗ₖ (1 : Matrix k k R)ᵀ) * inj R n j
  rw [Matrix.transpose_one, inj_nat]

lemma project_mulVec (j : k) (x : m × k → R) (a : m) :
    ((inj R m j)ᵀ *ᵥ x) a = x (a, j) := by
  simp [Matrix.mulVec, dotProduct, inj, Fintype.sum_prod_type]

omit [Fintype n] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
lemma column (M : Matrix n m R) (N : Matrix k k R) (x : m × k → R) (j : k) :
    (fun a => ((M ⊗ₖ N) *ᵥ x) (a, j)) =
      ∑ b, N j b • (M *ᵥ fun a => x (a, b)) := by
  ext a
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_apply,
    Finset.mul_sum, mul_assoc, mul_left_comm]

end

lemma archStar_tensor (A T : Coeff) (x) (j : T.ι) :
    (fun a => (A.tensor T).archStar x (a, j)) =
      ∑ b, (T.conj j b : ℂ) • A.archStar (fun a => x (a, b)) := by
  rw [archStar_apply, tensor_conj, Matrix.castInt_kronecker]
  change star (fun a => ((A.conj.castInt ℂ ⊗ₖ T.conj.castInt ℂ) *ᵥ x) (a, j)) = _
  rw [column]
  simp [archStar_apply]

lemma inj_equiv (A) (ht : T.KTrivial) (j : T.ι) :
    IsKEquivariant A (A.tensor T) (inj ℤ A.ι j) := by
  intro ℓ g hg
  rw [inj_castInt, tensor_act, ht _ _ hg, inj_nat]

lemma project_equiv (A) (ht : T.KTrivial) (j : T.ι) :
    IsKEquivariant (tensor A T) A (inj ℤ A.ι j)ᵀ := by
  intro ℓ g hg
  rw [Matrix.castInt_transpose, inj_castInt, tensor_act, ht _ _ hg, project_nat]

end Column

open Column

variable {i : A ⟶ B} {p : B ⟶ C}

theorem Stamp.tensorK_step (h : Stamp i p) (ht : T.KTrivial)
    (compat : ∀ j : T.ι, ∀ x ∈ A.archFil,
      (inj ℤ _ j).castInt ℂ *ᵥ x ∈ (A.tensor T).archFil) :
    Stamp (i.tensor (𝟙 T)) (p.tensor (𝟙 T)) := by
  refine ⟨h.on, h.split.map (fun e => e.kroneckerOne T.ι),
    h.sound.tensor ht.isPrimary.sound, h.kTrivial.tensor ht, ?_⟩
  obtain ⟨k⟩ := vouch_iff.mp h.vouch
  let F : Submodule ℂ ((B.tensor T).ι → ℂ) :=
    { carrier := {x | ∀ j, (fun a => x (a, j)) ∈ k.F}
      zero_mem' := fun _ => k.F.zero_mem
      add_mem' := fun hx hy j => k.F.add_mem (hx j) (hy j)
      smul_mem' := fun c _ hx j => k.F.smul_mem c (hx j) }
  refine Vouch.from_tickets F ?_ ?_ ?_
  · intro x hx j
    rw [archStar_tensor]
    exact k.F.sum_mem fun _ _ => k.F.smul_mem _ (k.real (hx _))
  · intro x hx
    rw [← decompose x]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [← inj_castInt]
    apply compat
    apply k.strict
    have g := hx j
    rw [Hom.tensor_matrix, id_matrix, Matrix.castInt_kronecker,
      Matrix.castInt_one, column] at g
    simpa [Matrix.one_apply] using g
  · rintro ⟨a, j⟩
    apply (k.ticket (Pi.single a 1)).push (inj_equiv B ht j)
    · intro x hx b
      rw [inj_castInt]
      simp -index only [inj_mulVec]
      by_cases h : b = j
      · simpa only [_root_.ite_eq_left h] using hx
      · simp only [_root_.ite_eq_right h]
        exact k.F.zero_mem
    · intro x hx
      rw [Hom.tensor_matrix, id_matrix, Matrix.mulVec_mulVec, inj_nat,
        ← Matrix.mulVec_mulVec, hx]
      ext ⟨d, b⟩
      rw [inj_mulVec, Pi.single_apply, Pi.single_apply]
      simp -index only [Prod.mk.injEq, ← ite_and, and_comm]

lemma Sticker.arch_bot (h : A.Sticker) : A.archFil = ⊥ := by
  obtain ⟨B, _|n, hb, hn, ⟨e⟩⟩ := h
  · omega
  suffices ∀ n, (B.shift n).Customs ⊤ by
    have t : A.Customs ⊥ := (this n).twist.of_ki (.ofIso e) (by simp)
    exact le_bot_iff.mp t.archFil_le
  intro k
  induction k with
  | zero =>
    obtain ⟨Y, s, M, hY, ⟨g⟩⟩ := hb.geometric
    exact (cof_customs M).of_ki g.symm (fun _ _ => trivial)
  | succ k ih => exact ih.twist.mono le_top

lemma Stamp.tensorK_sticker (h : Stamp i p) (ht : T.KTrivial) (ha : A.Sticker) :
    Stamp (i.tensor (𝟙 T)) (p.tensor (𝟙 T)) := by
  apply h.tensorK_step ht
  rw [ha.arch_bot]
  simp

namespace Induction


@[expose] section

def swap : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if j = i.rev then 1 else 0

@[instance_reducible] def perm : Coeff :=
  invol (.fin 2) swap (by
    change swap * swap = 1
    ext
    simp only [Matrix.mul_apply, swap, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true, Fin.rev_rev, Matrix.one_apply]
    simp only [eq_comm])

lemma kTrivial : perm.KTrivial := kTrivial_invol _ _ _

/-- Induction-of-restriction. -/
abbrev induced (A : Coeff) := A.tensor perm

abbrev map (f : A ⟶ B) : induced A ⟶ induced B := f.tensor (𝟙 perm)

variable (A) (j : Fin 2)

def put : Matrix (induced A).ι A.ι ℤ := inj ℤ A.ι j
def get : Matrix A.ι (induced A).ι ℤ := (inj ℤ A.ι j)ᵀ

theorem put_K : A.IsKEquivariant (induced A) (put A j) :=
  inj_equiv _ kTrivial _

theorem get_K : (induced A).IsKEquivariant A (get A j) :=
  project_equiv _ kTrivial _

theorem get_put (k : Fin 2) :
    get A j * put A k = if j = k then 1 else 0 := by
  apply Matrix.mulVec_injective
  funext x a
  rw [get, put, ← Matrix.mulVec_mulVec, project_mulVec, inj_mulVec]
  split_ifs <;> simp

/-- Conjugation swaps and applies the lattice involution. -/
theorem conj_col (x : (induced A).ι → ℤ) :
    (fun a => ((induced A).conj *ᵥ x) (a, j)) =
      A.conj *ᵥ fun a => x (a, j.rev) := by
  rw [show (induced A).conj = A.conj ⊗ₖ swap from rfl, column]
  simp only [swap, Matrix.of_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, _root_.ite_true]

theorem get_conj : get A j * (induced A).conj = A.conj * get A j.rev := by
  apply Matrix.mulVec_injective
  funext x
  have g (k) (y) : get A k *ᵥ y = fun a => y (a, k) :=
    funext (project_mulVec k y)
  rw [← Matrix.mulVec_mulVec, g, conj_col, ← Matrix.mulVec_mulVec, g]

theorem conj_put : (induced A).conj * put A j = put A j.rev * A.conj := by
  apply Matrix.mulVec_injective
  funext x
  rw [put, put, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  suffices ∀ k, (fun a => ((induced A).conj *ᵥ (inj ℤ A.ι j *ᵥ x)) (a, k)) =
      fun a => (inj ℤ A.ι j.rev *ᵥ (A.conj *ᵥ x)) (a, k)
    from funext fun ⟨a, k⟩ => congrFun (this k) a
  intro k
  rw [conj_col]
  simp -index only [inj_mulVec, Fin.rev_eq_iff]
  split_ifs
  · rfl
  · exact Matrix.mulVec_zero _

@[simps] def diag : A ⟶ induced A :=
  ⟨put A 0 + put A 1, isEquivariant_iff.mpr ⟨fun ℓ g hg => by
    rw [Matrix.castInt_add, Matrix.mul_add, Matrix.add_mul, put_K A _ ℓ g hg,
      put_K A _ ℓ g hg], by
    rw [Matrix.mul_add, Matrix.add_mul, conj_put, conj_put, add_comm]
    rfl⟩⟩

@[simps] def codiag : induced A ⟶ A :=
  ⟨get A 0 + get A 1, isEquivariant_iff.mpr ⟨fun ℓ g hg => by
    rw [Matrix.castInt_add, Matrix.mul_add, Matrix.add_mul, get_K A _ ℓ g hg,
      get_K A _ ℓ g hg], by
    rw [Matrix.mul_add, Matrix.add_mul, get_conj, get_conj, add_comm]
    rfl⟩⟩

theorem diag_codiag : diag A ≫ codiag A = (2 : ℕ) • 𝟙 A := by
  rw [two_smul]
  apply hom_ext
  simp [Matrix.mul_add, Matrix.add_mul, get_put]

end

end Induction

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
