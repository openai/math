module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CyclicT

/-!
# Rotation and multiplication
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-! Elementary string operations for the rotation identity. -/

section Bend

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E R : Type} [CommRing R] {A B W X : Word n E}

/-- Evaluation. -/
def cap (A : Word n E) : Mat (A ++ dual A) [] R :=
  (cup A)ᵀ * swap (R := R) _ _

lemma cap_apply (a b : Idxs A) (i) :
    cap (R := R) A i (a ⊕ₜ Idxs.dual A b) = if b = a then 1 else 0 := by
  rw [cap, mul_swap_apply, Matrix.transpose_apply, cup_apply]

lemma intertwines_cap : Intertwines (cap (R := R) A) :=
  intertwines_cup.transpose.mul intertwines_swap

private lemma cap_assoc (A B : Word n E) :
    A ++ B ++ dual B = A ++ (B ++ dual B) := List.append_assoc ..

private def capTail (A B : Word n E) : Mat (A ++ B ++ dual B) A R :=
  ident (R := R) (List.append_nil _) * tensor (1 : Mat A A R) (cap B) *
    ident (R := R) (cap_assoc A B)

private lemma intertwines_capTail : Intertwines (capTail (R := R) A B) :=
  ((intertwines_ident _).mul (intertwines_one.tensor intertwines_cap)).mul (intertwines_ident _)

private lemma capTail_apply (a a' : Idxs A) (b b' : Idxs B) :
    capTail (R := R) A B a (a' ⊕ₜ b ⊕ₜ Idxs.dual B b') =
      (if a = a' then 1 else 0) * (if b' = b then 1 else 0) := by
  have e : Idxs.cast (cap_assoc A B) (a' ⊕ₜ b ⊕ₜ Idxs.dual B b') =
      a' ⊕ₜ (b ⊕ₜ Idxs.dual B b') := Idxs.coords_injective (by
    simp only [Idxs.coords_cast, Idxs.coords_join, List.append_assoc])
  have d : a = Idxs.cast (List.append_nil A) (a ⊕ₜ Idxs.empty) :=
    Idxs.coords_injective (by
      simp only [Idxs.coords_cast, Idxs.coords_join, Idxs.coords_nil, List.append_nil])
  conv_lhs => rw [d, capTail, mul_ident_apply, e, ident_mul_apply]
  rw [tensor_apply, Matrix.one_apply, cap_apply]

private lemma bend_assoc (X B W : Word n E) :
    X ++ dual (B ++ W) = X ++ dual W ++ dual B := by simp

/-- Bend an outgoing wire 'B' to an incoming dual. -/
def bend (f : Mat (X ++ dual W) (A ++ B) R) : Mat (X ++ dual (B ++ W)) A R :=
  capTail (R := R) A B * tensor f (1 : Mat (dual B) (dual B) R) *
    ident (R := R) (bend_assoc X B W)

lemma Intertwines.bend {f : Mat (X ++ dual W) (A ++ B) R} (hf : Intertwines f) :
    Intertwines (bend f) :=
  (intertwines_capTail.mul (hf.tensor intertwines_one)).mul (intertwines_ident _)

lemma bend_apply (f : Mat (X ++ dual W) (A ++ B) R) (a i b w) :
    bend f a (i ⊕ₜ Idxs.dual _ (b ⊕ₜ w)) =
      f (a ⊕ₜ b) (i ⊕ₜ Idxs.dual W w) := by
  have e : Idxs.cast (bend_assoc X B W) (i ⊕ₜ Idxs.dual _ (b ⊕ₜ w)) =
      i ⊕ₜ Idxs.dual W w ⊕ₜ Idxs.dual B b := Idxs.coords_injective (by
    simp only [Idxs.coords_cast, Idxs.coords_join, Idxs.coords_dual,
      List.reverse_append, List.append_assoc])
  rw [bend, mul_ident_apply, e, Matrix.mul_apply, sum_join, sum_join]
  simp [tensor_apply, Matrix.one_apply, capTail_apply]

private lemma bud_assoc (B W : Word n E) :
    dual W ++ (dual B ++ B) = dual (B ++ W) ++ B := by simp

/-- Insert a cup, inverse to bending. -/
def bud (B W : Word n E) : Mat (dual W) (dual (B ++ W) ++ B) R :=
  ident (R := R) (bud_assoc B W) *
    tensor (1 : Mat (dual W) (dual W) R) (cup B) *
    ident (R := R) (List.append_nil _).symm

lemma intertwines_bud : Intertwines (bud (R := R) B W) :=
  ((intertwines_ident _).mul (intertwines_one.tensor intertwines_cup)).mul (intertwines_ident _)

lemma bud_apply (b b' : Idxs B) (w w' : Idxs W) :
    bud (R := R) B W (Idxs.dual _ (b ⊕ₜ w) ⊕ₜ b') (Idxs.dual _ w') =
      (if w = w' then 1 else 0) * (if b = b' then 1 else 0) := by
  have d : Idxs.cast (List.append_nil (dual W)).symm (Idxs.dual _ w') =
      Idxs.dual _ w' ⊕ₜ Idxs.empty :=
    Idxs.coords_injective (by
      simp only [Idxs.coords_cast, Idxs.coords_join, Idxs.coords_nil, List.append_nil])
  have e : Idxs.dual _ (b ⊕ₜ w) ⊕ₜ b' =
      Idxs.cast (bud_assoc B W) (Idxs.dual _ w ⊕ₜ (Idxs.dual _ b ⊕ₜ b')) :=
    Idxs.coords_injective (by
      simp only [Idxs.coords_cast, Idxs.coords_join, Idxs.coords_dual,
        List.reverse_append, List.append_assoc])
  rw [bud, mul_ident_apply, d, e, ident_mul_apply, tensor_apply, Matrix.one_apply, cup_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]

lemma cast_assoc_symm (a : Idxs A) (b : Idxs B) (w : Idxs W) :
    Idxs.cast (List.append_assoc _ _ _).symm (a ⊕ₜ (b ⊕ₜ w)) = a ⊕ₜ b ⊕ₜ w :=
  Idxs.coords_injective (by simp only [Idxs.coords_cast, Idxs.coords_join, List.append_assoc])

lemma bud_cup :
    tensor (bud B W) (1 : Mat W W R) * cup (R := R) W =
      ident (R := R) (List.append_assoc (dual (B ++ W)) B W).symm * cup (R := R) (B ++ W) := by
  ext i j
  obtain ⟨db, w', rfl⟩ := split i
  obtain ⟨d, b', rfl⟩ := split db
  obtain ⟨bw, rfl⟩ := (Idxs.dual _).surjective d
  obtain ⟨b, w, rfl⟩ := split bw
  rw [tensor_one_mul_cup_apply, bud_apply]
  rw [← cast_assoc_symm, ident_mul_apply, cup_apply]
  by_cases h : b = b' <;> simp [h]

private lemma sum_aux (k : Idxs (X ++ (dual (B ++ W) ++ B)) → R) :
    ∑ i, k i = ∑ x : Idxs X, ∑ b : Idxs B, ∑ w : Idxs W, ∑ b' : Idxs B,
      k (x ⊕ₜ (Idxs.dual _ (b ⊕ₜ w) ⊕ₜ b')) := by
  rw [sum_join]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_join, ← (Idxs.dual _).sum_comp, sum_join]

lemma bend_bud (f : Mat (X ++ dual W) (A ++ B) R) :
    tensor (bend f) (1 : Mat B B R) *
      ident (R := R) (List.append_assoc X (dual (B ++ W)) B).symm *
      tensor (1 : Mat X X R) (bud B W) = f := by
  ext i j
  obtain ⟨a, b, rfl⟩ := split i
  obtain ⟨x, d, rfl⟩ := split j
  obtain ⟨w, rfl⟩ := (Idxs.dual _).surjective d
  rw [Matrix.mul_apply, sum_aux]
  simp only [mul_ident_apply, cast_assoc_symm, tensor_apply, bend_apply, Matrix.one_apply,
    bud_apply]
  simp

end Bend

/-! Rotation of cyclic operators (cyc:coeffrule). -/

section TRotate

open LatticeModifications Step

variable {n : ℕ} {E : Type} {θ : Equiv.Perm E} (O : Coordinate n E)
variable {A B W : Word n E}

/-!
When rotating the operator for `term f` we bend the outgoing `B` wire of
`f` into an incoming dual. This leaves also an identity wire on `θB`, by
naturality of rotation for tensor products and associativity of rotation.
-/

private lemma splice : loopWord θ (B ++ W) =
    relabel θ B ++ (relabel θ W ++ dual (B ++ W)) := by simp [loopWord, relabel]

private def spun (f : Mat (loopWord θ W) (A ++ B) ℂ) :
    Mat (loopWord θ (B ++ W)) (relabel θ B ++ A) ℂ :=
  tensor (1 : Mat (relabel θ B) (relabel θ B) ℂ) (bend f) *
    ident (R := ℂ) splice

private lemma spun_it {f : Mat (loopWord θ W) (A ++ B) ℂ} (hf : Intertwines f) :
    Intertwines (spun f) :=
  (intertwines_one.tensor hf.bend).mul (intertwines_ident _)

private lemma spun_apply (f : Mat (loopWord θ W) (A ++ B) ℂ) (b a b' i c j) :
    spun f (Idxs.rename θ _ b ⊕ₜ a)
      (Idxs.rename θ _ (b' ⊕ₜ i) ⊕ₜ Idxs.dual _ (c ⊕ₜ j)) =
      if b = b' then f (a ⊕ₜ c) (Idxs.rename θ _ i ⊕ₜ Idxs.dual _ j) else 0 := by
  have e : Idxs.cast splice (Idxs.rename θ _ (b' ⊕ₜ i) ⊕ₜ Idxs.dual _ (c ⊕ₜ j)) =
      Idxs.rename θ _ b' ⊕ₜ (Idxs.rename θ _ i ⊕ₜ Idxs.dual _ (c ⊕ₜ j)) :=
    Idxs.coords_injective (by
      simp only [Idxs.coords_cast, Idxs.coords_join, Idxs.coords_rename, List.append_assoc])
  rw [spun, mul_ident_apply, e, tensor_apply, Matrix.one_apply, bend_apply]
  simp

private lemma term_entry (f : Mat (loopWord θ W) A ℂ) (a k) :
    term O θ W f a k = ∑ i, ∑ j, algebraMap ℂ O
      (f a (Idxs.rename θ W i ⊕ₜ Idxs.dual W j)) * rho W O.x i j := by
  rw [term_apply, Matrix.mul_apply, sum_join, ← (Idxs.rename θ W).sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← (Idxs.dual W).sum_comp]
  simp only [coeff_apply, extend_apply]

private lemma strip (u : Vec (A ++ B) O) (b a k) :
    (turn θ A B O.x * u) (Idxs.rename θ _ b ⊕ₜ a) k =
      ∑ c, rho B O.x b c * u (a ⊕ₜ c) k := by
  rw [Matrix.mul_apply, sum_join]
  simp [turn_apply]

private lemma term_spun (f : Mat (loopWord θ W) (A ++ B) ℂ) :
    turn θ A B O.x * term O θ W f = term O θ (B ++ W) (spun f) := by
  ext x k
  obtain ⟨b, a, rfl⟩ := split x
  obtain ⟨b, rfl⟩ := (Idxs.rename θ _).surjective b
  rw [strip]
  simp only [term_entry, Finset.mul_sum, sum_join, spun_apply, rho_append, tensor_apply]
  simp [apply_ite (algebraMap ℂ O)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ =>
    Finset.sum_congr rfl (fun j _ => ?_)))
  exact mul_left_comm _ _ _

universe u

public lemma Rotating.transfer_cancel (S : Rotating.{u} n E θ) (h : A = B) (x) :
    S.transfer h (S.transfer h.symm x) = x := by cases h; rfl

variable (S : Cycles.{u} n E θ)

public lemma Cycles.act_ident (h : A = B) :
    S.act (ident h) = S.transfer h := by
  cases h
  exact S.act_one _

private lemma bud_rotate (B W) (x : S.space []) :
    S.rotate (relabel θ W ++ dual (B ++ W)) B
      (S.transfer (List.append_assoc _ _ _).symm
        (S.act (tensor (1 : Mat (relabel θ W) (relabel θ W) ℂ) (bud B W)) (S.orbit W x))) =
      S.transfer splice (S.orbit (B ++ W) x) := by
  have e :
      S.act (tensor (1 : Mat (relabel θ W) (relabel θ W) ℂ) (bud B W)) (S.orbit W x) =
      S.rotate (dual (B ++ W) ++ B) W (S.transfer (List.append_assoc _ _ _).symm
        (S.act (cup (B ++ W)) x)) := by
    rw [← S.act_ident,
      ← S.act_mul_apply (intertwines_ident _) intertwines_cup, ← bud_cup,
      S.act_mul_apply (intertwines_bud.tensor intertwines_one) intertwines_cup,
      S.rotate_tensor intertwines_bud intertwines_one, rename_one]
    rfl
  rw [e, S.law.rotate_append, Rotating.transfer_cancel]
  rfl

private lemma act_spun {f : Mat (loopWord θ W) (A ++ B) ℂ}
    (hf : Intertwines f) (x) :
    S.rotate A B (S.act f (S.orbit W x)) =
      S.act (spun f) (S.orbit (B ++ W) x) := by
  conv_lhs => rw [← bend_bud f]
  rw [S.act_mul_apply ((hf.bend.tensor intertwines_one).mul (intertwines_ident _))
      (intertwines_one.tensor intertwines_bud),
    S.act_mul_apply (hf.bend.tensor intertwines_one) (intertwines_ident _),
    S.rotate_tensor hf.bend intertwines_one, rename_one, S.act_ident,
    bud_rotate S, ← S.act_ident,
    ← S.act_mul_apply (intertwines_one.tensor hf.bend) (intertwines_ident _)]
  rfl

/-- Compatibility of cyclic operators with rotation. -/
public lemma Cycles.T_rotate [NeZero n] (S : Cycles.{u} n E θ)
    (O : Coordinate n E) (A B) (u : Vec (A ++ B) O) (x) :
    S.T O _ (turn θ A B O.x * u) x = S.rotate A B (S.T O _ u x) := by
  induction u using term_induction O θ with
  | add _ _ h k => simp [Matrix.mul_add, h, k]
  | terms W f =>
    rw [T_turn_reduce, term_spun, T_term' S O (spun_it (intertwines_average f)),
      ← act_spun S (intertwines_average f), T_term]

variable [NeZero n]

private lemma T_coeff_mul (W) (v : Vec ([] : Word n E) O) (x) :
    S.T O _ (coeff θ W O.x * v) x = S.orbit W (S.T O _ v x) := by
  have e : extend O (cup W) = cup W := map_cup (algebraMap ℂ O)
  rw [coeff, Matrix.mul_assoc, S.T_rotate, ← e, S.T_mul O intertwines_cup]
  rfl

/-- Multiplier identity on Satake invariants. -/
public lemma Cycles.T_smul (S : Cycles.{u} n E θ) (O : Coordinate n E)
    {a} (ha : O.Invariant θ a) (u : Vec A O) (x) :
    S.T O A (a • u) x = S.T O A u (S.T O [] (a • 1) x) := by
  induction u using term_induction O θ with
  | add _ _ h k => simp [h, k]
  | terms W f =>
    have e : a • term O θ W (average f) =
        extend O (average f) * (coeff θ W O.x * (a • (1 : Vec [] O))) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, term_apply]
    rw [S.T_smul_reduce O ha, e, S.T_mul O (intertwines_average f), T_coeff_mul, T_term]

end TRotate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
