module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Adic scaling of subobjects

In arbitrary abelian categories; no assumptions about exact (co)limits.
Positive exponents are direct images, negative exponents are preimages.
For invariant estimates it is useful that composing scalings errs on only
one side for ambient torsion-free objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive Subobject

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (p : ℕ) {A B : C}

/-- Positive: image under multiplication; negative: preimage. -/
def scale (i : ℤ) (S : Subobject A) : Subobject A :=
  if 0 ≤ i then push (p ^ i.toNat • 𝟙 A) S else pull (p ^ (-i).toNat • 𝟙 A) S

lemma scale_nat (n : ℕ) (S : Subobject A) :
    scale p n S = push (p ^ n • 𝟙 A) S := by simp [scale]

@[simp] lemma scale_zero (S : Subobject A) :
    scale p 0 S = S := by simp [scale]

lemma scale_neg_nat (n : ℕ) (S : Subobject A) :
    scale p (-n) S = pull (p ^ n • 𝟙 A) S := by
  cases n
  · simp
  · rw [scale, _root_.ite_eq_right (by omega), neg_neg, Int.toNat_natCast]

lemma scale_one (S : Subobject A) :
    scale p 1 S = push (p • 𝟙 A) S := by simpa using scale_nat p 1 S

lemma scale_neg_one (S : Subobject A) :
    scale p (-1) S = pull (p • 𝟙 A) S := by simpa using scale_neg_nat p 1 S

@[gcongr] lemma scale_mono (i : ℤ) {S T : Subobject A} (h : S ≤ T) :
    scale p i S ≤ scale p i T := by
  unfold scale
  split
  · exact push_mono _ h
  · exact pull_mono _ h

lemma scale_nat_gc (n : ℕ) :
    GaloisConnection (scale p (A := A) n) (scale p (-n)) :=
  fun _ _ => by rw [scale_nat, scale_neg_nat, push_le_iff_le_pull]

lemma scale_nat_le (n : ℕ) (S : Subobject A) : scale p n S ≤ S := by
  rw [scale_nat, push_le_iff, nsmul_comp, id_comp, comp_nsmul]
  simp

lemma scale_nat_cancel_le (n : ℕ) (S : Subobject A) :
    scale p n (scale p (-n) S) ≤ S := (scale_nat_gc p n).l_u_le _

lemma le_scale_cancel_nat (n : ℕ) (S : Subobject A) :
    S ≤ scale p (-n) (scale p n S) := (scale_nat_gc p n).le_u_l _

private lemma powmul_add (m n : ℕ) :
    p ^ (m + n) • 𝟙 A = (p ^ m • 𝟙 A) ≫ (p ^ n • 𝟙 A) := by
  rw [pow_add, mul_smul, nsmul_comp, id_comp]

lemma scale_nat_nat (m n : ℕ) (S : Subobject A) :
    scale p m (scale p n S) = scale p (m + n) S := by
  rw [add_comm, ← Nat.cast_add, scale_nat, scale_nat, scale_nat, powmul_add, push_comp]

lemma scale_neg_neg (m n : ℕ) (S : Subobject A) :
    scale p (-m) (scale p (-n) S) = scale p (-(m + n)) S := by
  rw [← Nat.cast_add, scale_neg_nat, scale_neg_nat, scale_neg_nat, powmul_add, pull_comp]

private lemma scale_induct {P : ∀ (_ : ℤ), Prop} (h : ∀ n : ℕ, P n) (g : ∀ n : ℕ, P (-n))
    (i : ℤ) : P i := by cases i with
  | ofNat n => exact h n
  | negSucc n => exact g (n+1)

/-- Opposite-sign composition reduces to a cancellation at one stage. -/
private lemma cancel_pos_neg (m n : ℕ) (S : Subobject A) :
    ∃ (F : Subobject A → Subobject A) (_ : Monotone F) (T : Subobject A) (k : ℕ),
      scale p m (scale p (-n) S) = F (scale p k (scale p (-k) T)) ∧
      scale p (m + -n) S = F T := by
  obtain h|h := le_total n m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_comm (n : ℤ), ← scale_nat_nat, add_neg_cancel_right]
    exact ⟨_, fun _ _ h => scale_mono p d h, S, n, rfl, rfl⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, ← scale_neg_neg, show (m : ℤ) + -(m + d) = -d by omega]
    exact ⟨id, monotone_id, scale p (-d) S, m, rfl, rfl⟩

private lemma cancel_neg_pos (m n : ℕ) (S : Subobject A) :
    ∃ (F : Subobject A → Subobject A) (_ : Monotone F) (T : Subobject A) (k : ℕ),
      scale p (-m) (scale p n S) = F (scale p (-k) (scale p k T)) ∧
      scale p (-m + n) S = F T := by
  obtain h|h := le_total n m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_comm (n : ℤ), ← scale_neg_neg, show -(d + (n : ℤ)) + n = -d by omega]
    exact ⟨_, fun _ _ h => scale_mono p (-d) h, S, n, rfl, rfl⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, ← scale_nat_nat, show -(m : ℤ) + (m + d) = d by omega]
    exact ⟨id, monotone_id, scale p d S, m, rfl, rfl⟩

lemma scale_nat_scale_le (m : ℕ) (i : ℤ) (S : Subobject A) :
    scale p m (scale p i S) ≤ scale p (m + i) S := by
  induction i using scale_induct
  · exact (scale_nat_nat ..).le
  · rename_i n
    obtain ⟨_, mono, _, _, a, b⟩ := cancel_pos_neg p m n S
    rw [a, b]; exact mono (scale_nat_cancel_le ..)

lemma scale_scale_nat_ge (i : ℤ) (n : ℕ) (S : Subobject A) :
    scale p (i + n) S ≤ scale p i (scale p n S) := by
  induction i using scale_induct
  · exact (scale_nat_nat ..).ge
  · rename_i m
    obtain ⟨_, mono, _, _, a, b⟩ := cancel_neg_pos p m n S
    rw [a, b]; exact mono (le_scale_cancel_nat ..)

lemma scale_neg_scale_ge (m : ℕ) (i : ℤ) (S : Subobject A) :
    scale p (-m + i) S ≤ scale p (-m) (scale p i S) :=
  (scale_nat_gc p m _ _).mp ((scale_nat_scale_le ..).trans_eq (by rw [add_neg_cancel_left]))

lemma scale_scale_neg_le (i : ℤ) (n : ℕ) (S : Subobject A) :
    scale p i (scale p (-n) S) ≤ scale p (i + -n) S :=
  calc
    _ ≤ scale p (i + -n) (scale p n (scale p (-n) S)) := by
      apply le_trans _ (scale_scale_nat_ge ..)
      rw [neg_add_cancel_right]
    _ ≤ _ := scale_mono _ _ (scale_nat_cancel_le ..)

lemma scale_anti {i j : ℤ} (h : i ≤ j) (S : Subobject A) :
    scale p j S ≤ scale p i S := by
  rw [show j = i + (j-i).toNat by omega]
  exact (scale_scale_nat_ge ..).trans (scale_mono _ _ (scale_nat_le ..))

@[gcongr] lemma scale_mono_anti {i j : ℤ} (h : i ≤ j) {S T : Subobject A}
    (h' : S ≤ T) : scale p j S ≤ scale p i T :=
  (scale_mono _ _ h').trans (scale_anti _ h _)

lemma scale_le {i : ℤ} (hi : 0 ≤ i) (S : Subobject A) : scale p i S ≤ S := by
  simpa using scale_anti p hi S

lemma le_scale {i : ℤ} (hi : i ≤ 0) (S : Subobject A) : S ≤ scale p i S := by
  simpa using scale_anti p hi S

lemma epi_pow_smul_id (h : Epi (p • 𝟙 A)) (n : ℕ) : Epi (p ^ n • 𝟙 A) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; infer_instance
  | succ n ih => rw [powmul_add, pow_one]; infer_instance

variable {p}

lemma TF.scale_neg_nat_cancel (h : TF p A) (n : ℕ) (S : Subobject A) :
    scale p (-n) (scale p n S) = S := by
  have := (h.pow n).mono
  rw [scale_nat, scale_neg_nat, pull_push_of_mono]

lemma scale_nat_neg_cancel (h : Epi (p • 𝟙 A)) (n : ℕ) (S : Subobject A) :
    scale p n (scale p (-n) S) = S := by
  have := epi_pow_smul_id p h n
  rw [scale_nat, scale_neg_nat, push_pull_of_epi]

lemma TF.scale_scale_le (h : TF p A) (i j : ℤ) (S : Subobject A) :
    scale p i (scale p j S) ≤ scale p (i+j) S := by
  induction i using scale_induct
  · exact scale_nat_scale_le ..
  rename_i m
  induction j using scale_induct
  · rename_i n
    obtain ⟨_, _, _, _, a, b⟩ := cancel_neg_pos p m n S
    rw [a, b, h.scale_neg_nat_cancel]
  · exact scale_scale_neg_le ..

lemma scale_scale_ge (h : Epi (p • 𝟙 A)) (i j : ℤ) (S : Subobject A) :
    scale p (i+j) S ≤ scale p i (scale p j S) := by
  induction i using scale_induct
  · rename_i m
    induction j using scale_induct
    · exact scale_scale_nat_ge ..
    rename_i n
    obtain ⟨_, _, _, _, a, b⟩ := cancel_pos_neg p m n S
    rw [a, b, scale_nat_neg_cancel h]
  · exact scale_neg_scale_ge ..

lemma TF.scale_scale_nat (h : TF p A) (i : ℤ) (n : ℕ) (S : Subobject A) :
    scale p i (scale p n S) = scale p (i+n) S :=
  le_antisymm (h.scale_scale_le ..) (scale_scale_nat_ge ..)

lemma TF.scale_neg_scale (h : TF p A) (n : ℕ) (i : ℤ) (S : Subobject A) :
    scale p (-n) (scale p i S) = scale p (-n+i) S :=
  le_antisymm (h.scale_scale_le ..) (scale_neg_scale_ge ..)

lemma scale_scale (h : IsIso (p • 𝟙 A)) (i j : ℤ) (S : Subobject A) :
    scale p i (scale p j S) = scale p (i+j) S :=
  le_antisymm (TF.scale_scale_le (inferInstanceAs (Mono _)) ..)
    (scale_scale_ge inferInstance ..)

/-- Scaling is an order automorphism when the ambient is rational. -/
def scaleOrderIso (h : IsIso (p • 𝟙 A)) (i : ℤ) :
    Subobject A ≃o Subobject A :=
  OrderIso.ofHomInv
    ⟨scale p i, fun _ _ => scale_mono p i⟩
    ⟨scale p (-i), fun _ _ => scale_mono p (-i)⟩
    (by ext x : 2; simp [scale_scale h]) (by ext x : 2; simp [scale_scale h])

@[simp] lemma scaleOrderIso_apply (h : IsIso (p • 𝟙 A)) (i : ℤ) (S : Subobject A) :
    scaleOrderIso h i S = scale p i S := rfl
@[simp] lemma scaleOrderIso_symm_apply (h : IsIso (p • 𝟙 A)) (i : ℤ) (S : Subobject A) :
    (scaleOrderIso h i).symm S = scale p (-i) S := rfl

lemma scale_gc (h : IsIso (p • 𝟙 A)) (i : ℤ) :
    GaloisConnection (scale p (A := A) i) (scale p (-i)) :=
  (scaleOrderIso h i).to_galoisConnection

variable (p)

lemma scale_nat_push (n : ℕ) (f : A ⟶ B) (S : Subobject A) :
    scale p n (S.push f) = (scale p n S).push f := by
  rw [scale_nat, scale_nat, ←push_comp, ←push_comp, comp_nsmul, nsmul_comp, id_comp, comp_id]

lemma scale_neg_nat_pull (n : ℕ) (f : A ⟶ B) (T : Subobject B) :
    scale p (-n) (T.pull f) = (scale p (-n) T).pull f := by
  rw [scale_neg_nat, scale_neg_nat, ←pull_comp, ←pull_comp, comp_nsmul, nsmul_comp, id_comp, comp_id]

lemma push_scale_le (i : ℤ) (f : A ⟶ B) (S : Subobject A) :
    (scale p i S).push f ≤ scale p i (S.push f) := by
  induction i using scale_induct
  · exact (scale_nat_push ..).ge
  · rw [← scale_nat_gc p _ _ _, scale_nat_push]
    exact push_mono _ (scale_nat_cancel_le ..)

lemma scale_pull_le (i : ℤ) (f : A ⟶ B) (T : Subobject B) :
    scale p i (T.pull f) ≤ (scale p i T).pull f := by
  rw [←push_le_iff_le_pull]
  exact (push_scale_le ..).trans (scale_mono _ _ (push_pull_le ..))

variable {p}

lemma scale_push (h : Epi (p • 𝟙 A)) (g : TF p B) (i : ℤ)
    (f : A ⟶ B) (S : Subobject A) :
    scale p i (S.push f) = (scale p i S).push f :=
  le_antisymm
    (calc
      _ ≤ scale p i ((scale p (-i) (scale p i S)).push f) :=
        scale_mono _ _ (push_mono _ (by simpa using scale_scale_ge h (-i) i S))
      _ ≤ scale p i (scale p (-i) ((scale p i S).push f)) :=
        scale_mono _ _ (push_scale_le ..)
      _ ≤ _ := by simpa using g.scale_scale_le i (-i) ((scale p i S).push f))
    (push_scale_le ..)

lemma scale_pull (h : Epi (p • 𝟙 A)) (g : TF p B) (i : ℤ)
    (f : A ⟶ B) (T : Subobject B) :
    scale p i (T.pull f) = (scale p i T).pull f :=
  le_antisymm (scale_pull_le ..) (by
    apply le_trans (by simpa using scale_scale_ge h i (-i) ((scale p i T).pull f))
      (scale_mono _ _ ?_)
    apply le_trans (scale_pull_le ..)
    exact pull_mono _ (by simpa using g.scale_scale_le (-i) i T))

lemma scale_nat_top (p : ℕ) (n : ℕ) (A : C) :
    scale p n (⊤ : Subobject A) = kernelSubobject (Adic.mk (p^n) A) := by
  rw [scale_nat, push_top, Adic.mk]
  let f : A ⟶ A := p^n • 𝟙 A
  apply eq_of_forall_ge_iff
  intro T
  nth_rw 1 [← pull_proj_bot T]
  rw [pull_bot, image_le_kernel_iff]
  constructor
  · intro h
    rw [← pull_proj_bot T, pull_bot, ← cokernel.π_desc f _ h, kernel_comp]
    exact kernel_le_pull ..
  · intro h
    rw [← image_le_kernel_iff, ← pull_bot, pull_proj_bot]
    exact (image_le_kernel_iff.mpr (cokernel.condition f)).trans h

lemma scale_nat_le_iff {n : ℕ} {S T : Subobject A} :
    scale p n S ≤ T ↔ p ^ n • (S.arrow ≫ T.proj) = 0 := by
  rw [scale_nat, push_le_iff, nsmul_comp, id_comp, comp_nsmul]

lemma TF.scale_inf (h : TF p A) (i : ℤ) (S T : Subobject A) :
    scale p i (S ⊓ T) = scale p i S ⊓ scale p i T := by
  induction i using scale_induct
  · rename_i n
    have := (h.pow n).mono
    rw [scale_nat, scale_nat, scale_nat, push_inf]
  · rw [scale_neg_nat, scale_neg_nat, scale_neg_nat, pull_inf]

lemma scale_sup (h : Epi (p • 𝟙 A)) (i : ℤ) (S T : Subobject A) :
    scale p i (S ⊔ T) = scale p i S ⊔ scale p i T := by
  induction i using scale_induct
  · rw [scale_nat, scale_nat, scale_nat, push_sup]
  rename_i n
  have := epi_pow_smul_id _ h n
  rw [scale_neg_nat, scale_neg_nat, scale_neg_nat, pull_sup]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
