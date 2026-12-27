module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.MapOps

/-!
# The augmentation powers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {a b c : X}
  {R : Type*} [CommRing R] {d e m n : ℕ}


lemma cls_low (p q : Arc a b) : cls R 0 p = cls R 0 q := by
  have := order_zero.mp ((order_succ 0).mp (order_cls (b := b) R 0)
    (p.trans q.symm)) q
  simpa [Path.Homotopic.Quotient.trans_assoc, sub_eq_zero] using this

lemma aug_low_injective : Function.Injective (aug : P R 0 a b →ₗ[R] _) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  cases isEmpty_or_nonempty (Arc a b) with
  | inl h =>
    clear hx
    induction x with
    | cls p => exact isEmptyElim p
    | _ => simp_all
  | inr h =>
    obtain ⟨p⟩ := h
    suffices aux : x = aug x • cls R 0 p by simpa [hx] using aux
    clear hx
    induction x with
    | cls q => simp; exact cls_low _ _
    | zero => simp
    | add _ _ h k => rw [map_add, add_smul, ← h, ← k]
    | smul _ _ h => rw [map_smul, smul_eq_mul, ← smul_smul, ← h]

lemma mem_length_one (x : P R d a b) :
    x ∈ length 1 ↔ aug x = 0 := by
  rw [mem_length_succ (Nat.zero_le _),
    ← map_eq_zero_iff _ aug_low_injective, aug_trunc]

lemma length_one : (length 1 : Submodule R (P R d a b)) = LinearMap.ker aug :=
  Submodule.ext mem_length_one

lemma order_iff_length {M : Type*} [AddCommGroup M] [Module R M]
    (f : P R d a b →ₗ[R] M) :
    Order n (fun p => f (cls R d p)) ↔ ∀ x ∈ length n, f x = 0 := by
  refine ⟨length_killed f, ?_⟩
  intro h
  cases n with
  | zero => exact order_zero.mpr fun _ => h _ trivial
  | succ n =>
    by_cases e : n ≤ d
    · intro l hl p
      rw [diff_post]
      apply h
      rw [mem_length_succ e, ← diff_post]
      simpa using (order_cls R n l hl p)
    · exact ((order_cls R d).post f).mono (by omega)

lemma length_succ_le_iff (S : Submodule R (P R d a b)) :
    length (n+1) ≤ S ↔
      ∀ g : Arc a a, ∀ x ∈ length n, comp (cls R d g - 1) x ∈ S := by
  have : length (n+1) ≤ S ↔ ∀ x ∈ length (n+1), S.mkQ x = 0 := by simp [SetLike.le_def]
  rw [this, ← order_iff_length, order_succ]
  refine forall_congr' fun g => ?_
  have h := order_iff_length (n := n) (S.mkQ.comp (comp (cls R d g - 1)))
  dsimp only [LinearMap.comp_apply] at h
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  simpa using h

lemma cls_sub_one (g : Arc a a) : cls R d g - 1 ∈ length 1 := by
  simp [mem_length_one, ← cls_refl]

lemma span_length_one :
    (length 1 : Submodule R (P R d a a)) =
      Submodule.span R (Set.range fun g => cls R d g - 1) := by
  apply le_antisymm _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr cls_sub_one))
  rw [length_succ_le_iff, length_zero]
  rintro g x -
  let S := Submodule.span R (Set.range fun g : Arc a a => cls R d g - 1)
  induction x with
  | cls p =>
    have h (r) : cls R d r - 1 ∈ S := Submodule.subset_span (Set.mem_range_self r)
    simpa using S.sub_mem (h (g.trans p)) (h p)
  | zero => simp
  | add _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ h => rw [map_smul]; exact S.smul_mem _ h

lemma comp_length {x : P R d a b} {y : P R d b c}
    (hx : x ∈ length m) (hy : y ∈ length n) :
    comp x y ∈ length (m+n) := by
  induction m generalizing x with
  | zero =>
    rw [zero_add]
    cases n with
    | zero => trivial
    | succ n =>
      by_cases e : n ≤ d
      · rw [mem_length_succ e] at hy ⊢
        rw [trunc_comp, hy, map_zero]
      · rw [length_of_gt (by omega), Submodule.mem_bot] at hy
        simp [hy]
  | succ m ih =>
    rw [Nat.succ_add]
    suffices h : (length (m+1) : Submodule R (P R d a b)) ≤
        (length (m+n+1)).comap (comp.flip y) from h hx
    rw [length_succ_le_iff]
    intro g p hp
    rw [Submodule.mem_comap, LinearMap.flip_apply, comp_assoc]
    exact (length_succ_le_iff _).mp le_rfl g _ (ih hp)

lemma length_succ_le_iff' (S : Submodule R (P R d a b)) :
    length (n+1) ≤ S ↔
      ∀ x : P R d a a, x ∈ length 1 → ∀ y ∈ length n, comp x y ∈ S :=
  ⟨fun h _ hx _ hy => h (add_comm 1 n ▸ comp_length hx hy),
    fun h => (length_succ_le_iff _).mpr fun g => h _ (cls_sub_one g)⟩

lemma length_succ (n : ℕ) :
    (length (n+1) : Submodule R (P R d a a)) = length 1 * length n := by
  apply le_antisymm
  · exact (length_succ_le_iff' _).mpr fun _ hx _ hy => Submodule.mul_mem_mul hx hy
  · exact Submodule.mul_le.mpr ((length_succ_le_iff' _).mp le_rfl)

lemma length_add (m n : ℕ) :
    (length (m+n) : Submodule R (P R d a a)) = length m * length n := by
  induction m with
  | succ m ih => rw [Nat.succ_add, length_succ (m+n), ih, ← mul_assoc, ← length_succ]
  | zero =>
    rw [zero_add]
    refine le_antisymm (fun x hx => one_mul x ▸ Submodule.mul_mem_mul trivial hx)
      (Submodule.mul_le.mpr fun _ hx _ hy => zero_add n ▸ comp_length hx hy)

lemma length_pow (hn : n ≠ 0) :
    (length n : Submodule R (P R d a a)) = LinearMap.ker aug ^ n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n with
  | zero => simpa using length_one
  | succ n ih => rw [length_succ (n+1), ih, pow_succ' _ (n+1), length_one]

lemma mul_length {x y : P R d a a} (hx : x ∈ length m) (hy : y ∈ length n) :
    x * y ∈ length (m+n) := by
  rw [length_add]; exact Submodule.mul_mem_mul hx hy

lemma pow_length {x : P R d a a} (hx : x ∈ length 1) (n : ℕ) : x^n ∈ length n := by
  induction n with
  | zero => trivial
  | succ n ih => rw [pow_succ]; exact mul_length ih hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
