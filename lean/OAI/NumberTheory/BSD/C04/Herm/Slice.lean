module

public import OAI.NumberTheory.BSD.C04.Herm.Pad

/-!
# Slices of the space of widths

Here `Herm.Slice` is data for going from widths on some active axes to widths
on a larger set of axes, respecting translations supported on active axes.
It facilitates defeq reslicing of diagrams graded by widths (e.g., marking and
wall actions) with flexibility in the prescription for the spectator block.
See `SliceGood` for predicates ensuring transfer of wall/packet laws.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Herm

variable {ι κ σ R : Type*}

section PadDiag
variable [Ring R] [StarRing R] [TrivialStar R]

/-- Pad with spectator diagonal given by `d`. Ignores `d` in range of `e`. -/
def padDiag (A : Herm ι R) (e : ι ↪ κ) (d : κ → R) : Herm κ R :=
  (A.block (diag fun i => d i.val)).reindex (padEquiv e)


variable (A : Herm ι R) (e : ι ↪ κ) (d : κ → R)

@[simp] lemma padDiag_in (i j : ι) :
    A.padDiag e d (e i) (e j) = A i j := by
  rw [padDiag, reindex_apply, padEquiv_symm_in, padEquiv_symm_in]
  rfl

lemma padDiag_out {i : κ} (hi : i ∉ Set.range e) :
    A.padDiag e d i i = d i := by
  classical
  rw [padDiag, reindex_apply, padEquiv_symm_out _ hi]
  simp

lemma padDiag_off {i j : κ} (hi : i ∉ Set.range e) (hne : i ≠ j) :
    A.padDiag e d i j = 0 := by
  classical
  rw [padDiag, reindex_apply, padEquiv_symm_out _ hi]
  by_cases hj : j ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hj
    rw [padEquiv_symm_in]
    rfl
  rw [padEquiv_symm_out _ hj]
  simp [hne]

lemma eq_padDiag {M : Herm κ R}
    (hin : ∀ i j, M (e i) (e j) = A i j)
    (hout : ∀ i ∉ Set.range e, M i i = d i)
    (hoff : ∀ i ∉ Set.range e, ∀ j, i ≠ j → M i j = 0) :
    M = A.padDiag e d := by
  have hout' (i) (hi : i ∉ Set.range e) (j) : M i j = A.padDiag e d i j := by
    by_cases h : i = j
    · subst j; rw [padDiag_out _ _ _ hi, hout i hi]
    · rw [padDiag_off _ _ _ hi h, hoff i hi j h]
  ext i j
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := hj
      rw [padDiag_in, hin]
    · rw [M.symm, (A.padDiag e d).symm]
      exact hout' j hj i
  · exact hout' i hi j

lemma padDiag_add (B : Herm ι R) :
    (A + B).padDiag e d = A.padDiag e d + B.pad e := by
  symm
  apply eq_padDiag
  · intro i j; rw [add_apply, add_apply, padDiag_in, pad_in]
  · intro i hi; rw [add_apply, pad_out_left _ _ hi, add_zero, padDiag_out _ _ _ hi]
  · intro i hi j h; rw [add_apply, pad_out_left _ _ hi, add_zero, padDiag_off _ _ _ hi h]

lemma padDiag_diag (a : ι → R) {b : κ → R}
    (hin : ∀ i, b (e i) = a i) (hout : ∀ i ∉ Set.range e, b i = d i) :
    (diag a).padDiag e d = diag b := by
  classical
  symm
  apply eq_padDiag
  · intro i j; rw [diag_apply, diag_apply, e.injective.eq_iff, hin]
  · intro i hi; rw [diag_apply, ite_eq_left rfl, hout i hi]
  · intro i _ j h; rw [diag_apply, ite_eq_right h]

end PadDiag

/-- Data of a slice of width space. -/
@[ext] structure Slice (ι κ R : Type*) [Ring R] [StarRing R] where
  e : ι ↪ κ
  w : Herm ι R → Herm κ R
  add (A B) : w (A + B) = w A + B.pad e

namespace Slice
variable [Ring R] [StarRing R]

lemma w_injective (s : Slice ι κ R) : Function.Injective s.w := by
  intro A B h
  rw [← zero_add A, ← zero_add B, s.add, s.add] at h
  exact pad_injective _ (add_left_cancel h)

lemma sub (s : Slice ι κ R) (A B) :
    s.w (A - B) = s.w A - B.pad s.e := by
  rw [sub_eq_add_neg, s.add, pad_neg, sub_eq_add_neg]

@[simps e w] def refl (ι : Type*) (R : Type*) [Ring R] [StarRing R] : Slice ι ι R where
  e := .refl _
  w A := A
  add A B := by rw [pad_refl]

@[simps e w] def trans (s : Slice ι κ R) (t : Slice κ σ R) : Slice ι σ R where
  e := s.e.trans t.e
  w A := t.w (s.w A)
  add A B := by rw [s.add, t.add, pad_pad]

@[simps e w] def reindex (e : ι ≃ κ) : Slice ι κ R where
  e := e.toEmbedding
  w A := A.reindex e
  add A B := by rw [pad_equiv]; rfl

@[simps e w] def padDiag [TrivialStar R] (e : ι ↪ κ) (d : κ → R) : Slice ι κ R where
  e := e
  w A := A.padDiag e d
  add A B := A.padDiag_add _ _ B

end Slice

section Compose
variable [Ring R] [StarRing R] [TrivialStar R]

lemma padDiag_padDiag (A : Herm ι R) (e : ι ↪ κ) (f : κ ↪ σ)
    {d : κ → R} {d' d'' : σ → R}
    (hi : ∀ i ∉ Set.range e, d i = d'' (f i)) (ho : ∀ i ∉ Set.range f, d' i = d'' i) :
    (A.padDiag e d).padDiag f d' = A.padDiag (e.trans f) d'' := by
  have aux (i) (h : f i ∉ Set.range (e.trans f)) : i ∉ Set.range e := by
    rintro ⟨j, rfl⟩; exact h ⟨j, rfl⟩
  apply eq_padDiag
  · intro i j; simp
  · intro i h
    by_cases hf : i ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hf
      rw [padDiag_in, padDiag_out _ _ _ (aux i h), hi i (aux i h)]
    · rw [padDiag_out _ _ _ hf, ho i hf]
  · intro i h j ne
    by_cases hf : i ∈ Set.range f
    · by_cases hg : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hf
        obtain ⟨j, rfl⟩ := hg
        rw [padDiag_in, padDiag_off _ _ _ (aux i h) (ne ∘ congrArg f)]
      · rw [symm, padDiag_off _ _ _ hg ne.symm]
    · rw [padDiag_off _ _ _ hf ne]

end Compose

end OAI.NumberTheory.BSD.Herm
