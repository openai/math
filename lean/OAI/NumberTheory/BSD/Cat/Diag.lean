module

public import Mathlib.RingTheory.Idempotents

/-!
# Diagonal decompositions

`Diag e` says the (finite) family `e` is a complete system of orthogonal
idempotents. We use finsums, so that merely stating the hypothesis only
requires a family of endomorphisms, not a choice of Fintype. We provide
block extensionality lemmas useful to avoid lengthy double sum manipulations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

/-- A complete orthogonal decomposition of 1 in a semiring.
Intended for use with `[Finite ι]`. -/
structure Diag {R : Type*} [Semiring R] {ι : Type*} (e : ι → R) : Prop where
  idem : ∀ i, e i * e i = e i
  orth : Pairwise (e · * e · = 0)
  sum : ∑ᶠ i, e i = 1

namespace Diag

variable {R S : Type*} [Semiring R] [Semiring S] {ι : Type*} {e : ι → R}

lemma iff [Fintype ι] : Diag e ↔ CompleteOrthogonalIdempotents e := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · exact fun h => ⟨h.orth, by simpa [finsum_eq_sum_of_fintype] using h.sum⟩
  · rintro ⟨h, h'⟩
    exact ⟨(CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨h,h'⟩).idem, h,
      by rwa [finsum_eq_sum_of_fintype]⟩

lemma mul (h : Diag e) (i j : ι) [Decidable (i = j)] :
    e i * e j = if i = j then e i else 0 := by
  split
  · subst j; exact h.idem i
  · exact h.orth ‹_›


lemma commute (h : Diag e) (i j : ι) : Commute (e i) (e j) := by
  by_cases he : i = j
  · subst j; exact .refl _
  · exact (h.orth he).trans (h.orth (Ne.symm he)).symm

lemma sum_univ [Fintype ι] (h : Diag e) : ∑ i, e i = 1 := by
  simpa [finsum_eq_sum_of_fintype] using h.sum

section
variable [Finite ι]

lemma of_orth (h : Pairwise (e · * e · = 0)) (h' : ∑ᶠ i, e i = 1) : Diag e := by
  let := Fintype.ofFinite ι
  exact iff.mpr (CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨h, by simpa [finsum_eq_sum_of_fintype] using h'⟩)

lemma map (h : Diag e) (f : R →+* S) : Diag (fun i => f (e i)) := by
  let := Fintype.ofFinite ι
  exact iff.mpr ((iff.mp h).map f)

lemma reindex (h : Diag e) {κ : Type*} (f : κ ≃ ι) : Diag (fun i => e (f i)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofEquiv ι f.symm
  exact iff.mpr ((CompleteOrthogonalIdempotents.equiv f).mpr (iff.mp h))

lemma finsum_mul (h : Diag e) (a : R) : ∑ᶠ i, (e i * a) = a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, h.sum_univ, one_mul]


lemma mul_finsum (h : Diag e) (a : R) : ∑ᶠ i, (a * e i) = a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum, h.sum_univ, mul_one]

lemma ext_left (h : Diag e) {a b : R} (hab : ∀ i, e i * a = e i * b) : a = b := by
  rw [← h.finsum_mul a, ← h.finsum_mul b]; simp_rw [hab]

lemma ext_right (h : Diag e) {a b : R} (hab : ∀ i, a * e i = b * e i) : a = b := by
  rw [← h.mul_finsum a, ← h.mul_finsum b]; simp_rw [hab]

lemma mul_sum_right (h : Diag e) (a : ι → R) (i : ι) :
    (∑ᶠ j, (a j * e j)) * e i = a i * e i := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
  classical
  simp [mul_assoc, h.mul]

lemma mul_sum_left (h : Diag e) (a : ι → R) (i : ι) :
    e i * (∑ᶠ j, (e j * a j)) = e i * a i := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  classical
  simp [← mul_assoc, h.mul]


/-- Assemble a scalar action, choosing separate values in each block. -/
def scale (h : Diag e) (f : S →+* R) (c : ∀ x i, Commute (f x) (e i)) :
    (ι → S) →+* R where
  toFun a := ∑ᶠ i, (f (a i) * e i)
  map_one' := by
    apply h.ext_right
    intro i
    simp only [h.mul_sum_right, Pi.one_apply, map_one]
  map_mul' a b := by
    apply h.ext_right
    intro i
    rw [h.mul_sum_right, mul_assoc, h.mul_sum_right, (c (b i) i).eq,
        ← mul_assoc, h.mul_sum_right, mul_assoc, ← (c (b i) i).eq,
        ← mul_assoc, ← map_mul, Pi.mul_apply]
  map_zero' := by
    apply h.ext_right
    intro i
    simp only [h.mul_sum_right, Pi.zero_apply, map_zero]
  map_add' a b := by
    apply h.ext_right
    intro i
    rw [h.mul_sum_right, add_mul, h.mul_sum_right, h.mul_sum_right,
      Pi.add_apply, map_add, add_mul]

lemma scale_mul (h : Diag e) (f : S →+* R) (c : ∀ x i, Commute (f x) (e i)) (a : ι → S)
    (i : ι) : h.scale f c a * e i = f (a i) * e i :=
  h.mul_sum_right _ _


/-- Coarsening recognized on the individual blocks. -/
lemma of_refinement (h : Diag e) {κ : Type*} [Finite κ] {p : κ → R}
    (f : ι → κ) (hkeep : ∀ i, p (f i) * e i = e i)
    (hkill : ∀ i j, j ≠ f i → p j * e i = 0) :
    Diag p := by
  classical
  apply of_orth
  · intro j k hjk
    apply h.ext_right
    intro i
    rw [zero_mul, mul_assoc]
    rcases eq_or_ne k (f i) with hz | hz
    · subst k; rw [hkeep, hkill _ _ hjk]
    · rw [hkill _ _ hz, mul_zero]
  · apply h.ext_right
    intro i
    let := Fintype.ofFinite κ
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul, one_mul,
      Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _)
        (fun j _ hj => hkill i j hj), hkeep]

/-- Pass to pointwise semiring-valued functions, or the other way around. -/
lemma pi_iff {α : Type*} {R : α → Type*} [∀ i, Semiring (R i)]
    {e : ι → (i : α) → R i} :
    Diag e ↔ ∀ a : α, Diag (fun i => e i a) := by
  constructor
  · intro h a
    exact h.map (Pi.evalRingHom R a)
  · intro h
    apply of_orth
    · intro i j hij
      funext a
      exact (h a).orth hij
    · let := Fintype.ofFinite ι
      rw [finsum_eq_sum_of_fintype]
      funext a
      rw [Finset.sum_apply]
      exact (h a).sum_univ

end

end Diag
end OAI.NumberTheory.BSD
