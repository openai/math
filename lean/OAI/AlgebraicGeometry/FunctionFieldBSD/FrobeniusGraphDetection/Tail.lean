module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Tensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Split

/-!
# The total weight filtration

`Stage.tail` is the total weight filtration on the external product.
Box subspaces and this filtration are coordinate for tensor products of
split bases.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

variable (s : Stage k C q)

namespace Stage

/-- The total weight filtration. -/
def tail (n : ℕ) : Submodule k (U k C q ι) :=
  Submodule.span k {x | ∃ m : Pos q → ℕ, n ≤ ∑ i, m i ∧
    ∃ v, (∀ i, v i ∈ s.fil (m i)) ∧ word k v = x}

variable {n : ℕ}

lemma tail_mem (m : Pos q → ℕ) (hm : n ≤ ∑ i, m i) {v : Pos q → ι → C}
    (hv : ∀ i, v i ∈ s.fil (m i)) : word k v ∈ s.tail n :=
  Submodule.subset_span ⟨m, hm, v, hv, rfl⟩

lemma tail_le {R : Submodule k (U k C q ι)}
    (h : ∀ m : Pos q → ℕ, n ≤ ∑ i, m i →
      ∀ v, (∀ i, v i ∈ s.fil (m i)) → word k v ∈ R) :
    s.tail n ≤ R :=
  Submodule.span_le.mpr (by rintro _ ⟨m, hm, v, hv, rfl⟩; exact h m hm v hv)

lemma tail_send {N : Type} [AddCommGroup N] [Module k N]
    (f : U k C q ι →ₗ[k] N) {B : Submodule k N} {x} (hx : x ∈ s.tail n)
    (h : ∀ m : Pos q → ℕ, n ≤ ∑ i, m i →
      ∀ v, (∀ i, v i ∈ s.fil (m i)) → f (word k v) ∈ B) :
    f x ∈ B :=
  s.tail_le (R := B.comap f) h hx

lemma scale_weight {a : Pos q → C} (d : Pos q → ℕ)
    (ha : ∀ i, a i ∈ s.J^(d i)) {x : U k C q ι} (hx : x ∈ s.tail n) {n'}
    (h : n' ≤ (∑ i, d i) + n) :
    scale a x ∈ s.tail n' := by
  apply s.tail_send _ hx
  intro m hm v hv
  rw [scale_word]
  refine s.tail_mem (fun i => d i + m i) ?_ (fun i => s.mul_fil (ha i) (hv i))
  rw [Finset.sum_add_distrib]
  exact h.trans (Nat.add_le_add_left hm _)

lemma scale_tail (a : Pos q → C) {x : U k C q ι} (hx : x ∈ s.tail n) :
    scale a x ∈ s.tail n :=
  s.scale_weight (fun _ => 0) (by simp) hx (by simp)

end Stage

variable {s} (d : Pos q → Split s ι)

/-- Index for the product basis. -/
abbrev Letters := ∀ i, (d i).Idx

def wordBasis : Basis (Letters d) k (U k C q ι) :=
  Basis.piTensorProduct (fun i => (d i).b)

def total (a : Letters d) : ℕ := ∑ i, (d i).wt (a i)

lemma wordBasis_apply (a) :
    wordBasis d a = word k (fun i => (d i).b (a i)) :=
  Basis.piTensorProduct_apply _ _

lemma coord_word (a) (v) :
    (wordBasis d).coord a (word k v) =
      ∏ i, (d i).b.coord (a i) (v i) :=
  Basis.piTensorProduct_repr_tprod_apply _ _ _

lemma factor_ne {a v}
    (hne : (wordBasis d).coord a (word k v) ≠ 0) (i) :
    (d i).b.coord (a i) (v i) ≠ 0 := by
  rw [coord_word, Finset.prod_ne_zero_iff] at hne
  exact hne i (Finset.mem_univ i)

lemma coord_box {P : Pos q → Submodule k (ι → C)}
    (h : ∀ i, (d i).Splits (P i)) :
    Coord (wordBasis d) (box P) (fun a => ∀ i, (d i).b (a i) ∈ P i) where
  basis ha := by rw [wordBasis_apply]; exact box_mem ha
  supp := by
    intro x a hx hn i
    by_contra he
    apply hn
    suffices x ∈ LinearMap.ker ((wordBasis d).coord a) from this
    refine box_le ?_ hx
    intro v hv
    exact not_ne_iff.mp (fun hne => he ((h i).supp (hv i) (factor_ne d hne i)))

lemma coord_strip (i : Pos q) {P : Submodule k (ι → C)}
    (h : (d i).Splits P) :
    Coord (wordBasis d) (strip i P) (fun a => (d i).b (a i) ∈ P) := by
  apply (coord_box d _).congr
  · intro a
    refine ⟨fun hm => by simpa using hm i, ?_⟩
    intro hm j
    split
    · subst j; exact hm
    · trivial
  · intro j
    split
    · subst j; exact h
    · exact Coord.top

lemma coord_tail (n : ℕ) :
    Coord (wordBasis d) (s.tail n) (fun a => n ≤ total d a) where
  basis ha := by
    rw [wordBasis_apply]
    exact s.tail_mem _ ha (fun i => ((d i).fil _).basis le_rfl)
  supp := by
    intro x a hx hn
    by_contra he
    apply hn
    suffices x ∈ LinearMap.ker ((wordBasis d).coord a) from this
    refine s.tail_le ?_ hx
    intro m hm v hv
    exact not_ne_iff.mp fun hne => he (hm.trans (Finset.sum_le_sum fun i _ =>
      ((d i).fil _).supp (hv i) (factor_ne d hne i)))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
