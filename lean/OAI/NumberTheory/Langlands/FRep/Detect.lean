module

public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Coeff
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Finite detection on tensor-generated characters

There are finitely many tensor-generated labels such that, for any element g
and coefficient automorphism σ fixing their character values at g, σ fixes
the corresponding values for every tensor-generated label.

Noetherian argument: order the roots of X pointwise, and consider functions
of g, σ. Each condition above cuts out a closed subset, using only functions
from the coefficient algebra, the ordered roots and their inverses, and the
images of these roots (and inverses) under σ. All these functions belong to
one finitely generated algebra.
-/

namespace OAI.NumberTheory.Langlands.FRep

open Extensions

variable {k G : Type} [Field k] [Group G]

private theorem mem_roots {X : FRep k G} {g : G} {x : k} :
    x ∈ X.roots g ↔ Module.End.HasEigenvalue (X.ρ g) x := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Polynomial.mem_roots (X.charpoly_monic g).ne_zero

open Module.End in
private theorem mem_roots_of_embeds {X Y : FRep k G} {g : G} {x : k}
    (h : X.Embeds Y) (hx : x ∈ X.roots g) : x ∈ Y.roots g := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨v, hv⟩ := (mem_roots.mp hx).exists_hasEigenvector
  have : HasEigenvector (Y.ρ g) x (i v) := by
    rw [hasEigenvector_iff, mem_eigenspace_iff, ← i.isIntertwining,
      hv.apply_eq_smul, map_smul]
    exact ⟨rfl, fun h => hv.2 (hi (h.trans (map_zero _).symm))⟩
  exact mem_roots.mpr (hasEigenvalue_of_hasEigenvector this)

open Set

private def Covered (R : Subring (G → k)) (Y : FRep k G) : Prop :=
  ∃ s : Set R, s.Finite ∧ ∀ g x, x ∈ Y.roots g →
    x ∈ (fun f : R => f.val g) '' s ∧ x⁻¹ ∈ (fun f : R => f.val g) '' s

variable [IsAlgClosed k]

private theorem covered {R : Subring (G → k)} {X Y : FRep k G}
    (hx : Covered R X) (h : X.TensorGenerated Y) : Covered R Y := by
  induction h with
  | self => exact hx
  | one =>
    refine ⟨{1}, finite_singleton _, ?_⟩
    simp
  | prod _ _ hy hz =>
    obtain ⟨s, hs, hy⟩ := hy
    obtain ⟨t, ht, hz⟩ := hz
    refine ⟨s ∪ t, hs.union ht, fun g x hx => ?_⟩
    rw [roots_prod, Multiset.mem_add] at hx
    rw [image_union]
    rcases hx with h | h
    · exact (hy g x h).imp Or.inl Or.inl
    · exact (hz g x h).imp Or.inr Or.inr
  | dual _ hy =>
    obtain ⟨s, hs, hy⟩ := hy
    refine ⟨s, hs, fun g x hx => ?_⟩
    rw [roots_dual, Multiset.mem_map] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    rw [inv_inv]
    exact (hy g x hx).symm
  | sub _ h hy =>
    obtain ⟨s, hs, hy⟩ := hy
    exact ⟨s, hs, fun g x hx => hy g x (mem_roots_of_embeds h hx)⟩
  | tensor _ _ hy hz =>
    obtain ⟨s, hs, hy⟩ := hy
    obtain ⟨t, ht, hz⟩ := hz
    refine ⟨image2 (· * ·) s t, hs.image2 _ ht, fun g x hx => ?_⟩
    rw [roots_tensor, Multiset.mem_tensor] at hx
    obtain ⟨x, hx, y, hy', rfl⟩ := hx
    rw [mul_inv]
    obtain ⟨⟨a, ha, e⟩, ⟨b, hb, e'⟩⟩ := hy g x hx
    obtain ⟨⟨c, hc, f⟩, ⟨d, hd, f'⟩⟩ := hz g y hy'
    exact ⟨⟨a * c, ⟨a, ha, c, hc, rfl⟩, congrArg₂ _ e f⟩,
      ⟨b * d, ⟨b, hb, d, hd, rfl⟩, congrArg₂ _ e' f'⟩⟩

private theorem order_aux {α : Type*} (m : Multiset α) {n : ℕ} (h : m.card = n) :
    ∃ f : Fin n → α, ↑(List.ofFn f) = m := by
  subst n
  induction m using Quotient.inductionOn with
  | _ l => exact ⟨l.get, congrArg _ (List.ofFn_get l)⟩

private theorem order_roots (X : FRep k G) (g : G) :
    ∃ f : Fin X.dim → k, (∀ x, x ∈ X.roots g ↔ ∃ i, f i = x) ∧ ∑ i, f i = X.char g := by
  obtain ⟨f, hf⟩ := order_aux _ (X.card_roots g)
  refine ⟨f, ?_, ?_⟩
  · simp [← hf]
  · simp [← X.sum_roots, ← hf, List.sum_ofFn]

private theorem cover_char {R : Subring (G → k)} {Y : FRep k G} (h : Covered R Y) :
    ∃ s : Set R, s.Finite ∧ ∀ g, ∃ f ∈ s, f.val g = Y.char g := by
  obtain ⟨s, hs, hc⟩ := h
  have : Finite s := hs
  refine ⟨range (fun z : Fin Y.dim → s => ∑ i, (z i).val), finite_range _, ?_⟩
  intro g
  obtain ⟨x, hx, hx'⟩ := order_roots Y g
  have hi i : ∃ f : s, f.val.val g = x i := by
    obtain ⟨f, fs, e⟩ := (hc g _ ((hx _).mpr ⟨i, rfl⟩)).1
    exact ⟨⟨f, fs⟩, e⟩
  choose z hz using hi
  refine ⟨_, ⟨z, rfl⟩, ?_⟩
  simpa [hz] using hx'

private theorem exists_cover (X : FRep k G) :
    ∃ s : Set (G → k), s.Finite ∧ Covered (Subring.closure s) X := by
  choose x hx _ using order_roots X
  let s := range (fun i g => x g i) ∪ range (fun i g => (x g i)⁻¹)
  have hs : s.Finite := (finite_range _).union (finite_range _)
  refine ⟨s, hs, Subtype.val ⁻¹' s, hs.preimage Subtype.val_injective.injOn, fun g y hy => ?_⟩
  obtain ⟨i, rfl⟩ := (hx g _).mp hy
  have h (f) (hf : f ∈ s) :
      f g ∈ (fun v : Subring.closure s => v.val g) '' (Subtype.val ⁻¹' s) :=
    ⟨⟨f, Subring.subset_closure hf⟩, hf, rfl⟩
  exact ⟨h (fun g => x g i) (.inl ⟨i, rfl⟩), h (fun g => (x g i)⁻¹) (.inr ⟨i, rfl⟩)⟩

omit [IsAlgClosed k] in
private theorem detect {W : Type} {ι : Type*} (A : Subalgebra k (W → k)) (hA : A.FG)
    (P : ι → W → Prop) (sep : ∀ i w, ¬ P i w →
      ∃ f ∈ A, f w ≠ 0 ∧ ∀ x, P i x → f x = 0) :
    ∃ s : Finset ι, ∀ w, (∀ i ∈ s, P i w) → ∀ i, P i w := by
  classical
  have := A.fg_iff_finiteType.mp hA
  have := Algebra.FiniteType.isNoetherianRing k A
  let I (s : Finset ι) : Ideal A := {
    carrier := {f | ∀ w, (∀ i ∈ s, P i w) → f.val w = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun hf hg w hw => ((congrArg₂ _ (hf w hw) (hg w hw)).trans (add_zero 0))
    smul_mem' := fun _ _ hf w hw => mul_eq_zero_of_right _ (hf w hw)
  }
  obtain ⟨s, hs⟩ := wellFounded_gt.min_mem (range I) (range_nonempty I)
  refine ⟨s, fun w hw i => ?_⟩
  by_contra hn
  apply wellFounded_gt.not_lt_min (range I) (mem_range_self (insert i s))
  rw [← hs]
  refine lt_of_le_not_ge (fun _ hf x hx => hf x (fun j hj => hx j (Finset.mem_insert_of_mem hj))) ?_
  intro h
  obtain ⟨f, hf, ne, hz⟩ := sep i w hn
  have : (⟨f, hf⟩ : A) ∈ I (insert i s) := fun x hx => hz x (hx i (Finset.mem_insert_self ..))
  exact ne (h this w hw)

/-- Finite detection on all character values of the tensor-generated representations. -/
public theorem exists_char_detectors (X : FRep k G) :
    ∃ s : Finset {Y // X.TensorGenerated Y}, ∀ g (σ : k →+* k),
      (∀ Y ∈ s, σ (Y.val.char g) = Y.val.char g) →
      ∀ Y, X.TensorGenerated Y → σ (Y.char g) = Y.char g := by
  classical
  let W := G × (k →+* k)
  let a : (G → k) →ₐ[k] (W → k) := AlgHom.pi (fun w => Pi.evalAlgHom _ _ w.1)
  let b : (G → k) →+* (W → k) := RingHom.pi (fun w => w.2.comp (Pi.evalRingHom _ w.1))
  obtain ⟨s, hs, hx⟩ := exists_cover X
  let A := X.coeffAlgebra.map a ⊔ Algebra.adjoin k (a '' s ∪ b '' s)
  have fg : A.FG := (X.coeffAlgebra_fg.map a).sup (Subalgebra.fg_def.mpr
    ⟨_, (hs.image a).union (hs.image b), rfl⟩)
  let P (Y : {Y // X.TensorGenerated Y}) (w : W) :=
    w.2 (Y.val.char w.1) = Y.val.char w.1
  have hi : Algebra.adjoin k (a '' s ∪ b '' s) ≤ A := le_sup_right
  have ha : Subring.closure s ≤ A.toSubring.comap a.toRingHom :=
    Subring.closure_le.mpr (fun x hx => hi (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)))
  have hb : Subring.closure s ≤ A.toSubring.comap b :=
    Subring.closure_le.mpr (fun x hx => hi (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  apply Exists.imp (fun t ht g σ h Y hy => ht (g, σ) h ⟨Y, hy⟩) (detect A fg P ?_)
  rintro ⟨Y, hy⟩ w hw
  have hc : a Y.char ∈ A :=
    (le_sup_left : X.coeffAlgebra.map a ≤ A)
      ⟨_, hy.coeffAlgebra_le Y.char_mem_coeffAlgebra, rfl⟩
  obtain ⟨t, ht, h⟩ := cover_char (covered hx hy)
  let := ht.fintype
  let f (z : t) :=
    (if z.val.val w.1 = Y.char w.1 then b z.val.val else a z.val.val) - a Y.char
  have hf z : f z ∈ A := sub_mem (by
    split
    · exact hb z.val.property
    · exact ha z.val.property) hc
  refine ⟨∏ z, f z, prod_mem (fun z _ => hf z), ?_, ?_⟩
  · rw [Finset.prod_apply, Finset.prod_ne_zero_iff]
    intro z _
    unfold f
    rw [Pi.sub_apply, sub_ne_zero]
    split
    · rename_i he
      change w.2 (z.val.val w.1) ≠ Y.char w.1
      rw [he]
      exact hw
    · assumption
  · intro x hP
    obtain ⟨z, hz, e⟩ := h x.1
    rw [Finset.prod_apply, Finset.prod_eq_zero (Finset.mem_univ (⟨z, hz⟩ : t))]
    unfold f
    rw [Pi.sub_apply, sub_eq_zero]
    split
    · change x.2 (z.val x.1) = Y.char x.1
      rw [e]
      exact hP
    · exact e

end OAI.NumberTheory.Langlands.FRep
