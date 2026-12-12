module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Passing from a spectral ring to a virtual spectral algebra

For the transfer argument, we'll obtain spectra initially on a ring. Their zero kernel
(the ideal of elements with empty last spectrum) need not be trivial. This file isolates
the quotient step. We'll apply it once, directly on a ring of suitable *sequences* of signals;
thus we don't have to form an explicit quotient at each ultraproduct index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L B : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/-- Common spectral structure in the compactness argument, both before and after passage to
the limit. -/
structure Spectra (π : R →+* k) (L : Type) (m : ℕ) (B : Type) [CommRing B] where
  label : (L → R) →+* B
  spec : ℕ → B → Set Momentum
  spec_bot (x : B) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : B} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : B} : spec i x ⊆ spec m x
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : B) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_scalar (i : ℕ) (c : R) (x : B) : spec i (label (fun _ => c) * x) ⊆ spec i x
  spec_kernel {f : L → R} (h : π ∘ f = 0) : spec m (label f) = ∅

namespace Spectra

variable [CommRing B] (s : Spectra π L m B)

lemma spec_zero (i : ℕ) : s.spec i 0 = ∅ := by
  apply subset_empty_iff.mp
  rw [← map_zero s.label]
  exact (s.spec_subset_last i).trans (s.spec_kernel (by ext; simp)).subset

lemma spec_neg (i : ℕ) (x : B) : s.spec i (-x) = s.spec i x := by
  have h (x : B) : s.spec i (-x) ⊆ s.spec i x := by
    have hy : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
    simpa only [hy, map_neg, map_one, neg_mul, one_mul] using s.spec_scalar i (-1) x
  exact (h x).antisymm (by simpa only [neg_neg] using h (-x))

lemma spec_sub (i : ℕ) (x y : B) : s.spec i (x - y) ⊆ s.spec i x ∪ s.spec i y := by
  simpa only [sub_eq_add_neg, s.spec_neg] using s.spec_add i x (-y)

lemma spec_sum {ι : Type} (i : ℕ) (t : Finset ι) (f : ι → B)
    {P : Momentum} (h : P ∈ s.spec i (∑ j ∈ t, f j)) : ∃ j ∈ t, P ∈ s.spec i (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [s.spec_zero] at h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases s.spec_add _ _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self .., h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

/-- Spectra in disjoint sets: summing cannot cause cancellation. -/
lemma subset_sum_of_disjoint {x y : B}
    (h : Disjoint (s.spec m x) (s.spec m y)) (j : ℕ) :
    s.spec j x ⊆ s.spec j (x + y) := by
  intro P hx
  have hs := s.spec_sub j (x + y) y
  rw [add_sub_cancel_right] at hs
  exact (hs hx).resolve_right fun hy =>
    Set.disjoint_left.mp h (s.spec_subset_last _ hx) (s.spec_subset_last _ hy)

/-- The product axiom of r:axioms (failure direction). -/
def Product : Prop :=
  ∀ (i : ℕ) (x y : B) (P : Momentum), P ∈ s.spec i (x * y) →
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)

/-- Components across a cut. We require an additive, scalar-closed relation giving a splitting
of each ring element; we will get actual linear operators after quotienting. -/
structure Split (u : Plane) (b : ℝ) where
  rel : B → B → Prop
  add {x y x' y' : B} : rel x y → rel x' y' → rel (x + x') (y + y')
  scalar (c : R) {x y : B} :
    rel x y → rel (s.label (fun _ => c) * x) (s.label (fun _ => c) * y)
  total (x : B) : ∃ y z, rel y z ∧ y + z = x
  fst (i : ℕ) {x y : B} : rel x y →
    s.spec i x ⊆ s.spec i (x + y) ∩ {P | P.coord u ≤ b}
  snd (i : ℕ) {x y : B} : rel x y →
    s.spec i y ⊆ s.spec i (x + y) ∩ {P | (b : EReal) ≤ P.coord u}

variable {s} {u : Plane} {b : ℝ}

lemma Split.sub (d : s.Split u b) {x y x' y' : B}
    (h : d.rel x y) (h' : d.rel x' y') : d.rel (x - x') (y - y') := by
  have he : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
  simpa only [sub_eq_add_neg, he, map_neg, map_one, neg_mul, one_mul]
    using! d.add h (d.scalar (-1) h')

def Split.reverse (d : s.Split (-u) (-b)) : s.Split u b where
  rel x y := d.rel y x
  add h h' := d.add h h'
  scalar c _ _ h := d.scalar c h
  total x := by
    obtain ⟨y, z, h, e⟩ := d.total x
    exact ⟨z, y, h, (add_comm z y).trans e⟩
  fst i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.snd i h
  snd i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.fst i h

/-! ### Passing to the quotient

The product rule ensures we have a null ideal. We then get a label map from
`L → k` on the quotient, endowing it with a `k`-algebra structure. Spectra descend
using the addition rule. Any splitting descends too: the total additive relation
becomes single-valued on the quotient because a null input has null components
(by the subset hypotheses); the relation thus supplies linear maps. For most of
the argument we just assume a ring surjection with the given kernel.
-/

def nullIdeal (h : s.Product) : Ideal B where
  carrier := {x | s.spec m x = ∅}
  add_mem' {a b} ha hb := by
    refine subset_empty_iff.mp ((s.spec_add m a b).trans ?_)
    change s.spec m a = ∅ at ha
    change s.spec m b = ∅ at hb
    rw [ha, hb, union_empty]
  zero_mem' := s.spec_zero _
  smul_mem' c x hx := by
    apply subset_empty_iff.mp
    intro P hP
    obtain ⟨_, _, _, _, _, _, hy, _⟩ := h m c x P hP
    exact ((show s.spec m x = ∅ from hx).subset (s.spec_subset_last _ hy)).elim

variable {Q : Type} [CommRing Q] {q : B →+* Q}
  (surj : Function.Surjective q) (kernel : ∀ x, q x = 0 ↔ s.spec m x = ∅)

include kernel in
private lemma quotient_label (hπ : Function.Surjective π) :
    ∃ φ : (L → k) →+* Q, ∀ f, φ (π ∘ f) = q (s.label f) := by
  let r : (L → R) →+* (L → k) := RingHom.pi fun i => π.comp (Pi.evalRingHom _ i)
  have hr : Function.Surjective r := by
    intro f
    choose g hg using fun i => hπ (f i)
    exact ⟨g, funext hg⟩
  have hk : RingHom.ker r ≤ RingHom.ker (q.comp s.label) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    exact (kernel _).mpr (s.spec_kernel hf)
  exact ⟨r.liftOfSurjective hr ⟨_, hk⟩, r.liftOfSurjective_comp_apply hr ⟨_, hk⟩⟩

include surj kernel

private lemma quotient_spec :
    ∃ F : ℕ → Q → Set Momentum, ∀ i x, F i (q x) = s.spec i x := by
  have sub i x y (h : q x = q y) : s.spec i x ⊆ s.spec i y := by
    have h0 := subset_empty_iff.mp ((s.spec_subset_last i).trans
      ((kernel (x - y)).mp (by simp [h])).subset)
    simpa only [h0, sub_add_cancel, empty_union] using s.spec_add i (x - y) y
  obtain ⟨r, hr⟩ := surj.hasRightInverse
  exact ⟨fun i x => s.spec i (r x), fun i x =>
    (sub i _ _ (hr _)).antisymm (sub i _ _ (hr _).symm)⟩

omit surj in
private lemma split_unique (d : s.Split u b) {x y x' y' : B}
    (a : d.rel x y) (a' : d.rel x' y') (h : q (x + y) = q (x' + y')) :
    q x = q x' ∧ q y = q y' := by
  have he : s.spec m ((x - x') + (y - y')) = ∅ :=
    (kernel _).mp (by rw [sub_add_sub_comm, map_sub, h, sub_self])
  have hr := d.sub a a'
  rw [← sub_eq_zero, ← map_sub, kernel, ← sub_eq_zero (a := q y), ← map_sub, kernel]
  exact ⟨subset_empty_iff.mp (fun _ hx => he.subset (d.fst _ hr hx).1),
    subset_empty_iff.mp (fun _ hx => he.subset (d.snd _ hr hx).1)⟩

private lemma quotient_split (hπ : Function.Surjective π) (d : s.Split u b)
    [Algebra k Q] (action : ∀ c x, q (s.label (fun _ => c) * x) = π c • q x)
    {F : ℕ → Q → Set Momentum} (spec : ∀ i x, F i (q x) = s.spec i x) :
    ∃ L R : Q →ₗ[k] Q,
      (∀ x, L x + R x = x) ∧
      (∀ i x, F i (L x) ⊆ F i x ∩ {P | P.coord u ≤ b}) ∧
      (∀ i x, F i (R x) ⊆ F i x ∩ {P | (b : EReal) ≤ P.coord u}) := by
  have aux (z : Q) : ∃ x y, d.rel x y ∧ q (x + y) = z := by
    obtain ⟨t, rfl⟩ := surj z
    obtain ⟨x, y, a, rfl⟩ := d.total t
    exact ⟨x, y, a, rfl⟩
  choose x y hxy hadd using aux
  have add z z' : q (x (z + z')) = q (x z) + q (x z') ∧ q (y (z + z')) = q (y z) + q (y z') := by
    rw [← map_add, ← map_add]
    apply split_unique kernel d (hxy _) (d.add (hxy z) (hxy z'))
    rw [hadd, add_add_add_comm, map_add, hadd, hadd]
  have smul (c : k) z : q (x (c • z)) = c • q (x z) ∧ q (y (c • z)) = c • q (y z) := by
    obtain ⟨a, rfl⟩ := hπ c
    rw [← action, ← action]
    apply split_unique kernel d (hxy _) (d.scalar a (hxy z))
    rw [hadd, ← mul_add, action, hadd]
  refine ⟨{ toFun := fun z => q (x z)
            map_add' := fun z z' => (add z z').1
            map_smul' := fun c z => (smul c z).1 },
          { toFun := fun z => q (y z)
            map_add' := fun z z' => (add z z').2
            map_smul' := fun c z => (smul c z).2 }, ?_, ?_, ?_⟩
  · exact fun z => (map_add q _ _).symm.trans (hadd z)
  · intro i z
    simpa only [← spec, hadd] using! d.fst i (hxy z)
  · intro i z
    simpa only [← spec, hadd] using! d.snd i (hxy z)

private lemma descent (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  obtain ⟨φ, hφ⟩ := quotient_label kernel hπ
  obtain ⟨F, hF⟩ := quotient_spec surj kernel
  let : Algebra k Q := (φ.comp (Pi.constRingHom L k)).toAlgebra
  let ψ : (L → k) →ₐ[k] Q := { φ with commutes' := fun _ => rfl }
  have action (c : R) (x : B) : q (s.label (fun _ => c) * x) = π c • q x := by
    rw [map_mul, ← hφ, Algebra.smul_def]
    rfl
  refine ⟨{ carrier := Q
            spec := F
            isClosed_spec := ?_
            spec_bot := ?_
            spec_mono := ?_
            spec_subset_last := ?_
            spec_last_eq_empty := ?_
            spec_one_subset := ?_
            spec_add := ?_
            spec_smul_subset := ?_
            product := ?_
            split := fun u b => quotient_split surj kernel hπ (split u b).some action hF },
          ψ, fun i f => (congrArg (F i) (hφ f)).trans (hF _ _)⟩
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    simpa only [hF] using closed i y
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, s.spec_bot]
  · intro i j h x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_mono h
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_subset_last _
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, kernel]
  · rw [← map_one q, hF]
    exact s.spec_one_subset
  · intro i x y
    obtain ⟨_, rfl⟩ := surj x
    obtain ⟨_, rfl⟩ := surj y
    rw [← map_add, hF, hF, hF]
    exact s.spec_add ..
  · intro i c x
    obtain ⟨_, rfl⟩ := hπ c
    obtain ⟨_, rfl⟩ := surj x
    rw [← action, hF, hF]
    exact s.spec_scalar ..
  · intro i x y P
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    simpa only [← map_mul, hF] using prod i a b P

omit surj kernel

/-- Descend to the quotient by the ideal of empty last spectrum. Label spectra pass through
the construction unchanged. -/
theorem descend (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, 0 ≤ b → Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  refine descent (q := Ideal.Quotient.mk (nullIdeal prod)) Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) hπ closed prod ?_
  intro u b
  rcases le_total 0 b with hb | hb
  · exact split u b hb
  · exact (split (-u) (-b) (neg_nonneg.mpr hb)).map Split.reverse

end Spectra

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
