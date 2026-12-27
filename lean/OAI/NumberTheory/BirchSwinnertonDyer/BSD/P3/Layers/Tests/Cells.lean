module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Cochain
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Diagrams free on cells

`Cells P` exhibits the graded object of P as a sum of representables,
on some set of generators ("slots"). A cochain is equivalent to
a family of values at those slots.

There is a notion of ideal of the slot set: stable under differential support,
so that restricting a cochain to an ideal does not lose the ability to compute
its differential there.

Semifree: inductively attaching such cells (the differential goes into
the span of earlier slots). Finite cell complexes are automatically semifree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]
  {P Q : Chain J R} {X Y : Big.{u,v} J R}
  {i j n m : ℤ} {a b c : J}

variable {L : ℤ → J → Type u}

/-- A slot labelled by a key at a vertex and degree. -/
structure Slot (L : ℤ → J → Type u) where
  i : ℤ
  a : J
  key : L i a

/-- A slot together with an arrow to the specified vertex. -/
structure Occ (L : ℤ → J → Type u) (i : ℤ) (b : J) where
  a : J
  key : L i a
  e : a ⟶ b

abbrev Occ.slot (p : Occ L i b) : Slot L := ⟨i, p.a, p.key⟩
abbrev Occ.to (p : Occ L i b) (e : b ⟶ c) : Occ L i c := ⟨p.a, p.key, p.e ≫ e⟩

structure Cells (P : Chain J R) where
  L : ℤ → J → Type u
  basis : ∀ i a, Module.Basis (Occ L i a) R (T P i a)
  arr_basis : ∀ {i a b} (p : Occ L i a) (e : a ⟶ b),
    arr P i e (basis i a p) = basis i b (p.to e)

namespace Cells

variable (B : Cells P)

abbrev Slots : Type u := Slot B.L

def gen (s : B.Slots) : T P s.i s.a :=
  B.basis s.i s.a ⟨s.a, s.key, 𝟙 _⟩

lemma basis_eq (p : Occ B.L i a) : B.basis i a p = arr P i p.e (B.gen p.slot) := by
  simp [gen, B.arr_basis, Occ.slot, Occ.to]

def supp (x : T P i a) : Set B.Slots :=
  Occ.slot '' (((B.basis i a).repr x).support : Set (Occ _ i a))

lemma finite_supp (x : T P i a) : (B.supp x).Finite :=
  (Finset.finite_toSet _).image _

lemma degree {x : T P i a} {s : B.Slots} (h : s ∈ B.supp x) : s.i = i := by
  obtain ⟨p, -, rfl⟩ := h; rfl

def span (I : Set B.Slots) (i : ℤ) (a : J) : Submodule R (T P i a) :=
  Submodule.span R (B.basis i a '' (Occ.slot ⁻¹' I))

variable {I : Set B.Slots}

lemma mem_span {x : T P i a} : x ∈ B.span I i a ↔ B.supp x ⊆ I :=
  (B.basis i a).mem_span_image.trans Set.image_subset_iff.symm

lemma basis_mem (p : Occ B.L i a) (hp : p.slot ∈ I) : B.basis i a p ∈ B.span I i a :=
  Submodule.subset_span ⟨p, hp, rfl⟩

lemma gen_mem (s : B.Slots) (hs : s ∈ I) : B.gen s ∈ B.span I s.i s.a :=
  B.basis_mem _ hs

@[elab_as_elim] lemma onSpan {p : T P i a → Prop} (x : T P i a) (hx : x ∈ B.span I i a)
    (basis : ∀ q : Occ B.L i a, q.slot ∈ I → p (B.basis i a q))
    (zero : p 0)
    (add : ∀ u v, p u → p v → p (u+v))
    (smul : ∀ (r : R) u, p u → p (r • u)) : p x :=
  Submodule.span_induction (p := fun z _ => p z) (by rintro _ ⟨q,h,rfl⟩; exact basis q h) zero
    (fun u v _ _ => add u v) (fun r u _ => smul r u) hx

lemma arr_mem (e : a ⟶ b) {x : T P i a} (hx : x ∈ B.span I i a) :
    arr P i e x ∈ B.span I i b := by
  refine B.onSpan x hx ?_ (by rw [map_zero]; exact zero_mem _) ?_ ?_
  · intro p hp; rw [B.arr_basis]; exact B.basis_mem _ hp
  · intro _ _ h k; rw [map_add]; exact add_mem h k
  · intro _ _ h; rw [map_smul]; exact Submodule.smul_mem _ _ h

/-! Describing cochains by their values. -/

def ev (s : B.Slots) : C P X n →ₗ[R] T X (s.i+n) s.a where
  toFun f := f.v s.i _ rfl (B.gen s)
  map_smul' _ _ := rfl
  map_add' _ _ := rfl

lemma agree_v {f g : C P X n} (h : ∀ s ∈ I, B.ev s f = B.ev s g)
    {x : T P i a} (hx : B.supp x ⊆ I) (hj : i+n=j) : f.v i j hj x = g.v i j hj x := by
  subst j
  refine B.onSpan x (B.mem_span.mpr hx) ?_ (by rw [map_zero, map_zero]) ?_ ?_
  · intro p hp
    rw [B.basis_eq, f.nat, g.nat]
    exact congrArg (arr X _ p.e) (h p.slot hp)
  · intro _ _ k l; rw [map_add, map_add, k, l]
  · intro _ _ k; rw [map_smul, map_smul, k]

lemma ext {f g : C P X n} (h : ∀ s, B.ev s f = B.ev s g) : f = g := by
  ext i j hj a x
  exact B.agree_v (fun s _ => h s) (Set.subset_univ _) hj

section
variable (y : ∀ s : B.Slots, T X (s.i+n) s.a)

def row (i j : ℤ) (hj : i+n=j) (a : J) : T P i a →ₗ[R] T X j a := by
  subst j
  exact (B.basis i a).constr R (fun p => arr X _ p.e (y p.slot))

lemma row_basis (p : Occ B.L i a) :
    B.row y i _ rfl a (B.basis i a p) = arr X _ p.e (y p.slot) :=
  Module.Basis.constr_basis _ _ _ _

def assign : C P X n :=
  C.mk (B.row y) (by
    intro i j hj a b e x
    subst j
    suffices (B.row y i _ rfl b).comp (arr P i e) =
        (arr X _ e).comp (B.row y i _ rfl a) from DFunLike.congr_fun this x
    refine (B.basis i a).ext fun p => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, B.arr_basis, row_basis, row_basis]
    exact arr_comp p.e e _)

@[simp] lemma ev_assign (s : B.Slots) : B.ev s (B.assign y) = y s :=
  (B.row_basis y ⟨_, _, 𝟙 _⟩).trans (arr_id _)

end

/-! Cochains on a set of slots.

We will speak of a cochain on I, and of agreeing, vanishing etc. there;
outside I its values are immaterial.
-/

def N (I : Set B.Slots) : Submodule R (C P X n) where
  carrier := {f | ∀ s ∈ I, B.ev s f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' h k s hs := by rw [map_add, h s hs, k s hs, add_zero]
  smul_mem' _ _ h s hs := by rw [map_smul, h s hs, smul_zero]

lemma N_anti {A : Set B.Slots} (h : A ⊆ I) :
    B.N (X := X) (n := n) I ≤ B.N A :=
  fun _ hf s hs => hf s (h hs)

lemma sub_N {f g : C P X n} :
    f-g ∈ B.N I ↔ ∀ s ∈ I, B.ev s f = B.ev s g := by
  change (∀ s ∈ I, B.ev s (f-g) = 0) ↔ _
  simp only [map_sub, sub_eq_zero]

/-- Slots used by the differential at s. -/
def lower (s : B.Slots) : Set B.Slots :=
  B.supp (δ P s.i (s.i+1) (B.gen s))

lemma ev_d (r : n+1=m) (s : B.Slots) {f : C P X n} (hf : f ∈ B.N (B.lower s)) :
    B.ev s (C.d m f) = δ X _ _ (B.ev s f) := by
  change (C.d m f).v _ _ rfl (B.gen s) = _
  have h : ∀ t ∈ B.lower s, B.ev t f = B.ev t 0 :=
    fun t ht => by rw [hf t ht, map_zero]
  rw [C.d_v r, B.agree_v h (Set.Subset.refl _), C.zero_v, smul_zero, sub_zero]; rfl

def Ideal (I : Set B.Slots) : Prop := ∀ s ∈ I, B.lower s ⊆ I

lemma d_N (hI : B.Ideal I) (m : ℤ) {f : C P X n} (hf : f ∈ B.N I) :
    C.d m f ∈ B.N I := by
  intro s hs
  by_cases r : n+1=m
  · rw [B.ev_d r s (B.N_anti (hI s hs) hf), hf s hs, map_zero]
  · rw [C.d_shape r, map_zero]

lemma ideal_empty : B.Ideal ∅ := fun _ h => h.elim

lemma ideal_inter {A : Set B.Slots} (h : B.Ideal I) (k : B.Ideal A) : B.Ideal (I ∩ A) :=
  fun s hs _ ht => ⟨h s hs.1 ht, k s hs.2 ht⟩

lemma ideal_union {A : Set B.Slots} (h : B.Ideal I) (k : B.Ideal A) : B.Ideal (I ∪ A) :=
  fun s hs _ ht => hs.imp (fun g => h s g ht) fun g => k s g ht

lemma ideal_insert {s : B.Slots} (h : B.Ideal I) (k : B.lower s ⊆ I) :
    B.Ideal (insert s I) := by
  rintro t (rfl|g) u hu
  · exact .inr (k hu)
  · exact .inr (h t g hu)

/-! Semifree complexes and rank filtration. -/

def Ranked (r : B.Slots → ℕ) : Prop :=
  ∀ s t, t ∈ B.lower s → r t < r s

def Semifree : Prop := ∃ r, B.Ranked r

def rank : B.Slots → ℕ := Classical.epsilon B.Ranked

lemma ranked (h : B.Semifree) : B.Ranked B.rank := Classical.epsilon_spec h

lemma semifree [Finite B.Slots] : B.Semifree := by
  obtain ⟨k,hk⟩ := (Set.finite_range (fun s : B.Slots => s.i)).bddAbove
  refine ⟨fun s => (k - s.i).toNat, fun s t ht => ?_⟩
  have : t.i = s.i+1 := B.degree ht
  have : t.i ≤ k := hk (Set.mem_range_self t)
  dsimp only
  omega

def low (k : ℕ) : Set B.Slots := {s | B.rank s < k}

lemma ideal_low (h : B.Semifree) (k : ℕ) : B.Ideal (B.low k) :=
  fun s hs t ht => lt_trans (B.ranked h s t ht) hs

lemma lower_low (h : B.Semifree) {k : ℕ} {s : B.Slots} (hs : B.rank s ≤ k) :
    B.lower s ⊆ B.low k :=
  fun t ht => lt_of_lt_of_le (B.ranked h s t ht) hs

lemma bound (h : I.Finite) : ∃ k, I ⊆ B.low k := by
  obtain ⟨k,hk⟩ := (h.image B.rank).bddAbove
  exact ⟨k+1, fun s hs => Nat.lt_succ_of_le (hk ⟨s,hs,rfl⟩)⟩

/-- Finite ideal. -/
structure Piece where
  slots : Set B.Slots
  ideal : B.Ideal slots
  fin : slots.Finite

instance : Nonempty B.Piece := ⟨⟨∅, B.ideal_empty, Set.finite_empty⟩⟩
instance : Preorder B.Piece := Preorder.lift Piece.slots

instance : IsDirectedOrder B.Piece where
  directed I J :=
    ⟨⟨_, B.ideal_union I.ideal J.ideal, I.fin.union J.fin⟩,
      Set.subset_union_left, Set.subset_union_right⟩

lemma sub_piece_of (hI : I.Finite) (h : ∀ s ∈ I, ∃ A : B.Piece, s ∈ A.slots) :
    ∃ A : B.Piece, I ⊆ A.slots := by
  choose! A hA using h
  obtain ⟨L, hL⟩ := (hI.image A).bddAbove
  exact ⟨L, fun s hs => hL ⟨s,hs,rfl⟩ (hA s hs)⟩

lemma mem_piece (h : B.Semifree) (s : B.Slots) : ∃ A : B.Piece, s ∈ A.slots := by
  induction s using (measure B.rank).wf.induction with
  | h s ih =>
    obtain ⟨A, hA⟩ := B.sub_piece_of (I := B.lower s) (B.finite_supp _)
      (fun t ht => ih t (B.ranked h s t ht))
    exact ⟨⟨_, B.ideal_insert A.ideal hA, A.fin.insert s⟩, Set.mem_insert _ _⟩

lemma sub_piece (h : B.Semifree) (hI : I.Finite) : ∃ A : B.Piece, I ⊆ A.slots :=
  B.sub_piece_of hI fun s _ => B.mem_piece h s

lemma limit (f : ℕ → C P X n) (hf : ∀ k, f (k+1) - f k ∈ B.N (B.low k)) :
    ∃ g, ∀ k, g - f k ∈ B.N (B.low k) := by
  refine ⟨B.assign (fun s => B.ev s (f (B.rank s + 1))), fun k => B.sub_N.mpr ?_⟩
  intro s hs
  rw [ev_assign]
  change B.rank s + 1 ≤ k at hs
  induction k, hs using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact ih.trans (B.sub_N.mp (hf k) s hk).symm

end Cells

/-- A finite complex built from representables (composition test). -/
structure Test (J : Type u) [Category.{0} J] (R : Type) [CommRing R] where
  obj : Chain J R
  cells : Cells obj
  finite : Finite cells.Slots

attribute [instance] Test.finite

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
