module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Coordinate subspaces

Basic API for subspaces supported on a subset of a basis.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
open Module

variable {k M ι : Type} [Field k] [AddCommGroup M] [Module k M]
variable {b : Basis ι k M} {P Q : Submodule k M}

lemma coord_basis (b : Basis ι k M) [DecidableEq ι] (i j : ι) :
    b.coord i (b j) = if j = i then 1 else 0 :=
  b.repr_self_apply j i

lemma sum_coord [Fintype ι] (b : Basis ι k M) (x : M) : ∑ i, b.coord i x • b i = x := b.sum_repr x

lemma mem_span_iff {x : M} {s : Set ι} :
    x ∈ Submodule.span k (b '' s) ↔ ∀ i, b.coord i x ≠ 0 → i ∈ s := by
  rw [b.mem_span_image]
  simp [Set.subset_def, Basis.coord_apply]

/-- `P` is a coordinate subspace for `b`, supported on the basis indices
satisfying `p`. -/
structure Coord (b : Basis ι k M) (P : Submodule k M) (p : ι → Prop) : Prop where
  basis : ∀ {i}, p i → b i ∈ P
  supp : ∀ {x i}, x ∈ P → b.coord i x ≠ 0 → p i

namespace Coord

variable {p r : ι → Prop}

lemma basis_iff (h : Coord b P p) {i} : b i ∈ P ↔ p i := by
  classical
  exact ⟨fun h' => h.supp h' (by simp), h.basis⟩

lemma eq_span (h : Coord b P p) : P = Submodule.span k (b '' {i | p i}) :=
  le_antisymm (fun _ hx => mem_span_iff.mpr fun _ => h.supp hx)
    (Submodule.span_le.mpr (Set.forall_mem_image.mpr fun _ hi => h.basis hi))

lemma mem (h : Coord b P p) {x} : x ∈ P ↔ ∀ i, b.coord i x ≠ 0 → p i := by
  rw [h.eq_span]
  exact mem_span_iff

lemma zero (h : Coord b P p) {x i} (hx : x ∈ P) (hi : ¬p i) : b.coord i x = 0 :=
  not_ne_iff.mp fun he => hi (h.supp hx he)

lemma le (h : Coord b P p) (h' : Coord b Q r) (hle : ∀ i, p i → r i) : P ≤ Q :=
  fun _ hx => h'.mem.mpr fun i hi => hle i (h.supp hx hi)

lemma top : Coord b ⊤ (fun _ => True) := ⟨fun _ => trivial, fun _ _ => trivial⟩

lemma bot : Coord b ⊥ (fun _ => False) where
  basis h := h.elim
  supp hx he := he (by simp only [Submodule.mem_bot] at hx; rw [hx, map_zero])

lemma congr (h : Coord b P p) (he : ∀ i, p i ↔ r i) : Coord b P r :=
  (funext fun i => propext (he i) : p = r) ▸ h

lemma inf (h : Coord b P p) (h' : Coord b Q r) :
    Coord b (P ⊓ Q) (fun i => p i ∧ r i) where
  basis hi := ⟨h.basis hi.1, h'.basis hi.2⟩
  supp hx he := ⟨h.supp hx.1 he, h'.supp hx.2 he⟩

lemma sup (h : Coord b P p) (h' : Coord b Q r) :
    Coord b (P ⊔ Q) (fun i => p i ∨ r i) where
  basis hi := hi.elim (fun a => Submodule.mem_sup_left (h.basis a))
    (fun a => Submodule.mem_sup_right (h'.basis a))
  supp := by
    rintro x i hx he
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    by_contra! hf
    exact he (by rw [map_add, h.zero hy hf.1, h'.zero hz hf.2, add_zero])

lemma finrank_eq_card (h : Coord b P p) :
    finrank k P = Nat.card {i // p i} := by
  rw [h.eq_span, Set.image_eq_range]
  exact finrank_eq_nat_card_basis
    (Basis.span (b.linearIndependent.comp _ Subtype.val_injective))

lemma card_outside [Finite ι] (h : Coord b P p) :
    Nat.card {i // ¬p i} + finrank k P = finrank k M := by
  classical
  let := Fintype.ofFinite ι
  rw [h.finrank_eq_card, finrank_eq_nat_card_basis b]
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]

end Coord

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
