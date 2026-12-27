module

public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

noncomputable section

/-!
# Global rectangles

Many constructions start with a pole on each of a set of axes, equal
to a fixed reference pole away from a finite set. Here we define the
basic type `Box` for such data; also used for coordinatewise operations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Data on axes, equal to a reference value off a finite set. -/
structure Box (I : Type*) {P : Type*} (r : P) where
  pole : I → P
  finite : {i | pole i ≠ r}.Finite

namespace Box

variable {I J P P' : Type*} {r : P} {r' : P'}

instance : CoeFun (Box I r) (fun _ => I → P) := ⟨pole⟩

lemma pole_injective : Function.Injective (pole (I := I) (r := r)) :=
  fun x y h => by cases x; cases y; cases h; rfl

@[ext] lemma ext {D E : Box I r} (h : ∀ i, D i = E i) : D = E :=
  pole_injective (funext h)

@[simp] lemma mk_apply (f : I → P) (hf : {i | f i ≠ r}.Finite) (i : I) :
    mk f hf i = f i := rfl

/-- The live axes of a box. -/
def live (D : Box I r) : Set I := {i | D i ≠ r}

@[simp] lemma mem_live {D : Box I r} {i} : i ∈ D.live ↔ D i ≠ r := .rfl

lemma finite_live (D : Box I r) : D.live.Finite := D.finite

/-- The reference box. -/
def base : Box I r := ⟨fun _ => r, by simp⟩

instance : Inhabited (Box I r) := ⟨base⟩

@[simp] lemma base_apply (i : I) : (base : Box I r) i = r := rfl

@[simp] lemma live_base : (base : Box I r).live = ∅ := by simp [live]

/-- Zip two boxes coordinate by coordinate. -/
def zip {Q : Type*} {q : Q}
    (D : Box I r) (E : Box I r')
    (f : I → P → P' → Q) (h : ∀ i, f i r r' = q) : Box I q :=
  ⟨fun i => f i (D i) (E i), (D.finite.union E.finite).subset (by
    intro i hi
    by_cases hd : D i = r
    · right; exact fun he => hi (by rw [hd, he, h])
    · exact .inl hd)⟩

@[simp] lemma zip_apply {Q : Type*} {q : Q}
    (D : Box I r) (E : Box I r')
    (f : I → P → P' → Q) (h : ∀ i, f i r r' = q) (i) :
    D.zip E f h i = f i (D i) (E i) := rfl

instance [Preorder P] : Preorder (Box I r) := .lift pole
instance [PartialOrder P] : PartialOrder (Box I r) := .lift pole pole_injective

lemma le_def [Preorder P] {D E : Box I r} : D ≤ E ↔ ∀ i, D i ≤ E i := .rfl

instance [Lattice P] : Max (Box I r) :=
  ⟨fun D E => D.zip E (fun _ => (· ⊔ ·)) (by simp)⟩
instance [Lattice P] : Min (Box I r) :=
  ⟨fun D E => D.zip E (fun _ => (· ⊓ ·)) (by simp)⟩
instance [Lattice P] : Lattice (Box I r) :=
  pole_injective.lattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)
instance [DistribLattice P] : DistribLattice (Box I r) :=
  pole_injective.distribLattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma sup_apply [Lattice P] (D E : Box I r) (i) : (D ⊔ E) i = D i ⊔ E i := rfl
@[simp] lemma inf_apply [Lattice P] (D E : Box I r) (i) : (D ⊓ E) i = D i ⊓ E i := rfl

open Classical

/-- Glue: use `D` on `S`, `E` off `S`. -/
def paste (S : Set I) (D E : Box I r) : Box I r :=
  D.zip E (fun i x y => if i ∈ S then x else y) (by simp)

lemma paste_apply (S : Set I) (D E : Box I r) (i : I) [Decidable (i ∈ S)] :
    paste S D E i = if i ∈ S then D i else E i := by
  by_cases h : i ∈ S <;> simp [paste, h]

@[simp] lemma paste_mem {S : Set I} (D E : Box I r) {i} (h : i ∈ S) :
    paste S D E i = D i := (paste_apply ..).trans (_root_.ite_eq_left h)

@[simp] lemma paste_notMem {S : Set I} (D E : Box I r) {i} (h : i ∉ S) :
    paste S D E i = E i := (paste_apply ..).trans (_root_.ite_eq_right h)

/-- Change one coordinate. -/
def update (D : Box I r) (i : I) (p : P) : Box I r :=
  ⟨fun j => if j = i then p else D j, (D.finite.insert i).subset (by
    intro j hj
    by_cases h : j = i
    · exact .inl h
    · exact .inr (by simpa [h] using hj))⟩

lemma update_apply (D : Box I r) (i : I) (p : P) (j : I) [Decidable (j = i)] :
    D.update i p j = if j = i then p else D j := by
  by_cases h : j = i <;> simp [update, h]

@[simp] lemma update_self (D : Box I r) (i) (p) :
    D.update i p i = p := (update_apply ..).trans (_root_.ite_eq_left rfl)

@[simp] lemma update_of_ne (D : Box I r) {j i} (h : j ≠ i) (p) :
    D.update i p j = D j := (update_apply ..).trans (_root_.ite_eq_right h)

@[simp] lemma update_eq_self (D : Box I r) (i) : D.update i (D i) = D := by
  ext j; by_cases h : j = i <;> simp [h]

@[simp] lemma update_idem (D : Box I r) (i) (p q) : (D.update i p).update i q = D.update i q := by
  ext j; by_cases h : j = i <;> simp [h]

lemma update_comm (D : Box I r) {i j} (h : i ≠ j) (p q) :
    (D.update i p).update j q = (D.update j q).update i p := by
  ext k
  by_cases hik : k = i
  · simp [hik, h]
  by_cases hjk : k = j
  · simp [hjk, h.symm]
  simp [hik, hjk]

section
variable [Preorder P] {D E : Box I r} {i : I} {p q : P}

lemma update_le_update (h : D ≤ E) (i : I) (hp : p ≤ q) :
    D.update i p ≤ E.update i q := by
  intro j; by_cases hij : j = i
  · simpa [hij]
  · simpa [hij] using h j

@[simp] lemma update_le_update_iff :
    D.update i p ≤ D.update i q ↔ p ≤ q :=
  ⟨fun h => by simpa using h i, update_le_update le_rfl i⟩

@[simp] lemma le_update_self : D ≤ D.update i p ↔ D i ≤ p := by
  rw [← update_le_update_iff (D := D) (i := i), update_eq_self]

@[simp] lemma update_le_self : D.update i p ≤ D ↔ p ≤ D i := by
  rw [← update_le_update_iff (D := D) (i := i), update_eq_self]
end

/-- A box supported on one axis. -/
def single (i : I) (p : P) : Box I r := update base i p

@[simp] lemma single_self (i : I) (p : P) : (single i p : Box I r) i = p := update_self ..

@[simp] lemma single_of_ne {j i : I} (h : j ≠ i) (p : P) : (single i p : Box I r) j = r :=
  update_of_ne base h _

@[simp] lemma single_ref (i : I) : (single i r : Box I r) = base := update_eq_self base _

/-- Reindex along an equivalence (pushforward). -/
def reindex (e : I ≃ J) (D : Box I r) : Box J r :=
  ⟨fun j => D (e.symm j), D.finite.preimage e.symm.injective.injOn⟩

@[simp] lemma reindex_apply (e : I ≃ J) (D : Box I r) (j) :
    reindex e D j = D (e.symm j) := rfl

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
