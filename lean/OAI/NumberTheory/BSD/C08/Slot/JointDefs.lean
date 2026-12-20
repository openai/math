module

public import OAI.NumberTheory.BSD.C08.Slot.Defs

/-!
# Families of joint tensor slots: interface

In the rank-tensor `Slot` calculus, binary jointness `p.Apart q` is witnessed by a slot of
the tensor product. Such a witness is automatically unique. For larger
(possibly infinite) families, we track slots supported on subsets of a
given family. Informally (for a joint family), `Supported s U p` says that `p` factors through
the slots `s i` at some distinct indices in `U`. A family is `Joint` if we
can form pairs on disjoint supports.

`OAI.NumberTheory.BSD.C08.Slot.Pair`, `.Joint`, `.Nary` have successively more API,
culminating in the criterion that a finite family is joint iff it consists
of tensor factors (up to a final ambient slot).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open BSD.Cat
variable {C : Stage} [C.Tensor] {A X Y : C.Obj}

/-- Tensor-apartness of two slots, i.e. they are the left and right
components of a single slot. -/
def Apart (p : Slot X A) (q : Slot Y A) : Prop :=
  ∃ r : Slot (X ⊗ₒ Y) A, r.comp (left X Y) = p ∧ r.comp (right X Y) = q

/-- Combine two apart slots in the same ambient to get a joint slot there. -/
def pair (p : Slot X A) (q : Slot Y A) (h : p.Apart q) : Slot (X ⊗ₒ Y) A :=
  h.choose

@[simp] theorem pair_comp_left (p : Slot X A) (q : Slot Y A) (h : p.Apart q) :
    (p.pair q h).comp (left X Y) = p :=
  h.choose_spec.1

@[simp] theorem pair_comp_right (p : Slot X A) (q : Slot Y A) (h : p.Apart q) :
    (p.pair q h).comp (right X Y) = q :=
  h.choose_spec.2

section Joint
variable {ι : Type*} {Z : ι → C.Obj}

/-- Slots using the family `s` only on U. Generated from the identity
leaves and empty slot by pairing on disjoint supports and precomposition. -/
inductive Supported (s : ∀ i, Slot (Z i) A) :
    Set ι → {X : C.Obj} → Slot X A → Prop
  | leaf (i : ι) : Supported s {i} (s i)
  | unit : Supported s ∅ (Slot.unit A)
  | mono {U V : Set ι} {X} {p : Slot X A} (hp : Supported s U p) (h : U ⊆ V) :
      Supported s V p
  | pre {U : Set ι} {X Y} {p : Slot X A} (hp : Supported s U p) (g : Slot Y X) :
      Supported s U (p.comp g)
  | pair {U V : Set ι} {X Y} {p : Slot X A} {q : Slot Y A}
      (hp : Supported s U p) (hq : Supported s V q) (h : Disjoint U V) (a : p.Apart q) :
      Supported s (U ∪ V) (p.pair q a)

/-- A (possibly infinite) joint family of slots. Intuitively, every
finite subfamily is witnessed by a slot of the tensor product.
Criterion phrased for ease of combining supported slots:
slots with disjoint support are apart. -/
def Joint (s : ∀ i, Slot (Z i) A) : Prop :=
  ∀ ⦃U V : Set ι⦄ ⦃X Y⦄ ⦃p : Slot X A⦄ ⦃q : Slot Y A⦄,
    Supported s U p → Supported s V q → Disjoint U V → p.Apart q

variable {s : ∀ i, Slot (Z i) A}

theorem supported_singleton (s : ∀ i, Slot (Z i) A) (i : ι) :
    Supported s {i} (s i) := by constructor

theorem Supported.of_mem {U : Set ι} {i : ι} (h : i ∈ U) : Supported s U (s i) :=
  (supported_singleton s i).mono (Set.singleton_subset_iff.mpr h)

theorem Joint.apart (hs : Joint s) {i j : ι} (h : i ≠ j) : (s i).Apart (s j) :=
  hs (supported_singleton s i) (supported_singleton s j) (by simpa using h)

abbrev Joint.pair (hs : Joint s) (i j : ι) (h : i ≠ j) :=
  (s i).pair (s j) (hs.apart h)

theorem Joint.supported_pair (hs : Joint s) (i j : ι) (h : i ≠ j) :
    Supported s {i, j} (hs.pair i j h) :=
  ((supported_singleton s i).pair (supported_singleton s j)
    (by simpa using h) (hs.apart h)).mono (by rw [Set.singleton_union])

end Joint

section Nary
variable {n : ℕ} {ι : Type*} [Finite ι]

def singleFold : {n : ℕ} → (X : Fin n → C.Obj) → (i : Fin n) →
    Slot (X i) (Obj.fold X)
  | 0, _, i => i.elim0
  | _+1, X, i => Fin.cases (left _ _)
      (fun j => (right _ _).comp (singleFold (fun k => X k.succ) j)) i

def singlePack (X : Fin n → C.Obj) (i : Fin n) : Slot (X i) (Obj.pack X) :=
  (iso (Obj.packFoldIso X)).comp (singleFold X i)

/-- Slot of a single factor in a finite tensor product. -/
def single (X : ι → C.Obj) : (i : ι) → Slot (X i) (Obj.tensor X) :=
  Equiv.piCongrLeft (fun i => Slot (X i) (Obj.tensor X)) (enumFin ι)
    (singlePack fun i => X (enumFin ι i))

theorem single_enum (X : ι → C.Obj) (i) :
    single X (enumFin ι i) = singlePack (fun j => X (enumFin ι j)) i :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

def fold : {n : ℕ} → {X Y : Fin n → C.Obj} → (∀ i, Slot (X i) (Y i)) →
    Slot (Obj.fold X) (Obj.fold Y)
  | 0, _, _, _ => Slot.id _
  | _+1, _, _, p => (p 0).tens (fold fun i => p i.succ)

def pack {X Y : Fin n → C.Obj} (p : ∀ i, Slot (X i) (Y i)) :
    Slot (Obj.pack X) (Obj.pack Y) :=
  (iso (Obj.packFoldIso Y)).comp ((fold p).comp (iso (Obj.packFoldIso X).symm))

/-- Tensor product of a family of slots. -/
def tensor {X Y : ι → C.Obj} (p : ∀ i, Slot (X i) (Y i)) :
    Slot (Obj.tensor X) (Obj.tensor Y) :=
  pack fun i => p (enumFin ι i)

end Nary
end OAI.NumberTheory.ShaFiniteness.Stage.Slot
