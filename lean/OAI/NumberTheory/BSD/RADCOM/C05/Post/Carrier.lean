module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Face
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Kinds
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Shape

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open Sheet
open scoped Classical

/-- A lane. -/
@[ext] structure Lane (C : Sheet) where
  coeff : C.Ob
  face : Face
  offset : HMat ℕ

/-- A carrier. -/
structure Carrier (C : Sheet) where
  idx : Type
  [fintype : Fintype idx]
  lane : idx → Lane C
  shape : C.StackShape idx

attribute [instance] Carrier.fintype

variable {C : Sheet}

namespace Lane

structure Support (l : Lane C) (k : Kinds) (s : Finset ℕ) : Prop where
  face : (k.dom s true).IsFace l.face
  offset : k.Valid s true l.offset

def freeze (l : Lane C) (F : Face) (H : HMat ℕ) : Lane C :=
  ⟨l.coeff, l.face ∪ F, l.offset + H⟩

def shift (l : Lane C) (H : HMat ℕ) : Lane C :=
  ⟨l.coeff, l.face, l.offset + H⟩


variable (l : Lane C) (F G : Face) (H K : HMat ℕ)

@[simp] theorem freeze_coeff : (l.freeze F H).coeff = l.coeff := rfl
@[simp] theorem freeze_face : (l.freeze F H).face = l.face ∪ F := rfl
@[simp] theorem freeze_offset : (l.freeze F H).offset = l.offset + H := rfl
@[simp] theorem shift_coeff : (l.shift H).coeff = l.coeff := rfl
@[simp] theorem shift_face : (l.shift H).face = l.face := rfl
@[simp] theorem shift_offset : (l.shift H).offset = l.offset + H := rfl

@[simp] theorem freeze_empty : l.freeze ∅ H = l.shift H := by simp [freeze, shift]

@[simp] theorem shift_zero : l.shift 0 = l := by simp [shift]

theorem freeze_freeze :
    (l.freeze F H).freeze G K = l.freeze (F ∪ G) (H + K) := by
  simp [freeze, Finset.union_assoc, add_assoc]

theorem shift_shift : (l.shift H).shift K = l.shift (H + K) := by
  simp [shift, add_assoc]

/-- One-lane carrier. -/
def single : Carrier C where
  idx := Unit
  lane _ := l
  shape := .single

end Lane

namespace Carrier

variable {ι : Type} [Fintype ι]

/-- Family of lanes, stacked canonically. -/
def family (f : ι → Lane C) : Carrier C where
  idx := ι
  lane := f
  shape := .canon

def zero : Carrier C where
  idx := Empty
  lane := Empty.elim
  shape := .zero

instance : Zero (Carrier C) := ⟨zero⟩

def plus (c d : Carrier C) : Carrier C where
  idx := c.idx ⊕ d.idx
  lane := Sum.elim c.lane d.lane
  shape := c.shape.plus d.shape


instance : HasPlus (Carrier C) := ⟨plus⟩

def relane (c : Carrier C) (f : Lane C → Lane C) : Carrier C :=
  { c with lane := fun i => f (c.lane i) }

def freeze (c : Carrier C) (F : Face) (H : HMat ℕ) :=
  c.relane (fun l => l.freeze F H)

def shift (c : Carrier C) (H : HMat ℕ) :=
  c.relane (fun l => l.shift H)

def Support (c : Carrier C) (k : Kinds) (s : Finset ℕ) : Prop :=
  ∀ i, (c.lane i).Support k s

variable (c d : Carrier C) (l : Lane C) (f : ι → Lane C)
variable (F G : Face) (H K : HMat ℕ) (k : Kinds) (s : Finset ℕ)

@[simp] theorem lane_single : l.single.lane = fun _ => l := rfl
@[simp] theorem lane_family : (family f).lane = f := rfl
@[simp] theorem lane_plus : (c ⊞ d).lane = Sum.elim c.lane d.lane := rfl
@[simp] theorem lane_freeze : (c.freeze F H).lane = fun i => (c.lane i).freeze F H := rfl
@[simp] theorem lane_shift : (c.shift H).lane = fun i => (c.lane i).shift H := rfl

@[simp] theorem support_zero : (0 : Carrier C).Support k s :=
  fun i => Empty.elim i

@[simp] theorem support_single : l.single.Support k s ↔ l.Support k s :=
  ⟨(· ()), fun h _ => h⟩

@[simp] theorem support_family :
    (family f).Support k s ↔ ∀ i, (f i).Support k s := Iff.rfl


@[simp] theorem support_plus :
    (c ⊞ d).Support k s ↔ c.Support k s ∧ d.Support k s :=
  Sum.forall

theorem relane_relane (g h : Lane C → Lane C) :
    (c.relane g).relane h = c.relane (fun x => h (g x)) := rfl

theorem relane_id : c.relane (fun x => x) = c := rfl

theorem plus_relane (g : Lane C → Lane C) :
    (c ⊞ d).relane g = c.relane g ⊞ d.relane g := by
  change (plus c d).relane g = plus _ _
  unfold relane plus
  congr 1
  funext i
  cases i <;> rfl

@[simp] theorem freeze_empty : c.freeze ∅ H = c.shift H := by simp [freeze, shift]

@[simp] theorem shift_zero : c.shift 0 = c := by simp [shift, relane_id]

theorem freeze_freeze :
    (c.freeze F H).freeze G K = c.freeze (F ∪ G) (H + K) := by
  simp [freeze, relane_relane, Lane.freeze_freeze]

theorem shift_shift : (c.shift H).shift K = c.shift (H + K) := by
  simp [shift, relane_relane, Lane.shift_shift]

theorem plus_freeze :
    (c ⊞ d).freeze F H = c.freeze F H ⊞ d.freeze F H :=
  plus_relane ..

theorem plus_shift : (c ⊞ d).shift H = c.shift H ⊞ d.shift H :=
  plus_relane ..

theorem single_freeze : l.single.freeze F H = (l.freeze F H).single := rfl

theorem single_shift : l.single.shift H = (l.shift H).single := rfl

end Carrier


/-- Family of values indexed by axes, face, width. -/
abbrev Ev (α : Type*) := Finset ℕ → Face → HMat ℕ → α

namespace Ev

variable {α : Type*}

def freeze (u : Ev α) (F : Face) (H : HMat ℕ) : Ev α :=
  fun s G A => u s (F ∪ G) (H + A)

def shift (u : Ev α) (H : HMat ℕ) : Ev α :=
  fun s G A => u s G (H + A)

variable (u : Ev α) (F G : Face) (H K : HMat ℕ) (s : Finset ℕ) (A : HMat ℕ)

@[simp] theorem freeze_apply :
    u.freeze F H s G A = u s (F ∪ G) (H + A) := rfl

@[simp] theorem shift_apply :
    u.shift H s G A = u s G (H + A) := rfl

@[simp] theorem freeze_empty : u.freeze ∅ H = u.shift H := by funext _ _ _; simp

@[simp] theorem shift_zero : u.shift 0 = u := by funext _ _ _; simp

theorem freeze_freeze :
    (u.freeze F H).freeze G K = u.freeze (F ∪ G) (H + K) := by
  funext _ _ _; simp [Finset.union_assoc, add_assoc]

theorem shift_shift : (u.shift H).shift K = u.shift (H + K) := by
  funext _ _ _; simp [add_assoc]

end Ev

end OAI.NumberTheory.BSD.RADCOM.C05.Post
