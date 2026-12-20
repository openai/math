module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Carrier
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.World
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Split

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor]

namespace World

variable (W : World T C)

/-- Compatible maps. -/
structure Hom (r : Scope) (P Q : PadGrid T C) (f : Post.Ev C.Arr) : Prop where
  hom {t} : r.axes t → (P.grid t).Hom (W.domain r t) (Q.grid t) (f t)
  mul {t u F G A B} :
    W.On r t F A → W.At u G B → Disjoint t u →
    f (t ∪ u) (F ∪ G) (A + B) ⊚ P.mul t u F G A B =
      Q.mul t u F G A B ⊚ f t F A * (W.X u G B).id

variable {ι : Type*} [Finite ι] (s : C.StackShape ι) (P : ι → PadGrid T C)

/-- Block diagonal with tensor on source. Definition inlined to avoid
importing stack-tensor proofs in raw syntax. -/
@[irreducible] def diagSource (S₁ S₂ : C.Stack ι) (X : C.Ob) (f : ι → C.Arr) : C.Arr :=
  (S₁.total * X).sumAll S₂.total (fun i => S₂.inc i ⊚ f i ⊚ S₁.pr i * X.id)

/-- Stack of padded grids over a world. -/
def stack : PadGrid T C where
  grid t := Grid.stack s fun i => (P i).grid t
  mul t u F G A B := diagSource
    (Grid.stackAt s (fun i => (P i).grid t) F A)
    (Grid.stackAt s (fun i => (P i).grid (t ∪ u)) (F ∪ G) (A + B))
    (W.X u G B) (fun i => (P i).mul t u F G A B)

end World

namespace Post

namespace Lane

variable (l : Lane C) (W : World T C)

/-- Grid of a lane: freeze on left and tensor coefficient on left. -/
def pad : PadGrid T C :=
  (W.toPadGrid.freeze l.face l.offset).tensorLeft l.coeff

abbrev grid := (l.pad W).grid
abbrev mul := (l.pad W).mul

/-- Object at an evaluation. -/
def X : Ev C.Ob :=
  fun s F A => l.coeff * W.X s (l.face ∪ F) (l.offset + A)

theorem grid_X (s F A) : (l.grid W s).X F A = l.X W s F A := rfl

theorem X_eq (s F A) :
    l.X W s F A = l.coeff * W.X s (l.face ∪ F) (l.offset + A) := rfl

theorem mul_eq (t u F G A B) :
    l.mul W t u F G A B =
    l.coeff.id * W.mul t u (l.face ∪ F) G (l.offset + A) B := rfl

/-- Lane valid at base axes s. -/
structure Valid (s : Finset ℕ) : Prop extends l.Support W.k s where
  has : W.Has s

def full : Ev C.Cut := fun s F A => (l.X W s F A).full

end Lane

namespace Carrier

variable (c : Carrier C) (W : World T C)

/-- Carrier valid at base axes s. -/
structure Valid (s : Finset ℕ) : Prop where
  support : c.Support W.k s
  has : W.Has s

/-- Grid of a carrier. -/
def pad : PadGrid T C := W.stack c.shape (fun i => (c.lane i).pad W)

abbrev grid := (c.pad W).grid
abbrev mul := (c.pad W).mul

def stack : Ev (C.Stack c.idx) :=
  fun s F A => c.shape.make (fun i => (c.lane i).X W s F A)

/-- Object at an evaluation. -/
def X : Ev C.Ob := fun s F A => (c.stack W s F A).total

def full : Ev C.Cut := fun s F A => (c.X W s F A).full

def inc (i : c.idx) : Ev C.Arr := fun s F A => (c.stack W s F A).inc i

def pr (i : c.idx) : Ev C.Arr := fun s F A => (c.stack W s F A).pr i

/-- Part on a set of lanes. -/
def piece (S : Set c.idx) : Ev C.Cut :=
  fun s F A => (c.stack W s F A).box
    (fun i => if i ∈ S then (c.lane i).full W s F A else ⊥)

theorem piece_le (S : Set c.idx) : c.piece W S ≤ c.full W :=
  fun s F A => (c.stack W s F A).box_le_full _

theorem grid_X (s F A) : (c.grid W s).X F A = c.X W s F A := rfl

theorem mul_eq (t u F G A B) :
    c.mul W t u F G A B = World.diagSource (c.stack W t F A)
      (c.stack W (t ∪ u) (F ∪ G) (A + B))
      (W.X u G B) (fun i => (c.lane i).mul W t u F G A B) := rfl

theorem stack_total (s F A) : (c.stack W s F A).total = c.X W s F A := rfl

theorem stack_part (s F A i) :
    (c.stack W s F A).part i = (c.lane i).X W s F A := rfl

variable {ι : Type} [Fintype ι]

@[simp] theorem X_single (l : Lane C) : l.single.X W = l.X W := rfl

theorem stack_single (l : Lane C) (s F A) :
    l.single.stack W s F A = Stack.single (l.X W s F A) := rfl

@[simp] theorem X_zero : (0 : Carrier C).X W = fun _ _ _ => 0 := rfl

theorem stack_family (l : ι → Lane C) (s F A) :
    (family l).stack W s F A = Sheet.stack (fun i => (l i).X W s F A) := rfl

@[simp] theorem X_plus (d : Carrier C) (s F A) :
    (c ⊞ d).X W s F A = c.X W s F A ⊞ d.X W s F A := rfl

theorem stack_plus (d : Carrier C) (s F A) :
    (c ⊞ d).stack W s F A = (c.stack W s F A).plus (d.stack W s F A) :=
  c.shape.plus_make d.shape (fun i => ((c ⊞ d).lane i).X W s F A)

end Carrier

variable (W : World T C)

/-- Matrix between carriers. -/
structure Mat (s : Finset ℕ) (c d : Carrier C) (f : Ev C.Arr) : Prop
    extends W.Hom (W.over s) (c.pad W) (d.pad W) f where
  src : c.Valid W s
  tgt : d.Valid W s

/-- PP term at base axes s. The family of cuts is completely unconstrained
outside tests; at tests it is constrained by one fixed PP formula at s. -/
def Term (s : Finset ℕ) (c : Carrier C) (u : Ev C.Cut) : Prop :=
  ∃ d q f g, Mat W s c q f ∧ Mat W s d q g ∧
    ∀ ⦃t F A⦄, W.Test s t F A → u t F A = (f t F A).comap (g t F A).im

/-- A matrix kernel. -/
def Kernel (s : Finset ℕ) (c : Carrier C) (u : Ev C.Cut) : Prop :=
  ∃ d f, Mat W s c d f ∧ ∀ ⦃t F A⦄, W.Test s t F A → u t F A = (f t F A).ker

variable {W} {s t : Finset ℕ} {F : Face} {A : HMat ℕ} {c d : Carrier C}
  {f : Ev C.Arr} {u : Ev C.Cut}

section
omit [C.Tensor]

theorem Carrier.Valid.lane (h : c.Valid W s) (i : c.idx) :
    (c.lane i).Valid W s := ⟨h.support i, h.has⟩

theorem Lane.Valid.single {l : Lane C} (h : l.Valid W s) :
    l.single.Valid W s := ⟨fun _ => h.toSupport, h.has⟩

theorem Carrier.Valid.plus (h : c.Valid W s) (g : d.Valid W s) :
    (c ⊞ d).Valid W s :=
  ⟨(Carrier.support_plus ..).mpr ⟨h.support, g.support⟩, h.has⟩

theorem Carrier.valid_zero (h : W.Has s) : (0 : Carrier C).Valid W s :=
  ⟨Carrier.support_zero _ _, h⟩

theorem Carrier.valid_family {ι : Type} [Fintype ι] {l : ι → Lane C}
    (h : W.Has s) (hl : ∀ i, (l i).Valid W s) : (family l).Valid W s :=
  ⟨fun i => (hl i).toSupport, h⟩

end

theorem Mat.on (hf : Mat W s c d f) (h : W.Test s t F A) :
    f t F A :ₒ c.X W t F A ⟶ d.X W t F A :=
  (hf.hom h.axes).on h.face h.valid

theorem Kernel.valid (hu : Kernel W s c u) : c.Valid W s := by
  obtain ⟨_, _, h, _⟩ := hu
  exact h.src

theorem Term.valid (hu : Term W s c u) : c.Valid W s := by
  obtain ⟨_, _, _, _, h, _⟩ := hu
  exact h.src

theorem Term.le (hu : Term W s c u) (h : W.Test s t F A) :
    u t F A ≤ (c.X W t F A).full := by
  obtain ⟨_, _, _, _, hf, _, e⟩ := hu
  rw [e h, ← (hf.on h).src]
  exact Arr.comap_le_full ..

end Post
end OAI.NumberTheory.BSD.RADCOM.C05
