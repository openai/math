module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Arity
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ren
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-!
# Atoms in symmetric wall systems

Our states have wall systems on countably many axes. The parameter
is a rational matrix giving the width as a deviation from identity.
It is acted on by walls and by finite permutations—the two kinds of atoms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

variable {A B : HMat ℕ} {s t : Finset ℕ} {σ : FPerm} {p : Wall ℤ}

/-- Allowed global widths. -/
def Width (A : HMat ℕ) : Prop := A.EntriesIn qRat

/-- Allowed walls. -/
structure Allowed (p : Wall ℤ) : Prop where
  rat : p.v.EntriesIn qRat
  ne : p.v ≠ 0
  thickness : RatReal p.t
  nonneg : 0 ≤ p.t

/-- The two kinds of atoms, acting on deviations. -/
inductive Atom
  | wall (p : Wall ℤ)
  | perm (σ : FPerm)

theorem Width.rat (h : Width A) : A.EntriesIn qRat := h

theorem Width.valid (h : Width A) (on : A.On s) : (WallDom.rat s).Valid A :=
  ⟨on,h⟩

theorem Width.zero : Width 0 := HMat.entriesIn_zero _
theorem Width.diag (s) : Width (HMat.diagId s) := HMat.entriesIn_diagId _ _

theorem Width.add (h : Width A) (k : Width B) : Width (A+B) := h.rat.add k
theorem Width.neg (h : Width A) : Width (-A) := h.rat.neg
theorem Width.sub (h : Width A) (k : Width B) : Width (A-B) := h.rat.sub k
theorem Width.ren (h : Width A) (f) : Width (A.ren f) := h.rat.ren _

theorem Allowed.step (h : Allowed p) (on : p.v.Cols s) : (WallDom.rat s).Step p :=
  ⟨⟨on,h.rat,h.ne⟩,h.thickness,h.nonneg⟩

theorem allowed_of_step (h : (WallDom.rat s).Step p) : Allowed p :=
  ⟨h.ray.2.1,h.ray.2.2,h.scalar,h.nonneg⟩

theorem Allowed.wt (h : Allowed p) : Width p.wt := by
  apply h.rat.sq.smul
  obtain ⟨r,hr⟩ := h.thickness
  exact mem_qRat.mpr ⟨r, by rw [← hr, qcoe_ratCast]⟩

theorem Allowed.ren (h : Allowed p) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Allowed (p.ren f) :=
  ⟨h.rat.renR _,fun eq => h.ne ((QMat.renR_eq_zero hf).mp eq),h.thickness,h.nonneg⟩

theorem FPerm.On.ren (hσ : σ.On s) (hA : A.On t) (d : Disjoint s t) :
    A.ren σ = A :=
  (hA.ren_congr (g := id) (fun _ => hσ.fix d)).trans (A.ren_id)

namespace Atom

/-- Acting on deviations. -/
def go : Atom → HMat ℕ → HMat ℕ
  | wall p, A => A + p.wt
  | perm σ, A => A.ren σ

@[simp] theorem go_wall (p A) : (wall p).go A = A + p.wt := rfl
@[simp] theorem go_perm (σ A) : (perm σ).go A = A.ren σ := rfl

def Valid : Atom → Prop
  | wall p => Allowed p
  | perm _ => True

def On : Atom → Finset ℕ → Prop
  | wall p => p.v.Cols
  | perm σ => σ.On

variable {u : Atom}

theorem Valid.go (h : u.Valid) (a : Width A) : Width (u.go A) := by
  cases u with
  | wall p => exact a.add (Allowed.wt h)
  | perm σ => exact a.ren _

theorem On.mono (h : u.On s) (sub : s ⊆ t) : u.On t := by
  cases u with
  | wall p => exact QMat.Cols.mono h sub
  | perm σ => exact FPerm.On.mono h sub

theorem exists_on (u : Atom) : ∃ s, u.On s := by
  cases u with
  | wall p => exact p.v.exists_cols
  | perm σ => exact σ.exists_on

theorem On.go (h : u.On s) (a : A.On s) : (u.go A).On s := by
  cases u with
  | wall p => exact a.add ((QMat.Cols.sq h).smul _)
  | perm σ => exact (FPerm.On.image h) ▸ (a.ren σ)

theorem On.go_add (h : u.On s) (b : B.On t) (d : Disjoint s t) :
    u.go (A+B) = u.go A + B := by
  cases u with
  | wall p => exact add_right_comm ..
  | perm σ => rw [go_perm, HMat.ren_add, FPerm.On.ren h b d, go_perm]

theorem On.add_go (h : u.On s) (a : A.On t) (d : Disjoint t s) :
    u.go (A+B) = A + u.go B := by
  rw [add_comm A, h.go_add a d.symm, add_comm]

/-- Push an atom along an embedding. -/
def push : Atom → (ℕ ↪ ℕ) → Atom
  | wall p, e => wall (p.ren e)
  | perm σ, e => perm (σ.push e)

@[simp] theorem push_wall (p e) : (wall p).push e = wall (p.ren e) := rfl
@[simp] theorem push_perm (σ e) : (perm σ).push e = perm (σ.push e) := rfl

theorem Valid.push (h : u.Valid) (e) : (u.push e).Valid := by
  cases u with
  | wall p => exact Allowed.ren h e.injective
  | perm _ => trivial

theorem On.push (h : u.On s) (e) : (u.push e).On (s.image e) := by
  cases u with
  | wall p => exact QMat.Cols.renR h _
  | perm σ => exact FPerm.On.push h _

@[simp] theorem push_refl (u : Atom) : u.push (.refl _) = u := by
  cases u with
  | wall p => exact congrArg wall (p.ren_id)
  | perm σ => exact congrArg perm (σ.push_refl)

theorem push_push (u : Atom) (e f) : (u.push e).push f = u.push (e.trans f) := by
  cases u with
  | wall p => exact congrArg wall (p.ren_ren ..)
  | perm σ => exact congrArg perm (σ.push_push ..)

theorem go_push (u : Atom) (e) (A) : (u.push e).go (A.ren e) = (u.go A).ren e := by
  cases u with
  | wall p => simp
  | perm σ =>
    rw [push_perm, go_perm, go_perm, HMat.ren_ren, HMat.ren_ren]
    exact congrArg A.ren (funext (σ.push_apply e))

end Atom

/-! ## Wall lanes -/

/-- A pure wall lane is an arity with an allowed deviation on those axes. -/
@[ext] structure Lane (g : Grid) where
  arity : Arity g
  dev : HMat ℕ
  valid : Width dev
  support : dev.On arity.axes

namespace Lane

variable {g : Grid}

instance : One (Lane g) where
  one := ⟨0, 0, .zero, HMat.on_zero _⟩

@[simp] theorem arity_one : (1 : Lane g).arity = 0 := rfl

@[simp] theorem dev_one : (1 : Lane g).dev = 0 := rfl

/-- Stack a lane with any further deviation on all axes. -/
def stack (x : Lane g) (B : HMat ℕ) : HMat ℕ :=
  x.dev + B.ren x.arity.up

theorem width_stack (x : Lane g) (b : Width B) : Width (x.stack B) :=
  x.valid.add (b.ren _)

@[simp] theorem stack_one (B) : (1 : Lane g).stack B = B := by
  rw [stack, dev_one, zero_add, arity_one, Arity.up_zero]
  exact B.ren_id

@[simp] theorem stack_zero (x : Lane g) : x.stack 0 = x.dev := by simp [stack]

instance : Mul (Lane g) where
  mul x y := ⟨x.arity + y.arity, x.stack y.dev, x.width_stack y.valid, .add
    (x.support.mono (x.arity.axes_sub _))
    ((y.support.ren _).mono (x.arity.axes_image_sub _))⟩

@[simp] theorem arity_mul (x y : Lane g) : (x*y).arity = x.arity + y.arity := rfl
@[simp] theorem dev_mul (x y : Lane g) : (x*y).dev = x.stack y.dev := rfl

@[simp] theorem stack_mul (x y : Lane g) (B) : (x*y).stack B = x.stack (y.stack B) := by
  simp only [stack, dev_mul, arity_mul, HMat.ren_add, HMat.ren_ren, Arity.up_add_eq]
  exact add_assoc ..

set_option maxHeartbeats 800000 in
instance : Monoid (Lane g) where
  one_mul x := Lane.ext (zero_add _) (stack_one _)
  mul_one x := Lane.ext (add_zero _) (stack_zero _)
  mul_assoc x y z := Lane.ext (add_assoc ..) (stack_mul ..)

/-- Quiver edge: atom moving from one lane to another,
operating within the arity. -/
structure Edge (x y : Lane g) where
  atom : Atom
  valid : atom.Valid
  support : atom.On x.arity.axes
  arity : x.arity = y.arity
  go : atom.go x.dev = y.dev

theorem stack_go (x : Lane g) (u : Atom) (B) :
    (u.push x.arity.up).go (x.stack B) = x.stack (u.go B) := by
  obtain ⟨s,hs⟩ := u.exists_on
  rw [stack, (hs.push _).add_go x.support (x.arity.disjoint _), Atom.go_push]
  rfl

variable {x y : Lane g}

theorem Edge.go_stack (e : Edge x y) (B) : e.atom.go (x.stack B) = y.stack B := by
  obtain ⟨s,hs⟩ := B.exists_on
  rw [stack, e.support.go_add (hs.ren _) (x.arity.disjoint _), e.go, stack, e.arity]

def idEdge (x : Lane g) : Edge x x where
  atom := .perm 1
  valid := trivial
  support := FPerm.on_one _
  arity := rfl
  go := x.dev.ren_id

def left (z : Lane g) (e : Edge x y) : Edge (z*x) (z*y) where
  atom := e.atom.push z.arity.up
  valid := e.valid.push _
  support := (e.support.push _).mono (z.arity.axes_image_sub _)
  arity := by rw [arity_mul, arity_mul, e.arity]
  go := by rw [dev_mul, stack_go, e.go, dev_mul]

def right (e : Edge x y) (z : Lane g) : Edge (x*z) (y*z) where
  atom := e.atom
  valid := e.valid
  support := e.support.mono (x.arity.axes_sub _)
  arity := by rw [arity_mul, arity_mul, e.arity]
  go := e.go_stack _

def swap (x y : Lane g) : Edge (x*y) (y*x) where
  atom := .perm (x.arity.braid y.arity)
  valid := trivial
  support := x.arity.braid_on _
  arity := add_comm ..
  go := by
    rw [dev_mul, dev_mul, stack, stack, Atom.go_perm, HMat.ren_add, HMat.ren_ren,
      x.support.ren_congr (fun _ => x.arity.braid_left y.arity),
      y.support.ren_congr (f := x.arity.braid y.arity ∘ x.arity.up) (g := id) (fun _ => x.arity.braid_right y.arity),
      HMat.ren_id, add_comm]

end Lane
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
