module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Linear
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.Tactic.Abel

/-!
# Vertical cubical chains of a category (more precisely, its core)

A tile records objects at the vertices of a binary cube and isomorphisms along
its edges. The boundary takes the alternating sum of differences of opposite
faces.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {n : ℕ} {d : ℤ}

/-- Diagram of cube shape and vertical degree `n`. -/
structure Tile (C : Type 1) [Category.{0} C] where
  n : ℕ
  p : Wire n ⥤ C

def Tile.push (F : C ⥤ D) (t : Tile C) : Tile D := ⟨t.n, t.p ⋙ F⟩

abbrev Row (C : Type 1) [Category.{0} C] := Free (Tile C)

def dab (p : Wire n ⥤ C) : Row C := dot ⟨n,p⟩

@[simp] theorem aug_dab (p : Wire n ⥤ C) : aug (dab p) = 1 := aug_dot ..

/-- Functoriality. -/
def push (F : C ⥤ D) : Row C →ₗ[ℚ] Row D := Free.map (Tile.push F)

@[simp] theorem push_dot (F : C ⥤ D) (t) : push F (dot t) = dot (t.push F) := Free.map_dot ..

@[simp] theorem push_dab (F : C ⥤ D) (p : Wire n ⥤ C) :
    push F (dab p) = dab (p ⋙ F) := push_dot ..

@[simp] theorem aug_push (F : C ⥤ D) (x) : aug (push F x) = aug x := aug_map ..

theorem push_push (F : C ⥤ D) (G : D ⥤ E) (x) :
    push G (push F x) = push (F ⋙ G) x := Free.map_map ..


@[elab_as_elim] theorem Row.ind {motive : Row C → Prop} (x)
    (tile : ∀ n (p : Wire n ⥤ C), motive (dab p))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (c : ℚ) x, motive x → motive (c • x)) : motive x :=
  Free.ind x (fun t => tile t.n t.p) zero add smul

@[simp] theorem push_id (x : Row C) : push (𝟭 C) x = x := by
  induction x using Row.ind <;> simp_all
  rfl

/-- Homogeneous subspace. -/
def grade (C : Type 1) [Category.{0} C] (d : ℤ) : Submodule ℚ (Row C) :=
  Finsupp.supported _ _ { t | (t.n : ℤ) = d }

def At (d : ℤ) (x : Row C) : Prop := x ∈ grade C d

theorem at_iff (x : Row C) :
    At d x ↔ ∀ t ∈ x.support, (t.n : ℤ) = d := by
  unfold At grade
  rw [Finsupp.mem_supported]
  exact ⟨fun h _ ht => h ht, fun h _ ht => h _ ht⟩

namespace At

variable {x y : Row C}

@[simp] theorem zero : At d (0 : Row C) := (grade C d).zero_mem
theorem add (hx : At d x) (hy : At d y) : At d (x+y) := (grade C d).add_mem hx hy
theorem sub (hx : At d x) (hy : At d y) : At d (x-y) := (grade C d).sub_mem hx hy
theorem smul (c : ℚ) (hx : At d x) : At d (c • x) := (grade C d).smul_mem c hx

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Row C} (hf : ∀ i ∈ s, At d (f i)) :
    At d (∑ i ∈ s, f i) := (grade C d).sum_mem hf

end At

theorem at_dab (p : Wire n ⥤ C) : At n (dab p) := by
  classical
  simp [at_iff, dab, dot]

@[elab_as_elim] theorem At.ind {motive : Row C → Prop} {x} (hx : At d x)
    (tile : ∀ n (p : Wire n ⥤ C), (n : ℤ) = d → motive (dab p))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (c : ℚ) x, motive x → motive (c • x)) : motive x :=
  Free.supportInd x zero add smul (fun t ht => tile t.n t.p ((at_iff _).mp hx t ht))

theorem At.neg_degree {x : Row C} (hx : At d x) (hd : d < 0) : x = 0 := by
  refine hx.ind (fun _ _ hn => by omega) rfl ?_ ?_ <;> intros <;> simp_all

theorem At.push {x : Row C} (hx : At d x) (F : C ⥤ D) : At d (push F x) := by
  refine hx.ind ?_ (by simp) ?_ ?_
  · rintro n p rfl; rw [push_dab]; exact at_dab _
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro c x hx; rw [map_smul]; exact hx.smul _

theorem At.push_const {x : Row C} (hx : At d x) (Y : D) :
    Paint.push ((Functor.const C).obj Y) x =
    aug x • dab ((Functor.const (Wire d.toNat)).obj Y) := by
  refine hx.ind ?_ (by simp) ?_ ?_
  · rintro n p rfl; simp; rfl
  · intro x y hx hy; rw [map_add, hx, hy, map_add, add_smul]
  · intro c x hx; rw [map_smul, hx, map_smul, smul_eq_mul, mul_smul]

/-! ### Differential -/

/-- One term in `bd`, before applying the sign. -/
def door : {n : ℕ} → (Wire n ⥤ C) → Fin n → Row C
  | 0, _, i => Fin.elim0 i
  | _+1, p, i => dab (pin i 1 ⋙ p) - dab (pin i 0 ⋙ p)

/-- Vertical differential. Faces 1 minus faces 0, alternating
starting with + at first axis. -/
def bd : Row C →ₗ[ℚ] Row C :=
  Free.lift fun t => ∑ i, sgn i.val • door t.p i

theorem bd_dab (p : Wire n ⥤ C) :
    bd (dab p) = ∑ i, sgn i.val • door p i := Free.lift_dot ..

@[simp] theorem bd_vertex (p : Wire 0 ⥤ C) : bd (dab p) = 0 := by simp [bd_dab]

@[simp] theorem aug_bd (x : Row C) : aug (bd x) = 0 := by
  induction x using Row.ind with
  | tile n p => cases n with
    | zero => simp
    | succ => simp [bd_dab, door]
  | _ => simp_all

theorem At.bd {x : Row C} (hx : At d x) : At (d-1) (bd x) := by
  refine hx.ind ?_ (by simp) ?_ ?_
  · rintro (_|n) p rfl
    · simp
    rw [bd_dab]; simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact At.sum fun i _ => At.smul _ ((at_dab _).sub (at_dab _))
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro c x hx; rw [map_smul]; exact hx.smul _

theorem push_bd (F : C ⥤ D) (x) : push F (bd x) = bd (push F x) := by
  induction x using Row.ind with
  | tile n p => cases n with
    | zero => simp
    | succ => simp [bd_dab, door, Functor.assoc]
  | _ => simp_all

@[simp] theorem bd_bd (x : Row C) : bd (bd x) = 0 := by
  induction x using Row.ind with
  | tile n p =>
    match n with
    | 0 => simp
    | 1 => rw [bd_dab]; simp [door]
    | n+2 =>
      rw [bd_dab, map_sum]
      simp only [map_smul, door, map_sub, bd_dab, ← Finset.sum_sub_distrib, Finset.smul_sum]
      simp only [← smul_sub]
      apply cancel
      intro i j
      simp only [← Functor.assoc, pin_swap i j]
      abel
  | _ => simp_all

/-! ### Homology -/

def wash (C : Type 1) [Category.{0} C] (d : ℤ) : Ringlet (Row C) where
  cy := grade C d ⊓ bd.ker
  ex := (grade C (d+1)).map bd

abbrev Cy (C : Type 1) [Category.{0} C] (d : ℤ) := (wash C d).cy

/-- Vertical homology of the category. -/
abbrev V (C : Type 1) [Category.{0} C] (d : ℤ) := (wash C d).H

def mark : Cy C d →ₗ[ℚ] V C d := (wash C d).mkH

theorem rep : Function.Surjective (mark (C := C) (d := d)) := (wash ..).onto

theorem mark_zero (x : Cy C d) :
    mark x = 0 ↔ ∃ y, At (d+1) y ∧ bd y = x.val := (wash ..).zero_iff x

theorem mark_eq (x y : Cy C d) :
    mark x = mark y ↔ ∃ z, At (d+1) z ∧ bd z = x.val - y.val := (wash ..).eq_iff x y

theorem at_cy (x : Cy C d) : At d x.val := x.property.1

@[simp] theorem bd_cy (x : Cy C d) : bd x.val = 0 := x.property.2

def V.aug : V C d →ₗ[ℚ] ℚ :=
  (wash ..).lift ((Paint.aug (α := Tile C)).comp (Cy C d).subtype) (by
    rintro x ⟨y,-,hy⟩
    change Paint.aug x.val = 0
    rw [← hy, aug_bd])

@[simp] theorem aug_mark (x : Cy C d) : V.aug (mark x) = aug x.val := rfl

theorem mem_cy {x} : x ∈ Cy C d ↔ At d x ∧ bd x = 0 := Iff.rfl

theorem push_cy (F : C ⥤ D) {x} (hx : x ∈ Cy C d) : push F x ∈ Cy D d := by
  obtain ⟨ha,hb⟩ := mem_cy.mp hx
  exact mem_cy.mpr ⟨ha.push F, by rw [← push_bd, hb, map_zero]⟩

/-- Induced map of a functor on vertical homology. -/
def run (F : C ⥤ D) : V C d →ₗ[ℚ] V D d :=
  (wash C d).map (wash D d) (push F) (fun _ => push_cy F) (by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_, At.push hy F, (push_bd F y).symm⟩)

@[simp] theorem run_mark (F : C ⥤ D) (x : Cy C d) :
    run F (mark x) = mark ⟨push F x, push_cy F x.property⟩ := rfl

@[simp] theorem aug_run (F : C ⥤ D) (x : V C d) : V.aug (run F x) = V.aug x := by
  obtain ⟨x,rfl⟩ := rep x; simp

@[simp] theorem run_id (x : V C d) : run (𝟭 C) x = x := by
  obtain ⟨x,rfl⟩ := rep x; simp

theorem run_run (F : C ⥤ D) (G : D ⥤ E) (x : V C d) :
    run G (run F x) = run (F ⋙ G) x := by
  obtain ⟨x,rfl⟩ := rep x
  simp [push_push]

theorem run_const (Y : D) {x : V C d} (hx : V.aug x = 0) :
    run ((Functor.const C).obj Y) x = 0 := by
  obtain ⟨x,rfl⟩ := rep x
  rw [run_mark]
  rw [aug_mark] at hx
  simp [(at_cy x).push_const, hx]
  exact map_zero (mark (C := D) (d := d))

end BSD.P6.PathMark.Paint
end
end OAI.NumberTheory.BirchSwinnertonDyer
