module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

@[ext] structure Letter where
  /-- The primary underlying the occurrence. -/
  prim : Primary
  /-- False: insert the primary. True: insert its dual. -/
  neg : Bool

namespace Letter

@[instance_reducible] def plus (c : Primary) : Letter := ⟨c, false⟩

@[instance_reducible] def minus (c : Primary) : Letter := ⟨c, true⟩

@[instance_reducible] def ι (a : Letter) : Shape := a.prim.obj.ι

@[instance_reducible] def dual (a : Letter) : Letter := ⟨a.prim, !a.neg⟩

@[simp] theorem prim_dual (a : Letter) : a.dual.prim = a.prim := rfl

@[simp] theorem neg_dual (a : Letter) : a.dual.neg = !a.neg := rfl

@[simp] theorem prim_plus (c : Primary) : (plus c).prim = c := rfl
@[simp] theorem prim_minus (c : Primary) : (minus c).prim = c := rfl
@[simp] theorem neg_plus (c : Primary) : (plus c).neg = false := rfl
@[simp] theorem neg_minus (c : Primary) : (minus c).neg = true := rfl
@[simp] theorem dual_plus (c : Primary) : (plus c).dual = minus c := rfl
@[simp] theorem dual_minus (c : Primary) : (minus c).dual = plus c := rfl
@[simp] theorem dual_dual (a : Letter) : a.dual.dual = a := by
  ext <;> simp

end Letter

inductive WTree (L : Type) : Shape → Type where
  | base (s : Shape) : WTree L s
  | atom (a : Letter) (l : L) : WTree L a.ι
  | prod {s t} (x : WTree L s) (y : WTree L t) : WTree L (s.prod t)

structure WW (L : Type) where
  ι : Shape
  tree : WTree L ι

abbrev Wrd (I : Type) := WW (I × ℝ)

namespace WW
variable {L M N : Type}

@[instance_reducible] def base (s : Shape) : WW L := ⟨_, .base s⟩

@[instance_reducible] def atom (a : Letter) (l : L) : WW L := ⟨_, .atom a l⟩

instance : Mul (WW L) := ⟨fun x y => ⟨_, .prod x.tree y.tree⟩⟩

instance : One (WW L) := ⟨.base .one⟩

instance : Inhabited (WW L) := ⟨1⟩

/-- Induction on words. -/
@[induction_eliminator, elab_as_elim, instance_reducible]
def ind {motive : WW L → Sort*}
    (base : ∀ s, motive (.base s))
    (atom : ∀ a l, motive (.atom a l))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (w : WW L) : motive w :=
  WTree.rec (motive := fun _ t => motive ⟨_, t⟩)
    base atom (fun _ _ => mul _ _) w.tree

theorem one_def : (1 : WW L) = base .one := rfl

@[instance_reducible] def map (f : L → M) (w : WW L) : WW M :=
  ⟨w.ι, ind (motive := fun v => WTree M v.ι)
    WTree.base (fun a l => .atom a (f l)) (fun _ _ => .prod) w⟩

@[instance_reducible] def dual (w : WW L) : WW L :=
  ⟨w.ι, ind (motive := fun v => WTree L v.ι)
    WTree.base (fun a l => .atom a.dual l) (fun _ _ => .prod) w⟩

variable (f : L → M) (s : Shape) (a : Letter) (l : L) (x y : WW L)

@[simp] theorem map_base : (base s).map f = base s := rfl

@[simp] theorem map_atom : (atom a l).map f = atom a (f l) := rfl

@[simp] theorem map_mul : (x * y).map f = x.map f * y.map f := rfl

@[simp] theorem map_one : (1 : WW L).map f = 1 := rfl

@[simp] theorem dual_base : (base s : WW L).dual = base s := rfl
@[simp] theorem dual_atom : (atom a l).dual = atom a.dual l := rfl
@[simp] theorem dual_mul : (x * y).dual = x.dual * y.dual := rfl
@[simp] theorem dual_one : (1 : WW L).dual = 1 := rfl

@[simp] theorem map_id : x.map id = x := by
  induction x <;> simp_all

theorem map_id' : x.map (fun i => i) = x := map_id x

theorem map_map (g : M → N) : (x.map f).map g = x.map (g ∘ f) := by
  induction x <;> simp_all

@[simp] theorem dual_dual : x.dual.dual = x := by
  induction x <;> simp_all

theorem map_dual : x.dual.map f = (x.map f).dual := by
  induction x <;> simp_all

/-- The list of coefficient occurrences, annotated by `L`. -/
def atoms (x : WW L) : List (Letter × L) :=
  ind (motive := fun _ => _) (fun _ => []) (fun a l => [(a,l)]) (fun _ _ => (· ++ ·)) x

@[simp] theorem atoms_base : (base s : WW L).atoms = [] := rfl
@[simp] theorem atoms_atom : (atom a l).atoms = [(a,l)] := rfl
@[simp] theorem atoms_mul : (x * y).atoms = x.atoms ++ y.atoms := rfl
@[simp] theorem atoms_one : (1 : WW L).atoms = [] := rfl

@[simp] theorem atoms_map : (x.map f).atoms = x.atoms.map (Prod.map id f) := by
  induction x <;> simp_all

@[simp] theorem atoms_dual : x.dual.atoms = x.atoms.map (Prod.map Letter.dual id) := by
  induction x <;> simp_all

def length (x : WW L) : ℕ := x.atoms.length

@[simp] theorem length_base : (base s : WW L).length = 0 := rfl
@[simp] theorem length_atom : (atom a l).length = 1 := rfl
@[simp] theorem length_mul : (x * y).length = x.length + y.length := List.length_append
@[simp] theorem length_one : (1 : WW L).length = 0 := rfl

@[simp] theorem length_map : (x.map f).length = x.length := by simp [length]
@[simp] theorem length_dual : x.dual.length = x.length := by simp [length]

def All (p : Letter → L → Prop) (x : WW L) : Prop :=
  ∀ a l, (a,l) ∈ x.atoms → p a l

variable (p : Letter → L → Prop)

@[simp] theorem all_base : (base s).All p := by simp [All]
@[simp] theorem all_one : (1 : WW L).All p := all_base .one p
@[simp] theorem all_atom : (atom a l).All p ↔ p a l := by simp [All]
@[simp] theorem all_mul : (x * y).All p ↔ x.All p ∧ y.All p := by
  simp [All, or_imp, forall_and]

@[simp] theorem all_map (q : Letter → M → Prop) :
    (x.map f).All q ↔ x.All (fun a l => q a (f l)) := by
  induction x <;> simp_all

@[simp] theorem all_dual :
    x.dual.All p ↔ x.All (fun a => p a.dual) := by
  induction x <;> simp_all

theorem All.imp {x : WW L} {p q : Letter → L → Prop} (hx : x.All p)
    (hp : ∀ a l, p a l → q a l) : x.All q :=
  fun a l h => hp a l (hx a l h)

theorem map_congr {x : WW L} {f g : L → M} (h : x.All (fun _ l => f l = g l)) :
    x.map f = x.map g := by
  induction x with
  | base => rfl
  | atom =>
    rw [all_atom] at h
    rw [map_atom, map_atom, h]
  | mul x y hx hy =>
    rw [all_mul] at h
    rw [map_mul, map_mul, hx h.1, hy h.2]

/-- Erase decorations (retains tree, shape, and coefficient letters). -/
@[instance_reducible] def bare (x : WW L) : WW Unit := x.map (fun _ => ())

@[simp] theorem bare_base : (base s : WW L).bare = base s := rfl
@[simp] theorem bare_atom : (atom a l).bare = atom a () := rfl
@[simp] theorem bare_mul : (x * y).bare = x.bare * y.bare := rfl
@[simp] theorem bare_one : (1 : WW L).bare = 1 := rfl
@[simp] theorem bare_map : (x.map f).bare = x.bare := map_map ..
@[simp] theorem bare_dual : x.dual.bare = x.bare.dual := map_dual ..
@[simp] theorem length_bare : x.bare.length = x.length := length_map ..
@[simp] theorem bare_eq (x : WW Unit) : x.bare = x := map_id x

end WW

variable {I J K : Type}

namespace Wrd

@[instance_reducible] def ins (a : Letter) (i : I) (c : ℝ) : Wrd I :=
  .atom a (i,c)

end Wrd

namespace WW
open Wrd

@[instance_reducible] def reaxis (f : I → J) (x : Wrd I) : Wrd J :=
  x.map (Prod.map f id)

variable (x y : Wrd I) (f : I → J) (g : J → K)
variable (s : Shape) (a : Letter) (i : I) (c : ℝ) (t : I × ℝ)

@[simp] theorem reaxis_base : (base s).reaxis f = base s := rfl
@[simp] theorem reaxis_atom : (atom a t).reaxis f = atom a (f t.1, t.2) := rfl
@[simp] theorem reaxis_ins : (ins a i c).reaxis f = ins a (f i) c := rfl
@[simp] theorem reaxis_mul : (x * y).reaxis f = x.reaxis f * y.reaxis f := rfl
@[simp] theorem reaxis_one : (1 : Wrd I).reaxis f = 1 := rfl

@[simp] theorem reaxis_id : x.reaxis id = x := map_id x

theorem reaxis_reaxis : (x.reaxis f).reaxis g = x.reaxis (g ∘ f) :=
  map_map ..

theorem reaxis_dual : x.dual.reaxis f = (x.reaxis f).dual := map_dual ..

@[simp] theorem atoms_reaxis :
    (x.reaxis f).atoms = x.atoms.map (Prod.map id (Prod.map f id)) := atoms_map ..

@[simp] theorem all_reaxis (q : Letter → J × ℝ → Prop) :
    (x.reaxis f).All q ↔ x.All (fun a t => q a (f t.1, t.2)) :=
  all_map ..

@[simp] theorem length_reaxis : (x.reaxis f).length = x.length := length_map ..
@[simp] theorem bare_reaxis : (x.reaxis f).bare = x.bare := bare_map ..

@[simp] theorem atoms_ins : (ins a i c).atoms = [(a,i,c)] := rfl
@[simp] theorem length_ins : (ins a i c).length = 1 := rfl
@[simp] theorem bare_ins : (ins a i c).bare = atom a () := rfl

@[simp] theorem all_ins (p : Letter → I × ℝ → Prop) :
    (ins a i c).All p ↔ p a (i,c) :=
  all_atom ..

@[simp] theorem dual_ins : (ins a i c).dual = ins a.dual i c := rfl

variable {M : Type}

@[simp] theorem map_ins (f : I × ℝ → M) :
    (ins a i c).map f = atom a (f (i,c)) := rfl

/-- Axes occurring. Always finite, no matter the axis type. -/
def axes (x : Wrd I) : Set I := { j | j ∈ x.atoms.map fun q => q.2.1 }

@[simp] theorem axes_base : (base s : Wrd I).axes = ∅ := by simp [axes]
@[simp] theorem axes_atom : (atom a t).axes = {t.1} := by simp [axes]
@[simp] theorem axes_ins : (ins a i c).axes = {i} := axes_atom ..
@[simp] theorem axes_one : (1 : Wrd I).axes = ∅ := axes_base ..
@[simp] theorem axes_mul : (x * y).axes = x.axes ∪ y.axes := by
  simp only [axes, atoms_mul, List.map_append, List.mem_append]
  rfl

@[simp] theorem axes_reaxis : (x.reaxis f).axes = f '' x.axes := by
  induction x using WW.ind <;> simp_all [Set.image_union]

@[simp] theorem axes_dual : x.dual.axes = x.axes := by
  induction x using WW.ind <;> simp_all

theorem finite_axes : x.axes.Finite :=
  List.finite_toSet _

theorem axes_subset (s : Set I) :
    x.axes ⊆ s ↔ x.All (fun _ t => t.1 ∈ s) := by
  induction x using WW.ind <;> simp_all

theorem reaxis_congr {x : Wrd I} {f g : I → J}
    (h : Set.EqOn f g x.axes) : x.reaxis f = x.reaxis g :=
  map_congr (All.imp ((axes_subset x { i | f i = g i }).mp h)
    fun _ _ h => Prod.ext h rfl)

/-- Put all occurrences on one axis at a common cutoff. -/
@[instance_reducible] def focus {L : Type} (x : WW L) (i : I) (c : ℝ) : Wrd I :=
  x.map (fun _ => (i,c))

variable {L : Type}

@[simp] theorem focus_base : (base s : WW L).focus i c = base s := rfl
@[simp] theorem focus_atom (l : L) : (atom a l).focus i c = ins a i c := rfl
@[simp] theorem focus_ins (j : J) (c' : ℝ) : (ins a j c').focus i c = ins a i c := rfl
@[simp] theorem focus_one : (1 : WW L).focus i c = 1 := rfl
@[simp] theorem focus_mul (x y : WW L) :
    (x*y).focus i c = x.focus i c * y.focus i c := rfl

section
variable (u : WW L)

@[simp] theorem reaxis_focus : (u.focus i c).reaxis f = u.focus (f i) c := map_map ..
@[simp] theorem focus_map (h : L → M) : (u.map h).focus i c = u.focus i c := map_map ..
@[simp] theorem focus_bare : u.bare.focus i c = u.focus i c := map_map ..
@[simp] theorem length_focus : (u.focus i c).length = u.length := length_map ..
@[simp] theorem bare_focus : (u.focus i c).bare = u.bare := bare_map ..

@[simp] theorem all_focus (p : Letter → I × ℝ → Prop) :
    (u.focus i c).All p ↔ u.All (fun a _ => p a (i,c)) := all_map ..

theorem focus_dual : u.dual.focus i c = (u.focus i c).dual := map_dual ..

end

end WW

/-- Induction on words with the specialization `Wrd I`. -/
@[induction_eliminator, elab_as_elim, instance_reducible]
def Wrd.ind {motive : Wrd I → Sort*}
    (base : ∀ s, motive (.base s))
    (ins : ∀ a i c, motive (.ins a i c))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (w : Wrd I) : motive w :=
  WW.ind base (fun a t => ins a t.1 t.2) mul w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
