module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
import Mathlib.Data.Finset.Sort

/-!
# Clock stacks for WKB elimination

At a step of the exterior construction, fields with several oscillatory
phases are combined, effective equations are taken and re-used, and a
construction with auxiliary phases returns to physical fields. Here is
some organization used throughout the compact WKB construction.
Compare ADS bchirp (especially "Equations at successive frequency scales"),
and breact.

We do the calculation on *actual profiles*: fields with extra periodic
shift variables, the **clocks**. We work in one pricing system (`Zoom`),
thus with the negligible errors already quotiented out. Spatial
differentiation is literal, with clock shifts frozen; i.e., *after*
application of the physical phases if starting with stripped amplitudes.
Vacuum expressions, differentiation at fixed spacetime point, means and
projections are all operations on these fields.

There can be many eliminations. We use a finite, linearly ordered set of
axes, fastest to slowest. Each axis has a block of phase shifts
`Clock i` (the whole family: `Clocks ι`). Finite dimensions can depend
on the step menu. We call the successive prefixes **cuts**, represented
simply by sets. (`Set.Iio a` and `Set.Iic a` are the cuts either side of `a`.)
A field can be presented on:
* purely spacetime (or phase space);
* the same with one clock;
* with all clocks.

The effective equation at a cut:
* Fields with all clocks are convenient e.g. for solving oscillator
  equations simultaneously.
* But we also want to change cut, and even change the stack of slower
  clocks without fuss. We use an interface involving **no** clock shifts:
  raw metric ↦ effective Einstein density and effective Hamiltonian.
  `Raw.Layer` is this as a *relation*. We can set up the layers using a
  certificate per axis. That certificate is concerned with just **one**
  clock.
* Peeling one axis is now particularly simple, by specializing the
  clock to zero.

This file is vocabulary and the elementary induction and folding tools for
walking down the axes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section
variable [Zoom] {α : Type}

/-- Spacetime coordinates. -/
abbrev K4 := Fin 4 → K
/-- Rank-two field components. We allow complex even for metric fields.
Reality is imposed separately. -/
abbrev KM := Matrix (Fin 4) (Fin 4) KC

/-- Shifts at one axis. The periodicity condition used in applications
is `PeriodicZ` (period 1 including all its integer multiples in K). -/
abbrev Clock (i : Type) := i → K
/-- All shifts. -/
abbrev Clocks (ι : α → Type) := (a : α) → Clock (ι a)

/-- Rank-two fields. -/
abbrev MF := K4 → KM
/-- Rank-two fields with one clock. -/
abbrev MP (i : Type) := Clock i × K4 → KM
/-- Rank-two fields with all clocks. -/
abbrev GM (ι : α → Type) := Clocks ι × K4 → KM

/-- Hamiltonians. -/
abbrev OH := K4 × K4 → KC
/-- Hamiltonians with one clock. -/
abbrev OP (i : Type) := Clock i × (K4 × K4) → KC
/-- Hamiltonians with all clocks. -/
abbrev GO (ι : α → Type) := Clocks ι × (K4 × K4) → KC

end

/-! ## Cut manipulations -/

namespace Clocks

universe u

variable {α : Type} [LinearOrder α] [Finite α]

open Set

/-- Induct on a set by inserting successively larger elements. -/
theorem setInduction {motive : Set α → Prop} (s : Set α)
    (empty : motive ∅)
    (insertMax : ∀ a s, s ⊆ Iio a → motive s → motive (insert a s)) :
    motive s := by
  induction s using (wellFounded_lt (α := Set α)).induction with
  | h s ih =>
    obtain rfl | h := s.eq_empty_or_nonempty
    · exact empty
    obtain ⟨a, ha⟩ := s.toFinite.exists_maximal h
    have hlt : s \ {a} < s := by
      exact ⟨sdiff_subset, fun hg => (hg ha.1).2 rfl⟩
    have heq : insert a (s \ {a}) = s := insert_sdiff_singleton.trans (insert_eq_of_mem ha.1)
    rw [← heq]
    exact insertMax a _ (fun _ hb => (ha.le hb.1).lt_of_ne hb.2) (ih _ hlt)

/-- Induct on cuts. -/
theorem cutInduction {motive : (s : Set α) → IsLowerSet s → Prop} (s : Set α) (hs : IsLowerSet s)
    (empty : motive ∅ isLowerSet_empty)
    (step : ∀ a, motive (Iio a) (isLowerSet_Iio a) → motive (Iic a) (isLowerSet_Iic a)) :
    motive s hs := by
  induction s using setInduction with
  | empty => exact empty
  | insertMax a s h ih =>
    have hs' : Iio a ⊆ s := by
      intro b hb
      have hmem : b ∈ insert a s := hs (le_of_lt hb) (mem_insert _ _)
      exact hmem.resolve_left (ne_of_lt hb)
    obtain rfl := hs'.antisymm h
    revert hs
    rw [Iio_insert]
    exact fun _ => step a (ih _)

variable {B : Type u}

/-- Left fold, visiting each axis in the set in increasing order. -/
@[no_expose]
def fold (f : α → B → B) (s : Set α) (x : B) : B :=
  (s.toFinite.toFinset.sort).foldl (fun v a => f a v) x

@[simp]
theorem fold_empty (f : α → B → B) (x : B) : fold f ∅ x = x := by simp [fold]

theorem fold_union (f : α → B → B) {s t : Set α} (x : B)
    (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    fold f (s ∪ t) x = fold f t (fold f s x) := by
  have he : (s ∪ t).toFinite.toFinset.sort =
      s.toFinite.toFinset.sort ++ t.toFinite.toFinset.sort := by
    refine (Finset.sortedLT_sort _).pairwise.eq_of_mem_iff ?_ ?_
    · refine List.pairwise_append.mpr
        ⟨(Finset.sortedLT_sort _).pairwise, (Finset.sortedLT_sort _).pairwise, ?_⟩
      simpa only [Finset.mem_sort, Finite.mem_toFinset]
    · simp
  rw [fold, he, List.foldl_append]
  rfl

@[simp]
theorem fold_singleton (f : α → B → B) (a : α) (x : B) : fold f {a} x = f a x := by simp [fold]

theorem fold_insert (f : α → B → B) {a : α} {s : Set α} (x : B) (h : s ⊆ Iio a) :
    fold f (insert a s) x = f a (fold f s x) := by
  rw [← union_singleton, fold_union, fold_singleton]
  rintro b hb _ rfl
  exact h hb

theorem fold_Iic (f : α → B → B) (a : α) (x : B) :
    fold f (Iic a) x = f a (fold f (Iio a) x) := by
  rw [← Iio_insert, fold_insert _ _ Subset.rfl]

end Clocks

/-! ## Clock operations -/

variable [Zoom] {α : Type} {ι : α → Type} {i X B : Type}

/-- Specialize a profile, freezing the shifts. I.e., currying. -/
def freeze {θ : Type} (f : θ × X → B) (t : θ) : X → B := fun x => f (t, x)

/-- As function with extra shifts (ignored). -/
def inert {θ : Type} (f : X → B) : θ × X → B := fun p => f p.2

namespace Clock

variable [Finite i]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Mean in one clock. -/
def mean (f : Clock i × X → B) : X → B :=
  fun x => integralZ unitZ (fun t => f (t, x))

/-- Oscillatory part in that clock. -/
def osc (f : Clock i × X → B) : Clock i × X → B := f - inert (mean f)

end Clock

namespace Clocks

section Basic

variable [DecidableEq α]

/-- Independence of one clock. -/
def Skip (a : α) (f : Clocks ι × X → B) : Prop :=
  ∀ θ t x, f (Function.update θ a t, x) = f (θ, x)

/-- Independence of the indicated clocks. -/
def Free (s : Set α) (f : Clocks ι × X → B) : Prop :=
  ∀ a ∈ s, Skip a f

/-- Freeze all clocks except that at `a`. -/
def focus (a : α) (f : Clocks ι × X → B) (θ : Clocks ι) : Clock (ι a) × X → B :=
  fun p => f (Function.update θ a p.1, p.2)

/-- Apply an operator on profiles with one clock. In applications `op θ`
will typically depend only on clocks slower than `a`. -/
def act {Y C : Type} (a : α)
    (op : Clocks ι → (Clock (ι a) × X → B) → Clock (ι a) × Y → C)
    (f : Clocks ι × X → B) : Clocks ι × Y → C :=
  fun p => op p.1 (focus a f p.1) (p.1 a, p.2)

end Basic

variable [LinearOrder α] [∀ a, Finite (ι a)]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Mean in a single clock of the family. -/
def mean (a : α) (f : Clocks ι × X → B) : Clocks ι × X → B :=
  fun p => Clock.mean (focus a f p.1) p.2

/-- Concentrated in frequencies whose *first* nonzero frequency component
is at this axis. -/
structure Only (a : α) (f : Clocks ι × X → B) : Prop where
  free : Free (Set.Iio a) f
  mean_zero : mean a f = 0

variable [Finite α]

/-- Mean in clocks before a cut. More generally, mean over a set
(in increasing order, i.e. fastest first). -/
def before (s : Set α) (f : Clocks ι × X → B) : Clocks ι × X → B := fold mean s f

/-- Project to frequencies with first nonzero component at this axis. -/
def proj (a : α) (f : Clocks ι × X → B) : Clocks ι × X → B :=
  let g := before (Set.Iio a) f
  g - mean a g

end Clocks

/-- A convenient crude regularity. There is no global price bound in
this definition. -/
structure UniformZ {A B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B]
    [Reps A R] [Reps B S] (w : ℝ) (f : A → B) : Prop where
  lifts : Lifts f
  hol (x : A) : Hol f (disc w x)

/-! ## Effective layers -/

namespace Raw

/-- Interface for raw re-calculation. A layer associates to a metric
the effective Einstein density and effective Hamiltonian (after some
of the oscillations have been averaged out). It is a *relation*; the
interpretation is that it allows errors sufficiently high-priced. -/
abbrev Layer := MF → MF → OH → Prop

/-- Rules for going one axis slower. -/
structure Step (i : Type) where
  /-- Constraint on soft metric `g`, metric oscillations `Y`, and
  oscillatory part of preceding layer's effective density. -/
  vac : MF → MP i → MP i → Prop
  /-- Constraint on `g`, `Y`, preceding Hamiltonian profile, and new
  effective Hamiltonian. -/
  opt : MF → MP i → OP i → OH → Prop

/-- Certificate for extending the layer `prev` using rules `s`.
Here `t` runs over the shifts at this axis.

* `g`: metric after taking the mean;
* `F`: effective density, the mean of the density `A`;
* `H`: effective Hamiltonian;
* `Y`, `A`, `J`: metric oscillations, density, Hamiltonian, with the shifts.
-/
structure Pass [Finite i] (s : Step i) (prev : Clock i → Layer)
    (g F : MF) (H : OH) (Y A : MP i) (J : OP i) : Prop where
  regularY : ∃ w, UniformZ w Y
  regularA : ∃ w, UniformZ w A
  mean_zero : Clock.mean Y = 0
  mean : Clock.mean A = F
  vac : s.vac g Y (Clock.osc A)
  opt : s.opt g Y J H
  peel (t : Clock i) : prev t (g + freeze Y t) (freeze A t) (freeze J t)

/-- Layer obtained by one extension. The preceding layer can already
depend on the shifts here; e.g. faster wave programs can be encoded with
a slower tone modulation. -/
def more [Finite i] (s : Step i) (prev : Clock i → Layer) : Layer :=
  fun g F H => ∃ Y A J, Pass s prev g F H Y A J

/-- Successive layers of a tower of axes. `base` is typically obtained
from the bare operators (Einstein density of a metric, quadratic
Hamiltonian of a metric), allowing small errors. -/
def tower [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]
    (base : Clocks ι → Layer) (steps : (a : α) → Clocks ι → Step (ι a))
    (s : Set α) : Clocks ι → Layer :=
  Clocks.fold (fun a prev θ => more (steps a θ) (fun t => prev (Function.update θ a t))) s base

section Tower
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]
variable (base : Clocks ι → Layer) (steps : (a : α) → Clocks ι → Step (ι a))

@[simp]
theorem tower_empty : tower base steps ∅ = base := Clocks.fold_empty _ _

theorem tower_Iic (a : α) (θ : Clocks ι) :
    tower base steps (Set.Iic a) θ =
    more (steps a θ) (fun t => tower base steps (Set.Iio a) (Function.update θ a t)) := by
  rw [tower, Clocks.fold_Iic]
  rfl
end Tower

/-! ## Axis primitives -/

/-- Density or metric profile with arbitrary extra arguments. -/
abbrev Profile (θ : Type) := θ × K4 → KM

/-- Linear inversion primitives `T`, `C`, kept as unbundled functions
(the good domains matter). Typically `T` inverts a leading operator `D`
and `C = T ∘ D`, with possibly tapers, etc. Used on one axis and also
for their extensions acting with other clocks present. In the vacuum rule
we will want a normalized equation

`Y = C Y - T F + seed`

(perhaps to some prescribed precision) with `F` the oscillatory part
of the density. `seed` can include prescribed source terms etc.
This has a uniqueness mechanism because of a gain from `C - T ∘ L`
with `L` the linearization.
-/
structure Ops (θ : Type) where
  T : Profile θ → Profile θ
  C : Profile θ → Profile θ

/-- Good domains for the operators. -/
structure Zone (θ : Type) where
  /-- Admissible metrics for linearization estimates. -/
  gw : MF → Prop
  saneY : Profile θ → Prop
  saneF : Profile θ → Prop

/-- Act on a single clock in a larger family. The input family of operators
should normally depend only on slower shifts. -/
def Ops.act [DecidableEq α] (a : α) (u : Clocks ι → Ops (Clock (ι a))) : Ops (Clocks ι) where
  T := Clocks.act a (fun θ => (u θ).T)
  C := Clocks.act a (fun θ => (u θ).C)

/-- Good domains formed by testing slices. -/
def Zone.act [DecidableEq α] (a : α) (v : Clocks ι → Zone (Clock (ι a))) : Zone (Clocks ι) where
  gw g := ∀ θ, (v θ).gw g
  saneY Y := ∀ θ, (v θ).saneY (Clocks.focus a Y θ)
  saneF F := ∀ θ, (v θ).saneF (Clocks.focus a F θ)

end Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
