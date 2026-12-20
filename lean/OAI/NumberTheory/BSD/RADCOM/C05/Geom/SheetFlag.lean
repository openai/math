module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

/-!
# Flags on objects of a sheet

We use **typed** flags: `x : X.Flag`, containing cuts `Set.Iic X.full`.
This is an abbreviation of `OAI.NumberTheory.ShaFiniteness.F _`. For calculations in the sheet ambient
lattice use `x.atCut t : C.Cut`, coercing `cut x t` to that lattice.
Transport operations like `f.pushFlag Y x` take an explicit target object
(can use `_` if inferrable); this means calculations never need casts.
With these conventions one can compare flags even when object expressions
are not definitionally equal but provably the same:

* write `(∀ t, x.atCut t = y.atCut t)`;
* or `x.rebase Y = y`.

Prefer to work with equalities through `atCut` or other predicates not needing
dependently typed rewrites.

This file defines the types and some operations for CAT(0) flags in
complete sheets. For the general lattice theory see
`OAI.NumberTheory.ShaFiniteness.Flags.Canonical`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete]

/-- Flags over arbitrary lower intervals of the cut lattice. -/
abbrev Cut.Flag (U : C.Cut) := F (Set.Iic U)

/-- Flags on one object. -/
abbrev Ob.Flag (X : C.Ob) := X.full.Flag

variable {U V : C.Cut} {X Y : C.Ob}

/-- Upper cut, as an element of the whole ambient lattice. -/
def _root_.OAI.NumberTheory.ShaFiniteness.F.atCut (x : U.Flag) (t : ℝ) : C.Cut := (cut x t).1

export OAI.NumberTheory.ShaFiniteness.F (atCut)

theorem _root_.OAI.NumberTheory.ShaFiniteness.F.atCut_le (x : U.Flag) (t : ℝ) : x.atCut t ≤ U := (cut x t).2

theorem atCut_ext {x y : U.Flag} (h : ∀ t, x.atCut t = y.atCut t) : x = y :=
  cut_ext fun t => Subtype.ext (h t)

theorem le_iff_atCut {x y : U.Flag} : x ≤ y ↔ ∀ t, x.atCut t ≤ y.atCut t :=
  le_iff_cut

theorem atCut_antitone (x : U.Flag) : Antitone x.atCut :=
  fun _ _ h => (isFil_cut x).anti h

/-- Coerce (by meeting) to the indicated interval. -/
def Cut.bound (U A : C.Cut) : Set.Iic U := ⟨A ⊓ U, show A ⊓ U ≤ U from inf_le_right⟩

/-- Assemble a flag from cuts. -/
def Cut.ofCuts (U : C.Cut) (g : ℝ → C.Cut) : U.Flag :=
  assemble _ fun t => U.bound (g t)

/-- Assemble a flag from cuts in the object. -/
abbrev Ob.ofCuts (X : C.Ob) := X.full.ofCuts

/-- Push cuts along a given map. Use for appropriate `Push`es that stay below
the given endpoint. -/
def Cut.via (V : C.Cut) (f : C.Cut → C.Cut) (x : U.Flag) : V.Flag :=
  V.ofCuts fun t => f (x.atCut t)

/-- Reindex along a (possibly nondefinitional) equality X = Y. -/
def Ob.Flag.rebase (x : X.Flag) (Y : C.Ob) : Y.Flag :=
  Y.ofCuts x.atCut

theorem Cut.ofCuts_atCut (x : U.Flag) : U.ofCuts x.atCut = x := by
  simp only [ofCuts]
  have h : (fun t => U.bound (x.atCut t)) = cut x :=
    funext fun t => Subtype.ext (inf_eq_left.mpr (x.atCut_le t))
  rw [h]
  exact cut_ext fun t => congrFun (cut_assemble (isFil_cut x)) t

theorem atCut_rebase (x : X.Flag) (h : X = Y) (t : ℝ) :
    (x.rebase Y).atCut t = x.atCut t := by
  subst Y
  rw [Ob.Flag.rebase, Ob.ofCuts, Cut.ofCuts_atCut]

theorem Ob.Flag.rebase_eq_iff {x : X.Flag} {y : Y.Flag} (h : X = Y) :
    x.rebase Y = y ↔ ∀ t, x.atCut t = y.atCut t := by
  subst Y
  rw [rebase, Ob.ofCuts, Cut.ofCuts_atCut]
  exact ⟨by rintro rfl; exact fun _ => rfl, atCut_ext⟩

/-- Push by an epimorphism. `f : X → Y` and X.Flag. -/
def Arr.pushFlag (f : C.Arr) (Y : C.Ob) (x : U.Flag) : Y.Flag :=
  Y.ofCuts fun t => f.map (x.atCut t)

/-- Pull by a monomorphism. `f : X → Y` and Y.Flag. -/
def Arr.pullFlag (f : C.Arr) (X : C.Ob) (y : V.Flag) : X.Flag :=
  X.ofCuts fun t => f.comap (y.atCut t)

/-- Direct sum of flags. -/
def Ob.boxFlag (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) : (X ⊞ Y).Flag :=
  (X ⊞ Y).ofCuts fun t => X.box Y (x.atCut t) (y.atCut t)

end OAI.NumberTheory.BSD.RADCOM.Sheet
