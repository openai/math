module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Signals

Signals in a Bose system: a polynomial for each label. A few pointwise algebra maps
used throughout ERH Chapters on pressure and its applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Signals over the coefficient ring `R`, indexed by labels `L`, in row variables `X`. -/
abbrev Signal (R L X : Type) [CommRing R] := L → MvPolynomial X R

namespace Signal

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]

/-- Include ordinary signals (functions on labels) as signals. -/
def C : (L → R) →ₐ[R] Signal R L X :=
  AlgHom.pi fun l =>
    (Algebra.ofId R (MvPolynomial X R)).comp (Pi.evalAlgHom R _ l)

theorem C_apply (f : L → R) (l : L) :
    C (X := X) f l = MvPolynomial.C (f l) := rfl

/-- A row variable as a signal. -/
def var (x : X) : Signal R L X := fun _ => MvPolynomial.X x

theorem var_apply (x : X) (l : L) :
    var (R := R) x l = MvPolynomial.X x := rfl

/-- Rename row variables. -/
def rename (f : X → Y) : Signal R L X →ₐ[R] Signal R L Y :=
  AlgHom.pi fun l => (MvPolynomial.rename f).comp (Pi.evalAlgHom R _ l)

theorem rename_apply (f : X → Y) (z : Signal R L X) (l : L) :
    rename f z l = MvPolynomial.rename f (z l) := rfl

/-- Change the coefficient ring. -/
def map (f : R →+* S) : Signal R L X →+* Signal S L X :=
  RingHom.pi fun l => (MvPolynomial.map f).comp (Pi.evalRingHom _ l)

theorem map_apply (f : R →+* S) (z : Signal R L X) (l : L) :
    map f z l = MvPolynomial.map f (z l) := rfl

/-- Pull back on labels. -/
def comap (f : L' → L) : Signal R L X →ₐ[R] Signal R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)

theorem comap_apply (f : L' → L) (z : Signal R L X) (l : L') :
    comap f z l = z (f l) := rfl

@[simp]
theorem rename_id (z : Signal R L X) : rename id z = z := by
  funext l
  simp [rename_apply]

theorem rename_rename (f : X → Y) (g : Y → Z) (z : Signal R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPolynomial.rename_rename _ _ _

theorem map_rename (f : X → Y) (g : R →+* S) (z : Signal R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => MvPolynomial.map_rename _ _ _

theorem comap_rename (f : X → Y) (g : L' → L) (z : Signal R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl

@[simp]
theorem rename_C (f : X → Y) (z : L → R) : rename f (C z) = C z :=
  funext fun _ => MvPolynomial.rename_C _ _

@[simp]
theorem rename_var (f : X → Y) (x : X) :
    rename (R := R) (L := L) f (var x) = var (f x) :=
  funext fun _ => MvPolynomial.rename_X _ _

@[simp]
theorem map_C (f : R →+* S) (z : L → R) : map (X := X) f (C z) = C (f ∘ z) :=
  funext fun _ => MvPolynomial.map_C _ _

@[simp]
theorem map_var (f : R →+* S) (x : X) : map (L := L) f (var x) = var x :=
  funext fun _ => MvPolynomial.map_X _ _

@[simp]
theorem comap_C (f : L' → L) (z : L → R) : comap (X := X) f (C z) = C (z ∘ f) := rfl

@[simp]
theorem comap_var (f : L' → L) (x : X) : comap (R := R) f (var x) = var x := rfl

/-- A linear combination, with constant coefficients. -/
def lin {ι : Type} [Fintype ι] (a : ι → R) (z : ι → Signal R L X) : Signal R L X :=
  ∑ i, a i • z i

@[simp]
theorem rename_lin {ι : Type} [Fintype ι] (f : X → Y)
    (a : ι → R) (z : ι → Signal R L X) :
    rename f (lin a z) = lin a (fun i => rename f (z i)) := by
  simp [lin]

end Signal

end OAI.NumberTheory.ExtendedRiemannHypothesis
