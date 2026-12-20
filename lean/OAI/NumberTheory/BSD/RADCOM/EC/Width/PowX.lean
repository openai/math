module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.ColorCurve

/-!
# Powers

A power `E.powX A c` consists of arbitrary copies of E and of the
auxiliary curve, according to the color of each axis.
This file: just the space, projections, axis origin lines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable (E : Curve) (A : Type) [CommRing A] {B : Type} [CommRing B]
variable {ι κ : Type} (c : ι → Color)

/-- Power, definitional product. -/
abbrev powX : Space A := pi fun i => ((c i).curve E).X A

/-- Projection. -/
def axis (i : ι) : E.powX A c ⟶ ((c i).curve E).X A := proj _ i

/-- Single-axis line of width one. -/
def axisLine (i : ι) : Line (E.powX A c) :=
  (((c i).curve E).theta A).pull (E.axis A c i)

/-- Project to a family of axes. -/
def axes (f : κ → ι) : E.powX A c ⟶ E.powX A (c ∘ f) :=
  Hom.pi fun j => E.axis A c (f j)

@[simp] theorem axis_apply (i : ι) {R} (x : E.powX A c R) :
    E.axis A c i x = x i := rfl

@[simp] theorem axes_apply (f : κ → ι) {R} (x : E.powX A c R) (j : κ) :
    E.axes A c f x j = x (f j) := rfl

theorem axes_axis (f : κ → ι) (j : κ) :
    E.axes A c f ≫ E.axis A (c ∘ f) j = E.axis A c (f j) := rfl

theorem axes_axisLine (f : κ → ι) (j : κ) :
    (E.axisLine A (c ∘ f) j).pull (E.axes A c f) = E.axisLine A c (f j) := rfl

theorem axes_id : E.axes A c id = 𝟙 (E.powX A c) := rfl

theorem axes_comp {μ : Type} (f : κ → ι) (g : μ → κ) :
    E.axes A c f ≫ E.axes A (c ∘ f) g = E.axes A c (f ∘ g) := rfl

variable {A}

theorem base_powX (φ : A →+* B) : (E.powX A c).base φ = E.powX B c := rfl

theorem base_axis (φ : A →+* B) (i : ι) :
    (E.axis A c i).base φ = E.axis B c i := rfl

theorem base_axisLine (φ : A →+* B) (i : ι) :
    (E.axisLine A c i).base φ = E.axisLine B c i := rfl

theorem base_axes (φ : A →+* B) (f : κ → ι) :
    (E.axes A c f).base φ = E.axes B c f := rfl

variable {E c}

theorem axes_ext {Y : Space A} {f g : Y ⟶ E.powX A c}
    (h : ∀ i, f ≫ E.axis A c i = g ≫ E.axis A c i) : f = g :=
  Hom.ext _ _ fun x => funext fun i => congrArg (fun v => Hom.app v x) (h i)

end OAI.NumberTheory.BSD.RADCOM.Curve
