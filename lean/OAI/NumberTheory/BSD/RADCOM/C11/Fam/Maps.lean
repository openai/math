module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Op
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Defs

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG Sheet
open CategoryTheory

variable {k : Type} [Field k] {X Y Z : Space k}

namespace Spot

/-- Viewing an operator point as extending another along `π`. -/
structure Map (P : Spot X) (Q : Spot Y) (π : Y ⟶ X) where
  φ : P.A →ₐ[k] Q.A
  compat : Spec.map φ ≫ P.y = Q.y ≫ π

namespace Map

variable {P : Spot X} {Q : Spot Y} {π : Y ⟶ X} (m : P.Map Q π)

/-- How to pull functions on the actor affine. -/
abbrev comap : P.aff.Fn →ₐ[k] Q.aff.Fn := (Spec.map m.φ).comap

theorem frame {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Bundle X ι} {e : Matrix ι ι P.aff.Fn} (he : P.Frame V e) :
    Q.Frame (V.pull π) (e.map m.comap) := by
  change (V.pull (Q.y ≫ π)).Frame _
  rw [← m.compat]
  exact he.pull (Spec.map m.φ)

theorem lframe {L : Line X} {s : P.aff.Fn} (hs : P.LFrame L s) :
    Q.LFrame (L.pull π) (m.comap s) := by
  change (L.pull (Q.y ≫ π)).Frame _
  rw [← m.compat]
  exact hs.pull (Spec.map m.φ)

end Map
end Spot

namespace Op
variable {C : Sheet} [C.Linear k] {W₁ W₂ W : C.Ob}

/-- The family on Y restricts along π to the one on X, via
the carrier isomorphism f. -/
structure Along (P : Op W₁ X) (Q : Op W Y) (π : Y ⟶ X)
    (f : C.Arr) extends Spot.Map P.toSpot Q.toSpot π where
  on : f :ₒ W₁ ⟶ W
  iso : f.Iso
  natural (a : P.A) : f ⊚ (P.act a).arr = (Q.act (φ a)).arr ⊚ f

/-- Specified product compatibility (for boxes). -/
structure Joins [C.Tensor] (P : Op W₁ X) (Q : Op W₂ Y) (R : Op W Z)
    (π : Z ⟶ X) (π' : Z ⟶ Y) (f : C.Arr) where
  on : f :ₒ W₁ * W₂ ⟶ W
  iso : f.Iso
  left : P.Map R.toSpot π
  right : Q.Map R.toSpot π'
  natural_left (a : P.A) : f ⊚ ((P.act a).arr * W₂.id) = (R.act (left.φ a)).arr ⊚ f
  natural_right (b : Q.A) : f ⊚ (W₁.id * (Q.act b).arr) = (R.act (right.φ b)).arr ⊚ f

variable (P : Op W X)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Arrow evaluating a bundle hom. Use stacks with parts W. The source
is the evaluation stack's total (W-amplification for a bundle V).
Input frames identify evaluations with W-columns.
This works in particular for line bundles using a singleton stack on W. -/
def arr (s : C.Stack ι) (t : C.Stack κ)
    (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) :
    C.Arr :=
  s.opMat t (P.mat e e' f)

@[simp] theorem src_arr (s : C.Stack ι) (t : C.Stack κ)
    (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) :
    (P.arr s t e e' f).src = s.total := rfl

@[simp] theorem tgt_arr (s : C.Stack ι) (t : C.Stack κ)
    (e : Matrix ι ι P.aff.Fn) (e' : Matrix κ κ P.aff.Fn) (f : Matrix κ ι X.Fn) :
    (P.arr s t e e' f).tgt = t.total := rfl

end Op

section Pi

variable {Ω : Type}

/-- The operator point of an array of k-points (without the action). -/
def piSpot (x : Ω → X (LR.of k k)) : Spot X where
  A := Ω → k
  y := Spec.chart (R := fun _ => LR.of k k) x
  ff := Space.FF.spec_pi (fun _ : Ω => LR.of k k)

variable {C : Sheet} [C.Linear k] {W : C.Ob}

/-- The operator point of an array of k-points. -/
def piOp (x : Ω → X (LR.of k k)) (act : (Ω → k) →ₐ[k] W.End) : Op W X where
  toSpot := piSpot x
  act := act

variable (x : Ω → X (LR.of k k)) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Frame arising from actual evaluations at the array. -/
def piFrame (V : Bundle X ι) : Matrix ι ι (Spec k (Ω → k)).Fn :=
  Bundle.piFrame (fun _ => LR.of k k) (V.pull (piSpot x).y)

def piLFrame (L : Line X) : (Spec k (Ω → k)).Fn :=
  piFrame x L.bundle () ()

theorem piFrame_spec (V : Bundle X ι) : (piSpot x).Frame V (piFrame x V) :=
  Bundle.frame_piFrame (fun _ : Ω => LR.of k k) (V.pull (piSpot x).y)

theorem piLFrame_spec (L : Line X) : (piSpot x).LFrame L (piLFrame x L) :=
  Line.Frame.bundle_iff.mp (piFrame_spec x L.bundle)

end Pi

end OAI.NumberTheory.BSD.RADCOM.C11
