module

public import OAI.NumberTheory.BSD.C07.Profile.Masks
public import OAI.NumberTheory.BSD.C03.Regular
public import OAI.NumberTheory.BSD.Prob.Label.Proj

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}

namespace BDiag

variable (x : RDiag A pr) (v : A.Place)

/-- Two crossings with an arrow inserted in the middle. -/
def roundTrip (d : ℝ) (B C D : Box) (w : ℝ)
    (f : v.R d (x.slot C w) ⟶ₒ v.R d (x.slot C w)) :
    v.R d (x.slot B w) ⟶ₒ v.R d (x.slot D w) :=
  (x.cross v d C D w).comp (f.comp (x.cross v d B C w))

end BDiag

namespace Masks

variable {G : PhaseGroup} {x : RDiag A pr} (M : Masks x G)

abbrev sProj (v : A.Place) (d : ℝ) (B : Box) (w : ℝ) (s : Set (Z G)) :
    v.R d (x.slot B w) ⟶ₒ v.R d (x.slot B w) :=
  v.rhom d (x.slot B w) (x.slot B w) ((M.label B w).proj s)

/-- Adjacent-phase commutation in the intertwining format. -/
def CrossComm (V : PlaceEnv A pr) : Prop :=
  ∀ (p : pr) {i : ℤ} {d : ℝ}, 0 < d →
    ∀ {B C D : Box}, CrossAt p i d B C → CrossAt p (-i) d C D →
    ∀ (w : ℝ) {s t : Set (Z G)}, MeasurableSet s → MeasurableSet t →
    let v := V.place p
    let g := x.roundTrip v d B C D w (M.sProj v d C w t)
    g.comp (M.sProj v d B w s) = (M.sProj v d D w s).comp g

end Masks
end OAI.NumberTheory.BSD
