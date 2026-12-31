module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Frame
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Expr
public import OAI.NumberTheory.Langlands.BlochKato.TP.BandDefs

/-!
# Spectral packet models
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

structure Model (C T X : Type) [AddCommGroup C] [Lattice C] [CommRing X] where
  B : Budget X C
  actor : T → X

variable {ι C T X : Type} [AddCommGroup C] [Lattice C] [CommRing X]

/-- Spectral silence: supported at radial zero in the sense of cuts. -/
@[expose] def Model.quiet (M : Model C T X) (x : X) : Prop :=
  ∀ b, 0 < b → M.B.cut b x = x

variable [Module ℝ C]

structure Model.Valid (M : Model C T X) (F : Frame ι C) (charge : T → C)
    (eqs : Set (Word T)) (bits : Prop) : Prop where
  reduced : ∀ x : X, x*x = 0 → x=0
  kill : ∀ i p, F.width i p < 0 → ∀ x ∈ M.B.box p, x=0
  actor_mem : ∀ t, M.actor t ∈ M.B.box (charge t)
  static : ∀ t, M.B.Static (M.actor t)
  solves : ∀ w ∈ eqs, w.eval M.actor = 0
  idem : bits → ∀ x, x*x=x → M.quiet x

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
