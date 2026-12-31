module

public import OAI.NumberTheory.Langlands.Wires.Tau
public import OAI.NumberTheory.Langlands.Wires.Running.Active

/-!
# Bundled rich through environment

A bundle for a common list of structures on through windows, especially
when doing repetitions of varying data. This is the **running** setting:
activity, storage, handles (battery liberation); rank and length.
Optional central scalars.

We choose universes zero here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- A rich running through environment. -/
structure Cloud where
  N : Ac.{0}
  C : Ac.{0}
  [tensor : Tensor N]
  [abel : Abel C]
  [measured : Measured C]
  [depths : Depths C]
  W : Wires N C
  [rich : W.Rich]
  S : Store.{0}
  [directed : DirectedStore S]
  R : W.Running S
  handles : R.HasHandles

namespace Cloud

attribute [instance] tensor abel measured depths rich directed

/-- Optional central depth scalars in a cloud. -/
class Central (B : Cloud) extends Tau B.C where
  tau_range' (s : ℝ) (X : B.C) : (tau s X).range = Depths.D s X
  tau_ker' (s : ℝ) (X : B.C) : (tau s X).ker = Depths.K s X
  wr' (d s : ℝ) (X Y : B.N) :
    (B.R.activeAt d).wr (tau s (B.W.eval d X)) Y = tau s (B.W.eval d (X ⊗ₒ Y))
  move' (d s : ℝ) (m : B.S.Move) (X : B.N) :
    (B.R.storedAt d).move m (tau s (B.W.eval d X)) = tau s (B.W.eval d X)

variable (B : Cloud) [Central B]

instance : TauDepth B.C where
  tau_range := Central.tau_range'
  tau_ker := Central.tau_ker'

@[simp]
lemma scalar_wr (s : ℝ) (X Y : B.N) :
    B.R.active.wr (B.W.scalar s X) Y = B.W.scalar s (X ⊗ₒ Y) := by
  apply B.W.coeff_ext
  intro d
  simp only [Wires.Running.coeff_wr, Wires.coeff_scalar]
  exact Central.wr' ..

@[simp]
lemma scalar_move (s : ℝ) (m : B.S.Move) (X : B.N) :
    B.R.stored.move m (B.W.scalar s X) = B.W.scalar s X := by
  apply B.W.coeff_ext
  intro d
  simp only [Wires.Running.coeff_move, Wires.coeff_scalar]
  exact Central.move' ..

end Cloud
end OAI.NumberTheory.Langlands
