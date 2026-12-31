module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Pre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.United
public import OAI.NumberTheory.Langlands.AbelEnd

/-!
# Script mounting interface
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount

open ArithmeticGeometry.Langlands

open TP.Script Spec

/-- If we have arithmetic stencils on all meshes and a join, then
we have a Laurent realization. -/
def MountAPI : Prop :=
  ∀ {R : LAND.Region} {Good : (A : Type) → [Ring A] → Prop}
    {n : ℕ} [NeZero n]
    {T : Type} {p : Plan n T} {B : T → Box (Axes n)} {E : Set (Word T)} {D : ℝ}
    {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Module ℝ P] [Poles P]
    {b : Join.Piers P}
    {C : Ac.{0}} [Abel C] {Y : Grid C (Fin n → P)},
  (∀ c : Script.StageCat, R c.cat → ∀ X : c.cat, 0 < len c.cat X → Good (Mor X X)) →
  p.Valid B → 1 ≤ D →
  (∀ d, b.mass d = Poles.width d) →
  (∀ h, b.pin (h • Pin.H) = Poles.box (h,0)) →
  Join.United R b Y →
  (∀ N, 0 < N → Pre p B E b.pin Y N D) →
  Realizable Good B E

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount
