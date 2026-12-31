module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score

/-!
# Stage compiler API

A suitably strong reference voice yields a stage with score.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
open scoped Ac

variable {K : Ac.{0}} [Tensor K]

/-- Stage with specified angle index. -/
structure Backstage (σ : SpoolData K) (S : Store.{0}) {I : Type} (U : UFrame I) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [depths : Depths C]
  wires : Wires (U.spool fun _ => σ) C
  [rich : wires.Rich]
  run : wires.Running (U.store fun _ => S)
  handles : run.HasHandles
  weight (X) : wires.rank X = (U.spoolMass fun _ => σ).mass X

/-- An active library of through words with reference costs. -/
structure Library (_σ : SpoolData K) (S : Store.{0}) where
  D : Ac.{0}
  ob : AF K D
  active : Active ob
  stored : Stored S active
  cost {X Y} : Mor (ob X) (ob Y) → ℝ → ℝ

variable {σ : SpoolData K} {S : Store.{0}}

@[instance_reducible]
def Backstage.stage {I : Type} {U : UFrame I} [U.CI] (b : Backstage σ S U) :
    Stage σ S where
  I := I
  U := U
  __ := b

namespace Library

variable (P : Library σ S)

@[instance_reducible]
def motif : Motif σ S where
  Word X Y := Mor (P.ob X) (P.ob Y)
  cost f := P.cost f
  map f := P.ob.map f
  seq f g := f ≫ₐ g
  add f g := f + g
  wr f Z := P.active.wr f Z
  move m f := P.stored.move m f

structure Proper : Prop where
  moved (m : S.Move) {X Y} (f : P.motif.Word X Y) (d : ℝ) :
    P.cost (P.stored.move m f) d = P.cost f d
  handle (t : S.Region) (ht : S.Tiny t) :
    ∃ X, σ.mass X = 1 ∧ ∃ f : Mor (P.ob X) (P.ob X), P.stored.IsHandle t f

/-- Playback includes transfer of handles. -/
structure Plays (s : Stage σ S) extends s.Score P.motif where
  handle (X : s.D.N) (t : s.I → S.Region) (f : s.Line P.motif X X)
      (h : ∀ᶠ i in s.U.f, P.stored.IsHandle (t i) (f i)) :
    s.D.R.stored.IsHandle (s.U.cls t) (play X X f)

end Library

class CompilerKit : Prop where
  compile {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
    {P : Library σ S} (hp : P.Proper)
    {B : Cloud} {F : TFun K B.N} {v : P.motif.Voice B F} (hv : v.Strong)
    (size : ∀ r : ℝ, 0 ≤ r → ∃ X, σ.mass X = r)
    {I : Type} (U : UFrame I) [U.CI] :
    ∃ b : Backstage σ S U, Nonempty (P.Plays b.stage)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
