module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Strong
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Detect
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.TwinSlide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Canon

/-!
# Vertical assembly, given earning at canonical stamps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

variable {t : Twin}

variable {ρ : Jacquard a M} {Ω : M} {σ : Strait t}
    {v : JointWord a t} {k : Chest M v}

/-- Conditions for vertical assembly. -/
structure Stores (σ : Strait t) (ρ : Jacquard a M) (Ω : M) : Prop where
  rigged : Rigged a t
  flush : Flush a t
  mint : a.br.mint.Good 1
  calm : Calm a t.face
  jack {ℓ} : σ.Wide ℓ → Jackpot ρ Ω t.face ℓ

theorem Chest.Strong.keeper (s : Stores σ ρ Ω)
    (g : k.Strong σ ρ Ω) : ∃ ds, (k.keep ds).Valid σ ρ Ω :=
  ((g.full s.flush s.mint).slide s.calm (twin_slide s.rigged) s.jack).keeper s.calm s.jack

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
