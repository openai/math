module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Strong
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Money

/-!
# Each side of Ticket pays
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

variable {t : Twin} {σ : Strait t} {ρ : Jacquard a M} {τ : Jacquard o M} {Ω : M}

structure Abundant (σ : Strait t) (ρ : Jacquard a M) (Ω : M) : Prop where
  rig : Rigged a t
  flush : Flush a t
  flat : Flat a t.face
  funds : Funds a
  sound : σ.Sound
  live : Live (station a t.face) ρ σ.Wide
  issue (v : JointWord a t) : ∃ k : Chest M v, k.Loaded σ ρ Ω

theorem Abundant.money (h : Abundant σ ρ Ω) {ℓ} (w : σ.Wide ℓ) :
    Money ρ Ω t.face ℓ :=
  Dace.money h.funds h.flat h.live w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
