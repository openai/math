module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Abundant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Storefront
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Flush
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.PressLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.JointResize
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Foundation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Spoils

/-!
# Activating the vertical comparison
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

theorem Abundant.stores [Db.Law] [a.U.CI] [InkLaw]
    (h : Abundant σ ρ Ω) : Stores σ ρ Ω where
  rigged := h.rig
  flush := h.flush
  mint := InkLaw.good a.br
  calm := h.flat.calm
  jack w := (h.money w).jackpot h.funds (InkLaw.good a.br)

variable [DayLaw] [CastLaw] [CanvasLaw] [Test.OperatorLaw] [Bear.PressLaw]

private theorem abundant [a.U.CI]
    (ready : ∃ s, Tide.Ready (x := a.raw) a.U a.btn s t a.recd)
    (sound : σ.Sound) (live : Live (station a t.face) ρ σ.Wide)
    (x : ρ.Bountiful (station a t.face) (a.raw.viewer a.recd) σ.Wide (station a t.fx))
    (y : ρ.Bountiful (station a t.face) (a.raw.viewer a.recd) σ.Wide (station a t.fy)) :
    Abundant σ ρ Ω := by
  have b := rigged ready
  refine ⟨b, flush b, flat b, funds a, sound, live, fun v => ?_⟩
  obtain ⟨_, z⟩ := b
  exact spoils (Bear.PressLaw.press z sound live x y Ω (vertex (header v)))

theorem Ticket.abundantBoth [a.U.CI] [o.U.CI] (h : Ticket e σ ρ τ) (Ω : M) :
    Abundant σ ρ Ω ∧ Abundant σ τ Ω :=
  ⟨abundant h.readyLeft h.sound h.liveLeft h.leftX h.leftY,
   abundant h.readyRight h.sound h.liveRight h.rightX h.rightY⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
