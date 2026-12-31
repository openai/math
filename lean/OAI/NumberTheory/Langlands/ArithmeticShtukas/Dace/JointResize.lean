module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.JointYear

/-!
# Getting ready at the joint layout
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

variable {t : Twin}

lemma rigged (h : ∃ s, Tide.Ready (x := a.raw) a.U a.btn s t a.recd) :
    Rigged a t := by
  obtain ⟨s, h⟩ := h
  obtain ⟨d, x, y, z⟩ := h.age
  let l := a.plan (joint r)
  have g : ∀ᶠ i in a.U.f, (l i).Valid := .of_forall fun _ => joint_valid r
  exact ⟨s, h.good,
    ⟨d, x.resize l g, y.resize l g, z.resize l g⟩,
    h.left, h.right, h.fluid, h.wide, h.onTokens, h.split⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
