module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Money
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.JointYear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Waveless
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.Economy
import OAI.NumberTheory.Langlands.CatClimb

/-!
# Financial footing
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

open scoped Wage in
theorem funds (a : Room K r) [a.U.CI] : Funds a where
  complete := inferInstance
  collects := by
    intro _ _ _ _ _ _ h
    exact h.assembles (UFrame.ranked_climb a.U (fun i => ((a.raw.lamp a.recd) i).H.C)) _

theorem flat (k : Rigged a t) : Flat a t.face := by
  obtain ⟨_, g⟩ := k
  obtain ⟨_, _, _, h⟩ := g.age
  have base := steady_of_age h
  refine ⟨fun b => b.mini base, ?_⟩
  intro b c f ℓ hb m
  have tiny : HasRoom a.U (a.raw.lamp a.recd) b :=
    (Brine.short_iff _).mp (hb.mini base)
  obtain ⟨_, _, _, s⟩ := hb
  have n := m.neutral base s
  have bal : ∀ i, ((a.raw.lamp a.recd) i).Balanced := h.lamp
  exact (Tape.neutral_iff_meal (s := station a t.face) bal tiny ((n.room bal).mp tiny) f).mp n

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
