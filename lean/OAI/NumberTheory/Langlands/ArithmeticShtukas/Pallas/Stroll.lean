module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Pitch

/-!
# Common lobbies on the straight
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Pallas

open Hall

lemma lift_straight (d : Donor W.T.K) :
    (Excursion.straight g s I d).Lift U (Bandstand.rep W.T g) 1 where
  lim := ⟨1,tendsto_const_nhds⟩
  rep := .of_forall fun i a => by
    have : (Excursion.straight g s I d).curr i a = 1 := by
      simp [Excursion.straight,Excursion.curr]
    rw [this]
    change Bandstand.rep W.T g 1 1
    exact ⟨1, map_one _, by rw [map_one,map_one,inv_one]⟩

variable [HaveKinematics] [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K]
    [VelocityKit.{0}] [W.ConcertLaw] [HasDonors g W.T.K]

theorem stroll (edge : ∀ {I : Type} (U : UFrame I) (S), g.S₀ ⊆ S → g.EdgeLaw S U.f) :
    W.Stroll where
  shares S hS s _ U d hd hs d' hd' hs' :=
    rig_shares (edge U S hS) hs hs' (W.lift_straight U d)
      (W.lift_straight U d') (fun _ => .inl (fun _ _ => rfl))
  lodge S hS s _ U x hx := by
    obtain ⟨L,hL,_⟩ := hires W U x hS hx
    exact ⟨L,fun d _ _ _ h => h.pitch (edge U S hS) (W.lift_straight U d) hL⟩

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
