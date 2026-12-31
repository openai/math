module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Lodge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Lane.ClearLane

/-!
# Lane lookout in polar coordinates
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

namespace Hall

variable {T : WireSys W.bg.N}
    (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S)
    (μ : (W.parquet S s).Spec T)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (r : Mission.Run (fun _ : I => T) (W.o e.d hd) (W.scope e.d hd)
      (fun _ => g.slot (W.scope e.d hd)))

namespace Lane

variable {W U e hd hs μ x r} (h : Lane W U e hd hs μ x r)
include h

lemma sharp :
    ∀ᶠ i in U.f, Venue.Limit (r i).U x.shape.slots
      (fun j => ((r i).terrain j).venue) (e.skyline (W.scope _ hd) x U).venue :=
  h.rows.mono fun _ hi => hi.2.venue

lemma polar (w) : (W.lookout U e hd x r w).Polar U x.shape where
  works := h.works
  climate := h.climate
  fits := h.eligible.skyline_fits _
  halo _ _ := g.slotNest_halo _
  sharp := h.sharp

end Lane

omit [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] in
lemma tint_straight {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [Evaluators K] (d : Donor K) :
    (Excursion.straight g s I d).tint x U =
      fun c => U.f.limUnder (x.col c) := by
  funext c
  unfold Excursion.tint
  congr 1
  funext i
  exact Excursion.hue_straight d i _

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
