module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.FleetArchive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PaceProof

/-!
# Quantitative archive

Estimates for controlled families. Configuration may change,
even the type of removal labels. The coefficient is fixed,
good outside the varying set of punctures.

Parameters `u v` as in `Ticks`. Budgets are exponential-linear in v.
As used with long horizons T and degree n,
`u = T+|n|`, `v = T+ell n`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Rope BSD.Bound P3.Vol Depth

variable {B : Basin} {I : Type} {u v : I → ℝ}

namespace Cove.Control
variable {c : I → Cove B}

theorem sailsL (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    (Y : Primary) {p : I → Place ℚ} (h : ExpLin v (fun i => (p i).size)) :
    Pond.Sails (pmSys _) u v (fun i => (c i).pmL Y (p i)) := by
  exact hc.sails_pmL ⟨hp,he⟩ Y h

theorem sailsY (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    {Y : Primary} (y : ∀ i, Entry (c i).S Y) :
    Pond.Sails (pmSys _) u v (fun i => (c i).pmY ⟨Y,y i⟩) := by
  exact hc.sails_pmY ⟨hp,he⟩ y

end Cove.Control

namespace Fleet.Control
variable {F : I → Fleet B} {n : I → ℤ} {Y Z : Primary}

theorem crew (h : Fleet.Control v F) (hp : Poly u v) (he : ExpLin v u)
    (hn : Poly u (fun i => n i)) (y : ∀ i, Entry (F i).S Y) :
    Lines.Crew u v n (fun i => (F i).lines ⟨Y,y i⟩) := by
  exact h.endpoints ⟨hp,he⟩ hn y

theorem slender (h : Fleet.Control v F) (hp : Poly u v) (he : ExpLin v u)
    (hn : Poly u (fun i => n i)) (y : ∀ i, Entry (F i).S Y) :
    Slender Ban.rank v (fun i => n i) (fun i => ((F i).lane ⟨Y,y i⟩ (n i)).seq.base) := by
  exact h.lane_slender ⟨hp,he⟩ hn y

theorem laneCoeff (h : Fleet.Control v F) (hp : Poly u v) (he : ExpLin v u)
    (hn : Poly u (fun i => n i)) (y : ∀ i, Entry (F i).S Y) (z : ∀ i, Entry (F i).S Z)
    (f : Y ⟶ Z) :
    Ticks u v 0 0 (fun i =>
      ((F i).laneCoeff (U := ⟨Y,y i⟩) (V := ⟨Z,z i⟩) ⟨f⟩ (n i)).mat) := by
  exact h.coeff_ticks ⟨hp,he⟩ hn y z f

end Fleet.Control

theorem pinned_flash (S : Finset Nat.Primes)
    {R : P2.Realization} {X Y : Calm R} (f : X ⟶ Y) :
    P5.Windows.Pinned ((beam _).map (flashMap S f)) := by
  exact (flash_single S f).beam.pinned ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
