module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Aligned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

-- internal

/-!
# Metric estimates even at the tail

Low-order bounds and temporal safety for the base metric used in
focused constructions. Uniform even for points escaping to infinity,
by compactness modulo echoes. Applies to both `s.orbit.g` in lab and
`s.orbit.pull` in the aligned frame; for the latter the deck's extra
pose regularity saves the derivative we'd otherwise have to charge
for the pullback.

See `Good.lab_origin` and `Deck.pull_origin`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Aug Cyl Set ER

variable {c : Source.Config}

namespace Aug.Play
variable {p : Play c}

theorem Solves.pull_reg [c.Ready] (h : p.Solves) : COn ↑(mid c - 1) p.pull p.D := /-impl-/
  fun _ hx => cAt_tensor_iff.mp (h.pull_temporal hx).smooth

end Aug.Play

namespace Station

-- begin internal

private theorem origin {L : ℝ} (hl : 0 < L) {g : TenF} {k : ℕ∞}
    (hp : Periodic g L) (hr : COn k g (tube 1))
    (ht : ∀ x ∈ tube 1, Temporal (unpack (g x)))
    {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym k g x 1 1 ∧ ∃ z, Cv (g x) z ∧ Temporal (unpack z) := by
  obtain ⟨z, hz, hh⟩ := (PeriodCompact.tube hl _).jet_limit (Ev.all hp)
    (fun _ _ _ hy => CvJet.fixed (hr _ hy)) hx
  exact ⟨hh.sym, _, hh.val, ht z hz.1⟩

-- end internal

variable [c.Ready] {s : Station c} {D : Wedge.Drum} {x : ℋ (X 4)}

-- begin internal

private theorem temporal_mid (h : s.Deck D) {x : X 4} (hx : x ∈ tube 1) :
    TemporalAt (mid c) (tensor s.orbit.pull) x := by
  rw [s.orbit.tensor_pull]
  exact h.good.solves.aligned_temporal_of_charts le_rfl (h.charts.lower le_top) hx

-- end internal

theorem Deck.pull_mid (h : s.Deck D) :
    COn (mid c) s.orbit.pull (tube 1) := /-impl-/
  fun _ hx => cAt_tensor_iff.mp (temporal_mid h hx).smooth

theorem Good.lab_origin (h : s.Good) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym (mid c) s.orbit.g x 1 1 ∧ ∃ z, Cv (s.orbit.g x) z ∧ Temporal (unpack z) := /-impl-/ by
  refine origin h.pos h.solves.periodic.g h.inner (fun y hy => h.solves.sol.ok.temporal y ?_) hx
  rw [Play.Charts.lab, h.domain]
  exact ⟨hy, trivial⟩

theorem Deck.pull_origin (h : s.Deck D) (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym (mid c) s.orbit.pull x 1 1 ∧
      ∃ z, Cv (s.orbit.pull x) z ∧ Temporal (unpack z) := /-impl-/
  origin h.good.pos h.good.solves.pull_periodic h.pull_mid
    (fun _ hy => (temporal_mid h hy).eventually_temporal.self_of_nhds) hx

end Station

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
