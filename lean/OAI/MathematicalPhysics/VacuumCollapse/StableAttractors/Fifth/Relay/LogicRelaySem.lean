module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TwistScreen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Relay gates admit screen and relay transmission rules

Local lemmas for applying the Beam/Circuit APIs along a relay line:
the static certificate for one hop implies `RelayLink` and
`SingleScreen` (at every width bound on the lower mismatch;
it vanishes).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

variable [Epoch]

theorem Hop.isRelay [Cur] (h : Hop) :
    h.gate.IsRelay row (leaf 0) where
  row := ⟨[], Finset.mem_singleton_self _, rfl⟩
  only := by
    rintro _ ⟨k, hk, rfl⟩
    rw [keys, Finset.mem_singleton] at hk
    subst k; rfl
  signal := by decide
  strong := by
    intro a ha ne
    obtain ⟨i, rfl⟩ := ((h.mem_ins a).mp ha).resolve_left ne
    rw [consumes_leg]
    rfl

theorem HopPass.link {h : ℋ Hop} (hh : HopPass h) :
    RelayLink h.gate [] (leaf 0) where
  key := Ev.all (Finset.mem_singleton_self _)
  relay := Ev.all h.isRelay
  zone := hh.ends.mono (fun he => he.zone)
  link := Ev.all h.out_mem

omit [Epoch] in
theorem Config.legLabel (c : ℋ Config) (a : ℋ Addr) :
    ∃ j : Far.RayId 3, Ev (c.label a = c.P.atLeg j) := by
  by_cases ho : Ev (a = row.out)
  · exact ⟨none, by evt [ho]; rw [ho, label_out]; rfl⟩
  by_cases h1 : Ev (a = leaf 1)
  · exact ⟨some 1, by evt [h1]; rw [h1, label_leaf]; rfl⟩
  by_cases h2 : Ev (a = leaf 2)
  · exact ⟨some 2, by evt [h2]; rw [h2, label_leaf]; rfl⟩
  refine ⟨some 0, ?_⟩
  rw [← Ev.not_iff] at ho h1 h2
  evt [ho, h1, h2]
  rw [label, ite_eq_right ho, bundle, ite_eq_right h1, ite_eq_right h2]; rfl

theorem HopPass.screen {h : ℋ Hop} (hh : HopPass h) (x : ℝ) :
    SingleScreen x h.gate [] h.cfg.τ := /-impl-/ by
  refine ⟨⟨hh.cfg.τ, ?_, ?_⟩, 0, 0, .zero, ?_⟩
  · intro a _
    obtain ⟨j, hj⟩ := Config.legLabel h.cfg a
    refine (hh.cfg.gap j).congr ?_
    evt [hj]; rw [Hop.label, hj]
  · intro a _
    obtain ⟨j, hj⟩ := Config.legLabel h.cfg a
    evt [hj, hh.cfg.positive j] with hj hj'
    rw [Hop.label, hj]
    exact hj'
  · evt [hh.mismatch] with hm
    funext z
    rw [hm, Quad4.screen_eval]
    simp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
