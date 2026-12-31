module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelMemoryData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelMemory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondKernelSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Bounded pinned macro response

The pin problem has forces starting at positive times (more precisely
vanishing through time zero) and needs solutions of the same rhythm.

This retarded solver on the full play applies when the unstable seam
coordinates are already bounded. If the station is stable there are no
such coordinates. Uses history bounds and the wedge regularity upgrade;
away from the deck a run-tail repair gives the ambient extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.MacroForce

set_option autoImplicit false

public section
noncomputable section

open ER Kernel Station Tail Aug Set

variable {c : Source.Config} {j : Job c} {K : Scale} {f : ℋ TenF}
local notation "p" => (j.root.orbit)

theorem pin_start (h : MacroForce j K true f) :
    Ev (During (Ici 0) f) := /-impl-/
  h.rhythm.mono fun h' x hx => h' x (not_le.mp hx).le

theorem pin_pay (h : MacroForce j K true f) :
    Payable c K.g true f := /-impl-/ by
  obtain ⟨M, hM, hb⟩ := h.cost
  refine ⟨?_, M, hM.dom.congr_right (.all (Real.rpow_zero _)), hb⟩
  evt [hb, h.pin_start] with h1 h2
  exact ⟨⟨_, h1.lower (by unfold forceReg; omega)⟩, 0, h2⟩

variable [c.Ready]

/-- Bounded means unit cost in the gauge. -/
theorem restore_pinned (h : MacroForce j K true f) (hg : Ground j)
    (hu : ∀ n : ℋ ℤ, K.g.Dom ((p).seamU ((p).ret f) n) 1) :
    Restoration j K true f 0 (extendRun j.base ((p).ret f)) := /-impl-/ by
  have hs := hg.deck.good
  have hp := hs.host.dynamics
  have hy := h.pin_pay
  have hr : Ev ((p).Same (Iic 0) ((p).ret f) 0) := by
    evt [hy.ret, h.pin_start] with hf ha
    exact hp.ret_start hf ha
  constructor
  · evt []; exact ⟨Source.Valid.zero, by simp⟩
  · exact fun _ => by evt []; rfl
  · exact fun _ => .zero
  · evt [hr] with h0
    exact fun y hy => hg.deck.extend_zero y fun z hz ht => h0.g
      ((Play.Charts.lab _).mpr ⟨hg.deck.domain_subset hz, ht.trans hy⟩)
  · exact hr.mono fun h0 t ht => h0.slots (show t ∈ Iic 0 from ht)
  · evt [hy.ret] with h1
    exact hg.deck.extend_lin Past.univ (hg.deck.restrict_lin (hp.ret h1).lin)
  · constructor
    · have hm := hs.memory.bounded hy hu
      exact hg.deck.upgrade (Envelope.one _ hs.source.pos.le _)
        (hg.deck.restrict_history (hm.history hs _)) h.smooth.now
    · obtain ⟨M, -, hb⟩ := hy.bd
      evt [hy.ret, h.pin_start, hb, h.smooth.classic] with hy ha hb hw
      intro t
      -- For the smoothness clause on each individual history,
      -- use finite-time bounds only. Freeze f across the inner Cur.
      let f₀ : TenF := f
      let M₀ : ℝ := M
      have hm := hs.memory.ret (G := .ordinary) (high := true) (f := f₀)
        ⟨.all hy, M₀, .const _, .all hb⟩ 0 (.all ha) t
      exact hg.deck.upgrade (Envelope.one _ hs.source.pos.le _)
        (hg.deck.restrict_history (hm.history hs _)) (hw t)

theorem restore_pin_stable (h : MacroForce j K true f)
    (hg : Ground j) (hs : j.root.Stable) :
    ∃ x, Restoration j K true f 0 x := /-impl-/ by
  have hp := hg.deck.good.host
  have := hp.unstable_finite
  have := Module.finrank_zero_iff.mp (hp.stable_iff_dim.mp hs)
  refine ⟨_, h.restore_pinned hg fun _ => Gauge.Dom.zero.congr ?_⟩
  evt []
  exact Subsingleton.elim ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.MacroForce
