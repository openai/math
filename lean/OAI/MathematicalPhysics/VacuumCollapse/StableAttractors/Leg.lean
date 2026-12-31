module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.MetricCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitAperture
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitLegReg

-- internal

/-!
# Continuity and stability of ideal legs

Convergence of metrics (through 3 derivatives) and leg data gives
geometry convergence, and stability estimates between nearby leg data.

For a convenient API, this file reexports the
aperture definitions too. But here we focus on geometry; for aperture
convergence see e.g. `Leg.Converges.stencil` in `LegReg`.
These lemmas use `LegReg` (local smooth convergence);
the good geometry hypothesis (`Leg.Live`) is on the *limit* leg.

Here we use converging times. For the periodic station shift the leg
to bounded times with `l.shift` first.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg

set_option autoImplicit false

open Transmit

variable {l l' : ℋ Leg} {l₀ : Leg} {d : ℋ ℝ}
  {u θ : ℋ ℝ} {u₀ θ₀ : ℝ}
  {G : ℋ (X 4 → Mat 4)} {G₀ : X 4 → Mat 4}

theorem Converges.shift (h : Converges l l₀) {c : ℝ} (hd : Cv d c) :
    Converges (l.shift d) (l₀.shift c) := /-impl-/
  ⟨h.start.add hd, h.stop.add hd, h.t.add hd, h.z, h.F, h.turn, h.kick⟩

theorem Stable.shift (h : Stable l l' d) (e : ℋ ℝ) :
    Stable (l.shift e) (l'.shift e) d := /-impl-/
  let add {a b : ℋ ℝ} (hab : Ev (a = b)) : Ev (a + e = b + e) :=
    hab.mono fun h => congrArg (· + e) h
  ⟨add h.start, add h.stop, add h.t, h.z, h.F, h.turn, h.kick⟩

theorem Stable.symm (h : Stable l l' d) : Stable l' l d := /-impl-/
  ⟨h.start.mono (fun h => h.symm), h.stop.mono (fun h => h.symm), h.t.mono (fun h => h.symm),
   dom_symm h.z, dom_symm h.F, dom_symm h.turn, fun j => dom_symm (h.kick j)⟩

theorem Stable.converges (h : Stable l l' d) (hd : Cv d 0) (h' : Converges l' l₀) :
    Converges l l₀ := /-impl-/
  ⟨h'.start.congr_ev h.symm.start, h'.stop.congr_ev h.symm.stop, h'.t.congr_ev h.symm.t,
   cv_of_dom h.z hd h'.z, cv_of_dom h.F hd h'.F, cv_of_dom h.turn hd h'.turn,
   fun j => cv_of_dom (h.kick j) hd (h'.kick j)⟩

theorem Converges.stage (h : Converges l l₀) (hs : Ev (l.Stage u θ)) :
    ∃ u₀ θ₀, Cv u u₀ ∧ Cv θ θ₀ ∧ l₀.Stage u₀ θ₀ := /-impl-/ by
  have hub : Ev (u ∈ Set.Icc (l₀.start-1) (l₀.stop+1)) := by
    have ha : Ev (l₀.start-1 < l.start) := h.start.ev (lt_mem_nhds (sub_one_lt _))
    have hb : Ev (l.stop < l₀.stop+1) := h.stop.ev (gt_mem_nhds (lt_add_one _))
    evt [hs, ha, hb]
    exact ⟨ha.le.trans hs.1.1, hs.1.2.trans hb.le⟩
  obtain ⟨u₀, -, hu⟩ := exists_cv_mem isCompact_Icc hub
  obtain ⟨θ₀, hb, ht⟩ := exists_cv_mem isCompact_Icc (hs.mono fun h => h.2.1)
  refine ⟨u₀, θ₀, hu, ht,
    ⟨le_of_tendsto_of_tendsto h.start hu ?_, le_of_tendsto_of_tendsto hu h.stop ?_⟩,
    hb, fun e => ht.mem_closed isClosed_singleton ?_,
    fun e => ht.mem_closed isClosed_singleton ?_⟩
  · exact hs.mono fun h => h.1.1
  · exact hs.mono fun h => h.1.2
  · have he : Ev (u < l.t) := hu.eventually_lt h.t e
    evt [hs, he]
    exact hs.2.2.1 he
  · have he : Ev (l.t < u) := h.t.eventually_lt hu e
    evt [hs, he]
    exact hs.2.2.2 he

variable (h : Converges l l₀) (m : MetricCv G G₀) (h₀ : l₀.Live G₀)
include h m h₀

namespace Converges

theorem before : Cv (l.before G) (l₀.before G₀) := /-impl-/
  (h.calm m h₀).before.at_cv

theorem event : Cv (l.event G) (l₀.event G₀) := /-impl-/
  (h.calm m h₀).event.at_cv

theorem ruling : Cv (l.ruling G) (l₀.ruling G₀) := /-impl-/
  (h.calm m h₀).ruling.at_cv

theorem sweep (hθ : Cv θ θ₀) :
    Cv (l.sweep G θ) (l₀.sweep G₀ θ₀) := /-impl-/
  ((h.calm m h₀).sweep (.cv_const hθ)).at_cv

theorem pose (hu : Cv u u₀) (hθ : Cv θ θ₀) :
    Cv (l.pose G u θ) (l₀.pose G₀ u₀ θ₀) := /-impl-/
  ((h.calm m h₀).pose (.cv_const hu) (.cv_const hθ)).at_cv

theorem out : Cv (l.out G) (l₀.out G₀) := /-impl-/
  (h.calm m h₀).out.at_cv

theorem transport (hu : Cv u u₀) (hθ : Cv θ θ₀) :
    Cv (l.transport G u θ) (l₀.transport G₀ u₀ θ₀) := /-impl-/
  ((h.calm m h₀).transport (.cv_const hu) (.cv_const hθ)).at_cv

end Converges

namespace Stable

variable (s : Stable l l' d) (hd : Cv d 0)
include s hd

theorem before : ordinary.Dom (l.before G - l'.before G) d := /-impl-/
  s.test h hd (h.chart m h₀).before

theorem event : ordinary.Dom (l.event G - l'.event G) d := /-impl-/
  s.test h hd (h.chart m h₀).event

theorem ruling : ordinary.Dom (l.ruling G - l'.ruling G) d := /-impl-/
  s.test h hd (h.chart m h₀).ruling

theorem sweep (hθ : Cv θ θ₀) :
    ordinary.Dom (l.sweep G θ - l'.sweep G θ) d := /-impl-/
  s.test h hd ((h.chart m h₀).sweep (.cv_const hθ))

theorem pose (hu : Cv u u₀) (hθ : Cv θ θ₀) :
    ordinary.Dom (l.pose G u θ - l'.pose G u θ) d := /-impl-/
  s.test h hd ((h.chart m h₀).pose (.cv_const hu) (.cv_const hθ))

theorem out : ordinary.Dom (l.out G - l'.out G) d := /-impl-/
  s.test h hd (h.chart m h₀).out

theorem transport (hu : Cv u u₀) (hθ : Cv θ θ₀) :
    ordinary.Dom (l.transport G u θ - l'.transport G u θ) d := /-impl-/
  s.test h hd ((h.chart m h₀).transport (.cv_const hu) (.cv_const hθ))

end Stable

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Leg
