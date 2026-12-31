module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsPanelBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# Supplementary panel estimates and continuity
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Cyl

variable {s : ℋ Settings} {t P d : ℋ ℝ} {W : ℋ (Set (X 4))}
  {x : ℋ (X 4)} {G : Gauge}

theorem Panel.ic (h : Panel s t P d W) {v : ℋ VecF} {w : ℋ ℝ}
    (hv : ∀ y : ℋ (X 4), Ev (y ∈ scan t P d W x) → G.Dom (v y) w) :
    G.Sym ⊤ ((s.repeated t P).ic v) x 1 w := /-impl-/
  h.ic_bound hv

theorem PanelAt.cv_freeze {s : Settings} {t P d : ℝ}
    (h : Ev (PanelAt s t P d W))
    {g : ℋ TenF} {g₀ : TenF}
    (ht : ∀ y ∈ tube 1, Temporal (tensor g₀ y))
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ W) → ∀ z, Cv y z → CvJet 2 g y g₀ z)
    {z : X 4} (cx : Cv x z) (hz : z ∈ tube 1) :
    CvJet ⊤ ((s.repeated t P).freeze g).data x ((s.repeated t P).freeze g₀).data z := /-impl-/ by
  -- Intersect admissible windows, which retain all sensor supports.
  obtain ⟨U, h₀⟩ : ∃ U, PanelAt s t P d U :=
    Ev.const_iff.mp (h.mono fun hh => ⟨_, hh⟩)
  let V := {y | ∀ U, PanelAt s t P d U → y ∈ panel_window t P U}
  have ss {U} (hu : PanelAt s t P d U) : repeatSet P V ⊆ U := by
    rintro _ ⟨m, y, hyv, rfl⟩
    exact hu.repeats ⟨m, y, hyv U hu, rfl⟩
  have tubeV {z} (hz : z ∈ repeatSet P V) : z ∈ tube 1 := h₀.subset (ss h₀ hz)
  have read {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {cs : List (Channel ι F)}
      (hc : ∀ {W}, PanelAt s t P d W → RepeatOn ⊤ (panel_window t P W) d t P cs) :
      RepeatOn ⊤ V d t P cs :=
    { hc h₀ with
      window := fun y hy => (hy U h₀).2
      sensorSupp := fun _ m _ hy _ hw => (hc hw).sensorSupp _ m hy }
  have ra := read (fun h => h.seamed.aux)
  have rb := read (fun h => h.seamed.cap)
  have rc := read (fun h => h.seamed.constraint)

  have hg' (y : ℋ (X 4)) (hy : Ev (y ∈ repeatSet P V)) (z) (_ : z ∈ repeatSet P V) :=
    hg y ((h.and hy).mono fun ⟨hw, hy⟩ => ss hw hy) z

  have ha {x : ℋ (X 4)} {z} (hx : Cv x z) (hz : z ∈ tube 1) :
      CvJet ⊤ ((s.repeated t P).pre g).a x ((s.repeated t P).pre g₀).a z :=
    (CvJet.fixed (Ports.base_a h₀.reg hz) hx).add (ra.cvJet hg' hx)
  have hc (y : ℋ (X 4)) (hy : Ev (y ∈ repeatSet P V)) (z) (hz : z ∈ repeatSet P V)
      (cy : Cv y z) :
      CvJet 1 ((s.repeated t P).C g) y ((s.repeated t P).C g₀) z :=
    Frozen.C_cvJet (hg' y hy z hz cy) (ht z (tubeV hz))
      ((ha cy (tubeV hz)).lower le_top)
  refine Frozen.data_cvJet ((ha cx hz).lower le_top) ?_ ?_
  · simp only [h₀.periodic.rep_lam]
    exact CvJet.fixed contDiffAt_const cx
  · exact ((CvJet.fixed (h₀.reg.f z hz) cx).add (rb.cvJet hg' cx)).sub (rc.cvJet hc cx)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
