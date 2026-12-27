module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardReach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable (W : WX C)

/-- The forest slot has a visible leg mark below some constant band cut at `x`. -/
structure Tagged (ps : List (Cut W.T)) (x : W.I) (c : ℝ) : Prop where
  light : W.b.Light
  forest : W.Forest true ps
  marked : ∃ (a : ℝ) (hac : a ≤ c) (n : ℕ), ∃ q ∈ ps, q ≤ n • W.bandCut light x hac

variable {W} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

theorem Tagged.blank (m : W.Tagged ps x c) {w} (h : W.Valid w) :
    (⟨w, ps⟩ : W.Tray).BlankG (.rat _) :=
  W.loose_rat.blankG h m.forest

theorem Tagged.ward (m : W.Tagged ps x c) (b : W.b.Bounded) :
    W.Ward ps x c := by
  obtain ⟨a,hac,n,q⟩ := m.marked
  refine ⟨Forest.holster m.forest b,a,hac,n,W.station.restr_of_le ?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact q


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
