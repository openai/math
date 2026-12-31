module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy

/-!
# Choice of the flat-jet station

This file belongs to the implementation (`Period`/`Installed` are the APIs).
The period is chosen here too. No dependence on existence proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl MeasureTheory

variable {c : Source.Config}

/-- Sensor supported on a suitable interior patch. -/
structure Clear (S : Station c) (d : Passage.Design) (f : ER.TenF) (r : ℝ) : Prop where
  support : ∀ x ∈ tsupport f,
    x 0 ∈ Set.Ioo 0 (S.L - 1) ∧ 0.1 < rad x ∧ rad x < 0.4 ∧ gap (S.H .inner) x < 0
  away : ∀ x ∈ tsupport f, ∀ y, S.Shallow d y → r ≤ dist x y

/-- Scalar detector via unit scaling response, with a margin for the supporting patch.
See the marker argument in `Marker.Detect`. -/
structure Detector (S : Station c) (d : Passage.Design) (f : ER.TenF) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  compact : HasCompactSupport f
  margin : ∃ r > 0, ∀ T : Station c, T.Good → T.L = S.L → Station.soft r S T →
    Clear T d f r
  paired : ∀ y, S.orbit.LinOrbit (.ofProfile S.profile) y →
    ∫ x, ∑ i, f x i * y.g x i = (1 : ℝ)

structure Anchor (c : Source.Config) where
  s : Station c
  d : Passage.Design
  sensor : ER.TenF

structure Anchor.Good (κ : ℝ) (a : Anchor c) : Prop extends Detector a.s a.d a.sensor where
  good : a.s.Good
  stable : a.s.Stable
  rate : a.s.v.κ = κ
  period : 1 ≤ a.s.L
  flat : ∀ j, Gate.read j (a.s.G .inner) a.d.site = 0
  room : ∃ r : ℝ, 0 < r ∧ ∀ S : Station c, S.Good →
    S.L = a.s.L → S.par = a.s.par → Station.soft r a.s S → S.Roomy a.d

theorem nonempty_anchor : Nonempty (Anchor c) := by
  let m : CoreModel := ⟨0, 0, ⟨0, 0⟩, 0⟩
  let p : ER.Settings := ⟨0, 0, 0, 0, 0, 0, [], [], [], []⟩
  exact ⟨⟨⟨⟨m, fun _ => p⟩, 0, 0⟩, default, 0⟩⟩

def anchorFor (κ : ℝ) : Anchor c :=
  letI : Nonempty (Anchor c) := nonempty_anchor
  Classical.epsilon (Anchor.Good κ)

def anchor [Epoch] : Anchor Ep.cfg := anchorFor Ep.κ

theorem early_anchor : Early 40000001 (fun [_] => (⟨_, anchor⟩ : Σ c, Anchor c)) :=
  ((Ep.early_cfg.mono (by decide : _ ≤ 40000001)).map
    (fun c k => (⟨c, anchorFor k⟩ : Σ c, Anchor c))).ap Ep.early_κ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry
