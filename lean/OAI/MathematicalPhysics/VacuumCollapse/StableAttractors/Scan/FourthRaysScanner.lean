module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreeze

-- internal

/-!
# Ray-scanner conclusions for actual paths

Actual here as opposed to on the ideal layout.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open Ep (K H)
open ER (tensor)
open Cyl

class Scanner [Epoch] : Prop where
  /-- Rays at full resolution in interior chamber. -/
  interior {x y : ℋ Node} {ε : ℋ ℝ}
      (h : Ev (Fine (tensor Ep.gStar) (Ep.work 58) ε x y))
      (small : K.Bd (-1000 * Ep.p) ε)
      (duration : K.Bd 0 (y.t - x.t)) :
    PReach Region.interior.scene x y

  /-- As above at the low metric used for the radiation construction. -/
  low {x y : ℋ Node} {ε : ℋ ℝ}
      (h : Ev (Fine (tensor Ep.g0) (Ep.work 55) ε x y))
      (small : K.Bd (-1000 * Ep.p) ε)
      (duration : K.Bd 0 (y.t - x.t)) :
    PReach Region.interior.scene x y

  /-- Outer continuation in either propagation region. -/
  exterior {s : Side} {x y : ℋ Node} {ε : ℋ ℝ}
      (h : Ev (Fine (tensor (Ep.gX s)) s.region.safe ε x y))
      (small : H.Bd (-1000) ε)
      (duration : K.Bd 0 (y.t - x.t)) :
    PReach s.region.scene x y

  /-- In particular for exact rays in the final metric where it is
  accurate to high order in the chamber. -/
  segment {D : ℋ (Set (X 4))} {g : ℋ GField}
      (sub : Ev (D ⊆ Ep.work 58))
      (near : ∀ p : ℋ (X 4), Ev (p ∈ D) →
        K.Bd (-1000 * Ep.p) (tape 1 g p - tape 1 (tensor Ep.gStar) p))
      {a b : ℋ ℝ} {z : ℋ (Ray.Phase 3)}
      (h : Ev (Ray.Segment g a b z D))
      (hab : Ev (a ≤ b))
      (duration : K.Bd 0 (b - a)) :
    PReach Region.interior.scene (a, z) (b, Ray.flow g 0 a b z)

  /-- ERays.6: after a periodic correction, ray comparison even
  to first order along exterior horizon generators. -/
  correction : ∃ c : ℋ Corr,
    Ev (Corr.Periodic c Ep.Δ) ∧
    (∀ n : ℕ, Ev (Corr.Regular n c)) ∧
    ∀ g : ℋ GField,
      (∀ p : ℋ (X 4), Ev (p ∈ tube 1) →
        H.Bd (-1000) (tape 2 g p - tape 2 (tensor (Ep.gX .outer)) p)) →
      ∀ k : ℋ ℤ,
        WeakCmp g c (k * Ep.Δ) (Ep.flatStation.G .outer)
          (horSet .outer (Ep.flatStation.H .outer))

theorem scanner : Usually Scanner := /-impl-/ by
  refine Day.usually.mono ?_
  intro _ h
  exact {
    interior := Day.interior
    low := Day.low
    exterior := Day.exterior
    segment := by
      intro D g sub near a b z seg
      obtain ⟨_, s⟩ := Day.worlds .interior
      exact (Day.passage s sub near seg).scan
    correction := by
      obtain ⟨A, s⟩ := Day.worlds .exterior
      refine ⟨A.correction, s.period, s.regular, fun g near k => FinalAir.cmp ?_⟩
      exact ⟨s, Stage.station_echo k, fun p i => (near p i).mono (by norm_num)⟩
  }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
