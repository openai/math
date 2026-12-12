module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistCollision
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MovingPuncture
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberTopology

/-!
# Configuration spaces in parameter slices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

open MovingPuncture

lemma good_g (s : B.H.Pt) (z) :
    m.geo.toStrip.Good s z ↔ z ≠ s m.T ∧ m.Free (m.σ.pt s) (s m.r) z := by
  change ev s z m.g ≠ 0 ↔
    _ ∧ ev (m.σ.pt s) z D.out.poly ≠ 0 ∧ _ ∧ _ ∧ _
  rw [m.g_J,m.J_eq,map_mul,map_mul,F0,ev_map,m.H_eval,m.n_eval]
  simp only [mul_ne_zero_iff,Ne,sub_eq_zero]
  tauto

lemma holes_iff (s : B.H.Pt) (z) :
    z ∉ holes m.geo.toStrip (some t) s ↔ m.Free (m.σ.pt s) (s m.r) z := by
  change ¬ (z ≠ s m.T ∧ ¬ _) ↔ _
  rw [m.good_g]
  by_cases h : z = s m.T
  · subst z
    simp [(m.ok s).2.2]
  · simp [h]

lemma slice {s v : B.H.Pt} (h : Slice (P := B.toPlain) (some t) s v) :
    m.σ.pt s = m.σ.pt v ∧ s m.r = v m.r := by
  constructor
  · refine P.injective_coord ?_
    rw [m.coord,m.coord]
    exact funext fun i => h (i₀ i) (by simp [i₀,t])
  · rw [r,map_mul,map_mul]
    exact congrArg₂ _ (h (some u) (by simp [u,t])) (h none (by simp))

lemma slice_exists (s : B.H.Pt) (c : ℂ) (h : m.Free (m.σ.pt s) (s m.r) c) :
    ∃ v : B.H.Pt, Slice (P := B.toPlain) (some t) s v ∧ v m.T = c := by
  classical
  let v := Function.update (B.coord s) (some t) c
  have vt : v (some t) = c := Function.update_self ..
  have vu i (hi : i ≠ some t) : v i = B.coord s i := Function.update_of_ne hi ..
  have e : P.coord (m.σ.pt s) = v ∘ i₀ := by
    rw [m.coord]
    exact funext fun i => (vu (i₀ i) (by simp [i₀,t])).symm
  have g : v ∈ B.good := by
    rw [m.good _ _ e, Pattern.Allowed, vt, vu (some u) (by simp [u,t]), vu none (by simp),
      show B.coord s (some u) * B.coord s none = s m.r from (map_mul s ..).symm]
    exact ⟨(m.ok s).1,(m.ok s).2.1,h⟩
  refine ⟨B.point v g, ?_⟩
  change (∀ i, i ≠ some t → _ = _) ∧ B.coord (B.point v g) (some t) = c
  rw [B.coord_point]
  exact ⟨fun i h => (vu i h).symm,vt⟩

lemma slides : ConfigSlices m.geo.toStrip (some t) m.p where
  finite s :=
    (m.geo.toStrip.finite_bad (p := s) ((m.g_mon.map _).ne_zero)).subset (fun _ h => h.2)
  exists_pt s c h := m.slice_exists s c ((m.holes_iff ..).mp h)
  same s v h := by
    obtain ⟨e,f⟩ := m.slice h
    exact Set.ext fun z => not_iff_not.mp (by rw [m.holes_iff,m.holes_iff,e,f])
  diag s h := ((m.good_g ..).mp h).1 rfl
  spot_hole s := of_not_not fun h => ((m.holes_iff ..).mp h).2.1 rfl
