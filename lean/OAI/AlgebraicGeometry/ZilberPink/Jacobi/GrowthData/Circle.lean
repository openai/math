module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.FractionalBound
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UntwistVariation

/-!
# Full circle
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology

open Groups Pink PurePeriod Matrix
open scoped Plot PointedDomain Matrix.Norms.Operator Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable (r : Scene E sng k)

variable {Y : Type} [SACoord Y] [TopologicalSpace Y] [SASpace univ Y]
    {b : Y → ℝ} {p : Y → r.X.Pt} {x : Y → J.dom}
    (h : ∀ y, sng.π (x y) = r.j (p y))
    (bpos : ∀ y, 2 ≤ b y) (m : Mild r.X.H b p)
    (cx : Continuous x) (cp : Continuous p)


include bpos m cx cp

lemma circle :
    ∃ N : ℕ, ∀ y q, ‖q‖ = dial r (p y) →
      ‖song r (h y) q‖ ≤ Soft.cap (b y)^N ∧
      ‖(song r (h y) q)⁻¹‖ ≤ Soft.cap (b y)^N := by
  let U (s : Bool) := {t : Y × ℂ | ‖t.2‖ = dial r (p t.1) ∧
    phase s * t.2 ∈ Complex.slitPlane}
  let OK (N : ℕ) (t : Y × ℂ) :=
    ‖song r (h t.1) t.2‖ ≤ Soft.cap (b t.1)^N ∧
    ‖(song r (h t.1) t.2)⁻¹‖ ≤ Soft.cap (b t.1)^N
  have arc (s : Bool) : ∀ᶠ N in atTop, ∀ t ∈ U s, OK N t := by
    have us : SA univ (fun t => t ∈ U s) := by
      have := (reach_sa r).comp m.sa
      simp only [U, mem_ofPred_eq, dial, Complex.mem_slitPlane_iff]
      sadef
    have := SASpace.subtype us
    let f (t : U s) := t.val.1
    have c : Continuous f := continuous_subtype_val.fst
    obtain ⟨a,d⟩ := listen_soft r (x := x ∘ f) (p := p ∘ f)
      (b := b ∘ f) (fun t => h (f t)) (fun t => bpos (f t))
      (m.pull SA.self.val.fst) (cx.comp c) (cp.comp c)
      (q := fun t => t.val.2) (fun t => t.prop.1)
      SA.self.val.snd continuous_subtype_val.snd s (fun t => t.prop.2)
    filter_upwards [a.eventually_pow,d.eventually_pow] with N h₁ h₂ t m
    exact ⟨eventually_top.mp h₁ ⟨t,m⟩, eventually_top.mp h₂ ⟨t,m⟩⟩
  obtain ⟨N,a,d⟩ := ((arc false).and (arc true)).exists
  refine ⟨N,fun y q e => ?_⟩
  have ne : q ≠ 0 := norm_pos_iff.mp (e.symm ▸ dial_pos ..)
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane ne with g|g
  · exact a (y,q) ⟨e,by simpa [phase] using g⟩
  · exact d (y,q) ⟨e,by simpa [phase] using g⟩

lemma center : Soft ⊤ b (fun y => (r.spot (h y)).note) ∧
    Soft ⊤ b (fun y => (r.spot (h y)).note⁻¹) := by
  obtain ⟨N,a⟩ := circle r h bpos m cx cp
  constructor
  · refine ⟨N,.of_forall fun y => ?_⟩
    have g := music r (h y)
    beta_reduce
    rw [← g.note]
    exact HodgeMetric.circle_bound (fun _ e => (g.hol e).differentiableAt)
      (fun _ e => (a y _ e).1) (by rw [norm_zero]; exact (dial_pos ..).le)
  · refine ⟨N,.of_forall fun y => ?_⟩
    have g := music r (h y)
    beta_reduce
    rw [← g.note]
    refine HodgeMetric.circle_bound (f := fun q => (song r (h y) q)⁻¹)
      (fun q e => ?_) (fun _ e => (a y _ e).2) (by rw [norm_zero]; exact (dial_pos ..).le)
    exact (holAt_iff.mp ((holAt_iff.mpr (g.hol e)).lit_matInv (g.unit q))).differentiableAt
