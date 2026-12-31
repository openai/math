module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Flow comparison on a region

A variant of `Compare`'s `MetCmp.segment`: it suffices to compare metrics on
the segments. All comparison is on bounded windows around time center `B`.
Simply translate to the uncentered formulation, use the ray comparison
lemma (only needs control along the segment itself), translate back.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open Ray Set

variable {k : ℕ∞} {s : Side}
variable {g : ℋ GField} {B t u : ℋ ℝ} {g₀ : GField}
  {t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

-- begin internal

private def centered (g : GField) (B : ℝ) : GField := fun x => g (x + X.cons B 0)

private lemma flow_centered (g : GField) (B a b : ℝ) (w : Phase 3) :
    flow g 0 (a+B) (b+B) w = flow (centered g B) 0 a b w := by
  simpa only [Prod.mk_zero_zero, add_zero] using
    (flow_translate (G' := g) (G := centered g B) (μ' := 0) (μ := 0)
      (d := B) (e := 0) (fun _ => rfl) (fun _ => rfl) a b w)

-- end internal

/-- Metric derivative comparison gives high comparison of the flows,
assuming only control on the actual segment. The actual segment need not
quite stay in the tube: just require its spatial points to converge
to the ball and metric jet comparison there, to a good limiting metric. -/
theorem jet_segment (hf : Ev (Flows g 0 t u z))
    (ht : Cv (t-B) t₀) (hu : Cv (u-B) u₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    (jet : ∀ v : ℋ ℝ, Ev (v ∈ uIcc t u) → ∀ v₀ : ℝ, Cv (v-B) v₀ →
      let x : ℋ (X 3) := (flow g 0 t v z).1
      ∃ x₀ ∈ ball 1, Cv x x₀ ∧ TemporalAt 2 g₀ (X.cons v₀ x₀) ∧
        CvJet (k+1) g (X.cons v x) g₀ (X.cons v₀ x₀)) :
    Segment g₀ t₀ u₀ z₀ (tube 1) ∧
    CvJet k (fun p => flow g 0 p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => flow g₀ 0 p.1 p.2.1 p.2.2) (t₀, u₀, z₀) ∧
    CvJet k (fun p => dflow g p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => dflow g₀ p.1 p.2.1 p.2.2) (t₀, u₀, z₀) ∧
    CvJet k (fun p => factor g p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => factor g₀ p.1 p.2.1 p.2.2) (t₀, u₀, z₀) := /-impl-/ by
  have hf' : Ev (Flows (centered g B) 0 (t-B) (u-B) z) := by
    evt [hf]
    rw [← flows_translate (G := centered g B) (μ := 0)
      (G' := g) (μ' := 0) (d := B) (e := 0)
      (fun _ => rfl) (fun _ => rfl),
      Prod.mk_zero_zero, add_zero, sub_add_cancel, sub_add_cancel]
    exact hf
  have hc : Segment g₀ t₀ u₀ z₀ (tube 1) ∧
      FlowCv k (centered g B) 0 (t-B) (u-B) z g₀ 0 t₀ u₀ z₀ := by
    refine flowCv_segment hf' ht hu hz hn ?_
    intro v hv p
    obtain ⟨v₀, _, cv⟩ := exists_cv_uIcc ht hu hv
    have h : Ev (v+B ∈ uIcc t u) := by
      simpa only [mem_uIcc, sub_le_iff_le_add, le_sub_iff_add_le] using hv
    obtain ⟨x₀, hx₀, cx, good, j⟩ := jet _ h v₀ (by simpa using cv)
    simp only [p, event, ← flow_centered, sub_add_cancel]
    refine ⟨X.cons v₀ x₀, hx₀, cv.xcons cx, good, j.translate (a := X.cons B 0) ?_⟩
    evt []
    rw [← X.cons_add, add_zero]
  have he : Ev ((t-B, u-B, z) + (B, B, 0) = (t, u, z)) := by
    evt []
    rw [Prod.mk_add_mk, Prod.mk_add_mk, sub_add_cancel, sub_add_cancel, add_zero]
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · apply (CvJet.translate_iff he).mp
    simpa only [Prod.fst_add, Prod.snd_add, add_zero, flow_centered] using hc.2.flow
  · apply (CvJet.translate_iff he).mp
    simpa only [Prod.fst_add, Prod.snd_add, add_zero, dflow, flow_centered] using hc.2.dflow
  · apply (CvJet.translate_iff he).mp
    simpa only [Prod.fst_add, Prod.snd_add, add_zero, factor, flow_centered] using hc.2.factor

/-- Metric derivative comparison gives high comparison of the flows on
every segment contained in the region of metric comparison. -/
theorem segment_region (D : ℋ (Set (X 4))) (hD : Ev (D ⊆ tube 1))
    (m : ∀ {x : ℋ (X 4)} {y}, Cv (x - X.cons B 0) y → Ev (x ∈ D) → CvJet (k+1) g x g₀ y)
    (hg₀ : GoodSide 2 s g₀)
    (ht : Cv (t-B) t₀) (hu : Cv (u-B) u₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment g t u z D)) :
    Segment g₀ t₀ u₀ z₀ (tube 1) ∧
    CvJet k (fun p => flow g 0 p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => flow g₀ 0 p.1 p.2.1 p.2.2) (t₀, u₀, z₀) ∧
    CvJet k (fun p => dflow g p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => dflow g₀ p.1 p.2.1 p.2.2) (t₀, u₀, z₀) ∧
    CvJet k (fun p => factor g p.1 p.2.1 p.2.2) (t, u, z)
      (fun p => factor g₀ p.1 p.2.1 p.2.2) (t₀, u₀, z₀) := /-impl-/ by
  refine jet_segment (hs.mono fun h => h.flows) ht hu hz hn ?_
  intro v hv v₀ cv x
  have hx : Ev (X.cons v x ∈ D) := by evt [hs, hv]; exact hs.stays v hv
  have b : Ev (x ∈ ball 1) := by evt [hD, hx]; exact (hD hx :)
  obtain ⟨x₀, hx₀, cx⟩ := exists_cv_mem (ball_compact 1) b
  refine ⟨x₀, hx₀, cx, hg₀.good _ hx₀, m ?_ hx⟩
  simp only [← X.cons_sub, sub_zero]
  exact cv.xcons cx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
