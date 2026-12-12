module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Fiber

/-!
# Closure of lifted marks from trivial loops
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

lemma rise {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {Y : AffineChart E}
    {t : Y.A} (U : AffineChart.Away Y t)
    {D : Type} [TopologicalSpace D] (y : C(D,Y.Pt)) (in_range : ∀ i, y i ∈ Set.range U.loc.pt) :
    ∃ z : C(D,U.U.Pt), ∀ i, U.loc.pt (z i) = y i := by
  choose z ez using in_range
  refine ⟨⟨z, ?_⟩, ez⟩

  exact U.openImm.isOpenEmbedding.isInducing.continuous_iff.mpr
    (by rw [show U.loc.pt ∘ z = y from funext ez]; exact y.continuous)

def ran (b : CurveInduction S) : C(b.star.U.H.Mark,b.Y.Pt) := b.star.loc.pt.comp b.star.U.H.loc

lemma point_slot {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] (P : Plain E ι)
    {D : Type} [TopologicalSpace D] (x : C(D,ι → ℂ)) (good : ∀ i, x i ∈ P.good) :
    ∃ y : C(D,P.H.Pt), ∀ i, P.coord (y i) = x i := by
  refine ⟨⟨fun i => P.point _ (good i), ?_⟩, fun i => P.coord_point _ (good i)⟩
  exact P.continuous_of_coord (by simp_rw [P.coord_point]; exact x.continuous)

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

/-- If base slots of a marked arc run along a closed path factoring
through a simply connected patch, then marks close as well. -/
lemma lock {D : Type} [TopologicalSpace D] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace D] (p : C(I,D)) (loop : p 1 = p 0)
    (x : C(D,b.Slot)) (good : ∀ i, x i ∈ c.B.open.good)
    (m : C(I,b.star.U.H.Mark))
    (pr : ∀ i, b.coord h (b.ran (m i)) = x (p i)) :
    m 1 = m 0 := by
  obtain ⟨x',ex⟩ := point_slot c.B.toPlain x fun i => ((c.B.good_open _).mp (good i)).1
  obtain ⟨z,ez⟩ := rise c.port (b.ran.comp m) (fun i => (c.port_range _).mpr (by
    rw [ContinuousMap.comp_apply, pr, ← ex]; exact c.B.good_coord _))
  have piz (i) : c.pi.pt (z i) = x' (p i) :=
    c.B.injective_coord (by rw [coord_slot, ez, ContinuousMap.comp_apply, pr, ex])
  obtain ⟨z',⟨z0,zpi⟩,-⟩ := c.covering.existsUnique_continuousMap_lifts x' _ _ (piz 0)
  have pi' (i) : c.pi.pt (z' i) = x' i := congrFun zpi i
  have zz : z' ∘ p = z :=
    c.covering.eq_of_comp_eq (z'.continuous.comp p.continuous) z.continuous
      (funext fun i => (pi' _).trans (piz i).symm) 0 z0
  obtain ⟨y,ey⟩ := rise b.star (c.port.loc.pt.comp z') (fun i => by
    rw [b.star.range_pt,Set.mem_ofPred_eq,ContinuousMap.comp_apply]
    apply coord_t_ne h
    rw [← coord_slot,pi',ex]
    exact ((c.B.good_open _).mp (good i)).2)
  have my (i) : b.star.U.H.loc (m i) = y (p i) := by
    apply b.star.inj
    rw [ey, ContinuousMap.comp_apply, show z' (p i) = z i from congrFun zz i, ez]
    rfl
  obtain ⟨a,⟨a0,apl⟩,-⟩ := b.star.U.H.covering.existsUnique_continuousMap_lifts y _ _ (my 0)
  have am : a ∘ p = m :=
    b.star.U.H.covering.eq_of_comp_eq (a.continuous.comp p.continuous) m.continuous
      (funext fun i => (congrFun apl (p i)).trans (my i).symm) 0 a0
  rw [← am,Function.comp_apply,loop]; rfl

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
