module

import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UniformSeeds
public import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Period bounds over marked sectors
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric GrowthBounds Period Geo
open OAI.NumberTheory.Transcendence.Groups (FI)

variable {i : FI} {X : AffineSystem i}

private lemma lift_marks (h : X.Good) (k : X.patch) :
    Coefficients.SemialgebraicMark (fun p : X.U k => X.lift k p) := by
  intro a
  have ha : a ∈ Algebra.adjoin X.H.E (Set.range X.coord) := by rw [h.adjoin]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨l,rfl⟩ := ha
    change SA _ (fun p : X.U k => X.place (X.lift k p) l)
    simp_rw [h.section_lift k _ (Subtype.property _)]
    sadef
  | algebraMap a =>
    change SA _ (fun p => (X.H.loc _) _)
    simp_rw [Sol.commutes]
    sadef
  | add _ _ _ _ f g =>
    simp_rw [_root_.map_add]
    exact f.add g
  | mul _ _ _ _ f g =>
    simp_rw [_root_.map_mul]
    exact f.mul g

theorem window (h : X.Good) {H : Hall} (f : Pass X.H H) :
    Window (f.lift '' {s | X.Here s}) := by
  have := h.finite
  let P (k : X.patch) : Placement H :=
    { X := X.U k
      space := SASpace.subtype ((h.sa k).mono (Set.subset_univ _))
      f := fun p => f.lift (X.lift k p)
      cont := f.lift.continuous.comp (h.continuousOn k).domRestrict
      sa := fun a => by
        change SA _ (fun p => H.loc _ _)
        simp_rw [Pass.loc_lift]
        exact lift_marks h k (f.ψ a) }
  refine ⟨(Set.finite_range P).toFinset, ?_⟩
  rintro _ ⟨s,⟨k,hk,he⟩,rfl⟩
  exact ⟨P k, by simp, ⟨_,hk⟩, congrArg _ he⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι}

private def fuel (X : AffineSystem i) (s : X.H.Mark) : ThermalInput :=
  ⟨0, 2+‖X.place s‖,le_add_of_nonneg_right (norm_nonneg _)⟩

private lemma bounded (h : X.Good) (a : X.H.A) :
    BoundExists (fun t => ∀ s, WithinBound (fuel X s) (X.H.eval s a) t) := by
  have ha : a ∈ Algebra.adjoin X.H.E (Set.range X.coord) := by rw [h.adjoin]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨l,rfl⟩ := ha
    start_ticket
    intro s
    exact WithinBound.scale.of_norm_le ((norm_le_pi_norm (X.place s) l).trans
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)))
  | algebraMap a =>
    start_ticket
    intro s
    change WithinBound _ (X.H.loc _ _) _
    rw [Sol.commutes]
    exact .fixed
  | add _ _ _ _ ih ik =>
    start_ticket
    intro s
    rw [_root_.map_add]
    exact (ih.pay s).add (ik.pay s)
  | mul _ _ _ _ ih ik =>
    start_ticket
    intro s
    rw [_root_.map_mul]
    exact (ih.pay s).mul (ik.pay s)

private lemma vecCost {σ : Type} [Fintype σ] {v : σ → ℂ} {t r}
    (h : WithinBound r v t) : WithinBound r ‖v‖ t := by
  change |_| ≤ _
  rw [abs_of_nonneg (norm_nonneg _),pi_norm_le_iff_of_nonneg (pow_nonneg r.scale.nonneg _)]
  exact fun i => (h.ap i).norm_le

theorem bulk_bound (h : X.Good) (f : Pass X.H B.D) :
    ∃ n : ℕ, ∀ s, bulk B (f.lift s) ≤ (2 + ‖X.place s‖) ^ n := by
  have b (a : B.A) : BoundExists fun t => ∀ s,
      WithinBound (fuel X s) (B.base.pt (B.D.loc (f.lift s)) a) t := by
    simp_rw [f.loc_lift]
    exact bounded h _
  suffices BoundExists fun t => ∀ s, WithinBound (fuel X s) (bulk B (f.lift s)) t from
    ⟨this.bill.eval 0, fun s => (le_abs_self _).trans (this.pay s).abs_le⟩
  start_ticket
  intro s
  rw [bulk,size,center,← B.coord_base,mass,← norm_inv,← B.apply_inv]
  apply WithinBound.add
  · apply WithinBound.add WithinBound.fixed
    apply vecCost
    exact WithinBound.piGather (t := fun i => (b (B.X i)).bill) fun i => (b _).pay s
  · exact ((b _).pay s).norm
