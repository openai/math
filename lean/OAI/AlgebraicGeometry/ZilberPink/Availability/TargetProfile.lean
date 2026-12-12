module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GradedFlags
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalFiltration
import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-! Snapshot target and profile. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix Nonstandard
open PeriodBounds FlagInterpolation MarkedSystems.FormalFlags

open Period

local instance {n : Type} [DecidableEq n] [Fintype n] : Nonempty (MHS n) :=
  ⟨MHS.step _ 0⟩

lemma casts_chroma : ∀ᵂ M, ∀ {X : InternalSystem}, ☆X.X.Good →
    ∀ {e} [Finite (X.track e).E] {d w}, MarkGrades X e d w →
    ∀ (y : Head X) {n}, InScale n d →
      Casts (chroma X e y) n ∧ quiescent (chroma X e y) = asleep X e d y := by
  eventually M =>
  intro X g e _ d w h y n c
  rw [‡asleep_eq g h]
  unfold chroma
  have k := ‡casts_mhs (X.track e).E ✧((pan X.X.V e).fiber y) n (by
    transfer [g, (‡scale_iff _ _ _ _ h.grade).mp c]
    rw [g.pan_F]
    exact (shows_framed ..).fits_iff.mpr (by assumption))
  convert k using 3 <;> lin_transfer <;> rfl

lemma quiescent_chroma : ∀ᵂ M, ∀ {X : InternalSystem}, ☆X.X.Good →
    ∀ {e} [Finite (X.track e).E] {d w}, MarkGrades X e d w →
    ∀ (y : Head X), quiescent (chroma X e y) = asleep X e d y := by
  eventually M =>
  intro X g e _ d w h y
  refine (‡casts_chroma g h y (n := Finset.univ.sup (fun i => (d i).natAbs)) ?_).2
  intro i
  have t := Finset.le_sup (f := fun i => (d i).natAbs) (Finset.mem_univ i)
  rw [← abs_le,← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr t

section
variable [M : World] [Arith M] [TwoAdic M]

structure TargetSpec (X : InternalSystem) (e : ★TensorExpr) [Finite (X.track e).E]
    {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ)
    (j : Pick → Jump X) : Prop where
  still : (target X e σ j).Still
  P (p) : (target X e σ j).P p = comparison X e (landing X (j p))
  H (p) : (target X e σ j).H p = chroma X e (landing X (j p))
  move (p n) : (target X e σ j).move p n =
    GeneralLinearGroup.map (algebraMap (★ℤ_[2]) (★ℚ_[2])) (jumpMove X e (j p))

end

lemma target_spec : ∀ᵂ M, ∀ [TwoAdic M] {X : InternalSystem}, ☆X.X.Good →
    ∀ e [Finite (X.track e).E]
    {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ) (j : Pick → Jump X),
      TargetSpec X e σ j := by
  eventually M =>
  intro _ X g e _ K Pick _ σ j
  have move (p : Pick) (n : ★ℤ) :
      (target X e σ j).move p n =
        GeneralLinearGroup.map (algebraMap (★ℤ_[2]) (★ℚ_[2])) (jumpMove X e (j p)) := by
    simp only [target,ComparisonFamily.fromPointComparison,jumpMove,Diagram.ofIn]
    lin_transfer [g]
    intro h
    rw [PointComparison.move,PointComparison.flow_zero _ _ rfl,one_mul]
    exact (EmbeddingReturn.map_moveZ _ _ (four_pan h.four e).integral).symm
  refine ⟨⟨?_,fun p n m => (move p n).trans (move p m).symm⟩, ?_, ?_, move⟩
  · intro p τ
    simp only [target,ComparisonFamily.fromPointComparison,Diagram.ofIn]
    change _ = 1
    lin_transfer
    exact PointComparison.flow_zero _ _ rfl
  · intro p
    simp only [target,ComparisonFamily.fromPointComparison,Diagram.ofIn,comparison]
    lin_transfer
    rfl
  · intro p
    simp only [target,ComparisonFamily.fromPointComparison,Diagram.ofIn,chroma]
    lin_transfer
    rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability
