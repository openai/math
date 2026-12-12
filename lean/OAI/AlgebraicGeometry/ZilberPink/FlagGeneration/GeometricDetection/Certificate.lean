module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DerivationTest
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Growth
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FamilyDescent

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Comparison data from a bounded detector and matrix inversion
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

namespace InternalDetector

open scoped Matrix.Norms.Elementwise

def InverseClosed [M : World] [Arith M] : Prop :=
  ∀ {n : Ix} [Finite n.E] (K : Subfield (★ℂ)) (A : iMat ℂ n.E n.E),
    (∀ r c : n.E, ☆(A r c) ∈ K) → ∀ r c : n.E, ☆(A⁻¹ r c) ∈ K

private lemma lift {n : FI} (Y : HodgeEstimate n.α) (u : EmbeddingReturn Y.hall)
    (A : Matrix n.α n.α Y.B.A) :
    u.φ.mapMatrix (A.map (faceVal Y.B u.x)) = A.map (faceVal Y.B u.y) :=
  Matrix.ext fun r c => u.spec (Y.B.base.ψ (A r c))

omit [Tangent.Current] in
lemma inv_mapMatrix {F L n : Type} [Fintype n] [DecidableEq n] [Field F] [Field L]
    (f : F →+* L) (A : Matrix n n F) :
    (f.mapMatrix A)⁻¹ = f.mapMatrix A⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
      ← f.map_det, ← f.map_adjugate, ← map_inv₀]
  ext
  exact (_root_.map_mul f _ _).symm

omit [Tangent.Current] in
lemma via_eq {α : Type} {P : α → Prop} {x y : α} (h : P x) (e : x=y) : P y := e ▸ h

private lemma move_bound : ∀ᵂ M, InverseClosed → ∀ {n : Ix} [Finite n.E]
    (Y : EstimateFamily n) {S : Scale}, S.Good → ∀ (y : Y.Mark) (p : S.Pick) (u : Y.Step),
    ☆(u.x = y ∧ u.φ = (⬡(p.aut)).toRingHom) →
    ∀ A : ★(Matrix n.α n.α Y.B.A),
    (∀ r c : n.E, ☆(faceVal Y.B y (A r c)) ∈ S.K) →
      ☆(‖(A.map (faceVal Y.B u.y))⁻¹‖) ≤ S.breeze := by
  eventually M =>
  intro sealedH n _ Y S good y p u hu A h
  have t := sealedH (n:=n) S.K ✧(A.map (faceVal Y.B y)) (fun r c => by
    exact via_eq (h r c) (by transfer; rfl))
  have b := fun r c => good.bound (t r c) p
  transfer [hu,b]
  rw [← lift, inv_mapMatrix, hu.2, hu.1]
  exact (Matrix.norm_le_iff (Real.exp_pos _).le).mpr b

private lemma admitted_of_bound : ∀ᵂ M, InverseClosed → ∀ {n : Ix} [Finite n.E]
    (Y : EstimateFamily n) {S : Scale}, S.Good → ∀ (y : Y.Mark), RegularCenter Y y → Holds Y S.K y →
      ∀ (p : S.Pick) (u : Y.Step), ☆(u.x = y ∧ u.φ = (⬡(p.aut)).toRingHom) →
        ☆(u.y ∈ Y.S) → S.Soft (Y.bulk (Y.landing u)) → Y.Admitted S p y u := by
  eventually M =>
  intro sealedH n _ Y S good y f h p u hu mem softB
  refine ⟨hu,mem, ?_,?_⟩
  · transfer [f,hu]
    unfold HodgeEstimate.frame
    rw [← lift, hu.1]
    exact f.map u.φ.mapMatrix
  · have b := ‡move_bound sealedH Y good y p u hu
    have q := b ✧Y.g (fun r c => via_eq (h.frame r c) (by transfer; rfl))
    have j := b ✧Y.V.J (fun r c => via_eq (h.pol r c) (by transfer; rfl))
    have e : S.Soft S.breeze := ⟨1,(pow_one _).symm.le⟩
    apply (softB.max e).of_le
    transfer [q,j]
    exact max_le_max le_rfl (max_le q j)

lemma fresh : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
      RegularCenter Y (w.pass s) := by
  eventually M =>
  rintro X n Y w m d s ⟨k,-,h⟩
  transfer [h]
  exact h.boundedGauge.unit

lemma cert : ∀ᵂ M, InverseClosed →
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S v g}, TangentStage S X s v g →
      Y.Cert S d (w.pass s) (w.give ∘ v) := by
  eventually M =>
  intro sealedH X n Y w m d s h S v g c
  have := (‡rank h).1
  refine ⟨?_,‡rooted h c,‡pin h c,?_⟩
  · obtain ⟨k,-,h⟩ := h
    transfer [h]
    exact h.good
  · intro p
    have hv := c.stage.jump p
    unfold RightJump at hv
    refine ‡admitted_of_bound sealedH Y c.stage.good _ (‡fresh h)
      (‡holds h c) p (w.give (v p)) ?_ ?_ (‡soft h c.stage p)
    · transfer [hv]
      exact ⟨congrArg _ hv.1,hv.2.1⟩
    · obtain ⟨k,-,h⟩ := h
      transfer [hv,h]
      rw [h.region_eq]
      exact ⟨_,hv.2.2,rfl⟩
