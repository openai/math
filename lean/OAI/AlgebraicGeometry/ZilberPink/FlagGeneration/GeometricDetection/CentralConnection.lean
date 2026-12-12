module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.AdmissiblePlots
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FamilyDescent
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Connection coefficients at the center of a frame family
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open FlagRealization

private lemma CompatibleFrame.conn : ∀ᵂ M,
    ∀ [AutWorld M] {n : Ix} [Finite n.E] {Y : EstimateFamily n} [Finite (Ax Y)] {S : Scale}
    {y} (r : CompatibleFrame Y S y)
    (D : Derivation ℚ S.K S.K) (p : ★(Plot Y.hall)),
    ☆(p.pt 0 = y) →
    (∀ i : Ax Y, (D (r.b i) : ★ℂ) = ☆(sight p (Y.B.face.X i))) →
    (r.frameFamily.A D).map S.K.subtype = asMat ℂ _ _ ✧(Y.V.boundaryEval p) := by
  eventually M =>
  intro _ n _ Y _ S y r D p hy hd
  ext a t
  simp only [FrameFamily.A, Matrix.map_apply, Matrix.sum_apply, map_sum,
    Matrix.smul_apply, smul_eq_mul,_root_.map_mul]
  calc
    _ = ∑ i, asVec ℂ (Ax Y)
          ✧(fun i => sight p (Y.B.face.X i) * connectionEntry Y y i a t) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (D (r.b i) : ★ℂ) * (r.ω i).map S.K.subtype a t = _
      rw [hd,r.ω_home]
      unfold formAt
      lin_transfer
      rfl
    _ = _ := by
      lin_transfer [hy]
      intro hy
      unfold PeriodVariation.boundaryEval
      rw [← hy,Matrix.sum_apply]
      rfl

def DetectorData.loop {X : SystemData} {n : FI} {Y : HodgeEstimate n.α} (w : DetectorData X Y) : DetectorSystem X Y :=
  ⟨w.j,w.π,w.dec,w.t⟩

namespace InternalDetector

attribute [local instance] plot_nonempty

lemma conn : ∀ᵂ M,
    ∀ [AutWorld M] {X : InternalSystem} {n : Ix} [Finite n.E]
    {Y : EstimateFamily n} [Finite (Ax Y)] {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S v g}, TangentStage S X s v g →
    ∀ (r : CompatibleFrame Y S (w.pass s)) (L : ★(DetectorSystem X Y)), ☆(L = w.loop) →
    ∀ D, (r.frameFamily.A D).map S.K.subtype = asMat ℂ _ _ ✧(L.velocity ⬡(g D)) := by
  eventually M =>
  rintro _ X n _ Y _ w m d s ⟨k,-,h⟩ S v g c r L hL D
  refine (‡CompatibleFrame.conn r D ✧(w.j.plot ⬡(g D)) ?_ ?_).trans ?_
  · have e := c.listen.1 D
    transfer [e]
    exact congrArg _ e
  · intro i
    obtain ⟨z,hz,t⟩ := ‡accepted c (standard_natCast d)
      ✧(w.j.ψ (Y.B.face.X i)) (by
        transfer [h]; let := w.dec; exact h.boundedDetector.coords i)
    have e : r.b i = z := Subtype.ext <| (r.here i).symm.trans <| Eq.trans (by
      transfer
      exact DFunLike.congr_fun (w.j.eval_lift s) _) hz
    rw [e]
    refine (t D).symm.trans ?_
    transfer
    unfold sight
    rw [← Pass.hit, forms_D]
  · congr 1
    transfer [hL]; rw [hL]; rfl
