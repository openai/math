module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.CoordinateSlopes
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ResidueFlow
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# The speed coordinate of a compatible frame
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open FormalFlags
open scoped LaurentSeries
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine)

def Fast {n : FI} (Y : HodgeEstimate n.α) (y : Y.hall.Mark) (i : Y.ι) :=
  Y.V.Adapts Y.g Y.e ∧ Speed i Y.V ∧ Y.basePt y i = 1

private lemma native_speed {n : FI} (Y : HodgeEstimate n.α) (i : Y.ι)
    (y z : Y.hall.Mark) (h : Fast Y y i)
    (hy : IsUnit (Y.frame y)) (hz : IsUnit (Y.frame z))
    (he : ∀ j, j ≠ i → Y.basePt z j = Y.basePt y j) :
    Y.basePt z i • connectionEntry Y z i = connectionEntry Y y i ∧
    framed (Y.frame z) Y.e = framed (Y.frame y) Y.e := by
  obtain ⟨ad,v,one⟩ := h
  obtain ⟨static,res⟩ := v.static _ _ he
  rw [ad _ hz,ad _ hy] at static
  have b : Y.basePt y i • connectionEntry Y y i = _ := v.conn _
  rw [one,one_smul] at b
  exact ⟨(v.conn _).trans (res.trans b.symm),static⟩

private lemma external_speed : ∀ᵂ M, ∀ {n : Ix} [Finite n.E] (Y : EstimateFamily n) (i : Ax Y)
    (y z : Y.Mark), ☆(Fast Y y i) → RegularCenter Y y → RegularCenter Y z →
    (∀ j, j ≠ i → loc Y z j = loc Y y j) → ∀ e, Labels Y e →
    loc Y z i • formAt Y i z = formAt Y i y ∧
    framed (Y.frame z) e = framed (Y.frame y) e := by
  eventually M =>
  intro n _ Y i y z h hy hz he e l
  unfold Ne at he
  constructor
  · unfold formAt
    lin_transfer [h,hy,hz,he]
    exact fun h hy hz he => (native_speed Y i y z h hy hz he).1
  · change FlagInterpolation.push _ (FlagInterpolation.std e) = FlagInterpolation.push _ (FlagInterpolation.std e)
    unfold EstimateFamily.frame
    rw [‡(asFlt_std ℂ) _ _ _ l, ‡(asFlt_push ℂ), ‡(asFlt_push ℂ)]
    congr 1
    transfer [h,hy,hz,he]
    exact (native_speed Y i y z h hy hz he).2

lemma CompatibleFrame.speed : ∀ᵂ M,
    ∀ [AutWorld M] {n : Ix} [Finite n.E] {Y : EstimateFamily n} [Finite (Ax Y)] {S : Scale}
    {y} (r : CompatibleFrame Y S y) (i : Ax Y),
    ☆(Fast Y y i) → IsNilpotent (r.ω i) →
    ∀ c, (r.tread i c).F = (r.frameFamily.flag.vecScale (algebraMap _ _)).map
      (IsNilpotent.exp ((logLine c : (↥S.K)⸨X⸩) • castL (r.ω i))) := by
  eventually M =>
  intro _ n _ Y _ S y r i h hn c
  have hs : r.restrictedCoordinates.center i = 1 := by
    apply Subtype.ext
    change (r.b i : ★ℂ) = 1
    rw [← r.here]
    transfer [h]
    exact h.2.2
  have e (d : r.restrictedCoordinates.ArcPoint (Pi.single i c) r.restrictedCoordinates.home)
      (j : Ax Y) (hj : j ≠ i) : loc Y d.y.val j = loc Y y j := by
    change r.restrictedCoordinates.x d.y j = r.restrictedCoordinates.x r.restrictedCoordinates.here j
    rw [d.on_arc,r.restrictedCoordinates.at_home,Pi.single_eq_of_ne hj,map_zero,mul_zero,add_zero]
  have t (d) := ‡external_speed Y i y _ h r.fresh d.y.prop (e d) _ r.labels
  exact FrameFamily.ArcFrame.speed (r:=r.frameFamily) (‡CompatibleFrame.wide r) i c hn hs
    (fun d => (t d).1.trans (r.ω_home i).symm)
    (fun d => (t d).2)
    (r.frameFamily.arcFrame _)
