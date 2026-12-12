import OAI.Geometry.ExoticSphere.Sweep.FramedRings
import OAI.Geometry.FramedLink.LoopConjugacy
import OAI.Geometry.Skein.SweepTrace

/-!
Identify the oriented loop of a framed ring with the central loop of the annulus.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing Manifold.Cutting _root_.Topology Filter Set Function
open Manifold.Surface hiding logPolar
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily
open CrossingBounds (TangentMap)
open Skein.FramedCurve (spin)

open FramedLink

namespace FramedRing

/-- Parameter circle sense giving a positively tubed orbit. -/
def sense (g : FramedRing) : Circle → Circle :=
  if g.det < 0 then id else Inv.inv

lemma sense_invol (g : FramedRing) : Involutive g.sense := by
  rw [sense]
  split
  · exact fun _ => rfl
  · exact inv_involutive

lemma sense_continuous (g : FramedRing) : Continuous g.sense := by
  rw [sense]
  split
  · exact continuous_id
  · exact continuous_inv

variable {g : FramedRing}

def offset (g : FramedRing) (z : A.X) : Skein.Euclidean 2 :=
  g.lin (z.1.2.val - g.x, z.2.val - g.s)

def gauge (g : FramedRing) (z : A.X) : Circle × Skein.Euclidean 2 :=
  (g.sense z.1.1, g.offset z)

lemma gauge_inj (d : g.det ≠ 0) : Injective g.gauge := by
  intro z w h
  rw [gauge, gauge, Prod.mk.injEq] at h
  have e := (lin_bij d).1 h.2
  rw [Prod.mk.injEq] at e
  exact Prod.ext (Prod.ext (g.sense_invol.injective h.1)
    (Subtype.ext (sub_left_inj.mp e.1))) (Subtype.ext (sub_left_inj.mp e.2))

lemma gauge_pos (a : g.Annular) (u : Circle) :
    g.gauge (a.pos (g.sense u)) = (u, 0) := by
  refine Prod.ext (g.sense_invol u) ?_
  change g.offset _ = 0
  simp [offset, Annular.pos]
  exact map_zero g.lin

open Manifold.SupportedIsotopy (axes)

private lemma translate (r : ℝ) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.realOrientation (fun z : Band => z.val - r) :=
  Manifold.Orientation.positive_band_val.comp
    (show Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun t => t - r) from
      Manifold.Orientation.positive_real (by fun_prop) (by intro x; simp))

private lemma lin_signed (d : g.det ≠ 0) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
      (Manifold.Orientation.withSign (0 < g.det) (Manifold.Collars.euclidean 2).orientation).neg
        g.lin := by
  have p := Manifold.Orientation.positive_axes
  rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_no _ (by simp)] at p
  exact p.negL.of_comp_right axes.surjective (Manifold.Orientation.positive_axis_signed e.toBasis
      g.mat g.mat_det d).neg

lemma gauge_positive (d : g.det ≠ 0) :
    Manifold.Orientation.PreservesOrientation ann.cylinder.inside.orientation tubeOrientation
      g.gauge := by
  rw [Manifold.Collars.cylinder_orientation, tubeOrientation, Manifold.Orientation.leftFirst,
      Manifold.Orientation.withSign_yes _ (by simp)]
  have b :=
    Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation
  have p := ((translate g.x).prod (translate g.s)).comp (lin_signed d)
  rcases d.lt_or_gt with h|h
  · rw [Manifold.Orientation.withSign_no _ h.not_gt,
        Manifold.TangentOrientation.AtlasOrientation.neg_neg] at p
    have s :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation
          Manifold.Orientation.circleOrientation g.sense := by
      rw [sense, ite_eq_left h]; exact Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation
    exact b.comp (s.prod p)
  · rw [Manifold.Orientation.withSign_yes _ h] at p
    have s :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation
          Manifold.Orientation.circleOrientation.neg g.sense :=
      (show g.sense = Inv.inv from ite_eq_right h.not_gt) ▸ Manifold.Orientation.negative_reflect_circ
    have r := s.prod p
    rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
        Manifold.TangentOrientation.AtlasOrientation.neg_neg] at r
    exact b.comp r

lemma offset_d (g : FramedRing) {z : A.X} (hz : g.onAnnulus z) (v : ModelSpace A) :
    derivAt A (TangleCategory.Euclidean 2) g.offset z v = g.annularFrame z v := by
  have b := TangentMap.self (A := A) z v
  have x := b.fst.snd.scalar.sub (TangentMap.rc g.x)
  have s := b.snd.scalar.sub (TangentMap.rc g.s)
  have c (p : Skein.Euclidean 2) : SmoothAt A (TangleCategory.Euclidean 2) (fun _ => p) z :=
    smoothAt_const _
  rw [evalA hz]
  erw [(x.smooth.smul (c _)).d_add (s.smooth.smul (c _)),
    x.smooth.d_smul (c _), s.smooth.d_smul (c _), d_const, d_const,
    smul_zero, smul_zero, zero_add, zero_add]
  exact congrArg₂ (fun x s : ℝ => x • g.p + s • g.q)
    (x.speed.trans (sub_zero _)) (s.speed.trans (sub_zero _))

lemma Annular.oriented (a : g.Annular) :
    FramedComponent ann.cylinder.inside g.annularFrame (a.pos ∘ g.sense) := by
  have : Nonempty A.X := ⟨a.pos 1⟩
  let f := invFun g.gauge
  have left : f ∘ g.gauge = id := funext (leftInverse_invFun (gauge_inj a.det))
  have j (z : A.X) := (gauge_positive a.det).pointwise z
  have p (z : A.X) :
      Manifold.Orientation.PreservesOrientationAt tubeOrientation ann.cylinder.inside.orientation f
        (g.gauge z) :=
    (j z).of_comp_right (by rw [left]; exact (Manifold.Orientation.PreservesOrientation.identity _).pointwise _)
  refine ⟨f, fun u =>
    ⟨by rw [← gauge_pos a]; exact p _, .of_forall fun v =>
      (congrArg f (gauge_pos a v).symm).trans (congrFun left _)⟩, fun u => ?_⟩
  rw [← gauge_pos a]
  let z := a.pos (g.sense u)
  let B := smoothCircle.prod (TangleCategory.Euclidean 2)
  have k : LocalDiffeoAt A B g.gauge z := (j z).regular
  have l : SmoothAt B A f (g.gauge z) := LocalDiffeoAt.smoothAt (p z).regular
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := k.bij.2 w
  change g.annularFrame (f (g.gauge z)) (derivAt B A f _ (derivAt A B g.gauge z v)) =
    (derivAt A B g.gauge z v).2
  have e : f (g.gauge z) = z := congrFun left z
  erw [e, ← ContinuousLinearMap.comp_apply _ _ v, ← l.d_comp k.smoothAt, left, d_id]
  exact (g.offset_d (a.hit _) v).symm.trans ((TangentMap.of (v := v) k.smoothAt).snd.speed)

lemma Annular.represents_rotor (a : g.Annular) :
    RepresentsLink ann.cylinder.inside g.annularFrame [circleLoopBasedLoopClass (a.pos ∘ g.sense)
      (((continuous_id.prodMk continuous_const).prodMk continuous_const).comp g.sense_continuous)] :=
  RepresentsLink.single (show Injective (a.pos ∘ g.sense) from
    (show Injective a.pos from fun _ _ h => congrArg (Prod.fst ∘ Prod.fst) h).comp g.sense_invol.injective)
    (a.supp.trans (g.sense_invol.surjective.range_comp _).symm) a.oriented _
    (Conjugate.refl _)

def zeroLift : C(ann.X, ann.cylinder.inside.X) :=
  ⟨fun z => (z, 0), continuous_id.prodMk continuous_const⟩

def centralPath (g : FramedRing) : PathClass (((1, 0), 0) : ann.cylinder.inside.X) ((1, 0), 0) :=
  (if g.det < 0 then SweepTrace.generator else SweepTrace.generator.symm).map zeroLift

lemma representsSegment_central (g : FramedRing) :
    RepresentsPath (fun t => ((g.sense (circleLoop t), 0), 0)) g.centralPath := by
  have h : RepresentsPath (fun t => (circleLoop t, 0)) SweepTrace.generator :=
    RepresentsPath.mk (SweepTrace.roundPath.map (continuous_id.prodMk continuous_const))
  unfold sense centralPath
  split
  · exact h.map zeroLift
  have i (t : unitInterval) : (circleLoop t)⁻¹ = circleLoop (unitInterval.symm t) := by
    change (spin t)⁻¹ = spin (1-t)
    have e : spin 1 = 1 := circleLoop.target.trans Manifold.PlanarIsotopy.spin_zero
    rw [Manifold.PlanarIsotopy.spin_sub, e, one_div]
  simp_rw [i]
  exact h.symm.map zeroLift

private def contractBand (t : unitInterval) (x : Band) : Band :=
  ⟨(1-t.val) * x.val, by
    have h :=
      convex_Ioo (𝕜 := ℝ) _ _ x.property (show (0 : ℝ) ∈ Band from ⟨by norm_num, by norm_num⟩)
      (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)
    simpa [smul_eq_mul] using h⟩

lemma Annular.represents_centralLoop (a : g.Annular) :
    RepresentsLink ann.cylinder.inside g.annularFrame [⟨_, g.centralPath⟩] := by
  let H : unitInterval × Circle → ann.cylinder.inside.X :=
    fun p => ((g.sense p.2, contractBand p.1 ⟨_, a.x⟩), contractBand p.1 ⟨_, a.s⟩)
  have c (x : Band) : Continuous (fun p : unitInterval × Circle => contractBand p.1 x) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).subtype_mk _
  have hc : Continuous H := ((g.sense_continuous.comp continuous_snd).prodMk (c _)).prodMk (c _)
  refine a.represents_rotor.conj (.cons ?_ .nil)
  unfold circleLoopBasedLoopClass
  apply RepresentsPath.independentOn hc
  · have e (t) : H (0,circleLoop t) = a.pos (g.sense (circleLoop t)) := by simp [H,contractBand, Annular.pos]
    simp_rw [e]
    exact RepresentsPath.mk (circleLoop.map _)
  · have e (t) : H (1, circleLoop t) = ((g.sense (circleLoop t), 0), 0) := by
      simp [H, contractBand]
      rfl
    simp_rw [e]
    exact representsSegment_central g

end FramedRing
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
