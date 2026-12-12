import OAI.Geometry.ExoticSphere.Disk.PhaseJumps

/-!
At an isolated transverse crossing, the phase jump along a swept path is the weighted local index.
-/

/-! ## Field jumps -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

open Skein.SeparatingCut.Phases PageFibration

variable {X : Manifold.Collars.OrientedManifold 3} {m : ColoredLink X.toOpenManifold}
  {u : X.X → Circle}
  {U : Set X.X} {Y : X.X × ℝ → X.X} {L B : X.X → ℝ}
  {x : X.X} {f : ℝ → X.X} {s : ℝ}

structure IsolatedCrossing (m : ColoredLink X.toOpenManifold) (U : Set X.X)
    (f : ℝ → X.X) (s : ℝ) : Prop extends PositiveParam X.orientation (combinedFrame m) f s where
  mem : f s ∈ U
  avoids : ∀ᶠ r in 𝓝[≠] s, f r ≠ f s

lemma isolatedCrossing (mx : x ∈ U) (sub : U ⊆ m.s) :
    ∃ f s, IsolatedCrossing m U f s ∧ x = f s := by
  obtain ⟨f, c, s, rfl⟩ := belongs X.orientation (flag_tidy m) ((flag_s m).symm ▸ sub mx)
  refine ⟨_, _, ⟨circuitPositiveParam c s, mx, ?_⟩, rfl⟩
  obtain ⟨V, h, i⟩ := (spin_here s).inj
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with r hr n e
  exact n (i hr (mem_of_mem_nhds h) (c.inj e))

/-- The two conclusions at a point of a jump calculation. -/
def LocalIndexAt (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (P : X.X → ℝ) (x : X.X) (n : ℤ) :=
  HasSideLimits (orientedCurve X.orientation (combinedFrame m)) (weightedPhase m u) P x ∧
    jump (orientedCurve X.orientation (combinedFrame m)) P x = n

/-- Nearby verticals have no obstructions, possibly except x itself. -/
def IsolatedHits (m : ColoredLink X.toOpenManifold) (Y : X.X × ℝ → X.X)
    (U : Set X.X) (x : X.X) :=
  ∀ᶠ y in 𝓝[U] x, y ≠ x → AvoidsSupport m Y y

namespace AlignedLift
variable (h : AlignedLift m u U Y L B) (p : IsolatedCrossing m U f s)
include h p

lemma along : Tendsto f (𝓝 s) (𝓝[U] (f s)) := by
  have t : Tendsto f (𝓝 s) (𝓝[m.s] (f s)) := by
    rw [←flag_s]
    exact (p.trace ((flag_tidy m).frameRegularity _)).le
  exact tendsto_nhdsWithin_iff.mpr ⟨p.smoothAt.continuous, t (h.nhd _ p.mem)⟩

lemma nearby (c : IsolatedHits m Y U (f s)) :
    ∀ᶠ r in 𝓝[≠] s, f r ∈ U ∧ AvoidsSupport m Y (f r) := by
  have t := (h.along p).mono_left (show 𝓝[≠] s ≤ _ from nhdsWithin_le_nhds)
  filter_upwards [t.eventually self_mem_nhdsWithin, t.eventually c, p.avoids]
    with r a b n using ⟨a, b n⟩

lemma localIndexAt (c : IsolatedHits m Y U (f s)) {n : ℤ}
    (d : JumpSize s (field m u Y L B ∘ f) n) :
    LocalIndexAt m u (field m u Y L B) (f s) n := by
  obtain ⟨a, b, l, r, e⟩ := d
  have limit : Tendsto (spin ∘ (field m u Y L B ∘ f)) (𝓝[≠] s)
      (𝓝 (weightedPhase m u (f s))) := by
    have ac := ((weightedPhase_continuousOn h.phase.continuousOn).mono h.area _ p.mem).tendsto
    exact ((ac.comp (h.along p)).mono_left nhdsWithin_le_nhds).congr'
      ((h.nearby p c).mono fun _ k => (h.field_spin k.1 k.2).symm)
  have el := tendsto_nhds_unique (spin_cont.continuousAt.tendsto.comp l)
    (limit.mono_left (nhdsLT_le_nhdsNE _))
  have er := tendsto_nhds_unique (spin_cont.continuousAt.tendsto.comp r)
    (limit.mono_left (nhdsGT_le_nhdsNE _))
  have side := p.side ((flag_tidy m).frameRegularity _)
  have tl :
      Tendsto (field m u Y L B) ((orientedCurve X.orientation (combinedFrame m)).side (f s) false)
        (𝓝 a) :=
    by rw [side,tendsto_map'_iff]; exact l
  have tr :
      Tendsto (field m u Y L B) ((orientedCurve X.orientation (combinedFrame m)).side (f s) true)
        (𝓝 b) :=
    by rw [side,tendsto_map'_iff]; exact r
  constructor
  · intro b
    cases b
    · exact ⟨_, tl, el⟩
    · exact ⟨_, tr, er⟩
  · have g := orientedCurve_isClosedCurve X.orientation (flag_tidy m)
    rw [jump, g.sideLimit_eq p.enters.self_of_nhds tl, g.sideLimit_eq p.enters.self_of_nhds tr,
      e, Int.floor_intCast]

lemma field_jumpSize {a b : ℝ} (d : JumpSize s (pathLift m u Y ∘ f) a)
    (k : JumpSize s (B ∘ f) b) :
    JumpSize s (field m u Y L B ∘ f)
      (weight m (f s) * (0 - a - weight m (f s) * b)) := by
  have l := jumpSize_zero_of_continuousAt (show ContinuousAt (L ∘ f) s from
    (h.continuousTop _ p.mem).tendsto.comp (h.along p))
  refine (((l.sub d).sub (k.scale _)).scale _).congr ?_
  have t := ((h.along p).mono_right (nhdsWithin_mono _ h.area))
  filter_upwards [nhdsWithin_le_nhds
    (t.eventually (weight_local (h.area p.mem)))] with z hz
  simp only [comp_apply, field, hz]

lemma index_weighted {n : ℤ} (c : IsolatedHits m Y U (f s)) (q : AvoidsSupport m Y (f s))
    (d : JumpSize s (B ∘ f) (- (n : ℝ))) :
    LocalIndexAt m u (field m u Y L B) (f s) (n * weight m (f s)^2) := by
  have t : Tendsto f (𝓝 s) (𝓝[{x | x ∈ U ∧ AvoidsSupport m Y x}] (f s)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨p.smoothAt.continuous, ?_⟩
    rw [←nhdsNE_sup_pure]
    exact ⟨h.nearby p c, ⟨p.mem, q⟩⟩
  apply h.localIndexAt p c
  have ct : ContinuousAt (pathLift m u Y ∘ f) s :=
    (h.pathLift_continuousOn _ ⟨p.mem, q⟩).tendsto.comp t
  convert h.field_jumpSize p (jumpSize_zero_of_continuousAt ct) d using 1
  push_cast
  ring

omit p in
lemma index_zero (mx : x ∈ U) (c : IsolatedHits m Y U x) (q : AvoidsSupport m Y x)
    (b : ContinuousWithinAt B U x) :
    LocalIndexAt m u (field m u Y L B) x 0 := by
  obtain ⟨f, s, p, rfl⟩ := isolatedCrossing mx h.area
  have ct : ContinuousAt (B ∘ f) s := b.tendsto.comp (h.along p)
  simpa using h.index_weighted p c q (n := 0) (by simpa using jumpSize_zero_of_continuousAt ct)

end AlignedLift

def crossingDerivative (m : ColoredLink X.toOpenManifold) (Z : ℝ × ℝ → X.X) (s t : ℝ) : Slope :=
  (combinedFrame m (Z (s, t))).comp (derivAt (R.prod R) X.toOpenManifold Z (s, t))

lemma Phase.continuousAt_remove_pole {Z : ℝ × ℝ → X.X} {t} (h : Phase m u)
    (hsmooth : SmoothAt (R.prod R) X.toOpenManifold Z (s, t)) (mx : Z (s, t) ∈ m.s)
    (n : determinant (crossingDerivative m Z s t) ≠ 0) :
    ContinuousAt (fun z =>
      u (Z z) / linearPhase (crossingDerivative m Z s t) s t z ^ weight m (Z (s,t))) (s,t) := by
  obtain ⟨F, w, e⟩ := (flag_tidy m).frameRegularity (Z (s, t))
  have ms : Z (s, t) ∈ TangleCategory.support (combinedFrame m) := (flag_s m).symm ▸ mx
  have jet := (e.self_of_nhds.2 ms).2
  have c := h.normal mx (f := F) ⟨w.cOneAt, e.mono (fun _ k => k.1.mpr), jet⟩
  have d : HasFDerivAt (F ∘ Z) (crossingDerivative m Z s t) (s, t) := by
    rw [crossingDerivative, ← jet, ← w.d_comp hsmooth]
    have j := (w.comp hsmooth).diff.hasMFDerivAt.2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at j
    exact j
  have b := linearPhase_cancel n (e.self_of_nhds.1.mpr ms) d
  refine ((c.comp hsmooth.continuous).mul (b.zpow (weight m (Z (s, t))))).congr ?_
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply, comp_apply, Pi.div_apply, Pi.pow_apply, div_zpow]
  rw [← mul_div_assoc, div_mul_cancel]

def sweptPath (Y : X.X × ℝ → X.X) (f : ℝ → X.X) (z : ℝ × ℝ) :=
  Y (f z.1, z.2)

lemma AlignedLift.crossing (h : AlignedLift m u U Y L B) (p : IsolatedCrossing m U f s)
    (c : IsolatedHits m Y U (f s)) (b : ContinuousWithinAt B U (f s))
    {t} (mt : t ∈ Ioo 0 1) (hit : Y (f s, t) ∈ m.s)
    (uniq : ∀ t' ∈ seg, 0 < t' → Y (f s, t') ∈ m.s → t' = t)
    (n : determinant (crossingDerivative m (sweptPath Y f) s t) ≠ 0) :
    LocalIndexAt m u (field m u Y L B) (f s)
      (weight m (f s) * weight m (Y (f s, t)) * orientationSign (crossingDerivative m
            (sweptPath Y f) s t)) := by
  let I := {r | ContinuousAt f r ∧ f r ∈ U ∧ (r ≠ s → AvoidsSupport m Y (f r))}
  have v : I ∈ 𝓝 s := by
    have k := eventually_nhdsWithin_iff.mp (h.nearby p c)
    have l : ∀ᶠ r in 𝓝 s, f r ∈ U := (h.along p).eventually self_mem_nhdsWithin
    filter_upwards [p.smoothAt.near, l, k] with r sr mr cr using
      ⟨(show SmoothAt R X.toOpenManifold f _ from sr).continuous, mr, fun e => (cr e).2⟩
  have z : SmoothAt (R.prod R) X.toOpenManifold (sweptPath Y f) (s, t) :=
    (h.smoothAt _ p.mem _ ⟨mt.1.le, mt.2.le⟩).comp
      ((p.smoothAt.comp smoothAt_fst).pair smoothAt_snd)

  have jump : JumpSize s (pathLift m u Y ∘ f)
      (weight m (Y (f s, t)) * (-(orientationSign (crossingDerivative m (sweptPath Y f) s t) : ℝ))) := by
    let F := fun q : ℝ × ℝ => pathPhase m u Y (f q.1, q.2)
    apply linearPhase_phaseChange n mt _ v F
    intro q mq
    by_cases e : q = (s, t)
    · subst q
      apply ContinuousAt.continuousWithinAt
      refine (h.phase.continuousAt_remove_pole z hit n).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds mt.1.ne')]
        with r nr
      unfold F
      rw [pathPhase, ite_eq_right nr]
      rfl
    · have safe : 0 < q.2 → Y (f q.1, q.2) ∉ m.s := by
        intro pos m'
        by_cases a : q.1 = s
        · rw [a] at m'
          exact e (Prod.ext a (uniq q.2 mq.2 pos m'))
        exact mq.1.2.2 a q.2 mq.2 pos m'
      have bt : ContinuousWithinAt F (I ×ˢ seg) q :=
        (h.pathPhase_continuousOn mq.1.2.1 mq.2 safe).comp (f := fun r : ℝ × ℝ => (f r.1, r.2))
          (((mq.1.1.comp continuousAt_fst).prodMk_nhds
            continuousAt_snd).mono_left nhdsWithin_le_nhds)
          (fun _ k => ⟨k.1.2.1, k.2⟩)
      exact bt.div' (((linearPhase_continuousOn n e).zpow _).continuousWithinAt)

  have ct : ContinuousAt (B ∘ f) s := b.tendsto.comp (h.along p)
  apply h.localIndexAt p c
  convert h.field_jumpSize p jump (jumpSize_zero_of_continuousAt ct) using 1
  push_cast
  ring

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere
