import OAI.Geometry.Manifold.Sard
import OAI.Geometry.Skein.FramingClass
import OAI.Geometry.Skein.SignedDisk.Generators.Collars
import OAI.Topology.HermitianLine.Degree

/-!
A trivialization of the phase line glues local defining functions on the boundary sphere and gives a
transverse extension.
-/

/-! On the boundary sphere the phase line of our sheet trivializes, with section adjusted to be
exactly one on the prescribed vertical tails. Thus local defining functions can be rotated
compatibly. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Set Filter
open Function hiding support
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing
open FramedFamily hiding ModelSpace
open Skein
open SeparatingCut.Phases
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

lemma boxBoundary_section {L : Line SpaceTime} (h : L.LocallyTrivialOn boxBoundary) :
    ∃ g, L.SectionOn g boxBoundary := by
  have : Subsingleton (Hc boxBoundary 2) :=
    vanish_homeo boundaryHomeo (vanish_sphere (n := 1) (by simp [AmbientEuclidean, SpaceTime, Space, TransversePlane]))
  have := isCompact_iff_compactSpace.mp boxBoundary_compact
  let i := fun z : boxBoundary => z.val
  have l : (L.pull i).LocallyTrivial := h.pull continuous_subtype_val.continuousOn (fun z _ => z.2)
  have t : (L.pull i).CompactlySupported := by simp [Line.CompactlySupported]
  obtain ⟨g, hg, _⟩ :=
    lineClass_eq_zero.mp (show lineClass (L.pull i) l t = 0 from Subsingleton.elim ..)
  refine ⟨extend i g 1, ?_⟩
  have := (Line.pull_has_iff Topology.IsEmbedding.subtypeVal L (extend i g 1)).mp
    (by rw [extend_comp Subtype.val_injective]; exact hg)
  rwa [Subtype.range_val] at this

lemma edgeTracks_phase {g : SpaceTime → Circle} (h : ContinuousOn g (edgeTracks p q)) :
    ∃ f, Continuous f ∧ EqOn f g (edgeTracks p q) := by
  have := isCompact_iff_compactSpace.mp (edgeTracks_compact p q)
  have : Subsingleton (Hc (edgeTracks p q) 1) := by
    apply vanish_homeo (Homeomorph.Set.prod band (endpoints p q))
    have := (endpoints_finite p q).fintype
    have : ContractibleSpace ↑band :=
      (convex_Icc ..).contractibleSpace (nonempty_Icc.mpr (by norm_num))
    have : Subsingleton (Hc (endpoints p q) 1) := Hc.discrete 0
    exact (contractible_snd (Y := band) (X := endpoints p q) (n := 1)).2.subsingleton
  have r : Continuous ((edgeTracks p q).domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp h
  obtain ⟨a, c, _, e⟩ :=
    phase_eq_zero.mp (show Hc.phase _ r (by simp [EventuallyEq]) = 0 from Subsingleton.elim ..)
  have k := extend_comp Subtype.val_injective a 0
  obtain ⟨b, d, f⟩ := Line.extend_cont (edgeTracks_compact p q).isClosed
    (a := extend Subtype.val a 0)
    (continuousOn_iff_continuous_domRestrict.mpr (by
      change Continuous (_ ∘ _)
      rwa [k]))
  refine ⟨_, Circle.exp.continuous.comp d, fun z m => ?_⟩
  rw [comp_apply, f m, show extend _ _ _ z = a ⟨z, m⟩ from congrFun k ⟨z, m⟩]
  exact congrFun e ⟨z, m⟩

abbrev planeToComplex := Complex.equivRealProdCLM.symm

abbrev coordinateEquiv : TransversePlane ≃L[ℝ] Skein.Euclidean 2 :=
  planeToComplex.trans inPlane.symm.toContinuousLinearEquiv

private theorem plate_dim : Module.finrank ℝ (Skein.Euclidean 2) = 2 := by simp [Skein.Euclidean]

private abbrev BoxSpace := OpenManifold.self SpaceTime rfl

variable (X Y : MovieMap.BasedTangle p q)

private def boundaryFrame : TangleCategory.Frame BoxSpace :=
  fun z => coordinateEquiv.toContinuousLinearMap.comp (boundaryData X Y z)

private lemma boundaryFrame_mesh {z} :
    z ∈ TangleCategory.support (boundaryFrame X Y) ↔ z ∈ support (boundaryData X Y) := by
  constructor
  · intro h e
    apply h
    unfold boundaryFrame
    rw [e, ContinuousLinearMap.comp_zero]
  · intro h e
    exact h (ContinuousLinearMap.ext fun v => coordinateEquiv.injective (by
      rw [zero_apply, map_zero]
      exact DFunLike.congr_fun e v))

lemma boundaryData_rank {z} (m : z ∈ support (boundaryData X Y)) :
    Surjective (boundaryData X Y z) :=
  (endTangle X Y (sideSign z.1)).toTangle.regularFamily.productRegion.rank m

private lemma boundaryFrame_regular {z} (hz : z ∈ boxBoundary) :
    RegularFrameAt BoxSpace (boundaryFrame X Y) z := by
  have A := boundaryData_regular X Y z hz 0
  have c : ContDiff ℝ ∞ (Prod.mk (0 : ℝ) (α := ℝ) (β := SpaceTime)) :=
    contDiff_const.prodMk contDiff_id
  by_cases m : z ∈ support (boundaryData X Y)
  swap
  · obtain ⟨a, n⟩ := exists_ne (0 : Skein.Euclidean 2)
    refine ⟨fun _ => a, smoothAt_const _, ?_⟩
    filter_upwards [c.continuous.continuousAt.eventually (A.away m)] with y n'
    rw [show boundaryFrame X Y y ≠ 0 ↔ _ from boundaryFrame_mesh X Y]
    exact ⟨iff_of_false n n', fun h => (n' h).elim⟩
  obtain ⟨g, h, r, s⟩ := A.form m
  let f := g ∘ Prod.mk (0 : ℝ)
  have k : SmoothNear f z := by
    filter_upwards [c.continuous.continuousAt.eventually h] with y d
    exact d.comp y c.contDiffAt
  refine ⟨coordinateEquiv ∘ f, (smoothAt_self_iff rfl plate_dim _ _).mpr (k.mono fun y d =>
    coordinateEquiv.contDiff.contDiffAt.comp y d), ?_⟩
  filter_upwards [k, c.continuous.continuousAt.eventually (r.and s)] with y d b
  rw [show boundaryFrame X Y y ≠ 0 ↔ _ from boundaryFrame_mesh X Y]
  refine ⟨(map_eq_zero_iff coordinateEquiv coordinateEquiv.injective).trans b.1.symm,
    fun m => ⟨coordinateEquiv.surjective.comp (boundaryData_rank X Y m), ?_⟩⟩
  change SpaceTime at y
  have e : HasFDerivAt f (boundaryData X Y y) y := by
    rw [← show fderiv ℝ f y = boundaryData X Y y from b.2 m]
    exact ((show ContDiffAt ℝ ∞ f y from d).differentiableAt (by simp)).hasFDerivAt
  exact (d_self rfl plate_dim _ _).trans (coordinateEquiv.hasFDerivAt.comp y e).fderiv

/-- Twisted phase continuity relative local defining functions. -/
def CompatiblePhase (g : SpaceTime → Circle) :=
  ∀ z ∈ boxBoundary, ∃ f : SpaceTime → Skein.Euclidean 2,
    ContinuousWithinAt (fun y => g y / unitDirection (f y)) boxBoundary z ∧
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y ∧ (f y = 0 ↔ y ∈ support (boundaryData X Y)) ∧
      (y ∈ support (boundaryData X Y) →
       HasFDerivAt f (coordinateEquiv.toContinuousLinearMap.comp (boundaryData X Y y)) y)

lemma compatiblePhase_exists : ∃ g, CompatiblePhase X Y g := by
  let L : Line SpaceTime := phaseLine BoxSpace (boundaryFrame X Y)
  obtain ⟨g, h⟩ := boxBoundary_section (L := L)
    (phaseLine_bundleOn (fun _ hz => boundaryFrame_regular X Y hz))
  refine ⟨g, fun z hz => ?_⟩
  have k := boundaryFrame_regular X Y hz
  obtain ⟨f, s, c⟩ := k
  refine ⟨f, ?_, ?_⟩
  · by_cases m : z ∈ TangleCategory.support (boundaryFrame X Y)
    · apply (h z hz).continuous
      exact ((boundaryFrame_regular X Y hz).phase m
        ⟨s.cOneAt, c.mono (fun _ h => h.1.mpr), (c.self_of_nhds.2 m).2⟩).within boxBoundary
    · have a : ContinuousWithinAt g boxBoundary z := by
        simpa only [div_one] using (h z hz).continuous ((phaseLine_off m).within boxBoundary)
      exact a.div' ((contAt_unitDirection (mt c.self_of_nhds.1.mp m)).comp
          s.continuous).continuousWithinAt
  · change SpaceTime → Skein.Euclidean 2 at f
    have b := (smoothAt_self_iff rfl plate_dim f z).mp s
    refine (b.and c).mono (fun y ⟨a, l, m⟩ => ⟨a, l.trans (boundaryFrame_mesh X Y), fun i => ?_⟩)
    have e : fderiv ℝ f y = coordinateEquiv.toContinuousLinearMap.comp (boundaryData X Y y) :=
      (d_self rfl plate_dim f y).symm.trans (m ((boundaryFrame_mesh X Y).mpr i)).2
    rw [← e]
    exact (a.differentiableAt (by simp)).hasFDerivAt

lemma unroll : ∃ g, CompatiblePhase X Y g ∧ EqOn g 1 (edgeTracks p q) := by
  obtain ⟨g, h⟩ := compatiblePhase_exists X Y
  have b := edgeTracks_mesh X Y
  have c : ContinuousOn g (edgeTracks p q) := by
    intro z hz
    obtain ⟨f, a, d⟩ := h z (b hz).1
    have s : ∀ᶠ y in 𝓝[edgeTracks p q] z, g y = g y / unitDirection (f y) := by
      filter_upwards [self_mem_nhdsWithin, d.filter_mono nhdsWithin_le_nhds] with y hy k
      rw [k.2.1.mpr (b hy).2, unitDirection_zero, div_one]
    exact (a.mono fun _ hy => (b hy).1).congr_of_eventuallyEq s (s.self_of_nhdsWithin hz)
  obtain ⟨u, d, e⟩ := edgeTracks_phase c
  refine ⟨fun z => g z / u z, fun z hz => ?_, fun _ hz => div_eq_one.mpr (e hz).symm⟩
  obtain ⟨f, a, l⟩ := h z hz
  refine ⟨f, ?_, l⟩
  rw [show (fun y => g y / u y / unitDirection (f y)) =
      (fun y => g y / unitDirection (f y) / u y) from funext fun y => div_right_comm ..]
  exact a.div' d.continuousWithinAt

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Gluing local defining functions on the boundary sphere. Match the normal jet up to a
positive linear map on each sheet point, and exactly on the prescribed vertical sides. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Set Filter
open Function hiding support
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing
open FramedFamily hiding ModelSpace
open Skein
open SeparatingCut.Phases
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

private def blendFrames (b : SpaceTime → ℝ) (g f : SpaceTime → ℂ) :=
  b • g + (fun y => 1 - b y) • f

private lemma combine
    (R : SpaceTime → (SpaceTime → ℂ) → Prop)
    (congr : ∀ {z g f}, R z g → g =ᶠ[𝓝 z] f → R z f)
    (blend : ∀ {z g f b}, R z g → R z f → DifferentiableAt ℝ b z → b z ∈ Icc 0 1 →
      R z (blendFrames b g f))
    (loc : ∀ z ∈ boxBoundary, ∃ g, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y ∧ R y g) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ z ∈ boxBoundary, R z g := by
  let Better (s : Set SpaceTime) := ∀ f : SpaceTime → ℂ, ContDiff ℝ ∞ f → ∃ g,
      ContDiff ℝ ∞ g ∧ ∀ y, (y ∈ s ∨ R y f) → R y g
  suffices h : Better boxBoundary by
    obtain ⟨g, d, r⟩ := h (fun _ => 0) contDiff_const
    exact ⟨g, d, fun y m => r y (.inl m)⟩
  refine boxBoundary_compact.induction_on (p := Better) (fun f d =>
    ⟨f,d,fun _ h => h.resolve_left (by simp)⟩) ?_ ?_ ?_
  · intro s t e h f d
    obtain ⟨g, d, r⟩ := h f d
    exact ⟨g, d, fun y m => r y (m.imp_left (fun i => e i))⟩
  · intro s t h k f d
    obtain ⟨g, d, r⟩ := h f d
    obtain ⟨j, d, u⟩ := k g d
    refine ⟨j, d, fun y m => u y ?_⟩
    rcases m with (m|m)|m
    · exact .inr (r y (.inl m))
    · exact .inl m
    · exact .inr (r y (.inr m))
  · intro z hz
    obtain ⟨g, d⟩ := loc z hz
    obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp d
    let b : ContDiffBump z := ⟨r/2, r, by linarith, by linarith⟩
    have q : (0:ℝ) < b.rIn := by change _ < r/2; linarith
    have t : ContDiff ℝ ∞ (b : SpaceTime → ℝ) := b.contDiff
    refine ⟨Metric.ball z b.rIn, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ q),
      fun f e => ?_⟩
    let k := blendFrames b g f
    suffices s : ∀ y, ContDiffAt ℝ ∞ k y ∧
        ((y ∈ Metric.ball z b.rIn ∨ R y f) → R y k) by
      exact ⟨k, contDiff_iff_contDiffAt.mpr (fun y => (s y).1), fun y => (s y).2⟩
    intro y
    by_cases m : y ∈ Metric.closedBall z b.rOut
    · obtain ⟨a, u⟩ := h m
      refine ⟨(t.contDiffAt.smul a).add
        ((contDiffAt_const.sub t.contDiffAt).smul e.contDiffAt), ?_⟩
      rintro (m|l)
      · refine congr u ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds m] with x hx
        simp [k, blendFrames, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
      · exact blend u l (t.differentiable (by simp) y) ⟨b.nonneg, b.le_one⟩
    have l : k =ᶠ[𝓝 y] f := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds m] with x hx
      change ¬ dist x z ≤ b.rOut at hx
      simp [k, blendFrames, b.zero_of_le_dist (not_le.mp hx).le]
    exact ⟨e.contDiffAt.congr_of_eventuallyEq l, fun o => congr (o.resolve_left (fun i =>
      m ((Metric.mem_ball.mp i).trans b.rIn_lt_rOut).le)) l.symm⟩

private def positiveRatio (s : Circle) (c : ℂ) := 0 < (c / s).re

private lemma positiveRatio_ne {s c} (h : positiveRatio s c) : c ≠ 0 := by
  rintro rfl
  simp [positiveRatio] at h

private lemma positiveRatio_smul {s c} (h : positiveRatio s c) {r : ℝ} (p : 0 < r) :
    positiveRatio s (r • c) := by
  unfold positiveRatio
  rw [smul_div_assoc]
  simpa using mul_pos p (show 0 < (c / (s : ℂ)).re from h)

private lemma positiveRatio_mix {s c d} (h : positiveRatio s c) (k : positiveRatio s d)
    {r : ℝ} (p : r ∈ Icc 0 1) : positiveRatio s (r • c + (1-r) • d) := by
  rcases eq_or_lt_of_le p.1 with e|e
  · simpa [← e]
  rcases eq_or_lt_of_le p.2 with f|f
  · simpa [f]
  unfold positiveRatio
  rw [add_div, Complex.add_re]
  exact add_pos (positiveRatio_smul h e) (positiveRatio_smul k (sub_pos.mpr f))

variable (X Y : MovieMap.BasedTangle p q) (n : SpaceTime → Circle)

private abbrev complexMultiplier (c : ℂ) :=
  ContinuousLinearMap.mul ℝ ℂ c

private def scaledFrame (z : SpaceTime) (c : ℂ) : SpaceTime →L[ℝ] ℂ :=
  (complexMultiplier c).comp (planeToComplex.toContinuousLinearMap.comp (boundaryData X Y z))

private def HasLocalDefiningJet (z : SpaceTime) (f : SpaceTime → ℂ) :=
  z ∈ boxBoundary →
    (z ∉ support (boundaryData X Y) → positiveRatio (n z) (f z)) ∧
    (z ∈ support (boundaryData X Y) →
      f z = 0 ∧ ∃ c, positiveRatio (n z) c ∧
        (z ∈ edgeTracks p q → c = 1) ∧ HasFDerivAt f (scaledFrame X Y z c) z)

private lemma hasLocalDefiningJet_congr {z g f} (h : HasLocalDefiningJet X Y n z g)
    (e : g =ᶠ[𝓝 z] f) : HasLocalDefiningJet X Y n z f := by
  intro m
  rw [← e.eq_of_nhds]
  refine ⟨(h m).1, fun l => ?_⟩
  obtain ⟨u, c, v, t, k⟩ := (h m).2 l
  exact ⟨u, c, v, t, k.congr_of_eventuallyEq e.symm⟩

private lemma scaledFrame_mix (z : SpaceTime) (c d : ℂ) (a b : ℝ) :
    scaledFrame X Y z (a • c + b • d) =
      a • scaledFrame X Y z c + b • scaledFrame X Y z d := by
  apply ContinuousLinearMap.ext
  intro v
  simp [scaledFrame, complexMultiplier, mul_assoc]

private lemma smul_zero_jet
    {b : SpaceTime → ℝ} {f : SpaceTime → ℂ} {z} {L : SpaceTime →L[ℝ] ℂ}
    (d : DifferentiableAt ℝ b z) (k : f z = 0) (h : HasFDerivAt f L z) :
    HasFDerivAt (b • f) (b z • L) z := by
  simpa only [k, ContinuousLinearMap.smulRight_zero, add_zero] using d.hasFDerivAt.smul h

private lemma hasLocalDefiningJet_mix {z g f} (h : HasLocalDefiningJet X Y n z g)
    (k : HasLocalDefiningJet X Y n z f)
    {b : SpaceTime → ℝ} (d : DifferentiableAt ℝ b z) (t : b z ∈ Icc 0 1) :
    HasLocalDefiningJet X Y n z (blendFrames b g f) := by
  intro m
  refine ⟨fun l => positiveRatio_mix ((h m).1 l) ((k m).1 l) t, fun l => ?_⟩
  obtain ⟨u, c, i, j, a⟩ := (h m).2 l
  obtain ⟨v, e, r, s, y⟩ := (k m).2 l
  refine ⟨by simp [blendFrames, u, v], _, positiveRatio_mix i r t, ?_, ?_⟩
  · intro w
    rw [j w, s w, ← add_smul, add_sub_cancel, one_smul]
  · rw [scaledFrame_mix]
    exact (smul_zero_jet d u a).add
      (smul_zero_jet (d.const_sub 1) v y)

private lemma hasNoClosedComponent_near {f : SpaceTime → Skein.Euclidean 2} {z}
    (c : ContinuousWithinAt (fun y => n y / unitDirection (f y)) boxBoundary z) :
    let a := n z / unitDirection (f z)
    ∀ᶠ y in 𝓝 z, y ∈ boxBoundary → positiveRatio (n y) (a * (unitDirection (f y) : ℂ)) := by
  intro a
  have h :
      ContinuousWithinAt (fun y => ((a / (n y / unitDirection (f y)) : Circle) : ℂ).re) boxBoundary
        z :=
    (Complex.continuous_re.comp continuous_subtype_val).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.div' c)
  rw [← eventually_nhdsWithin_iff]
  filter_upwards [h.eventually (lt_mem_nhds (show 0 < _ by simp [a]))] with y k

  change 0 < ((a / (n y / unitDirection (f y)) : Circle) : ℂ).re at k
  rwa [div_div_eq_mul_div, Circle.coe_div, Circle.coe_mul] at k

private lemma lift_turn (x : Skein.Euclidean 2) (m : x ≠ 0) (a : ℂ) :
    a * inPlane x = ‖x‖ • (a * (unitDirection x : ℂ)) := by
  rw [unitDirection, dite_eq_right m, mul_smul_comm]
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr m) _).symm

private lemma spots (h : CompatiblePhase X Y n) (t : EqOn n 1 (edgeTracks p q)) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ z ∈ boxBoundary, HasLocalDefiningJet X Y n z g := by
  refine combine _ (hasLocalDefiningJet_congr X Y n) (fun m l => hasLocalDefiningJet_mix X Y n m l)
    ?_
  intro z hz
  obtain ⟨f, c, d⟩ := h _ hz
  let a : ℂ := n z / (unitDirection (f z) : ℂ)
  let L := (complexMultiplier a).comp inPlane.toContinuousLinearEquiv.toContinuousLinearMap
  have e : ∀ᶠ y in 𝓝 z, y ∈ edgeTracks p q → a = 1 := by
    by_cases m : z ∈ edgeTracks p q
    · have r := d.self_of_nhds.2.1.mpr (edgeTracks_mesh X Y m).2
      exact .of_forall fun _ _ => by simp [a,t m,r,unitDirection_zero]
    exact Eventually.mono ((edgeTracks_compact p q).isClosed.isOpen_compl.mem_nhds m :
      ∀ᶠ y in 𝓝 z, y ∉ edgeTracks p q) fun _ i m => (i m).elim
  have j : ∀ᶠ y in 𝓝 z, y ∈ boxBoundary → positiveRatio (n y) (a * (unitDirection (f y) : ℂ)) := by
    unfold a
    rw [← Circle.coe_div]
    exact hasNoClosedComponent_near n c
  refine ⟨L ∘ f, ?_⟩
  filter_upwards [j, d, e] with y k ⟨d, i, l⟩ edge
  refine ⟨L.contDiff.contDiffAt.comp y d, fun hy => ⟨?_, ?_⟩⟩
  · intro off
    change positiveRatio (n y) (a * inPlane (f y))
    rw [lift_turn (f y) (mt i.mp off)]
    exact positiveRatio_smul (k hy) (norm_pos_iff.mpr (mt i.mp off))
  · intro m
    refine ⟨by simp [i.mpr m], a, by simpa [i.mpr m, unitDirection_zero] using k hy, edge, ?_⟩
    have j :
        scaledFrame X Y y a = L.comp (coordinateEquiv.toContinuousLinearMap.comp
            (boundaryData X Y y)) := by
      apply ContinuousLinearMap.ext
      intro v
      let r := planeToComplex (boundaryData X Y y v)
      change a * r = a * inPlane (inPlane.symm r)
      rw [inPlane.apply_symm_apply]
    rw [j]
    exact L.hasFDerivAt.comp y (l m)

private def planarMultiplier (c : ℂ) : TransversePlane →L[ℝ] TransversePlane :=
  planeToComplex.symm.toContinuousLinearMap.comp ((complexMultiplier c).comp
      planeToComplex.toContinuousLinearMap)

private lemma planarMultiplier_mul (c d) :
    (planarMultiplier (c*d)).toLinearMap = (planarMultiplier c).toLinearMap.comp
      (planarMultiplier d).toLinearMap := by
  apply LinearMap.ext
  intro v
  change planeToComplex.symm (c*d*planeToComplex v) =
    planeToComplex.symm (c*planeToComplex (planeToComplex.symm (d*planeToComplex v)))
  rw [mul_assoc, planeToComplex.apply_symm_apply]

private lemma planarMultiplier_one :
    planarMultiplier 1 = ContinuousLinearMap.id ℝ TransversePlane := by
  apply ContinuousLinearMap.ext
  intro v
  change planeToComplex.symm (1 * planeToComplex v) = v
  rw [one_mul, planeToComplex.symm_apply_apply]

private lemma planarMultiplier_pos {c} (h : c ≠ 0) : 0 < (planarMultiplier c).toLinearMap.det := by
  have e := planarMultiplier_mul c c⁻¹
  rw [mul_inv_cancel₀ h, planarMultiplier_one] at e
  have n := LinearMap.det_comp (planarMultiplier c).toLinearMap (planarMultiplier c⁻¹).toLinearMap
  rw [← e, show (ContinuousLinearMap.id ℝ TransversePlane).toLinearMap = LinearMap.id from rfl,
    LinearMap.det_id] at n
  have m : (planarMultiplier c).toLinearMap.det ≠ 0 := fun i => by rw [i,zero_mul] at n; exact one_ne_zero n

  apply lt_of_le_of_ne _ m.symm
  let d := Complex.exp (Complex.log c / 2)
  have k : d * d = c := by rw [← Complex.exp_add,add_halves,Complex.exp_log h]
  rw [← k, planarMultiplier_mul, LinearMap.det_comp]
  exact mul_self_nonneg _

private lemma planarMultiplier_surj {c} (h : c ≠ 0) : Surjective (planarMultiplier c) := by
  have e := planarMultiplier_mul c c⁻¹
  rw [mul_inv_cancel₀ h, planarMultiplier_one] at e
  exact fun v => ⟨_, DFunLike.congr_fun e.symm v⟩

/-- Defining function and positively matched frame. -/
structure BoundaryDefiningFunction (G : SpaceTime → TransversePlane) : Prop where
  smooth : ContDiff ℝ ∞ G
  mesh : ∀ z ∈ boxBoundary, G z = 0 ↔ z ∈ support (boundaryData X Y)
  seam : ∀ z ∈ boxBoundary, z ∈ support (boundaryData X Y) →
    ∃ L : TransversePlane →L[ℝ] TransversePlane, 0 < L.toLinearMap.det ∧ Surjective L ∧
      (z ∈ edgeTracks p q → L = ContinuousLinearMap.id ℝ TransversePlane) ∧
      fderiv ℝ G z = L.comp (boundaryData X Y z)

lemma boundaryDefiningFunction_exists : ∃ G, BoundaryDefiningFunction X Y G := by
  obtain ⟨n, h, t⟩ := Generators.unroll X Y
  obtain ⟨g, d, r⟩ := spots X Y n h t
  refine ⟨planeToComplex.symm ∘ g, planeToComplex.symm.contDiff.comp d, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, b⟩ := r z hz hz
    exact (map_eq_zero_iff planeToComplex.symm planeToComplex.symm.injective).trans
      ⟨fun e => by_contradiction (fun k => positiveRatio_ne (a k) e), fun k => (b k).1⟩
  · intro z hz m
    obtain ⟨_, c, h, l, j⟩ := (r z hz hz).2 m
    exact ⟨planarMultiplier c, planarMultiplier_pos (positiveRatio_ne h),
        planarMultiplier_surj (positiveRatio_ne h), fun k => (l k).symm ▸ planarMultiplier_one,
      (planeToComplex.symm.hasFDerivAt.comp z j).fderiv⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Transverse extension, preserving the matched boundary data. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Set Filter
open Function hiding support
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open MeasureTheory

variable (X Y : MovieMap.BasedTangle p q)

lemma boundaryDefiningFunction_transverse :
    ∃ G, BoundaryDefiningFunction X Y G ∧ ∀ z, G z = 0 → Surjective (fderiv ℝ G z) := by
  obtain ⟨f, h⟩ := boundaryDefiningFunction_exists X Y
  have o : IsOpen boxBoundaryᶜ := boxBoundary_compact.isClosed.isOpen_compl
  obtain ⟨v, s, d, _⟩ := o.exists_contDiff_support_eq (n:=⊤)
  let w (z) := v z ^ 2
  have r : ContDiff ℝ ∞ w := d.pow 2
  have n z (m : z ∈ boxBoundaryᶜ) : w z ≠ 0 :=
    pow_ne_zero _ (show z ∈ Function.support v from s ▸ m)
  let g z := (w z)⁻¹ • f z
  have k z (m : z ∈ boxBoundaryᶜ) : ContDiffAt ℝ ∞ g z :=
    (r.contDiffAt.inv (n z m)).smul h.smooth.contDiffAt
  have ae : ∀ᵐ c ∂Measure.addHaar, c ∉ g '' (boxBoundaryᶜ ∩ {z | ¬ Surjective (fderiv ℝ g z)}) :=
    ae_iff.mpr (by simpa only [not_not] using! Manifold.Sard.measure_critical_values_zero Measure.addHaar g _ o k)
  obtain ⟨c, hc⟩ := ae.exists
  let G z := f z - w z • c
  have e z (m : z ∈ boxBoundary) : G z = f z ∧ fderiv ℝ G z = fderiv ℝ f z := by
    have a : v z = 0 := notMem_support.mp (by rw [s]; exact not_not_intro m)
    have b : HasFDerivAt w (0 : SpaceTime →L[ℝ] ℝ) z := by
      simpa [a] using ((d.differentiable (by simp) z).hasFDerivAt.pow 2)
    exact ⟨by simp [G,w,a],by
      simpa [G] using! (((h.smooth.differentiable (by simp) z).hasFDerivAt.sub
        (b.smul_const c)).fderiv)⟩
  have H : BoundaryDefiningFunction X Y G :=
    ⟨h.smooth.sub (r.smul contDiff_const),
     fun z m => by rw [(e z m).1]; exact h.mesh z m,
     fun z m i => by rw [(e z m).2]; exact h.seam z m i⟩
  refine ⟨G, H, fun z u => ?_⟩
  by_cases m : z ∈ boxBoundary
  · have i := (H.mesh z m).mp u
    obtain ⟨L, _, l, _, j⟩ := H.seam z m i
    rw [j]
    exact l.comp (boundaryData_rank X Y i)
  have eq : G =ᶠ[𝓝 z] fun y => w y • (g y - c) := by
    filter_upwards [o.mem_nhds m] with y p
    simp only [G, g, smul_sub, smul_inv_smul₀ (n y p)]
  rw [eq.eq_of_nhds] at u
  have l : g z = c := sub_eq_zero.mp ((smul_eq_zero.mp u).resolve_left (n z m))

  have i : fderiv ℝ G z = w z • fderiv ℝ g z := by
    simpa only [l, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] using
      (((r.differentiable (by simp) z).hasFDerivAt.smul
        (((k z m).differentiableAt (by simp)).hasFDerivAt.sub_const c)).congr_of_eventuallyEq eq).fderiv
  rw [i]
  have surj : Surjective (fderiv ℝ g z) := by
    by_contra b
    exact hc ⟨z, ⟨m, b⟩, l⟩
  intro v
  obtain ⟨x, a⟩ := surj ((w z)⁻¹ • v)
  exact ⟨x, by rw [smul_apply, a, smul_inv_smul₀ (n z m)]⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators
