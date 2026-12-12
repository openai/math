import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.Geometry.Skein.CouponArray.HeightIsotopy
import OAI.Geometry.Skein.CouponArray.InjectiveProjection

/-!
Flattening a height map near finitely many cuts makes the tangle locally vertical there.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

open OAI.Topology.Prism (interval)
open scoped ContDiff

structure HeightFlattening where
  run : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ ∞ (uncurry run)
  start : run 0 = id

namespace HeightFlattening

variable (j : HeightFlattening)

lemma smoothAt (s : ℝ) (z : ℝ) : SmoothAt R R (j.run s) z :=
  ((smoothAt_const s (B := R)).prodVec smoothAt_id).post _ j.smooth R.atlas.dim

def heightMap (s : ℝ) : HeightMap where
  mapPoint := Prod.map id (j.run s)
  smoothAt _ := smoothAt_fst.pair ((j.smoothAt s _).comp smoothAt_snd)
  base _ := rfl

def heightHomotopy : HeightHomotopy where
  mapAt := j.heightMap
  start := congrArg (Prod.map id) j.start
  smoothAt z :=
    have t : SmoothAt (R.prod smoothBox) R Prod.fst z := smoothAt_fst
    have h : SmoothAt (R.prod smoothBox) R (fun y => y.2.2) z := smoothAt_snd.snd
    smoothAt_snd.fst.pair ((t.prodVec h).post _ j.smooth R.atlas.dim)

structure FlattensNear (U : Set ℝ) (δ : ℝ) : Prop where
  displacementBound : j.heightHomotopy.DisplacementBound δ
  fixesCuts : ∀ t, ∀ z ∈ U, (j.heightHomotopy.atTime t).Respects z
  flat : ∀ z ∈ U, ∀ᶠ a in 𝓝 z, j.run 1 a = z
  active : ∀ (t : Topology.Prism.interval) x, j.run t.val =ᶠ[𝓝 x] id ∨ ∃ z ∈ U, |j.run t.val x - z| < δ

lemma narrow {U : Set ℝ} (h : U.Finite) :
    ∀ᶠ δ in nhdsPosZero, ∀ z ∈ U, ∀ w ∈ U, |z - w| ≤ δ → z = w := by
  apply (eventually_all_finite h).mpr
  intro z _
  apply (eventually_all_finite h).mpr
  intro w _
  by_cases e : z = w
  · exact .of_forall fun _ _ => e
  · exact (small_lt (abs_pos.mpr (sub_ne_zero.mpr e))).mono fun _ l k => (l.not_ge k).elim

lemma possible {U : Set ℝ} (h : U.Finite) :
    ∀ᶠ δ in nhdsPosZero, ∃ j : HeightFlattening, j.FlattensNear U δ := by
  filter_upwards [small_pos, narrow h] with δ pos sep
  let b (z : ℝ) : ContDiffBump z :=
    ⟨δ/2/2, δ/2, half_pos (half_pos pos), half_lt_self (half_pos pos)⟩
  let edge (x : ℝ) := ∑ z ∈ h.toFinset, b z x * (z - x)
  let run (s x : ℝ) := x + s * edge x

  have in_pin {z} (m : z ∈ U) (s) {x} (l : |x - z| ≤ δ/2) :
      run s x = x + (s * b z x) * (z - x) := by
    unfold run
    rw [show edge x = b z x * (z - x) from
      Finset.sum_eq_single_of_mem z (h.mem_toFinset.mpr m) ?_, mul_assoc]
    intro w mw ne
    have d : δ/2 ≤ dist x w := by
      rw [Real.dist_eq]
      by_contra! k
      refine ne (sep _ (h.mem_toFinset.mp mw) _ m ?_)
      rw [abs_le] at *
      constructor <;> linarith [abs_lt.mp k]
    rw [(b w).zero_of_le_dist d, zero_mul]
  have case_run (t : Topology.Prism.interval) (x) :
      run t.val =ᶠ[𝓝 x] id ∨ ∃ z ∈ U,
        |x-z| ≤ δ/2 ∧ run t.val x ∈ uIcc x z := by
    by_cases m : ∃ z ∈ U, |x-z| ≤ δ/2
    · obtain ⟨z, m, l⟩ := m
      refine Or.inr ⟨z, m, l, ?_⟩
      rw [in_pin m _ l]
      exact (convex_Icc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
        ⟨mul_nonneg t.property.1 (b z).nonneg,
          (mul_le_of_le_one_left (b z).nonneg t.property.2).trans (b z).le_one⟩

    · left
      push Not at m
      filter_upwards [(eventually_all_finite h).mpr (fun z hz =>
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          (show δ/2 < dist x z by rw [Real.dist_eq]; exact m z hz))]
        with y k
      have l : edge y = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        simp only [id_eq] at k
        rw [(b z).zero_of_le_dist (le_of_lt (k z (h.mem_toFinset.mp hz))), zero_mul]
      unfold run
      rw [l, mul_zero, add_zero]; rfl

  have sm : ContDiff ℝ ∞ edge :=
    ContDiff.sum (fun _ _ => (b _).contDiff.mul (contDiff_const.sub contDiff_id))
  let j : HeightFlattening :=
    ⟨run, contDiff_snd.add (contDiff_fst.mul (sm.comp contDiff_snd)),
      funext fun _ => by simp [run]⟩
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro t x
    change |run t.val x.2 - x.2| < δ
    rcases case_run t x.2 with o|⟨z,_,l,u⟩
    · rw [o.eq_of_nhds, id_eq, sub_self, abs_zero]; exact pos
    · rw [abs_le] at l
      rcases mem_uIcc.mp u with k|k <;> rw [abs_lt] <;> constructor <;> linarith
  · intro t z m x
    change (x.2 ≤ z → run t.val x.2 ≤ z) ∧ (z ≤ x.2 → z ≤ run t.val x.2)
    rcases case_run t x.2 with o|⟨w,n,l,u⟩
    · rw [o.eq_of_nhds]
      exact ⟨id, id⟩

    · rw [abs_le] at l
      by_cases e : w = z
      · subst w
        rcases mem_uIcc.mp u with k|k <;> constructor <;> intro <;> linarith
      · have d : ¬(-δ ≤ w-z ∧ w-z ≤ δ) := fun k => e (sep w n z m (abs_le.mpr k))
        rw [not_and_or] at d
        rcases d with d|d <;> rcases mem_uIcc.mp u with k|k <;>
          constructor <;> intro <;> linarith
  · intro z m
    filter_upwards [Metric.ball_mem_nhds z (half_pos pos), (b z).eventuallyEq_one] with y l e
    change run 1 y = z
    rw [Metric.mem_ball, Real.dist_eq] at l
    rw [in_pin m _ l.le, e]; simp
  · intro t x
    rcases case_run t x with o|⟨z,m,l,u⟩
    · exact Or.inl o
    · refine Or.inr ⟨z, m, ?_⟩
      change |run t.val x - z| < δ
      rw [abs_le] at l
      rcases mem_uIcc.mp u with k|k <;> rw [abs_lt] <;> constructor <;> linarith

lemma injectiveProjection {v w : WireFrame} {z u} {D} {k : Fin 2}
    (h : InjectiveProjection k v D z)
    (e : ∀ y, w (y, u) ≠ 0 → v (y, z) ≠ 0)
    (l : ∀ y a, w (y, u) (a, 0) = v (y, z) (a, 0)) :
    InjectiveProjection k w D u where
  direction_ne_zero y m b := by rw [l]; exact h.direction_ne_zero y m (e y b)
  unique y m y' m' b b' := h.unique y m y' m' (e y b) (e y' b')

lemma hasInjectiveProjection {s : DiagramData} (blank : s.slots = ∅) {t} {V D}
    (r : UnchangedOnExit (j.heightMap t) s V) (h : HasInjectiveProjection s.wire D V) :
    HasInjectiveProjection ((j.heightMap t).update s).wire D V := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, ?_⟩
  intro z m
  by_cases b : j.run t z ∈ V
  · have eq : ((j.heightMap t).update s).wire = (j.heightMap t).pullFrame s.wire :=
      funext fun _ => HeightMap.reads _ (fun _ a => by rw [blank] at a; exact a.elim)
    rw [eq]
    apply injectiveProjection (h _ b)
    · exact fun y w e => w (pullFrame_mono (b' := 0) e)
    intro y a
    have e : TransverseSlice.sliceBack smoothPlane ((j.heightMap t).pullFrame s.wire) z y =
        TransverseSlice.sliceBack smoothPlane s.wire (j.run t z) y :=
      (TransverseSlice.sliceBack_map (Z := smoothPlane) (Y := smoothPlane) (z := (y, z)) smoothAt_id (j.smoothAt t z) s.wire).trans
        (congrFun (pullFrame_id (TransverseSlice.sliceBack smoothPlane s.wire (j.run t z))) y)

    exact (TransverseSlice.sliceBack_apply ..).symm.trans
      ((DFunLike.congr_fun e a).trans (TransverseSlice.sliceBack_apply ..))
  · apply injectiveProjection (h _ m)
    · intro y
      rw [r (y, z) m b]; exact id
    · intro y a
      rw [r (y, z) m b]

lemma preservesProjection {m : ℕ} {P : Topology.Prism} {v : P → DiagramData}
    (b : ∀ p, (v p).slots = ∅)
    (i : Fin m) (c : SlabPartition P m) :
    j.heightHomotopy.preservesProjection v i c :=
  fun q _ _ r _ _ h => j.hasInjectiveProjection (b (base q)) r h

lemma read_bal {s : DiagramData} {x : BoxCoordinates} {t}
    (b : RegularHeight s (j.run t x.2)) :
    TransverseAt ((j.heightMap t).pullFrame s.wire) x :=
  TransverseSlice.Regular.map (Z := smoothPlane) (Y := smoothPlane) (z := x)
    (b x.1) localDiffeoAt_id (j.smoothAt t _)

lemma read_surj {s : DiagramData} {x : BoxCoordinates} {t} (b : RegularHeight s (j.run t x.2))
    (w : s.wire ((j.heightMap t).mapPoint x) ≠ 0) :
    Surjective ((j.heightMap t).pullFrame s.wire x) :=
  TransverseSlice.Regular.map_surj (Z := smoothPlane) (Y := smoothPlane) (z := x)
    (b x.1) w localDiffeoAt_id (j.smoothAt t _)

lemma heightMap_id {x : BoxCoordinates} {t} (e : j.run t =ᶠ[𝓝 x.2] id) :
    (j.heightMap t).mapPoint =ᶠ[𝓝 x] id :=
  ((continuous_snd.tendsto x).eventually e).mono fun _ eq => Prod.ext rfl eq

lemma read_id (s : DiagramData) {x : BoxCoordinates} {t} (e : j.run t =ᶠ[𝓝 x.2] id) :
    (j.heightMap t).pullFrame s.wire =ᶠ[𝓝 x] s.wire := by
  exact (pullFrame_congr (A := smoothBox) (B := smoothBox) s.wire (j.heightMap_id e)).trans
    (EventuallyEq.of_eq (pullFrame_id (A := smoothBox) s.wire))

variable {P : Topology.Prism} {v : P → DiagramData}

lemma at_pin {s : DiagramData} {t z}
    (r : (j.heightMap t).Respects z) (h : RegularHeight s z) :
    RegularHeight ((j.heightMap t).update s) z := by
  intro y
  change TransverseSlice.Regular smoothPlane _ _
  by_cases k : (j.heightMap t).FixesCollars s (y, z)
  · have b := r (y, z)
    have e : j.run t z = z := (b.1 le_rfl).antisymm (b.2 le_rfl)
    exact (j.read_bal (s := s) (t := t) (x := (y, z)) (by change RegularHeight s (j.run t z); rwa [e])).congr
      (HeightMap.reads _ k).symm
  · exact (h y).congr (ite_eq_right k).symm

lemma read_flat (s : DiagramData) {t z} {x : BoxCoordinates} (k : ∀ᶠ a in 𝓝 x.2, j.run t a = z) :
    (j.heightMap t).pullFrame s.wire x = straight (TransverseSlice.sliceBack smoothPlane s.wire z)
      x := by
  have e : (j.heightMap t).mapPoint =ᶠ[𝓝 x] fun y => (y.1, z) :=
    ((continuous_snd.tendsto x).eventually k).mono fun _ eq => Prod.ext rfl eq
  exact (pullFrame_germ (A := smoothBox) (B := smoothBox) s.wire e).trans
    (smoothAt_fst.pullFrame_comp (A := smoothBox) (C := smoothBox) (x := x)
      (smoothAt_id.pair (smoothAt_const (B := R) z)) s.wire).symm

lemma verticalSlice (hv : DiagramFamily v) {p : P} {z}
    (b : AvoidsSlots (v p) z) (k : ∀ᶠ a in 𝓝 z, j.run 1 a = z) :
    VerticalSlice (j.heightHomotopy.sweep v ∘ last) p z := by
  intro y
  have l :
      LocallyPreservesCollars v (base (last p)) (y, z) ((j.heightHomotopy.now (last p)).mapPoint
          (y, z)) := by
    change LocallyPreservesCollars v p (y, z) (y, j.run 1 z)
    rw [k.self_of_nhds]
    exact hv.locallyPreservesCollars b.outsideSlots
  refine ⟨fun q => TransverseSlice.sliceBack smoothPlane (v q).wire z, ?_⟩
  filter_upwards [
    ((((Continuity.prism last).comp continuous_fst).prodMk continuous_snd).tendsto
      (p, y, z)).eventually (j.heightHomotopy.germ_read l),
    (continuous_snd.snd.tendsto (p, y, z)).eventually k.eventually_nhds] with r e m
  exact e.trans (j.read_flat (v r.1) (x := r.2) m)

end HeightFlattening

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {K : Type} {ν : K → BoundaryPair} {atomic : Prop} {m n : ℕ}

open GridCriterion

abbrev GridCriterion.TestFamily.data (p : TestFamily ν m n) := diagramData p.diagrams

lemma GridCriterion.TestFamily.diagramFamily (p : TestFamily ν m n) : DiagramFamily p.data :=
  (tile_iff.mp p.isPlot).1

def GridCriterion.TestFamily.cuts (p : TestFamily ν m n) := ⋃ k, (p.subdivisions k).cuts

lemma GridCriterion.TestFamily.blank (p : TestFamily ν m n) (e : IsEmpty K) (q : p.parameters) :
    (p.data q).slots = ∅ := eq_empty_of_forall_notMem fun _ h =>
  let ⟨k, _⟩ := ((p.diagrams q).mem_slots_iff _).mp h
  e.false k

structure SmoothingData (atomic : Prop) (p : TestFamily ν m n) (δ : ℝ) : Prop where
  finiteSlices : ∀ q, FiniteSlices (p.data q)
  test : ∀ k, AdmissibleOffCuts atomic p.col p.data (p.subdivisions k)
  regularHeight : ∀ z ∈ p.cuts, ∀ q u, |u - z| < δ → RegularHeight (p.data q) u
  exists_flattening : ∃ j : HeightFlattening, j.FlattensNear p.cuts δ
  deformationBound : DeformationBound p.data δ
  gapBound : ∀ k, GapBound p.data (p.subdivisions k) δ
  holdsOn : (FiniteCriterion atomic).HoldsOn p → ∀ k, UniformGapBound p.data (p.subdivisions k).slabPartition δ

variable {p : TestFamily ν m n}

lemma eventually_smoothingData (s : (MarkedCriterion atomic).HoldsOn p) :
    ∀ᶠ δ in nhdsPosZero, SmoothingData atomic p δ := by
  have test : ∀ k, AdmissibleOffCuts atomic p.col p.data (p.subdivisions k) := s.2
  have f : p.cuts.Finite := finite_iUnion fun k => (test k).cutsAreEndpoints.finite
  have level (z) (m : z ∈ p.cuts) :
      ∀ᶠ δ in nhdsPosZero, ∀ q u, |u - z| < δ → RegularHeight (p.data q) u := by
    obtain ⟨k, t⟩ := mem_iUnion.mp m
    have e : ∀ᶠ u in 𝓝 z, ∀ q ∈ @univ p.parameters, RegularHeight (p.data q) u := by
      apply confine (compact_prism p.parameters)
      intro q _
      rw [← nhds_prod_eq]
      exact ((continuous_snd.prodMk continuous_fst).tendsto (z, q)).eventually
        (p.diagramFamily.near_regularHeight ((test k).regularHeight q z (((test k).cutsAreEndpoints z t).gap q)))
    obtain ⟨_, a, r⟩ := Metric.eventually_nhds_iff.mp e
    exact (small_lt a).mono fun _ d q u m =>
      r (y := u) (by rw [Real.dist_eq]; exact m.trans d) q trivial

  have dry :
      ∀ᶠ δ in nhdsPosZero, (FiniteCriterion atomic).HoldsOn p → ∀ k, UniformGapBound p.data
        (p.subdivisions k).slabPartition δ := by
    by_cases d : (FiniteCriterion atomic).HoldsOn p
    · filter_upwards [eventually_all.mpr fun k => (d.2 k).2.uniformGapBound p.diagramFamily]
      exact fun _ w _ => w
    · exact .of_forall fun _ h => (d h).elim

  filter_upwards [(eventually_all_finite f).mpr level, HeightFlattening.possible f,
      p.diagramFamily.deformationBound,
    eventually_all.mpr (fun k => (test k).gapBound p.diagramFamily), dry]
  exact fun _ l i r a b => ⟨s.1, test, l, i, r, a, b⟩

namespace SmoothingData

variable {δ : ℝ} {j : HeightFlattening}
variable (h : SmoothingData atomic p δ) (g : j.FlattensNear p.cuts δ)
include h g

lemma admissibleDeformation : j.heightHomotopy.AdmissibleDeformation p.data δ := by
  refine ⟨p.diagramFamily, g.displacementBound, h.deformationBound, ?_⟩
  intro q x
  let t := (time q).val
  let s := p.data (base q)
  change OutsideSlots s ((j.heightMap t).mapPoint x) → s.wire ((j.heightMap t).mapPoint x) ≠ 0 →
    Surjective ((j.heightMap t).pullFrame s.wire x)
  rcases g.active (time q) x.2 with e|⟨z,m,b⟩
  · rw [show (j.heightMap t).mapPoint x = x from (j.heightMap_id e).eq_of_nhds,
      show (j.heightMap t).pullFrame s.wire x = s.wire x from (j.read_id s e).eq_of_nhds]
    exact fun c => ((p.diagramFamily.diagram (base q)).regular c).surjective
  · exact fun _ => j.read_surj (h.regularHeight z m _ _ b)

lemma homotopy_diagramFamily : DiagramFamily (j.heightHomotopy.sweep p.data) :=
  (h.admissibleDeformation g).swept

def flatten : Homotopy p :=
  j.heightHomotopy.homotopy p (h.homotopy_diagramFamily g)

lemma finiteSlices_path (q : cyl p.parameters) :
    FiniteSlices (j.heightHomotopy.sweep p.data q) := by
  apply (h.admissibleDeformation g).finiteSlices
  intro x _
  rcases g.active (time q) x.2 with e|⟨z,m,b⟩
  · exact Or.inl ((h.finiteSlices _ x).congr (j.read_id _ e).symm)
  · exact Or.inr (j.read_bal (h.regularHeight z m _ _ b))

variable (empty : atomic → IsEmpty K)
include empty

lemma path : (MarkedCriterion atomic).HoldsOn (h.flatten g).path :=
  ⟨h.finiteSlices_path g, fun k => (h.test k).transport (h.gapBound k) (h.admissibleDeformation g)
    (fun q z m => g.fixesCuts (time q) z (mem_iUnion.mpr ⟨k, m⟩))
    (fun q z m =>
      j.at_pin (g.fixesCuts (time q) z (mem_iUnion.mpr ⟨k, m⟩))
        ((h.test k).regularHeight _ z (((h.test k).cutsAreEndpoints z m).gap _)))
    (fun a => j.preservesProjection (p.blank (empty a)) _ _)⟩

lemma finiteCriterion_path (d : (FiniteCriterion atomic).HoldsOn p) :
    (FiniteCriterion atomic).HoldsOn (h.flatten g).path :=
  ⟨h.finiteSlices_path g, fun k => ⟨(d.2 k).1.pull base,
    (d.2 k).2.transport (h.holdsOn d k) (h.admissibleDeformation g)
      (fun a => j.preservesProjection (p.blank (empty a)) _ _)⟩⟩

lemma stop : (FiniteCriterion atomic).HoldsOn (h.flatten g).endpoint := by
  have k := Homotopy.holdsOn_stop (h.path g empty)
  refine ⟨k.1, fun i => ⟨(h.test i).cutsAreEndpoints, AdmissibleOffCuts.admissible (k.2 i) ?_⟩⟩
  intro q z m
  exact j.verticalSlice p.diagramFamily ((h.test i).avoidsSlots q z
      (((h.test i).cutsAreEndpoints z m).gap q))
    (g.flat z (mem_iUnion.mpr ⟨i, m⟩))

end SmoothingData

lemma marked_of_finite (empty : atomic → IsEmpty K) :
    Change (FiniteCriterion atomic) (MarkedCriterion atomic) ν where
  base _ h := h
  test _ _ pp _ _ k := admissibleOffCuts (tile_iff.mp pp).1 k.1 k.2
  exists_homotopies p s := by
    obtain ⟨δ, h⟩ := (eventually_all.mpr (fun i => eventually_smoothingData (s i))).exists
    have : Nonempty HeightFlattening := ⟨⟨fun _ => id, contDiff_snd, rfl⟩⟩
    let j (U) := Classical.epsilon (fun j : HeightFlattening => j.FlattensNear U δ)
    have g (i) : (j (p i).cuts).FlattensNear (p i).cuts δ :=
      Classical.epsilon_spec (h i).exists_flattening
    refine ⟨_, fun i => (h i).path (g i) empty,
      fun i => (h i).stop (g i) empty, fun i => (h i).finiteCriterion_path (g i) empty, ?_⟩
    intro i l x y t e k
    have eq : (p i).cuts = (p l).cuts := iUnion_congr k
    exact HeightHomotopy.homotopy_eq _ ((h i).homotopy_diagramFamily (g i))
      ((h l).homotopy_diagramFamily (g l)) t
      (congrArg (fun U => (j U).heightHomotopy) eq) e

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

/-! The `CollaredCriterion`/`FiniteCriterion` change can use any small smooth vertical motion
transverse and producing `FiniteSlices` at all positive times. At sufficiently short times
all required shadows persist. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

open GridCriterion
open OAI.Topology.Prism (interval)
variable {P : Topology.Prism} {v : P → DiagramData} {f : HeightHomotopy} {δ α : ℝ}
variable {atomic : Prop} {m n : ℕ} {K : Type} {ν : K → BoundaryPair}

abbrev PositiveTime (x : ℝ) := x ∈ Ioc (0 : ℝ) 1

lemma ticks : ∀ᶠ α in nhdsPosZero, PositiveTime α :=
  (small_pos.and (small_lt zero_lt_one)).mono fun _ e => ⟨e.1, e.2.le⟩

def PositiveTime.time (h : PositiveTime α) (t : Topology.Prism.interval) : interval :=
  ⟨α * t.val, mul_nonneg h.1.le t.property.1, (mul_le_of_le_one_left t.property.1 h.2).trans
      t.property.2⟩

def PositiveTime.pointAtTime (h : PositiveTime α) (q : cyl P) : cyl P :=
  Topology.Prism.pair (base q) (h.time (GridResolution.time q))

lemma PositiveTime.time_del (h : PositiveTime α) (q : cyl P) :
    (GridResolution.time (h.pointAtTime q)).val ≤ α := mul_le_of_le_one_right h.1.le (GridResolution.time q).property.2

lemma short_time {b : cyl P → Prop}
    (h : ∀ q : cyl P, (time q).val = 0 → ∀ᶠ r in 𝓝 q, b r) :
    ∀ᶠ α in nhdsPosZero, ∀ q, (time q).val ≤ α → b q := by
  let U := {r : ℝ × cyl P | (time r.2).val ≤ r.1}
  have c : IsClosed U := isClosed_le
    (continuous_subtype_val.comp ((Continuity.prism time).comp continuous_snd)) continuous_fst
  have s : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ q, (α, q) ∈ U → b q := by
    refine confine_near (F := b ∘ Prod.snd) c (compact_prism _) (fun _ _ => trivial) ?_
    intro q e
    exact (continuous_snd.tendsto ((0 : ℝ), q)).eventually (h q (le_antisymm e (time q).property.1))
  exact s.filter_mono nhdsWithin_le_nhds

namespace HeightHomotopy

lemma sweep_begin {q : cyl P} (e : (time q).val = 0) :
    f.sweep v q = v (base q) :=
  (f.now q).update_eq_self (by unfold now atTime; rw [e, f.start]) _

def rescaleTime (f : HeightHomotopy) (α : ℝ) : HeightHomotopy where
  mapAt t := f.mapAt (α * t)
  start := by rw [mul_zero,f.start]
  smoothAt x := (f.smoothAt _).comp (A := R.prod smoothBox) (x := x)
    (((smoothAt_const (B := R) α).mul smoothAt_fst).pair smoothAt_snd)

lemma AdmissibleDeformation.rescaleTime (g : f.AdmissibleDeformation v δ) (h : PositiveTime α) :
    (f.rescaleTime α).AdmissibleDeformation v δ :=
  ⟨g.diagramFamily, fun t => g.displacementBound (h.time t), g.deformationBound,
    fun q => g.transverse (h.pointAtTime q)⟩

lemma short_hasInjectiveProjection (g : f.AdmissibleDeformation v δ) (e : ∀ p, (v p).slots = ∅)
    (d : Disk P) (a : Height P)
    (s : ∀ p, HasInjectiveProjection (v p).wire (d.get p).closedBall (a.get p).closedBall) :

    ∀ᶠ α in nhdsPosZero, ∀ q, HasInjectiveProjection ((f.rescaleTime α).sweep v q).wire
      (d.get (base q)).closedBall (a.get (base q)).closedBall := by
  let b (q : cyl P) := HasInjectiveProjection (f.sweep v q).wire
    (d.get (base q)).closedBall (a.get (base q)).closedBall
  have near (q) (k : (time q).val = 0) : ∀ᶠ r in 𝓝 q, b r :=
    g.swept.near_hasInjectiveProjection (e (base q)) ((Continuity.continuous_of_diskPlot d.pp).comp (Continuity.prism base))
      ((Continuity.continuous_of_diskPlot a.pp).comp (Continuity.prism base)) (by rw [sweep_begin k]; exact s _)
  filter_upwards [ticks, short_time near]
  exact fun _ h k q => k (h.pointAtTime q) (h.time_del q)

lemma short_angles (g : f.AdmissibleDeformation v δ) (e : atomic → ∀ p, (v p).slots = ∅)
    {c : SlabPartition P m} {i} (h : CoversSlabs atomic v c i) :
    ∀ᶠ α in nhdsPosZero, atomic → (f.rescaleTime α).preservesProjection v i c := by
  by_cases a : atomic
  · filter_upwards [(eventually_all_finite c.finite).mpr fun r hr =>
      (eventually_all_finite (r.payload i).disks_finite).mpr fun d m =>
        short_hasInjectiveProjection g (e a) d r.base (fun p =>
          (h p r hr).hasInjectiveProjection a _ ⟨d, m, rfl⟩)]
    rintro _ k _ q r hr _ _ ⟨d, m, rfl⟩ _
    exact k r hr d m q
  · exact .of_forall fun _ b => (a b).elim

structure FiniteSlicePerturbation (f : HeightHomotopy) (v : P → DiagramData) (δ : ℝ) : Prop where
  admissibleDeformation : f.AdmissibleDeformation v δ
  finiteSlices (q : cyl P) : (time q).val ≠ 0 → FiniteSlices (f.sweep v q)

lemma FiniteSlicePerturbation.rescaleTime (g : f.FiniteSlicePerturbation v δ) (h : PositiveTime α) :
    (f.rescaleTime α).FiniteSlicePerturbation v δ :=
  ⟨g.admissibleDeformation.rescaleTime h, fun q ne => g.finiteSlices (h.pointAtTime q)
      (mul_ne_zero h.1.ne' ne)⟩

structure ResolvesTestFamily (f : HeightHomotopy) (p : TestFamily ν m n) (δ : ℝ) (atomic : Prop) :
    Prop where
  perturbs : f.FiniteSlicePerturbation p.data δ
  path : (CollaredCriterion atomic).HoldsOn (f.homotopy p perturbs.admissibleDeformation.swept).path

variable {p : TestFamily ν m n}

def ResolvesTestFamily.homotopy (h : f.ResolvesTestFamily p δ atomic) :=
  f.homotopy p h.perturbs.admissibleDeformation.swept

lemma ResolvesTestFamily.keeps (h : f.ResolvesTestFamily p δ atomic)
    (d : (FiniteCriterion atomic).HoldsOn p) :
    (FiniteCriterion atomic).HoldsOn h.homotopy.path := by
  refine ⟨?_, h.path.2⟩
  intro q
  by_cases e : (time q).val = 0
  · change FiniteSlices (f.sweep p.data q)
    rw [sweep_begin e]
    exact d.1 _
  · exact h.perturbs.finiteSlices q e

lemma ResolvesTestFamily.stop (h : f.ResolvesTestFamily p δ atomic) :
    (FiniteCriterion atomic).HoldsOn h.homotopy.endpoint :=
  ⟨fun q => h.perturbs.finiteSlices (last q) (show (1 : ℝ) ≠ 0 from one_ne_zero),
    (Homotopy.holdsOn_stop h.path).2⟩

lemma resolvesTestFamily (empty : atomic → IsEmpty K)
    (d : (CollaredCriterion atomic).HoldsOn p)
    (g : f.FiniteSlicePerturbation p.data δ)
    (ins : ∀ k, UniformGapBound p.data (p.subdivisions k).slabPartition δ) :
    ∀ᶠ α in nhdsPosZero, (f.rescaleTime α).ResolvesTestFamily p δ atomic := by
  filter_upwards [ticks, eventually_all.mpr fun k =>
    short_angles g.admissibleDeformation (fun a => p.blank (empty a)) (d.2 k).2.coversSlabs] with _ t a
  exact ⟨g.rescaleTime t, fun _ => trivial, fun k => ⟨(d.2 k).1.pull base,
    (d.2 k).2.transport (ins k) (g.rescaleTime t).admissibleDeformation (a k)⟩⟩

end HeightHomotopy

/-- `FiniteSlicePerturbation` motion for any finite list. -/
def HasFiniteSlicePerturbations :=
  ∀ {I : Type} [Finite I] {Q : I → Topology.Prism} (v : ∀ i, Q i → DiagramData),
    (∀ i, DiagramFamily (v i)) → ∀ᶠ δ in nhdsPosZero, ∃ f : HeightHomotopy, ∀ i,
      f.FiniteSlicePerturbation (v i) δ

lemma HasFiniteSlicePerturbations.change (g : HasFiniteSlicePerturbations)
    (empty : atomic → IsEmpty K) :
    Change (FiniteCriterion atomic) (CollaredCriterion atomic) ν where
  base _ _ := trivial
  test _ _ _ _ _ h := h
  exists_homotopies p h := by
    obtain ⟨δ, ⟨f, k⟩, m⟩ := ((g (fun i => (p i).data) (fun i => (p i).diagramFamily)).and
      (eventually_all.mpr fun i => eventually_all.mpr fun l =>
        ((h i).2 l).2.uniformGapBound (p i).diagramFamily)).exists
    obtain ⟨α, r⟩ := (eventually_all.mpr (fun i =>
      HeightHomotopy.resolvesTestFamily empty (h i) (k i) (m i))).exists
    exact ⟨fun i => (r i).homotopy, fun i => (r i).path, fun i => (r i).stop,
      fun i => (r i).keeps, fun _ _ _ _ t e _ => HeightHomotopy.homotopy_eq _ _ _ t rfl e⟩

lemma HasFiniteSlicePerturbations.resolves [Topology.PrismDescent.Descent]
    (g : HasFiniteSlicePerturbations) (empty : atomic → IsEmpty K)
    (w : (MarkedCriterion atomic).Resolves ν) :
    GridResolution.Resolves atomic ν :=
  CollaredCriterion.resolves ((g.change empty).resolves.mp
      ((marked_of_finite empty).resolves.mpr w))

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
