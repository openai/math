import OAI.Geometry.Skein.FramedFamily.RegularFamilies
import OAI.Geometry.Skein.SignedDisk.MovieMap.BlackboardEnds

/-!
Regular projections with blackboard framing at the cuts provide local data for the framing index.
-/

/-! ## Regular diagrams, possibly ending on `HasBlackboardEnds` cuts -/

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap SignedMovie.Framing Framing
open Projection hiding zeroSurfaceColor
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : FramedCurve}

/-- Positive-horizontal condition on the vertical image. -/
def PositiveHorizontal (v : TransversePlane) := 0 < v.1 ∧ v.2 = 0

lemma PositiveHorizontal.ne_zero {v} (h : PositiveHorizontal v) : v ≠ 0 :=
  fun e => h.1.ne' (congrArg Prod.fst e)

inductive IntervalType
| all
| half

def IntervalType.range (s : IntervalType) (a : ℝ) : Set ℝ :=
  match s with
  | .all => univ
  | .half => Ici a

def TransverseCoordinate (ℓ : Space →L[ℝ] ℝ) (F : Frame) :=
  ∀ w, ℓ w = 0 → F w = 0 → w = 0

structure CurveChart (L : FramedCurve) (p : Space) where

  definingMap : Space → TransversePlane
  smooth : SmoothNear definingMap p
  derivative : ∀ᶠ q in 𝓝 p, q ∈ L.support → HasFDerivAt definingMap (L.conormal q) q
  ℓ : Space →L[ℝ] ℝ
  transverse : TransverseCoordinate ℓ (L.conormal p)
  interval : IntervalType
  tip_blackboard : interval = .half → PositiveHorizontal (L.conormal p e₃)
  defines : ∀ᶠ q in 𝓝 p, q ∈ L.support ↔ ℓ q ∈ interval.range (ℓ p) ∧ definingMap q = 0

structure RegularDiagram (L : FramedCurve) : Prop where
  compact : IsCompact L.support
  fullRank : ∀ p ∈ L.support, Surjective (L.conormal p)
  regularProjection : RegularProjection L
  chart : ∀ p ∈ L.support, Nonempty (Writhe.CurveChart L p)

lemma CurveChart.df_at {p} (c : Writhe.CurveChart L p) (m : p ∈ L.support) :
    HasFDerivAt c.definingMap (L.conormal p) p :=
  c.derivative.self_of_nhds m

lemma CurveChart.zero {p} (c : Writhe.CurveChart L p) (m : p ∈ L.support) :
    c.definingMap p = 0 :=
  (c.defines.self_of_nhds.mp m).2

lemma CurveChart.eqn {p} (c : Writhe.CurveChart L p) :
    ∀ᶠ q in 𝓝 p, q ∈ L.support → c.definingMap q = 0 :=
  c.defines.mono fun _ h m => (h.mp m).2

/-! ## The arrow -/

lemma immersed_of_rank {F : Frame} (h : Surjective F) (v : F e₃ ≠ 0) :
    xy (tangent F) ≠ 0 := by
  intro b
  obtain ⟨c, d⟩ := Prod.ext_iff.mp b
  change Projection.det (F e₂) (F e₃) = 0 at c
  change Projection.det (F e₃) (F e₁) = 0 at d
  have r (z : TransversePlane) : Projection.det z (F e₃) = 0 := by
    obtain ⟨w, rfl⟩ := h z
    rw [expand_frame F w]
    simp [Projection.det]
    unfold Projection.det at c d
    linear_combination w.2.1 * c - w.1 * d
  exact v (Prod.ext (by simpa [Projection.det] using r (0, 1))
      (by simpa [Projection.det] using r (1, 0)))

lemma RegularDiagram.immersed (h : RegularDiagram L) : Immersed L :=
  fun p m => immersed_of_rank (h.fullRank p m) (h.regularProjection.vertical_ne_zero p m)

abbrev tangentForm (F : Frame) := Deformation.detRight (normal F)

lemma tangentForm_transverseCoordinate {F : Frame} (h : xy (tangent F) ≠ 0) :
    TransverseCoordinate (tangentForm F) F := by
  intro w e k
  have b := ker_vector_parallel k (tangentForm F)
  rw [e, zero_smul] at b
  exact (smul_eq_zero.mp b).resolve_left (planarSpeedSq_pos h).ne'

/-- Relative speed read from planar projection. -/
def tangentSpeed (F : Frame) (v : Space) :=
  tangentForm F v / planarSpeedSq F

lemma smul_tangentSpeed {F : Frame} (h : xy (tangent F) ≠ 0) {v} (e : F v = 0) :
    tangentSpeed F v • tangent F = v := by
  rw [tangentSpeed, div_eq_inv_mul, mul_smul, ← ker_vector_parallel e (tangentForm F)]
  exact inv_smul_smul₀ (planarSpeedSq_pos h).ne' v

lemma tangentSpeed_ct : ContinuousOn (uncurry tangentSpeed)
    {p : Frame × Space | xy (tangent p.1) ≠ 0} := by
  have a : Continuous (fun p : Frame × Space => xy (tangent p.1)) := by
    unfold tangent vx vy vz Projection.det
    fun_prop
  have b : Continuous (fun p : Frame × Space => xy (normal p.1)) :=
    a.snd.neg.prodMk a.fst
  have c : Continuous (fun p : Frame × Space => xy p.2) :=
    xy.continuous.comp continuous_snd
  exact ((c.fst.mul b.snd).sub (b.fst.mul c.snd)).continuousOn.div
    ((a.fst.mul b.snd).sub (b.fst.mul a.snd)).continuousOn (fun _ m => (planarSpeedSq_pos m).ne')

lemma xy_ker {F : Frame} (h : xy (tangent F) ≠ 0) {v} (e : F v = 0) (b : xy v = 0) :
    v = 0 :=
  tangentForm_transverseCoordinate h v (by
    change SignedMovie.Framing.det (xy v) _ = 0
    rw [b]
    simp [SignedMovie.Framing.det]) e

private lemma cut_of_model {p} (U : Set Space)
    (h : FramedLocus.RegularAt (fun _ : ℝ => ⟨U, L.conormal⟩) 0 p)
    (m : p ∈ U)
    (ℓ : Space →L[ℝ] ℝ)
    (w : TransverseCoordinate ℓ (L.conormal p))
    (t : IntervalType)
    (b : t = .half → PositiveHorizontal (L.conormal p e₃))
    (e : ∀ᶠ q in 𝓝 p, q ∈ L.support ↔ ℓ q ∈ t.range (ℓ p) ∧ q ∈ U) :
    Nonempty (Writhe.CurveChart L p) := by
  obtain ⟨f, a, c, d⟩ := h.form m
  have k := (continuousAt_const.prodMk continuousAt_id).eventually
    (a.and (c.and d))
  refine ⟨fun q => f (0, q),
    k.mono (fun _ i => i.1.comp _ (contDiffAt_const.prodMk contDiffAt_id)),
    ?_, ℓ, w, t, b, (k.and e).mono fun _ i =>
      i.2.trans (and_congr_right fun _ => i.1.2.1)⟩
  filter_upwards [k, e] with q i j v
  have g := hasFiberDeriv (i.1.differentiableAt (by simp))
  rw [i.2.2 (j.mp v).2] at g
  exact g

lemma regularDiagram_regular (r : L.regular) (d : RegularProjection L) : RegularDiagram L := by
  refine ⟨r.1, fun p => (r.2 p).rank, d, fun p m => ?_⟩
  have i := immersed_of_rank ((r.2 p).rank m) (d.vertical_ne_zero p m)

  exact cut_of_model L.support (r.2 p) m _ (tangentForm_transverseCoordinate i) .all
    (by intro e; cases e)
    (Eventually.of_forall fun _ => (and_iff_right (mem_univ _)).symm)

lemma compact_diagramLink (X : Tangle A B) : IsCompact X.diagramLink.support := by
  obtain ⟨S, c, b⟩ := X.tangleFamily.uniformlyBounded
  refine (@isCompact_Icc ℝ _ _ _ (-1) 1 |>.prod c).of_isClosed_subset
    (X.regularFamily.closed.inter (isClosed_Icc.preimage continuous_fst))
    (fun p m => ⟨m.2, b 0 m.1⟩)

abbrev xRead : Space →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _

lemma holds_transverseCoordinate {s : ConormalField Space} {x y} {f : ConormalField TransversePlane}
    (h : IsProductAt s x f) (r : HasBoundary f A) (m : (x, y) ∈ MovieMap.support s) :
    TransverseCoordinate xRead (s (x, y)) := by
  have i : Injective (f y) :=
    (@LinearMap.injective_iff_surjective _ _ _ _ _ _ (f y).toLinearMap).mpr
      (r.rank (h.mem.mp m))
  intro w e d
  rw [h.apply] at d
  exact Prod.ext e (i (d.trans (map_zero _).symm))

lemma holds_blackboard {s : ConormalField Space} {x y} {f : ConormalField TransversePlane}
    (h : IsProductAt s x f) (b : BlackboardEnds f) (m : (x, y) ∈ MovieMap.support s) :
    PositiveHorizontal (s (x, y) e₃) := by
  rw [h.apply]
  exact b y (h.mem.mp m)

lemma regularDiagram_diagramLink (h : X.HasBlackboardEnds) (d : RegularProjection X.diagramLink) :
    RegularDiagram X.diagramLink := by
  refine ⟨compact_diagramLink X, fun _ m => X.regularFamily.rank m.1, d, fun (x, y) m => ?_⟩
  have k := cut_of_model (L := X.diagramLink) (MovieMap.support X.field) (X.regularFamily.regularAt _) m.1
  have mx : x ∈ Icc (-1) 1 := m.2
  rcases mx.1.eq_or_lt with rfl|l
  · have a := X.tangleFamily.productEnds.end_hold false 0
    refine k xRead (holds_transverseCoordinate a X.west m.1) .half
      (fun _ => holds_blackboard a h.1 m.1) ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).eventually_mem
      (show (-1:ℝ) < 1 by norm_num)] with q e
    exact ⟨fun v => ⟨v.2.1, v.1⟩, fun v => ⟨v.2, v.1, le_of_lt e⟩⟩
  rcases mx.2.eq_or_lt with rfl|u
  · have a := X.tangleFamily.productEnds.end_hold true 0
    refine k (-xRead) (fun _ e => holds_transverseCoordinate a X.east m.1 _
        (neg_eq_zero.mp e)) .half
      (fun _ => holds_blackboard a h.2 m.1) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).eventually_mem l] with q e
    exact ⟨fun v => ⟨neg_le_neg v.2.2, v.1⟩, fun v =>
      ⟨v.2, le_of_lt e, neg_le_neg_iff.mp v.1⟩⟩

  have i := immersed_of_rank (X.regularFamily.rank m.1) (d.vertical_ne_zero _ m)
  refine k _ (tangentForm_transverseCoordinate i) .all (by intro e; cases e) ?_
  filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds l u)] with q e
  exact ⟨fun v => ⟨mem_univ _, v.1⟩, fun v => ⟨v.2, e⟩⟩

/-! ## Smooth extension -/

open scoped _root_.Manifold in
lemma RegularDiagram.extend (r : RegularDiagram L) : Nonempty (FrameExtension L) := by
  let E (p : Space) : Set Frame := {f | p ∈ L.support → f = L.conormal p}
  have h (p) : Convex ℝ (E p) := by
    intro _ i _ j _ _ _ _ b v
    rw [i v, j v, ← add_smul, b, one_smul]
  have local_ext (p : Space) : ∃ U ∈ 𝓝 p, ∃ g,
      ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, Frame) ∞ g U ∧ ∀ q ∈ U, g q ∈ E q := by
    by_cases m : p ∈ L.support
    · obtain ⟨c⟩ := r.chart p m
      exact ⟨_, c.smooth.and c.derivative, fderiv ℝ c.definingMap,
        ContDiffOn.contMDiffOn (fun _ i => (i.1.fderiv_right le_rfl).contDiffWithinAt),
        fun _ i v => (i.2 v).fderiv⟩
    exact ⟨_, r.compact.isClosed.isOpen_compl.mem_nhds m,
      0, contDiffOn_const.contMDiffOn, fun _ i v => (i v).elim⟩
  obtain ⟨g, k⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Space) h local_ext
  obtain ⟨b, U, s, _, j, u, _, w⟩ := exists_cutoff r.compact Filter.univ_mem

  refine ⟨fun p => b p • g p,
    s.smul (contMDiff_iff_contDiff.mp g.contMDiff), ?_, U, u, ?_⟩
  · intro p m
    dsimp only
    rw [(j.filter_mono (nhds_le_nhdsSet m)).self_of_nhds, one_smul]
    exact k _ m
  · intro p v
    rw [w _ v, zero_smul]

lemma RegularDiagram.continuous_frame (r : RegularDiagram L) : ContinuousOn L.conormal L.support :=
  let ⟨e⟩ := r.extend
  e.smooth.continuous.continuousOn.congr e.agrees.symm

lemma RegularDiagram.kill (r : RegularDiagram L) {f : ℝ → Space} {t v} (h : HasDerivAt f v t)
    (m : ∀ᶠ u in 𝓝 t, f u ∈ L.support) :
    L.conormal (f t) v = 0 := by
  obtain ⟨c⟩ := r.chart _ m.self_of_nhds
  have e : c.definingMap ∘ f =ᶠ[𝓝 t] fun _ => (0 : TransversePlane) :=
    ((h.continuousAt.eventually c.eqn).and m).mono fun _ i => i.1 i.2
  exact ((c.df_at m.self_of_nhds).comp_hasDerivAt t h).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

/-! ## Finite crossings -/

section
open Manifold.Gluing
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : E} {f : E → F} {D : E →L[ℝ] F}

lemma imm_vec (s : SmoothNear f p) (d : HasFDerivAt f D p) (k : ∀ v, D v = 0 → v = 0)
    {m n} (he : Module.finrank ℝ E = m) (hf : Module.finrank ℝ F = n) :
    FramedFamily.ImmersionAt (.self E he) (.self F hf) f p := by
  refine ⟨(FramedFamily.smoothAt_self_iff ..).mpr s, ?_⟩
  rw [FramedFamily.d_self]
  change Injective (fderiv ℝ f p)
  rw [d.fderiv]
  exact (injective_iff_map_eq_zero _).mpr k

lemma imm_inj (s : SmoothNear f p) (d : HasFDerivAt f D p) (k : ∀ v, D v = 0 → v = 0) :
    ∃ U ∈ 𝓝 p, InjOn f U :=
  (imm_vec s d k rfl rfl).local_inj

end

lemma RegularDiagram.diagonal (r : RegularDiagram L) {p} (m : p ∈ L.support) :
    ∀ᶠ z in 𝓝 (p, p), z ∉ doublePoints L := by

  obtain ⟨c⟩ := r.chart _ m
  obtain ⟨U, u, i⟩ := imm_inj
    (c.smooth.mono fun _ h => h.prodMk xy.contDiff.contDiffAt)
    ((c.df_at m).prodMk xy.hasFDerivAt)
    (fun v e => xy_ker (r.immersed _ m) (congrArg Prod.fst e) (congrArg Prod.snd e))
  have t := c.eqn.and (eventually_mem_set.mpr u)
  filter_upwards [continuousAt_fst.eventually t,
    continuousAt_snd.eventually t] with z a b m
  exact m.2 (i a.2 b.2
    (Prod.ext ((a.1 m.1.1).trans (b.1 m.1.2.1).symm) m.1.2.2))

lemma RegularDiagram.isolate (r : RegularDiagram L) {x} (m : x ∈ doublePoints L) :
    ∀ᶠ z in 𝓝 x, z ∈ doublePoints L → z = x := by
  obtain ⟨c⟩ := r.chart _ m.1.1
  obtain ⟨d⟩ := r.chart _ m.1.2.1
  have t := r.regularProjection.cross _ m.1.1 _ m.1.2.1 m.1.2.2 m.2
  let W := xy.comp (ContinuousLinearMap.fst ℝ Space Space) -
    xy.comp (ContinuousLinearMap.snd ℝ Space Space)
  let f (z : Space × Space) := (c.definingMap z.1, d.definingMap z.2, W z)
  have s : SmoothNear f x := by
    filter_upwards [continuousAt_fst.eventually c.smooth,
      continuousAt_snd.eventually d.smooth] with z a b
    exact (a.comp _ contDiffAt_fst).prodMk ((b.comp _ contDiffAt_snd).prodMk
      W.contDiff.contDiffAt)

  have inj : ∃ U ∈ 𝓝 x, InjOn f U := by
    refine imm_inj s
      (((c.df_at m.1.1).comp x hasFDerivAt_fst).prodMk
        (((d.df_at m.1.2.1).comp x hasFDerivAt_snd).prodMk W.hasFDerivAt))
      (fun v e => ?_)
    obtain ⟨a, e⟩ := Prod.ext_iff.mp e
    obtain ⟨b, e⟩ := Prod.ext_iff.mp e
    change xy v.1 - xy v.2 = 0 at e
    exact Prod.ext_iff.mpr (Deformation.tangents_eq_zero a b t (sub_eq_zero.mp e))
  have eqn : ∀ᶠ z in 𝓝 x, z ∈ doublePoints L → f z = 0 := by
    filter_upwards [continuousAt_fst.eventually c.eqn,
      continuousAt_snd.eventually d.eqn] with z a b o
    exact Prod.ext (a o.1.1) (Prod.ext (b o.1.2.1) (sub_eq_zero.mpr o.1.2.2))
  obtain ⟨U, u, i⟩ := inj
  filter_upwards [eqn, u] with z e v o
  exact i v (mem_of_mem_nhds u) ((e o).trans (eqn.self_of_nhds m).symm)

lemma RegularDiagram.finite (r : RegularDiagram L) : (doublePoints L).Finite := by
  by_contra b
  have k := (r.compact.prod r.compact).inter_right
    (isClosed_eq (xy.continuous.comp continuous_fst) (xy.continuous.comp continuous_snd))
  obtain ⟨⟨p, q⟩, ⟨⟨u, v⟩, e⟩, a⟩ := Set.Infinite.exists_accPt_of_subset_isCompact b k
    (fun _ m => ⟨⟨m.1.1, m.1.2.1⟩, m.1.2.2⟩)
  apply (accPt_iff_frequently.mp a)
  rcases eq_or_ne p q with rfl|n
  · exact (r.diagonal u).mono fun _ j h => j h.2
  · exact (r.isolate ⟨⟨u, v, e⟩, n⟩).mono fun _ j h => h.1 (j h.2)

lemma z_ne {x} (m : x ∈ doublePoints L) : x.1.2.2 ≠ x.2.2.2 :=
  let ⟨a, b⟩ := Prod.ext_iff.mp m.1.2.2
  fun e => m.2 (Prod.ext a (Prod.ext b e))

lemma RegularDiagram.sign_ne (r : RegularDiagram L) (x) (m : x ∈ doublePoints L) :
    mixedDet L L x ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (z_ne m))
    (r.regularProjection.cross _ m.1.1 _ m.1.2.1 m.1.2.2 m.2)

/-! ## Sharp ⇒ diagram -/

lemma regularProjection_neat (h : L.generic) : RegularProjection L := by

  constructor
  · rintro ⟨x, p⟩ m b
    apply ((h x).fold p m (by simp [vx, b, Projection.det])).1
    simp [vy, b, Projection.det]
  · rintro ⟨x, p⟩ m ⟨y, q⟩ n e z
    obtain ⟨f, g⟩ := Prod.ext_iff.mp e
    change x = y at f
    subst y
    have i : p ≠ q := fun b => z (Prod.ext rfl b)
    have c : ¬ L.separated x := fun b => i (b m n g)
    have r (v) (w : (x, v) ∈ L.support) : vx (L.conormal (x, v)) ≠ 0 :=
      fun b => c ((h x).fold v w b).2.2.2
    intro b
    apply ((h x).crossing p q m n i g).1
    unfold FramedCurve.slope
    rw [div_eq_div_iff (r p m) (r q n)]
    rw [mul_comm, mul_comm _ (vx (L.conormal (x, p)))]
    exact (sub_eq_zero.mp b).symm

end

end OAI.Geometry.Skein.SignedDisk.Writhe
