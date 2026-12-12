import OAI.Geometry.Skein.FramedCurve.Components
import OAI.Geometry.Skein.SignedDisk.Writhe.RegularDiagrams
import OAI.Geometry.Skein.SignedMovie.Framing

/-!
On a compact regular diagram, the framing index separates into writhe and a signed count of
direction levels.
-/

/-! ## Tracks on compact regular diagrams -/

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap SignedMovie.Framing Framing
open Projection hiding zeroSurfaceColor
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

open FramedCurve

set_option backward.isDefEq.respectTransparency false

/-! ## Curve regularity -/

abbrev euclideanSpace : Manifold.Gluing.OpenManifold 3 := .self Space (by simp)

lemma CurveChart.exists_local_parametrization {p} (c : Writhe.CurveChart L p) (m : p ∈ L.support) :
    ∃ g : ℝ → Space, g (c.ℓ p) = p ∧ FramedFamily.ImmersionAt FramedFamily.R euclideanSpace g
      (c.ℓ p) ∧
      (𝓝[c.interval.range (c.ℓ p)] (c.ℓ p)).map g = 𝓝[L.support] p := by
  let t := c.ℓ p
  let h (z : Space) := (c.ℓ z, c.definingMap z)
  let axis := ContinuousLinearMap.inl ℝ ℝ TransversePlane
  have e : h p = axis t := Prod.ext rfl (c.zero m)
  have r : FramedFamily.LocalDiffeoAt euclideanSpace euclideanSpace h p :=
    FramedFamily.ImmersionAt.localDiffeoAt
      (imm_vec (c.smooth.mono fun _ i => c.ℓ.contDiff.contDiffAt.prodMk i)
        (c.ℓ.hasFDerivAt.prodMk (c.df_at m))
        (fun v a => c.transverse v (congrArg Prod.fst a) (congrArg Prod.snd a))
        _ _) rfl

  let g := r.inv ∘ axis
  have val : g t = p := (congrArg r.inv e.symm).trans r.at_inv
  have i : FramedFamily.ImmersionAt FramedFamily.R euclideanSpace g t :=
    FramedFamily.ImmersionAt.comp (e ▸ r.localDiffeoAt_inv.immersionAt)
      (imm_vec (smoothNear_of_contDiff axis.contDiff) axis.hasFDerivAt (fun _ a => congrArg Prod.fst a) _ _)
  have a : Tendsto g (𝓝 t) (𝓝 p) := val ▸ i.continuous
  refine ⟨g, val, i, le_antisymm ?_ ?_⟩
  · change Tendsto g (𝓝[c.interval.range t] t) (𝓝[L.support] p)
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (a.mono_left nhdsWithin_le_nhds)
    have b : Tendsto axis (𝓝 t) (𝓝 (h p)) :=
      e.symm ▸ axis.continuous.continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((a.eventually c.defines).and (b.eventually r.right)), self_mem_nhdsWithin]
      with u v w
    have z : h (g u) = (u, 0) := v.2
    exact v.1.mpr ⟨(show c.ℓ (g u) = u from congrArg Prod.fst z).symm ▸ w, congrArg Prod.snd z⟩
  · intro S mem
    obtain ⟨U, o, u, d⟩ := mem_nhdsWithin.mp mem
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.defines.and r.left), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (c.ℓ.continuous.continuousAt (o.mem_nhds u))]
      with q a b l
    obtain ⟨w, z⟩ := a.1.mp b
    have k : axis (c.ℓ q) = h q := Prod.ext rfl z.symm
    have v : g (c.ℓ q) = q := (congrArg r.inv k).trans a.2
    exact v ▸ (show g _ ∈ S from d ⟨l, w⟩)

lemma RegularDiagram.point (r : RegularDiagram L) (p) (m : p ∈ L.support) :
    InteriorPoint euclideanSpace L.support p ∨ Endpoint euclideanSpace L.support p ∧
      PositiveHorizontal (L.conormal p e₃) := by
  obtain ⟨c⟩ := r.chart _ m
  obtain ⟨g, v, i, e⟩ := c.exists_local_parametrization m
  cases t : c.interval with
  | all =>
    rw [t, IntervalType.range, nhdsWithin_univ] at e
    exact .inl ⟨g, _, v, i, e⟩
  | half =>
    rw [t, IntervalType.range] at e
    exact .inr ⟨⟨g, _, v, i, e⟩, c.tip_blackboard t⟩

lemma RegularDiagram.curve (r : RegularDiagram L) : CompactCurve euclideanSpace L.support :=
  ⟨r.compact, fun p m => (r.point p m).imp_right And.left⟩

lemma RegularDiagram.tip_blackboard (r : RegularDiagram L) {p}
    (h : Endpoint euclideanSpace L.support p) :
    PositiveHorizontal (L.conormal p e₃) :=
  ((r.point p h.mem).resolve_left h.not_interiorPoint).2

structure Traversal (L : Projection.FramedCurve) (f : ℝ → Space) : Prop where
  continuous : ContinuousOn f seg
  ico : InjOn f (Ico 0 1)
  ioc : InjOn f (Ioc 0 1)
  comp : ∃ x ∈ L.support, f '' seg = connectedComponentIn L.support x
  ends : f 0 = f 1 ∨ PositiveHorizontal (L.conormal (f 0) e₃) ∧ PositiveHorizontal (L.conormal (f 1) e₃)

variable {f : ℝ → Space}

lemma comp_stay (c : ∃ x ∈ L.support, f '' seg = connectedComponentIn L.support x) :
    MapsTo f seg L.support := by
  obtain ⟨x, _, e⟩ := c
  rw [mapsTo_iff_image_subset, e]
  exact connectedComponentIn_subset ..

lemma Traversal.stay (l : Traversal L f) : MapsTo f seg L.support := comp_stay l.comp

lemma track_stay (t : Track L) : MapsTo t.path seg L.support := comp_stay t.comp

abbrev reverseParam (s : ℝ) := 1 - s

private lemma reverseParam_back (s) : reverseParam (reverseParam s) = s := sub_sub_cancel _ _

private lemma maps_reverseParam : MapsTo reverseParam seg seg :=
  fun _ m => ⟨sub_nonneg.mpr m.2, sub_le_self _ m.1⟩

private lemma reverseParam_image : reverseParam '' seg = seg :=
  Subset.antisymm maps_reverseParam.image_subset (fun s m => ⟨_, maps_reverseParam m,
        reverseParam_back s⟩)

lemma Traversal.reverse (l : Traversal L f) : Traversal L (f ∘ reverseParam) := by
  have i : Injective reverseParam := Function.LeftInverse.injective reverseParam_back
  refine ⟨l.continuous.comp (continuous_const.sub continuous_id).continuousOn maps_reverseParam,
    l.ioc.comp i.injOn (fun _ m => ⟨sub_pos.mpr m.2, sub_le_self _ m.1⟩),
    l.ico.comp i.injOn (fun _ m => ⟨sub_nonneg.mpr m.2, sub_lt_self _ m.1⟩),
    ?_, ?_⟩
  · rw [image_comp, reverseParam_image]
    exact l.comp
  · simp only [comp_apply, reverseParam, sub_zero, sub_self]
    exact l.ends.imp Eq.symm And.symm

open Real

/-! ## The angle lift -/

abbrev fromQ := Complex.equivRealProdCLM.symm

lemma fromQ_dir (θ : ℝ) : fromQ (direction θ) = (Circle.exp θ : ℂ) := by
  rw [direction, fromQ, Complex.equivRealProdCLM_symm_apply]
  dsimp only
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_I, Circle.coe_exp]

lemma norm_dir (θ : ℝ) : ‖fromQ (direction θ)‖ = 1 := by
  rw [fromQ_dir, Circle.norm_coe]

private def unit (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    change dist _ _ = (1 : ℝ)
    rw [dist_zero_right, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h)]⟩

private lemma horizontal_unit {q} (h : PositiveHorizontal q) (n) :
    unit (fromQ q) n = 1 := by
  apply Subtype.ext
  change ‖fromQ q‖⁻¹ • fromQ q = (1 : ℂ)
  have e : fromQ q = (q.1 : ℂ) := Complex.ext rfl h.2
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1,
    Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.1.ne')]

lemma Traversal.toTrack (l : Traversal L f) (r : RegularDiagram L)
    (d : ∀ s ∈ Ioo 0 1, ∃ a : ℝ, 0 < a ∧ HasDerivAt f (a • tangent (L.conormal (f s))) s) :
    ∃ t : Track L, t.path = f := by
  let z (s : unitInterval) := fromQ (L.conormal (f s) e₃)
  have n (s) : z s ≠ 0 :=
    (map_ne_zero_iff _ fromQ.injective).mpr (r.regularProjection.vertical_ne_zero _ (l.stay s.prop))
  have c : Continuous z := fromQ.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp (r.continuous_frame.comp l.continuous l.stay)).clm_apply
      continuous_const)
  let γ : C(unitInterval, Circle) := ⟨fun s => unit (z s) (n s),
    Continuous.subtype_mk ((c.norm.inv₀ (fun s => norm_ne_zero_iff.mpr (n s))).smul c) _⟩
  have loop : γ 0 = γ 1 := by
    rcases l.ends with e | ⟨a,b⟩
    · have w : z 0 = z 1 := congrArg (fun p => fromQ (L.conormal p e₃)) e
      exact Subtype.ext (congrArg (fun y => ‖y‖⁻¹ • y) w)
    · exact (horizontal_unit a (n 0)).trans (horizontal_unit b (n 1)).symm
  obtain ⟨α, h⟩ := Circle.exp_surjective (γ 0)
  let g := Circle.isCoveringMap_exp.liftPath γ α h.symm
  let θ := g ∘ projIcc 0 1 zero_le_one

  have e (s) (m : s ∈ seg) : Circle.exp (θ s) = γ ⟨s, m⟩ := by
    rw [show θ s = g ⟨s, m⟩ from congrArg _ (projIcc_of_mem _ m)]
    exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ α h.symm) _
  obtain ⟨k, k_eq⟩ := Circle.exp_eq_exp.mp
    ((e 0 seg_zero).trans (loop.trans (e 1 seg_one).symm))
  refine ⟨⟨f, l.continuous, ⟨l.ico, ?_⟩, l.comp, d, θ, (g.continuous.comp
    continuous_projIcc).continuousOn, ?_, k, ?_⟩, rfl⟩
  · intro s m eq
    exact m.2.ne (l.ioc ⟨m.1, m.2.le⟩ ⟨zero_lt_one, le_rfl⟩ eq)
  · intro s m
    refine ⟨‖z ⟨s, m⟩‖, norm_pos_iff.mpr (n _), fromQ.injective ?_⟩
    change fromQ _ = fromQ (‖z ⟨s, m⟩‖ • direction (θ s))
    rw [map_smul, fromQ_dir, e s m]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr (n ⟨s, m⟩)) _).symm
  · rw [k_eq, add_sub_cancel_left, mul_comm]

/-! ## Orient by arrow -/

lemma Traversal.positive (l : Traversal L f) (r : RegularDiagram L)
    (h : ImmersedArc euclideanSpace f) :
    ∃ t : Track L, t.path '' seg = f '' seg := by
  let a (s) := tangentSpeed (L.conormal (f s)) (deriv f s)
  let I := Ioo (0 : ℝ) 1
  have sub : I ⊆ seg := Ioo_subset_Icc_self
  have sf {s} (m : s ∈ seg) : ContDiffAt ℝ ∞ f s :=
    ((FramedFamily.smoothAt_self_iff ..).mp (h s m).smoothAt).self_of_nhds
  have info (s) (m : s ∈ I) :
      a s ≠ 0 ∧ HasDerivAt f (a s • tangent (L.conormal (f s))) s := by
    have d := ((sf (sub m)).differentiableAt (by simp)).hasDerivAt
    have e : a s • tangent (L.conormal (f s)) = deriv f s :=
      smul_tangentSpeed (r.immersed _ (l.stay (sub m)))
        (r.kill d ((isOpen_Ioo.eventually_mem m).mono fun _ n => l.stay (sub n)))
    refine ⟨fun b => ?_, e.symm ▸ d⟩
    rw [b, zero_smul] at e
    have j := (h s (sub m)).inj
    rw [FramedFamily.d_self] at j
    change Injective (fderiv ℝ f s) at j
    exact ((map_ne_zero_iff (fderiv ℝ f s) j).mpr one_ne_zero) e.symm

  by_cases pos : ∀ s ∈ I, 0 < a s
  · obtain ⟨t, e⟩ := l.toTrack r (fun s m => ⟨_, pos _ m, (info s m).2⟩)
    exact ⟨t, by rw [e]⟩
  push Not at pos
  obtain ⟨u, um, nu⟩ := pos
  have dc : ContinuousOn (deriv f) seg :=
    fun _ m => ((sf m).derivWithin (m := ∞) le_rfl).continuousAt.continuousWithinAt
  have ac : ContinuousOn a I :=
    (tangentSpeed_ct.comp ((r.continuous_frame.comp l.continuous l.stay).prodMk dc)
      (fun _ m => r.immersed _ (l.stay m))).mono sub
  have neg (s) (m : s ∈ I) : a s < 0 := by
    by_contra! ge
    obtain ⟨v, vm, z⟩ := isPreconnected_Ioo.intermediate_value um m ac ⟨nu, ge⟩
    exact (info v vm).1 z
  have tr : ∃ t : Track L, t.path = f ∘ reverseParam := by
    apply l.reverse.toTrack r
    intro s m
    have w : reverseParam s ∈ I := ⟨sub_pos.mpr m.2, sub_lt_self _ m.1⟩
    refine ⟨-a (reverseParam s), neg_pos.mpr (neg _ w), ?_⟩
    rw [neg_smul, ← neg_one_smul ℝ]
    exact (info _ w).2.scomp s ((hasDerivAt_id' _).const_sub _)
  obtain ⟨t, e⟩ := tr
  exact ⟨t, by rw [e, image_comp, reverseParam_image]⟩

private lemma join_framingIndex : FramedCurve.spin 0 = FramedCurve.spin 1 := by
  simpa using (spin_period 0).symm

private lemma ico_framingIndex : InjOn FramedCurve.spin (Ico 0 1) := by
  intro x hx y hy e
  rcases hx.1.eq_or_lt with rfl|xp
  · rcases hy.1.eq_or_lt with rfl|yp
    · rfl
    exact (hy.2.ne (spin_bij.injOn ⟨yp, hy.2.le⟩ ⟨zero_lt_one, le_rfl⟩
      (e.symm.trans join_framingIndex))).elim
  rcases hy.1.eq_or_lt with rfl|yp
  · exact (hx.2.ne (spin_bij.injOn ⟨xp, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩
      (e.trans join_framingIndex))).elim
  exact spin_bij.injOn ⟨xp, hx.2.le⟩ ⟨yp, hy.2.le⟩ e

lemma RegularDiagram.track (r : RegularDiagram L) {j : CurveShape} {g}
    (c : EmbeddedArc euclideanSpace j g)
    (comp : ∃ x ∈ L.support, g '' j.span = connectedComponentIn L.support x)
    (tip : ∀ y ∈ j.ends, Endpoint euclideanSpace L.support (g y)) :
    ∃ t : Track L, t.path '' seg = g '' j.span := by

  cases j with
  | edge =>
    have h : ImmersedArc euclideanSpace g := c.reg
    exact Traversal.positive
      ⟨h.ct, c.inj.mono Ico_subset_Icc_self, c.inj.mono Ioc_subset_Icc_self,
        comp, .inr ⟨r.tip_blackboard (tip _ (.inl rfl)), r.tip_blackboard (tip _ (.inr rfl))⟩⟩
      r h
  | loop =>
    have w : FramedCurve.spin '' seg = CurveShape.loop.span :=
      Subset.antisymm (subset_univ _) (spin_bij.surjOn.trans
        (image_mono Ioc_subset_Icc_self))
    rw [← w, ← image_comp] at comp ⊢
    have h : ImmersedArc euclideanSpace (g ∘ FramedCurve.spin) :=
      fun s _ => (c.reg _ trivial).comp (spin_here s).immersionAt
    exact Traversal.positive
      ⟨h.ct, c.inj.comp ico_framingIndex (fun _ _ => trivial),
        c.inj.comp spin_bij.injOn (fun _ _ => trivial),
        comp, .inl (congrArg g join_framingIndex)⟩ r h

lemma RegularDiagram.tracks (r : RegularDiagram L) : Nonempty (Tracks L) := by
  obtain ⟨ι, fin, j, g, h, e⟩ := r.curve.strands
  have per (i) : ∃ t : Track L, t.path '' seg = g i '' (j i).span := by
    apply r.track (h.embeddedArc i)
    · obtain ⟨x, m⟩ := (h.embeddedArc i).connected.nonempty
      exact ⟨x, e ▸ route_subset i m, e ▸ h.component m⟩
    · intro y hy
      exact e ▸ h.endpoint hy
  choose t image_eq using per
  obtain ⟨n, ⟨b⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun k => t (b.symm k), ?_, fun k l m => ?_⟩
  · refine e.symm.trans ?_
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun k => ?_)
    · refine subset_iUnion_of_subset (b i) ?_
      rw [b.symm_apply_apply, image_eq]
    · rw [image_eq]
      exact route_subset _
  · dsimp only
    rw [image_eq, image_eq]
    exact h.sep (b.symm.injective.ne m)

lemma turns_blackboard (t : Track L) (u : ∀ p ∈ L.support, 0 < (L.conormal p e₃).1) :
    t.windingNumber = 0 := by
  have c (s) (m : s ∈ seg) : 0 < cos (t.angle s) := by
    obtain ⟨r, h, e⟩ := t.lift s m
    have i := u _ (track_stay t m)
    rw [e] at i
    exact pos_of_mul_pos_right i h.le
  have b (a d) (m : a ∈ seg) (n : d ∈ seg) :
      t.angle d < t.angle a + π := by
    by_contra! ge
    obtain ⟨s, v, e⟩ := isPreconnected_Icc.intermediate_value m n t.liftCont
      ⟨le_add_of_nonneg_right pi_pos.le, ge⟩
    have h := c s v
    rw [e, cos_add_pi] at h
    exact (c a m).not_gt (neg_pos.mp h)
  have lo : -1 < (t.windingNumber : ℝ) :=
    (mul_lt_mul_iff_right₀ two_pi_pos).mp
      (by rw [← t.diff]; linarith [b _ _ seg_zero seg_one, pi_pos])
  have hi : (t.windingNumber : ℝ) < 1 :=
    (mul_lt_mul_iff_right₀ two_pi_pos).mp
      (by rw [← t.diff]; linarith [b _ _ seg_one seg_zero, pi_pos])
  norm_cast at lo hi
  omega

end

end OAI.Geometry.Skein.SignedDisk.Writhe

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap Framing
open SignedMovie.Framing hiding framingNumber_formula
open Projection hiding zeroSurfaceColor boundaryCard
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

open MeasureTheory Real
open FramedCurve (seg seg_zero seg_one)

lemma under_sub (L : Projection.FramedCurve) : under L ⊆ doublePoints L := by
  rintro x ⟨a, b, c, d, z⟩
  exact ⟨⟨a, b, Prod.ext c d⟩, fun (e : x.1 = x.2) =>
    z.ne (congrArg (fun p => p.2.2) e.symm)⟩

lemma RegularDiagram.under_finite (r : RegularDiagram L) : (under L).Finite :=
  r.finite.subset (under_sub _)

lemma divide_off (L : Projection.FramedCurve) :
    doublePoints L = under L ∪ Prod.swap '' under L := by
  ext x
  constructor
  · intro m
    obtain ⟨a, b, c⟩ := m.1
    obtain ⟨c, d⟩ := Prod.ext_iff.mp c
    rcases lt_or_gt_of_ne (z_ne m) with h|h
    · exact .inr ⟨x.swap, ⟨b, a, c.symm, d.symm, h⟩, Prod.swap_swap x⟩
    · exact .inl ⟨a, b, c, d, h⟩
  · rintro (m|⟨y,m,rfl⟩)
    · exact under_sub _ m
    · obtain ⟨⟨a, b, c⟩, d⟩ := under_sub _ m
      exact ⟨⟨b, a, c.symm⟩, fun (e : y.2 = y.1) => d e.symm⟩

lemma crossing_sign {x} (m : x ∈ under L) : mixedSign L L x = Framing.crossing L x := by
  simp only [mixedSign, comp_apply, signOfPositive, mixedDet, crossingDet, boolSign,
      decide_eq_true_eq,
    mul_pos_iff_of_pos_left (sub_pos.mpr m.2.2.2.2)]
  rfl

lemma exchangesFibers_sign (L : Projection.FramedCurve) (x) :
    mixedSign L L x = mixedSign L L x.swap := by
  apply congrArg signOfPositive
  unfold mixedDet crossingDet
  simp only [Prod.fst_swap, Prod.snd_swap, SignedMovie.Framing.det]
  ring

lemma RegularDiagram.crossings (r : RegularDiagram L) :
    finiteSum (doublePoints L) (mixedSign L L) = 2 * writhe L := by
  have s : Disjoint (under L) (Prod.swap '' under L) := by
    rw [disjoint_right]
    rintro _ ⟨x, m, rfl⟩ n
    exact m.2.2.2.2.not_gt n.2.2.2.2
  have f := r.under_finite
  have a : finiteSum (under L) (mixedSign L L) = writhe L := by
    rw [writhe, finsum_set_coe_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum _ f,
        finiteSum.eq_sum f]
    exact Finset.sum_congr rfl (fun _ m => crossing_sign (f.mem_toFinset.mp m))
  rw [divide_off, finiteSum.union f (f.image _) s,
    ← finiteSum.reindex f (Prod.swap_injective.injOn.bijOn_image)
      (h := mixedSign L L) (f := mixedSign L L) (fun x _ => exchangesFibers_sign L x),
    a, two_mul]

namespace Winding

variable (r : RegularDiagram L) (h : FrameExtension L) (t : Track L) {s θ : ℝ}

/-! ## Vertical coordinates -/

def radius (x : Space) := ‖fromQ (h.frame x e₃)‖

lemma polar (m : s ∈ seg) :
    h.frame (t.path s) e₃ = radius h (t.path s) • direction (t.angle s) := by
  obtain ⟨b, p, e⟩ := t.lift s m
  change L.conormal _ _ = b • direction _ at e
  rw [radius, h.agrees (track_stay t m), e, map_smul, norm_smul_of_nonneg p.le, norm_dir, mul_one]

include r in
lemma radial {x} (m : x ∈ L.support) :
    0 < radius h x ∧ DifferentiableAt ℝ (radius h) x := by
  have n : fromQ (h.frame x e₃) ≠ 0 :=
    (map_ne_zero_iff _ fromQ.injective).mpr (by rw [h.agrees m]; exact r.regularProjection.vertical_ne_zero _ m)
  have c := fromQ.contDiff.comp (h.smooth.clm_apply (contDiff_const (c := e₃)))
  exact ⟨norm_pos_iff.mpr n, (c.differentiable (by simp) x).norm ℝ n⟩

lemma sine (m : s ∈ seg) (θ) :
    h.normalCoeff (direction θ) (t.path s) =
      radius h (t.path s) * sin (t.angle s - θ) := by
  simp [FrameExtension.normalCoeff, normalCoeff, SignedMovie.Framing.det, polar h t m, direction,
      sin_sub]
  ring

lemma cosine (m : s ∈ seg) (z : h.normalCoeff (direction θ) (t.path s) = 0) :
    h.verticalCoeff (direction θ) (t.path s) * radius h (t.path s) * cos (t.angle s - θ) =
      planarSpeedSq (L.conormal (t.path s)) := by
  rw [← h.agrees (track_stay t m)]
  have p := frame_normalLift (direction θ) (h.frame (t.path s))
  rw [normalLift, show normalCoeff _ _ = 0 from z, zero_smul, zero_add, map_smul, polar h t m] at p
  obtain ⟨a, b⟩ := Prod.ext_iff.mp p
  change verticalCoeff _ _ * _ * _ = _
  simp [direction, cos_sub] at a b ⊢
  linear_combination (norm := ring) cos θ * a + sin θ * b +
    planarSpeedSq (h.frame (t.path s)) * Real.sin_sq_add_cos_sq θ

/-! ## Angle differentiability -/

include r

lemma root_iff (m : s ∈ seg) :
    t.path s ∈ h.roots (direction θ) ↔ IsInteger (halfTurns t.angle θ s) := by
  rw [FrameExtension.roots, mem_ofPred, and_iff_right (track_stay t m), sine h t m, mul_eq_zero,
    or_iff_right (radial r h (track_stay t m)).1.ne', sin_eq_zero_iff_integer]

lemma angle_diff (v : s ∈ Ioo 0 1) : DifferentiableAt ℝ t.angle s := by
  obtain ⟨h⟩ := r.extend
  have st := Ioo_subset_Icc_self v
  let θ := t.angle s
  let g (y : Space) := h.normalCoeff (direction θ) y / radius h y
  have eq {x} (i : x ∈ seg) :
      g (t.path x) = sin (t.angle x - θ) := by
    unfold g
    rw [sine h t i, mul_div_cancel_left₀ _ (radial r h (track_stay t i)).1.ne']
  have zero : g (t.path s) = 0 := by
    rw [eq st, show _ - θ = 0 from sub_self _, sin_zero]
  have u := radial r h (track_stay t st)
  have d : DifferentiableAt ℝ (fun x => arcsin (g (t.path x)) + θ) s := by
    obtain ⟨_, _, d⟩ := t.pos s v
    have o : DifferentiableAt ℝ (g ∘ t.path) s :=
      (((h.smooth_normalCoeff (direction θ)).differentiable (by simp) _).comp s d.differentiableAt).div
        (u.2.comp s d.differentiableAt) u.1.ne'
    exact ((hasDerivAt_arcsin (show g (t.path s) ≠ -1 by rw [zero]; norm_num)
      (by rw [zero]; norm_num)).differentiableAt.comp s (f := g ∘ t.path) o).add_const _
  refine d.congr_of_eventuallyEq ?_
  have m : seg ∈ 𝓝 s := Icc_mem_nhds v.1 v.2
  have c := (((t.liftCont s st).continuousAt m).sub_const θ)

  have n : t.angle s - θ ∈ Ioo (-(π/2)) (π/2) := by
    dsimp [θ]
    rw [sub_self]
    exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
  filter_upwards [m, c.eventually (isOpen_Ioo.eventually_mem n)] with x q j
  rw [eq q, arcsin_sin j.1.le j.2.le, sub_add_cancel]

lemma rate_at (v : s ∈ integerCrossings (halfTurns t.angle θ) 0 1) :
    ∃ k, 0 < k ∧ h.rootWeight (direction θ) (t.path s) =
      -(k * deriv (halfTurns t.angle θ) s) := by
  have p := Ioo_subset_Icc_self v.1
  have u := track_stay t p
  have c := cosine h t p (((root_iff r h t p).mpr v.2).2)
  have g := angle_diff r t v.1
  obtain ⟨a, b, d⟩ := t.pos s v.1
  have w := (((radial r h u).2.comp s d.differentiableAt).hasDerivAt).mul
    (g.hasDerivAt.sub_const θ).sin
  rw [sin_eq_zero_iff_integer.mpr v.2, mul_zero, zero_add] at w
  have m := ((h.smooth_normalCoeff (direction θ)).differentiable
    (by simp) _).hasFDerivAt.comp_hasDerivAt s d
  rw [map_smul, smul_eq_mul] at m
  have eq := m.unique (w.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem v.1).mono fun _ j => sine h t (Ioo_subset_Icc_self j) θ))

  have zz := planarSpeedSq_pos (r.immersed _ u)
  refine ⟨planarSpeedSq (L.conormal (t.path s)) * π / a, by positivity, ?_⟩
  rw [FrameExtension.rootWeight, FrameExtension.normalDeriv, h.agrees u, deriv_halfTurns _ g,
      div_mul_div_comm,
    neg_inj, eq_div_iff (mul_pos b pi_pos).ne', ← c]
  simp only [comp_apply] at eq
  linear_combination (norm := ring_nf)
    h.verticalCoeff (direction θ) (t.path s) * π * eq

def reached (θ) := t.path '' integerCrossings (halfTurns t.angle θ) 0 1

lemma per_track (g : RegularCrossings (halfTurns t.angle θ) 0 1) :
    (reached t θ).Finite ∧
    (∀ x ∈ reached t θ, h.rootWeight (direction θ) x ≠ 0) ∧
    finiteSum (reached t θ) (signOfPositive ∘ h.rootWeight (direction θ)) = 2 *
      t.windingNumber := by
  have m :
      finiteSum (reached t θ) (signOfPositive ∘ h.rootWeight (direction θ)) =
        -finiteSum (integerCrossings (halfTurns t.angle θ) 0 1) (signOfPositive ∘ deriv (halfTurns t.angle θ)) := by
    rw [← finiteSum.neg g.finite]
    refine (finiteSum.reindex g.finite ((t.inj.1.mono
      (fun _ z => Ioo_subset_Ico_self (show _ ∈ integerCrossings _ _ _ from z).1)).bijOn_image) ?_).symm
    intro s v
    obtain ⟨k, p, q⟩ := rate_at r h t v

    rcases lt_or_gt_of_ne (g.deriv_ne_zero _ v) with d|d
    · simp [comp_apply, q, signOfPositive, boolSign, d.not_gt, mul_neg_of_pos_of_neg p d]
    · simp [comp_apply, q, signOfPositive, boolSign, d, (mul_pos p d).not_gt]
  refine ⟨g.finite.image _, ?_, ?_⟩
  · rintro _ ⟨s, v, rfl⟩
    obtain ⟨k, p, q⟩ := rate_at r h t v
    exact q ▸ neg_ne_zero.mpr (mul_ne_zero p.ne' (g.deriv_ne_zero _ v))
  have e : halfTurns t.angle θ 0 = halfTurns t.angle θ 1 + ((2 * t.windingNumber : ℤ) : ℝ) := by
    unfold halfTurns
    rw [sub_eq_iff_eq_add.mp t.diff]
    push_cast
    field_simp
    ring
  rw [m, g.signedSum_eq_floor_sub zero_le_one, e, Int.floor_add_intCast]
  omega

variable (T : Tracks L)

lemma cover (g : ∀ i, RegularCrossings (halfTurns (T.track i).angle θ) 0 1) :
    h.roots (direction θ) = ⋃ i, reached (T.track i) θ := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro m
    have a := m.1
    rw [T.range] at a
    obtain ⟨i, s, v, rfl⟩ := mem_iUnion.mp a
    have d := (root_iff r h _ v).mp m
    refine ⟨i, s, ⟨⟨v.1.lt_of_ne ?_, v.2.lt_of_ne ?_⟩, d⟩, rfl⟩
    · rintro rfl; exact (g i).left_noninteger d
    · rintro rfl; exact (g i).right_noninteger d
  · rintro ⟨i, s, v, rfl⟩
    exact (root_iff r h _ (Ioo_subset_Icc_self v.1)).mpr v.2

end Winding

def HasPositiveCurve (L : Projection.FramedCurve) (x : Space) :=
  ∃ (f : ℝ → Space) (s a : ℝ), f s = x ∧ 0 < a ∧
    HasDerivAt f (a • tangent (L.conormal x)) s ∧ ∀ᶠ u in 𝓝 s, f u ∈ L.support

structure WindingFormula (h : FrameExtension L) (D : TransversePlane) (n : ℤ) : Prop where
  finite : (h.roots D).Finite
  transverse : ∀ x ∈ h.roots D, h.rootWeight D x ≠ 0
  test : ∀ x ∈ h.roots D, HasPositiveCurve L x
  sign_sum : finiteSum (doublePoints L) (mixedSign L L) + finiteSum (h.roots D) (signOfPositive ∘ h.rootWeight D) = 2 * n

open Winding

lemma RegularDiagram.ae_framingIndex (r : RegularDiagram L) (h : FrameExtension L) (T : Tracks L) :
    ∀ᵐ θ : ℝ, WindingFormula h (direction θ) (Framing.spin T) := by
  have good : ∀ᵐ θ : ℝ, ∀ i, RegularCrossings (halfTurns (T.track i).angle θ) 0 1 :=
    ae_all_iff.mpr fun i => ae_regularCrossings (T.track i).liftCont (fun _ => angle_diff r _)
  filter_upwards [good] with θ g
  have k := fun i => per_track r h _ (g i)
  constructor
  · rw [cover r h T g]
    exact finite_iUnion fun i => (k i).1
  · rw [cover r h T g]
    intro x m
    obtain ⟨i, m⟩ := mem_iUnion.mp m
    exact (k i).2.1 _ m

  · rw [cover r h T g]
    intro x m
    obtain ⟨i, s, v, rfl⟩ := mem_iUnion.mp m
    obtain ⟨a, p, d⟩ := (T.track i).pos s v.1
    exact ⟨_, s, a, rfl, p, d, (isOpen_Ioo.eventually_mem v.1).mono
      (fun _ j => track_stay _ (Ioo_subset_Icc_self j))⟩
  · have sub (t : Track L) : Winding.reached t θ ⊆ t.path '' seg :=
      image_mono (fun _ m => Ioo_subset_Icc_self m.1)
    rw [r.crossings, cover r h T g, finiteSum.biUnion (fun i => (k i).1)
      (fun _ _ n => (T.disjoint_paths n).mono (sub _) (sub _)), Framing.spin, mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl (fun i _ => (k i).2.2))

lemma RegularDiagram.ae_omega (r : RegularDiagram L) (h : FrameExtension L) :
    ∀ᵐ θ : ℝ, WindingFormula h (direction θ) (omega L) := by
  rw [omega, dite_eq_left r.tracks]
  exact r.ae_framingIndex h _

lemma RegularDiagram.framingIndex_eq (r : RegularDiagram L) (t : Tracks L) :
    Framing.spin t = omega L := by
  obtain ⟨h⟩ := r.extend
  obtain ⟨_, i, j⟩ := ((r.ae_framingIndex h t).and (r.ae_omega h)).exists
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (i.sign_sum.symm.trans j.sign_sum)

lemma RegularDiagram.blackboard (r : RegularDiagram L) (u : ∀ p ∈ L.support,
      0 < (L.conormal p e₃).1) :
    omega L = writhe L := by
  obtain ⟨t⟩ := r.tracks
  rw [← r.framingIndex_eq t, Framing.spin, Finset.sum_eq_zero (fun i _ => turns_blackboard
        (t.track i) u), add_zero]

lemma exists_regular_direction :
    ∃ᵐ θ : ℝ ∂volume, 0 < (direction θ).1 ∧ (direction θ).2 ≠ 0 := by
  have f : ∃ᵐ θ : ℝ ∂volume, θ ∈ Ioo 0 (π / 2) :=
    frequently_ae_iff.mpr (show volume (Ioo 0 (π / 2)) ≠ 0 from by
      rw [volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  exact f.mono fun _ m =>
    ⟨cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (by positivity)).trans m.1, m.2⟩,
      (sin_pos_of_pos_of_lt_pi m.1 (m.2.trans (half_lt_self pi_pos))).ne'⟩

lemma omega_screw (l : PushOff.RegularFramedLink L) (d : RegularProjection L) :
    omega L = L.framingNumber := by
  have r := regularDiagram_regular l.1 d
  obtain ⟨h⟩ := r.extend
  obtain ⟨_, ⟨p, _⟩, i⟩ := (exists_regular_direction.and_eventually (r.ae_omega h)).exists

  have e := SignedMovie.Framing.framingNumber_formula h p l
    r.immersed r.finite r.sign_ne i.finite i.transverse
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (e.trans i.sign_sum).symm

end

end OAI.Geometry.Skein.SignedDisk.Writhe
