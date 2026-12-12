import OAI.Geometry.Skein.BallGerm.GaugeDeformation
import OAI.Geometry.Skein.BallGerm.MovingPoints
import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation
import OAI.Geometry.Skein.SeamNormalization.BandReplacement
import OAI.Geometry.Skein.SeamNormalization.InsertionProfiles

/-!
A change of time supported away from the sides flattens a transverse slice of a film.
-/

/-! Retime in the spatial coordinate only, away from sides. -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

structure SliceFlattening where
  j : Band
  d : ℝ
  centered : |j.val| < d

namespace SliceFlattening
variable (L : SliceFlattening)

lemma pos : 0 < L.d := lt_of_le_of_lt (abs_nonneg _) L.centered

def cutoff (s w : ℝ) : ℝ :=
  1 - Real.smoothTransition s *
    (1 - Real.smoothTransition ((w - 4*L.d^2) / (5*L.d^2)))

lemma cutoff_mem (s w) : L.cutoff s w ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr (Real.smoothTransition.le_one _))
          (Real.smoothTransition.le_one _)).trans
    (sub_le_self _ (Real.smoothTransition.nonneg _))),
   sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
     (sub_nonneg.mpr (Real.smoothTransition.le_one _)))⟩

lemma cutoff_mono (s) : Monotone (L.cutoff s) := by
  intro x y h
  unfold cutoff
  have := Real.smoothTransition.nonneg s
  have := L.pos
  gcongr
  exact Real.smoothTransition.monotone (by gcongr)

lemma cutoff_smooth : ContDiff ℝ ∞ (uncurry L.cutoff) :=
  contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))))

def warp (s x : ℝ) := L.j.val + (x-L.j.val) * L.cutoff s ((x-L.j.val)^2)

lemma warp_smooth : ContDiff ℝ ∞ (uncurry L.warp) :=
  let b := contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞) |>.sub
    (show ContDiff ℝ ∞ (fun _ => L.j.val) from contDiff_const)
  contDiff_const.add (b.mul (L.cutoff_smooth.comp (contDiff_fst.prodMk (b.pow 2))))

lemma warp_speed (s x) (h : L.warp s x ≠ L.j.val) : 0 < deriv (L.warp s) x := by
  let w (x : ℝ) := (x-L.j.val)^2
  have hw := ((hasDerivAt_id' x).sub_const L.j.val).pow 2
  have d : DifferentiableAt ℝ (L.cutoff s) (w x) :=
    (L.cutoff_smooth.comp (contDiff_const (c := s) |>.prodMk contDiff_id))
      |>.differentiable (by simp) (w x)
  have h' := ((((hasDerivAt_id' x).sub_const L.j.val).mul
    (d.hasDerivAt.comp x hw)).const_add L.j.val)
  rw [show deriv (L.warp s) x = _ from h'.deriv]
  have a : 0 < L.cutoff s (w x) :=
    lt_of_le_of_ne (L.cutoff_mem s _).1 (by
      intro e
      apply h
      unfold warp
      unfold w at e
      rw [← e, mul_zero, add_zero])
  have b := mul_nonneg ((L.cutoff_mono s).deriv_nonneg (x := w x))
    (sq_nonneg (x-L.j.val))
  norm_num [w] at a b ⊢
  linarith

lemma warp_zero (x) : L.warp 0 x = x := by
  unfold warp cutoff
  rw [Real.smoothTransition.zero_of_nonpos le_rfl]
  ring

lemma warp_lock {x} (hx : |x| < L.d) : L.warp 1 x = L.j.val := by
  have a : |x-L.j.val| ≤ 2*L.d :=
    (abs_sub _ _).trans (by linarith [L.centered])
  have b : (x-L.j.val)^2 ≤ 4*L.d^2 := by
    nlinarith [sq_abs (x-L.j.val), abs_nonneg (x-L.j.val)]
  unfold warp cutoff
  rw [Real.smoothTransition.one_of_one_le le_rfl,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr b) (by positivity))]
  ring

lemma warp_far (s) {x} (hx : 4*L.d < |x|) : L.warp s x = x := by
  have a : 3*L.d ≤ |x-L.j.val| := by
    linarith [L.centered, abs_sub_abs_le_abs_sub x L.j.val]
  have := L.pos
  have b : 1 ≤ ((x-L.j.val)^2 - 4*L.d^2)/(5*L.d^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (x-L.j.val)]
  unfold warp cutoff
  rw [Real.smoothTransition.one_of_one_le b]
  ring

lemma warp_in (s) {x r} (hr : L.j.val ∈ Ioo (-r) r) (hx : x ∈ Ioo (-r) r) :
    L.warp s x ∈ Ioo (-r) r := by
  obtain ⟨hi, hj⟩ := L.cutoff_mem s ((x-L.j.val)^2)
  convert convex_Ioo _ _ hr hx (sub_nonneg.mpr hj) hi (sub_add_cancel _ _) using 1
  simp only [smul_eq_mul, warp]
  ring

def chart (s : ℝ) (x : Band) : Band :=
  ⟨L.warp s x.val, L.warp_in s L.j.property x.property⟩

lemma smoothAt_joint {n : ℕ} {P : OpenManifold n} {s : P.X → ℝ} {x : P.X → Band} {z}
    (hs : SmoothAt P R s z) (hx : SmoothAt P openBand x z) :
    SmoothAt P openBand (fun p => L.chart (s p) (x p)) z := by
  have v : SmoothAt P R (fun p => L.warp (s p) (x p).val) z :=
    (smooth_pair L.warp_smooth).comp (to_pair hs ((band_here _).smoothAt.comp hx))
  have h := band_here (L.chart (s z) (x z))
  exact (h.localDiffeoAt_inv.smoothAt.comp v).congr
    ((h.right.comp_tendsto v.continuous).mono fun _ h => Subtype.ext h)

lemma localDiffeoAt_chart {s x} (hn : L.chart s x ≠ L.j) :
    LocalDiffeoAt openBand openBand (L.chart s) x := by
  have g : ContDiff ℝ ∞ (L.warp s) :=
    L.warp_smooth.comp (contDiff_const (c := s) |>.prodMk contDiff_id)
  have hR : LocalDiffeoAt R R (L.warp s) x.val := Manifold.Orientation.localDiffeoAtReal_of_deriv
    (.of_forall fun _ => g.contDiffAt) (L.warp_speed _ _ (fun h => hn (Subtype.ext h))).ne'
  have v := hR.comp (band_here x)
  have h := band_here (L.chart s x)
  exact (h.localDiffeoAt_inv.comp v).congr
    ((h.right.comp_tendsto v.continuous).mono fun _ h => Subtype.ext h)

abbrev edit (s : ℝ) (z : (seamSpacetime Y).X) : (seamSpacetime Y).X :=
  ((z.1.1, L.chart s z.1.2), z.2)

lemma smoothAt_edit {s z} : SmoothAt (seamSpacetime Y) (seamSpacetime Y) (L.edit s) z :=
  ((smoothAt_fst.comp smoothAt_fst).pair
    (L.smoothAt_joint (smoothAt_const _) (smoothAt_snd.comp smoothAt_fst))).pair smoothAt_snd

lemma smoothAt_unedit {z} :
    SmoothAt (R.prod (seamSpacetime Y)) (seamSpacetime Y) (uncurry L.edit) z :=
  ((smoothAt_fst.comp (smoothAt_fst.comp smoothAt_snd)).pair
    (L.smoothAt_joint smoothAt_fst (smoothAt_snd.comp (smoothAt_fst.comp smoothAt_snd)))).pair
    (smoothAt_snd.comp smoothAt_snd)

lemma crosses {P : Field (seamSpacetime Y)} (tj : transverse L.j P)
    {s z} (hz : RegularFrameAt (seamSpacetime Y) P.frame (L.edit s z))
    (mem : L.edit s z ∈ TangleCategory.support P.frame) :
    Surjective ⇑(pullFrame (seamSpacetime Y) (L.edit s) P.frame z) := by
  by_cases h : L.chart s z.1.2 = L.j
  case neg =>
    have v : LocalDiffeoAt (seamSpacetime Y) (seamSpacetime Y) (L.edit s) z :=
      (localDiffeoAt_id.prod (L.localDiffeoAt_chart h)).prod localDiffeoAt_id
    exact (hz.surjective mem).comp v.bij.2
  have e : L.edit (Y := Y) s ∘ sliceAt z.1.2 = sliceAt L.j :=
    funext fun _ => Prod.ext (Prod.ext rfl h) rfl

  unfold transverse at tj
  rw [← e] at tj
  intro v
  obtain ⟨u, hu⟩ := tj (z.1.1, z.2) mem v
  change P.frame (L.edit s z) (derivAt (timedSurface Y) (seamSpacetime Y)
    (L.edit s ∘ sliceAt z.1.2) (z.1.1, z.2) u) = v at hu
  rw [L.smoothAt_edit.d_comp smoothAt_sliceAt] at hu
  exact ⟨derivAt (timedSurface Y) (seamSpacetime Y) (sliceAt z.1.2) (z.1.1, z.2) u, hu⟩

abbrev pull (s : ℝ) (P : Field (seamSpacetime Y)) := gaugePull (seamSpacetime Y) (L.edit s) 1 P

lemma regularityAt {P : Field (seamSpacetime Y)} (tj : transverse L.j P)
    {s z} (hs : s ∈ unitIntervalSet)
    (hz : CompatibleAt h (seamSpacetime Y) 1 P univ (L.edit s z)) :
    FamilyCompatibleAt h R (seamSpacetime Y) unitIntervalSet 1 (fun s => L.pull s P)
      (Prod.fst ⁻¹' unitIntervalSet) (s, z) := by
  have base : FamilyCompatibleAt h R (seamSpacetime Y) unitIntervalSet 1 (fun _ => P)
      (Prod.fst ⁻¹' unitIntervalSet) (s, L.edit s z) :=
    CompatibleAt.toFamily (W := univ) (z := (s, L.edit s z)) (P := R) (A := seamSpacetime Y) hz (area hs) (.of_forall fun _ => trivial)
  exact FamilyCompatibleAt.pull (A := seamSpacetime Y) (B := seamSpacetime Y) (P := R)
    (b := fun _ => P)
     (F := uncurry L.edit) (G := 1) (z := (s, z)) base
    (area hs) L.smoothAt_unedit.smoothGermWithin self_mem_nhdsWithin .refl (L.crosses tj hz.regularFrame)

lemma pull_zero (P : Field (seamSpacetime Y)) :
    L.pull 0 P = P := by
  unfold pull
  rw [show L.edit (Y := Y) 0 = id from
    funext fun z => Prod.ext (Prod.ext rfl (Subtype.ext (L.warp_zero _))) rfl, gaugePull_id]

lemma pull_far (P : Field (seamSpacetime Y)) (s)
    {z} (hz : 4*L.d < |z.1.2.val|) :
    L.pull s P z = P z := by
  have h : L.edit s =ᶠ[𝓝 z] id :=
    (((continuous_subtype_val.comp continuous_fst.snd).abs.continuousAt (x := z)).eventually
      (lt_mem_nhds hz)).mono fun _ h =>
        Prod.ext (Prod.ext rfl (Subtype.ext (L.warp_far s h))) rfl
  exact (gaugePull_germ P h rfl).trans (congrFun (gaugePull_id P) z)

lemma pull_lock (P : Field (seamSpacetime Y))
    {z} (hz : |z.1.2.val| < L.d) :
    L.pull 1 P z = gaugePull (seamSpacetime Y) (freeze L.j) 1 P z := by
  have h : L.edit 1 =ᶠ[𝓝 z] freeze L.j :=
    (((continuous_subtype_val.comp continuous_fst.snd).abs.continuousAt (x := z)).eventually
      (gt_mem_nhds hz)).mono fun _ h =>
        Prod.ext (Prod.ext rfl (Subtype.ext (L.warp_lock h))) rfl
  exact gaugePull_germ P h rfl

variable {r : ℝ}

lemma chart_bound (hr : L.d ≤ r) {x : Band} (hx : |x.val| < r) (s) :
    |(L.chart s x).val| < r :=
  abs_lt.mpr (L.warp_in s (abs_lt.mp (L.centered.trans_le hr)) (abs_lt.mp hx))

lemma pull_stationary (hr : L.d ≤ r) (P : Field (seamSpacetime Y)) (t : OpenUnit)
    (p : SurfacePoints h Y)
    (hP : ∀ z, |z.2.val| < r → P (z,t) = pause (verticalFrame p) (z,t))
    (s z) (hz : |z.2.val| < r) :
    L.pull s P (z, t) = P (z, t) := by
  trans gaugePull (seamSpacetime Y) (L.edit s) 1 (pause (verticalFrame p)) (z, t)
  · exact gaugePull_mono (hP _ (L.chart_bound hr hz s))
  rw [hP z hz]
  exact (pullField_comp L.smoothAt_edit smoothAt_fst _).trans
    ((pullField_comp (smoothAt_fst.comp L.smoothAt_edit) smoothAt_fst (boundaryOfBeads p).field).trans
      (pullField_comp smoothAt_fst smoothAt_fst _).symm)

variable {w : PhasedSite h} {σ : Seam w Y} {p q : SurfacePoints h Y}
variable {x y : DecoratedTangle (site w)} {F : Movie K x y}

lemma motion (hr : r ∈ Ico (0 : ℝ) 1) (hd : 4*L.d < r)
    (dry : AvoidsMarks σ r F) (hx : ProductNearSeam σ p r x) (hy : ProductNearSeam σ q r y)
    (tj : transverse L.j (bandSample σ F.val.field)) :
    ∃ G : Movie K x y, ReplacesBand σ r F.val (L.pull 1 (bandSample σ F.val.field)) G.val ∧
      Motion h 1 F.val G.val := by
  have w : L.d ≤ r := by linarith [L.pos]
  refine BandDeformation.extends_to_motion (g := fun s => L.pull s (bandSample σ F.val.field))
    ⟨fun s hs _ hz _ => L.regularityAt tj hs (dry.regularity (L.chart_bound w hz s) _),
     ⟨_, hd, hd.trans hr.2, fun s _ _ _ hz _ => L.pull_far _ s hz⟩, ?_⟩ dry
    (fun _ _ _ => congrFun (L.pull_zero _) _) ?_
  · filter_upwards [hx.tail F hr] with y h s _ b hb t
    rw [h b hb t]
    exact pullField_blank (h _ (L.chart_bound w hb s) _)
  · rintro _ (rfl|e)
    · filter_upwards [before_productNearSeam F hx] with t h s _ z hz
      rw [L.pull_zero]
      exact L.pull_stationary w _ t p h s z hz
    · rw [mem_singleton_iff] at e
      rw [e]
      filter_upwards [after_productNearSeam F hy] with t h s _ z hz
      rw [L.pull_zero]
      exact L.pull_stationary w _ t q h s z hz

end SliceFlattening

end

end OAI.Geometry.Skein.SeamNormalization

/-! ## Normalize a movie near the seam -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {w : PhasedSite h} {σ : Seam w Y} {r : ℝ} {p q : SurfacePoints h Y}
variable {x y : DecoratedTangle (site w)} {F : Movie K x y}

lemma avoid_dense (σ : Seam w Y) :
    Dense {z : (CylinderMovie.cylinder w.piece).X | ∃ r, 0 < r ∧ z.1 ∉ slab σ r} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨⟨z, t⟩, hz⟩
  by_cases h : z ∈ range σ.band.f
  case neg =>
    exact ⟨(z, t), hz, ⟨1, zero_lt_one, fun ⟨_, _, e⟩ => h ⟨_, e⟩⟩⟩
  obtain ⟨⟨y, b⟩, rfl⟩ := h
  let f : Band → (CylinderMovie.cylinder w.piece).X := fun b => (σ.band.f (y, b), t)
  have hf : Continuous f :=
    (σ.band.embedding.continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
  have hne : Dense {b : Band | b.val ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage isOpen_Ioo.isOpenMap_subtype_val
  obtain ⟨b, hb, hne⟩ := hne.inter_open_nonempty _ (hu.preimage hf) ⟨b, hz⟩
  exact ⟨f b, hb, ⟨_, abs_pos.mpr hne, mt (slab_mem _ _ (y, b)).mp (lt_irrefl _)⟩⟩

private lemma avoid_uniform (σ : Seam w Y) {A : Set (CylinderMovie.cylinder w.piece).X}
    (hf : A.Finite)
    (h : ∀ z ∈ A, ∃ r, 0 < r ∧ z.1 ∉ slab σ r) :
    ∃ r, 0 < r ∧ ∀ z ∈ A, z.1 ∉ slab σ r := by
  induction A, hf using Set.Finite.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun _ h => h.elim⟩
  | @insert z A _ _ ih =>
    obtain ⟨r, hr, hz⟩ := h z (mem_insert ..)
    obtain ⟨s, hs, hs'⟩ := ih (fun y hy => h y (mem_insert_of_mem _ hy))
    exact ⟨_, lt_min hr hs, by
      rintro _ (rfl|h) e
      · exact hz (slab_mono σ (min_le_left ..) e)
      · exact hs' _ h (slab_mono σ (min_le_right ..) e)⟩

lemma exists_avoidsMarks (σ : Seam w Y) (F : Movie K x y) :
    ∃ G : Movie K x y, Motion h 1 F.val G.val ∧ ∃ r, 0 < r ∧ AvoidsMarks σ r G := by
  classical
  have hf : F.val.centers.Finite :=
    (F.val.labeledGerms.toFinset.finite_toSet.image LabeledGerm.center).subset
      (by rintro _ ⟨i, hi, rfl⟩; exact ⟨i, List.mem_toFinset.mpr hi, rfl⟩)
  obtain ⟨f, hf'⟩ := exists_ambientIsotopy_move _ (avoid_dense σ) F.val.centers hf
  obtain ⟨G, -, hm, -, pins⟩ := IsotopyGauge.move (f := f) IsotopyGauge.one F
  refine ⟨G, hm, ?_⟩
  unfold AvoidsMarks
  rw [GermDiagram.centers, pins, centers_map]
  exact avoid_uniform σ (hf.image _) (by rintro _ ⟨_, hz, rfl⟩; exact hf' hz)

theorem normalize_avoidsMarks (hr : r ∈ Ioo (0 : ℝ) 1)
    (dry : AvoidsMarks σ r F) (hx : ProductNearSeam σ p r x) (hy : ProductNearSeam σ q r y) :
    ∃ G : Movie K x y, Motion h 1 F.val G.val ∧
      ∃ a : SeamNormalization.CylinderTangle p q, ∀ s : SmoothCutoff, Covers s a.flat →
        ProductMovie σ (r/5) a s G := by
  have hd : r/5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hr.1,hr.2]
  have h : r/5 ≤ r := by linarith [hr.1]
  obtain ⟨j, hj, tj⟩ := exists_transverse (dry.mono h) hd
  obtain ⟨a, ha⟩ := exists_sliceAt_cylinderTangle dry ⟨hr.1.le, hr.2⟩ hx hy (hj.trans_le h) tj
  let l : SliceFlattening := ⟨j, _, hj⟩
  have hd : 4*l.d < r := by dsimp [l]; linarith [hr.1]
  obtain ⟨G, hG, hm⟩ := l.motion ⟨hr.1.le, hr.2⟩ hd dry hx hy tj
  refine ⟨G, hm, a, fun s hs => ⟨?_, ?_⟩⟩
  · intro z hz
    rw [GermDiagram.centers, hG.marks] at hz
    exact dry.mono h z hz
  · intro z hz t
    rw [hG.read z (hz.trans_le h), render_sliceAt hs ha]
    exact l.pull_lock _ hz

/-- Normalize near the seam. -/
theorem normalize (F : Movie K x y)
    (hx : ∃ r, 0 < r ∧ ProductNearSeam σ p r x) (hy : ∃ r, 0 < r ∧ ProductNearSeam σ q r y) :
    ∃ G : Movie K x y, Motion h 1 F.val G.val ∧
      ∃ r, 0 < r ∧ ∃ a : SeamNormalization.CylinderTangle p q, ∀ s : SmoothCutoff, Covers s a.flat →
        ProductMovie σ r a s G := by
  obtain ⟨_, hf, hx⟩ := hx
  obtain ⟨_, hg, hy⟩ := hy
  obtain ⟨F, hm, _, hd, dry⟩ := exists_avoidsMarks σ F
  obtain ⟨r, hr, hr'⟩ := exists_between
    (lt_min zero_lt_one (lt_min hd (lt_min hf hg)))
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hr'
  obtain ⟨G, hG, h⟩ := normalize_avoidsMarks ⟨hr, hr'.1⟩ (dry.mono hr'.2.1.le)
    (hx.mono hr'.2.2.1.le) (hy.mono hr'.2.2.2.le)
  exact ⟨G, hm.trans hG, r/5, by positivity, h⟩

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable [HasMovieOperations] {A : CylinderAlgebra h}

lemma eval_splice_id {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {x y : DecoratedTangle b}
    (S : SkeinPresentation K A) (F : Movie K x y) :
    classOf F = classOf (splice F (idle K x)) := by
  apply S.homologyEquiv.injective
  rw [S.class_eq, S.class_eq, S.splice, S.idle]
  exact (Morita.cohomComp_id _).symm

variable {w : PhasedSite h} {σ : Seam w Y} {p q : SurfacePoints h Y}
  {x y : DecoratedTangle (site w)}

theorem factor (S : SkeinPresentation K A)
    (hx : ∃ r, 0 < r ∧ ProductNearSeam σ p r x) (hy : ∃ r, 0 < r ∧ ProductNearSeam σ q r y)
    (F : Movie K x y) :
    ∃ a : SeamNormalization.CylinderTangle p q, ∀ᶠ d in nearZero,
      ∀ (s : SmoothCutoff), Covers s a.flat →
        ∀ b, SweepLift s d b →
          ∀ y' (P : Movie K x y'), SeamMovie σ a d b P →
            ∃ G : Movie K y' y, StationaryAtSeam σ q (d.val/3) G ∧
              classOf F = classOf (splice G P) := by
  obtain ⟨J, hm, r, hr, a, h⟩ := normalize F hx hy
  refine ⟨a, ?_⟩
  filter_upwards [nearZero_lt hr] with d hd s hs b hb y' P hP
  obtain ⟨G, hG, e⟩ := (h s hs).split hd hb hP
  exact ⟨G, hG, (classOf_respectsRelations.motion (a := F) (b := J) hm).trans
      ((eval_splice_id S J).trans e)⟩

end

end OAI.Geometry.Skein.SeamNormalization
