import OAI.Geometry.Skein.FramedFamily.TubularCoordinates

/-!
Smooth choices of width thicken isotopic embeddings while controlling injectivity along their common
core.
-/

/-! ## Isotopies of open placements -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff

variable {k m n : ℕ}

/-- Smooth isotopy. -/
def IsotopicEmbedding {A B : Manifold.Collars.OrientedManifold n}
    (i j : Manifold.Collars.OrientedEmbedding A B) :
    Prop :=
  ∃ f : ℝ → Manifold.Collars.OrientedEmbedding A B, f 0 = i ∧ f 1 = j ∧
    (R.prod A.toOpenManifold).atlas.SmoothMap B.atlas (fun z => (f z.1).f z.2)

lemma smoothAt_real {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) {x} : SmoothAt R R f x :=
  smoothAt_of_global h.contMDiff _

lemma smoothAt_embedding {A B : Manifold.Collars.OrientedManifold n}
    (p : Manifold.Collars.OrientedEmbedding A B) {x} :
    SmoothAt A.toOpenManifold B.toOpenManifold p.f x := LocalDiffeoAt.smoothAt
      (p.preservesOrientation.regular x)

namespace IsotopicEmbedding
variable {A B C : Manifold.Collars.OrientedManifold n}
  {i j l : Manifold.Collars.OrientedEmbedding A B}

lemma refl (i : Manifold.Collars.OrientedEmbedding A B) : IsotopicEmbedding i i :=
  ⟨fun _ => i, rfl, rfl, fun _ => (smoothAt_snd.comp_smoothMap (smoothAt_embedding i)).atPoint⟩

lemma symm (p : IsotopicEmbedding i j) : IsotopicEmbedding j i := by
  obtain ⟨f, a, b, h⟩ := p
  exact ⟨fun t => f (1-t), by simp only [sub_zero,b], by simp only [sub_self,a],
    fun _ => (((smoothAt_fst.comp_smoothMap (smoothAt_real (f := fun x => 1-x) (contDiff_const.sub contDiff_id))).pair smoothAt_snd).comp_smoothMap
      (smoothAt_of_global h _)).atPoint⟩

lemma trans (p : IsotopicEmbedding i j) (q : IsotopicEmbedding j l) : IsotopicEmbedding i l := by
  obtain ⟨f, a, b, h⟩ := p
  obtain ⟨g, c, d, k⟩ := q
  let r (x : ℝ) := Real.smoothTransition (3*x)
  let s (x : ℝ) := Real.smoothTransition (3*x-2)
  have hr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (by fun_prop)
  let z (x : ℝ) := if x ≤ 1/2 then f (r x) else g (s x)
  refine ⟨z, ?_, ?_, fun y => SmoothAt.atPoint ?_⟩
  · rw [show z 0 = _ from ite_eq_left (by norm_num : (0 : ℝ) ≤ 1/2)]
    unfold r; rw [Real.smoothTransition.zero_of_nonpos (by norm_num), a]
  · rw [show z 1 = _ from ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1/2)]
    unfold s; rw [Real.smoothTransition.one_of_one_le (by norm_num), d]
  change ℝ × A.X at y
  by_cases hl : (y.1 : ℝ) < 2/3
  · refine (((smoothAt_fst.comp_smoothMap (smoothAt_real hr)).pair smoothAt_snd).comp_smoothMap
      (smoothAt_of_global h _)).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hl)] with x hx
    change ℝ × A.X at x
    change (x.1 : ℝ) < 2/3 at hx
    change (f (r x.1)).f x.2 = (z x.1).f x.2
    unfold z
    split
    · rfl
    · unfold r s; rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), b,c]
  · refine (((smoothAt_fst.comp_smoothMap (smoothAt_real hs)).pair smoothAt_snd).comp_smoothMap
      (smoothAt_of_global k _)).congr ?_
    have : 1/2 < (y.1 : ℝ) := by linarith
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds this)] with x hx
    change ℝ × A.X at x
    change (g (s x.1)).f x.2 = (z x.1).f x.2
    unfold z; rw [ite_eq_right (not_le.mpr hx)]

lemma compose (p : IsotopicEmbedding i j) {u v : Manifold.Collars.OrientedEmbedding B C}
    (q : IsotopicEmbedding u v) :
    IsotopicEmbedding (i.comp u) (j.comp v) := by
  obtain ⟨f, a, b, h⟩ := p
  obtain ⟨g, c, d, k⟩ := q
  exact ⟨fun t => (f t).comp (g t), by simp only [a,c], by simp only [b,d],
    fun _ => ((smoothAt_fst.pair (smoothAt_of_global h _)).comp_smoothMap (smoothAt_of_global k _)).atPoint⟩

end IsotopicEmbedding

lemma exists_smoothWidth (A : Manifold.Collars.OrientedManifold n) (s : Set (A.X × ℝ))
    (hs : ∀ x, s ∈ 𝓝 (x, (0 : ℝ))) :
    ∃ f, (∀ x, SmoothAt A.toOpenManifold R f x) ∧ (∀ x, f x ∈ Ioc (0 : ℝ) 1) ∧
      ∀ x {t : ℝ}, |t| < f x → (x,t) ∈ s := by
  let C x : Set ℝ := {e | e ∈ Ioc 0 1 ∧ ∀ t, |t| < e → (x,t) ∈ s}
  have hc x : Convex ℝ (C x) := by
    apply OrdConnected.convex
    exact ⟨fun _ a _ b _ m => ⟨⟨a.1.1.trans_le m.1, m.2.trans b.1.2⟩,
          fun t h => b.2 t (h.trans_le m.2)⟩⟩
  obtain ⟨f, h, k⟩ := convex_constraints A.toOpenManifold
    (show Module.finrank ℝ ℝ = 1 by simp) isClosed_univ C (fun x _ => hc x) (by
      intro x _
      obtain ⟨u, hu, v, hv, k⟩ := mem_nhds_prod_iff.mp (hs x)
      obtain ⟨e, a, b⟩ := Metric.mem_nhds_iff.mp hv
      refine ⟨_, (smoothAt_const (min e 1 : ℝ)).smoothGermWithin, ?_⟩
      rw [nhdsWithin_univ]
      filter_upwards [hu] with y hy
      refine ⟨⟨lt_min a one_pos, min_le_right ..⟩, fun t ht =>
        k ⟨hy, b ?_⟩⟩
      simpa [Metric.mem_ball] using ht.trans_le (min_le_left ..))
  exact ⟨f, h, fun x => (k x trivial).1, fun x t => (k x trivial).2 t⟩

private abbrev Field (A : Manifold.Collars.OrientedManifold n) :
    Manifold.Collars.OrientedManifold (n+1) :=
  { toOpenManifold := A.toOpenManifold.prod R
    orientation := Manifold.Orientation.rightFirst A.orientation
      Manifold.Orientation.realOrientation
    hausdorff := inferInstanceAs (T2Space (A.X × ℝ))
    secondCountable := inferInstanceAs (SecondCountableTopology (A.X × ℝ)) }

variable {A : Manifold.Collars.OrientedManifold n} {B : Manifold.Collars.OrientedManifold (n+1)}

private abbrev band (A : Manifold.Collars.OrientedManifold n) : Set (A.X × ℝ) := {x | |x.2| < 1}

open Classical in
private def bandOrZero (x : ℝ) : Band := if h : |x| < 1 then ⟨x,abs_lt.mp h⟩ else 0

private def extendBand (e : Manifold.Collars.OrientedEmbedding A.cylinder.inside B) (x : A.X × ℝ) :=
  e.f (x.1, bandOrZero x.2)

private lemma bandOrZero_val (x : Band) : bandOrZero x.val = x := dite_eq_left (abs_lt.mpr x.prop)

private lemma pos_extendBand (e : Manifold.Collars.OrientedEmbedding A.cylinder.inside B) {x}
    (hx : x ∈ band A) :
    Manifold.Orientation.PreservesOrientationAt (Field A).orientation B.orientation
      (extendBand e) x := by
  refine Manifold.Orientation.PreservesOrientationAt.comp (A := (Field A).toOpenManifold)
    (B := A.cylinder.inside.toOpenManifold) (f := Prod.map id bandOrZero) ?_
    (e.preservesOrientation.pointwise _)
  rw [show A.cylinder.inside.orientation = Manifold.Orientation.rightFirst A.orientation
      Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
  refine ((Manifold.Orientation.PreservesOrientation.identity _).pointwise x.1).prod ?_
  refine (Manifold.Orientation.positive_band_val.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ ?_)
  have u : IsOpen {z : ℝ | |z| < 1} := isOpen_lt continuous_abs continuous_const
  filter_upwards [u.mem_nhds hx] with z hz
  exact (congrArg Subtype.val (bandOrZero_val (⟨z, abs_lt.mp hz⟩ : Band))).symm

private lemma inj_extendBand (e : Manifold.Collars.OrientedEmbedding A.cylinder.inside B) :
    InjOn (extendBand e) (band A) := by
  intro x hx y hy h
  have := e.inj h
  change (x.1, bandOrZero x.2) = (y.1, bandOrZero y.2) at this
  rw [bandOrZero,bandOrZero,dite_eq_left (show |x.2| < 1 from hx),dite_eq_left (show |y.2| < 1 from hy)] at this
  exact Prod.ext (Prod.mk.inj this).1 (congrArg (fun z => z.2.val) this)

private structure Width (A : Manifold.Collars.OrientedManifold n) where
  f : A.X → ℝ
  smooth : ∀ x, SmoothAt A.toOpenManifold R f x
  mem : ∀ x, f x ∈ Ioc (0 : ℝ) 1

private def Width.strip (w : Width A) : Set (A.X × ℝ) :=
  {p | |p.2| < w.f p.1}

private def Width.small (w : Width A) :
    Manifold.Collars.OrientedEmbedding A.cylinder.inside (Field A) where
  f p := (p.1, w.f p.1 * p.2.val)
  inj := by
    rintro ⟨x, r⟩ ⟨y, s⟩ e
    obtain ⟨rfl, h⟩ := Prod.mk.inj e
    exact congrArg _ (Subtype.ext (mul_left_cancel₀ (w.mem _).1.ne' h))
  preservesOrientation := by
    rw [show A.cylinder.inside.orientation = Manifold.Orientation.rightFirst A.orientation
        Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
    refine Manifold.Orientation.positive_of fun ⟨x, r⟩ => Manifold.Orientation.positiveAt_skew_right
      ((smoothAt_fst.comp_smoothMap (w.smooth _)).mul (smoothAt_snd.comp_smoothMap
        (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _))))
      ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _) ?_
    exact (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
      (contDiff_const.mul contDiff_id) (fun _ => by simpa using (w.mem x).1))).pointwise _

private lemma Width.small_mem (w : Width A) (p) : w.small.f p ∈ w.strip := by
  change |w.f p.1 * _| < w.f p.1
  rw [abs_mul, abs_of_pos (w.mem p.1).1]
  exact mul_lt_of_lt_one_right (w.mem _).1 (abs_lt.mpr p.2.prop)

private def follow (w : Width A) (g : A.X × ℝ → B.X)
    (hg : ∀ p ∈ w.strip, Manifold.Orientation.PreservesOrientationAt (Field A).orientation
        B.orientation g p)
    (inj : InjOn g w.strip) : Manifold.Collars.OrientedEmbedding A.cylinder.inside B where
  f := g ∘ w.small.f
  preservesOrientation := Manifold.Orientation.positive_of fun p =>
    (w.small.preservesOrientation.pointwise p).comp (hg _ (w.small_mem p))
  inj := fun {x y} h => w.small.inj (inj (w.small_mem x) (w.small_mem y) h)

private lemma Width.sub (w : Width A) : w.strip ⊆ band A :=
  fun x h => lt_of_lt_of_le h (w.mem x.1).2

private def Width.tight (w : Width A) (e : Manifold.Collars.OrientedEmbedding A.cylinder.inside
      B) :=
  follow w (extendBand e) (fun _ h => pos_extendBand e (w.sub h)) ((inj_extendBand e).mono w.sub)

open Real (smoothTransition) in
private lemma Width.tightens (w : Width A) (e : Manifold.Collars.OrientedEmbedding A.cylinder.inside
      B) :
    IsotopicEmbedding e (w.tight e) := by
  let b (t : ℝ) : Width A := {
    f := fun x => 1 + smoothTransition t * (w.f x - 1)
    smooth := fun x => (smoothAt_const _).add ((smoothAt_const _).mul ((w.smooth x).sub (smoothAt_const _)))
    mem := fun x => by
      have ⟨a, c⟩ := w.mem x
      constructor
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (Real.smoothTransition.le_one t)) (sub_nonpos.mpr c)]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos
          (Real.smoothTransition.nonneg t) (sub_nonpos.mpr c)] }
  refine ⟨fun t => (b t).tight e, ?_, ?_, ?_⟩
  · refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p => ?_)
    change e.f (p.1, bandOrZero ((1 + smoothTransition 0 * _) * _)) = _
    rw [Real.smoothTransition.zero, zero_mul, add_zero, one_mul, bandOrZero_val]
    rfl
  · refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p => ?_)
    change e.f (p.1, bandOrZero ((1 + smoothTransition 1 * _) * _)) = _
    rw [Real.smoothTransition.one, one_mul, add_sub_cancel]
    rfl
  · intro p
    have s : SmoothAt (R.prod A.cylinder.inside.toOpenManifold) (Field A).toOpenManifold
        (fun z => (b z.1).small.f z.2) p :=
      smoothAt_snd.fst.pair (((smoothAt_const _).add
        ((smoothAt_fst.comp_smoothMap (smoothAt_real Real.smoothTransition.contDiff)).mul
          ((smoothAt_snd.fst.comp_smoothMap (w.smooth _)).sub (smoothAt_const _)))).mul
        (smoothAt_snd.snd.comp_smoothMap (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _))))
    exact (s.comp_smoothMap (LocalDiffeoAt.smoothAt (pos_extendBand e
            ((b _).sub ((b _).small_mem _))).regular)).atPoint

/-! ## Changing the depth extension -/

private lemma speed_depth {M : OpenManifold m} {x : M.X} (a : ℝ) :
    speed R (fun z => a * z.2) x = a := by
  have h : SmoothAt (M.prod R) R Prod.snd (x, 0) := smoothAt_snd
  have e : speed R (Prod.snd : M.X × ℝ → ℝ) x = (1 : ℝ) := by
    unfold speed
    erw [show (fun t : ℝ => (x, t).2) = id from rfl, d_id]
    rfl
  exact (speed_scale h (fun _ => a)).trans (by erw [e]; exact mul_one a)

private lemma speed_retime {M : OpenManifold m} {N : OpenManifold n} {x : M.X}
    {f : M.X × ℝ → N.X} (a : ℝ) (hf : SmoothAt (M.prod R) N f (x, 0)) :
    speed N (fun z => f (z.1, a*z.2)) x = a • speed N f x := by
  have g : SmoothAt (M.prod R) R (fun z : M.X × ℝ => a*z.2) (x, 0) :=
    (smoothAt_const _).mul smoothAt_snd
  have := (smoothAt_fst.pair g).speed_comp
    (g := f) (C := N) (by simpa using hf)
  erw [smoothAt_fst.speed_pair g, speed_depth, speed_zero id, mul_zero] at this
  refine this.trans ?_
  rw [hf.speed_eq, ← map_smul]
  exact congrArg _ (Prod.ext (smul_zero a).symm (mul_one a).symm)

private def normalRescale (A : Manifold.Collars.OrientedManifold n) (f : A.X × ℝ → A.X × ℝ) (s : ℝ)
    (p : A.X × ℝ) :=
  let q := f (p.1, s*p.2)
  (q.1, q.2 + (1-s)*p.2)

local notation "D" => Manifold.Collars.OrientedManifold.toOpenManifold (Field A)
local notation "o" => Manifold.Collars.OrientedManifold.orientation (Field A)

private lemma normalRescale_axis {f : A.X × ℝ → A.X × ℝ} (h : ∀ x, f (x, 0) = (x, 0))
    (s : ℝ) (x) : normalRescale A f s (x, 0) = (x, 0) := by
  simp [normalRescale, h]

private lemma normalRescale_sm {f : A.X × ℝ → A.X × ℝ} {x} (s : ℝ)
    (hf : SmoothAt D D f (x, 0)) :
    SmoothAt (R.prod D) D (uncurry (normalRescale A f)) (s, x, 0) := by
  have p : SmoothAt (R.prod D) D (fun z : ℝ × A.X × ℝ => f (z.2.1, z.1*z.2.2)) (s, x, 0) :=
    (smoothAt_snd.fst.pair (smoothAt_fst.mul smoothAt_snd.snd)).comp_smoothMap (by simpa using hf)
  exact p.fst.pair (p.snd.add (((smoothAt_const _).sub smoothAt_fst).mul smoothAt_snd.snd))

private lemma normalRescale_pos {f : A.X × ℝ → A.X × ℝ} {x s}
    (h : ∀ x, f (x, 0) = (x, 0))
    (hf : Manifold.Orientation.PreservesOrientationAt o o f (x, 0)) (hs : s ∈ Icc (0 : ℝ) 1) :
    Manifold.Orientation.PreservesOrientationAt o o (normalRescale A f s) (x, 0) := by
  have k : SmoothAt D D f (x, 0) := LocalDiffeoAt.smoothAt hf.regular
  let core (x : A.X) := (x, (0 : ℝ))
  have a : SmoothThickening A.toOpenManifold D core id x := ⟨smoothAt_id, .rfl⟩
  have b : SmoothThickening A.toOpenManifold D core f x := ⟨k, .of_forall h⟩
  have c : SmoothThickening A.toOpenManifold D core (normalRescale A f s) x :=
    ⟨(normalRescale_sm s k).slice, .of_forall (normalRescale_axis h s)⟩
  refine c.positive_iff.mpr ?_
  suffices speed D (normalRescale A f s) x =
      s • speed D f x + (1-s) • speed D id x by
    rw [this]
    exact orientedIso_augment_convex (D).atlas.dim
      (b.positive_iff.mp hf)
      (a.positive_iff.mp ((Manifold.Orientation.PreservesOrientation.identity o).pointwise _))
      hs.1 (sub_nonneg.mpr hs.2) (by ring)
  have p : SmoothAt D D (fun z : A.X × ℝ => f (z.1, s*z.2)) (x, 0) :=
    (smoothAt_fst.pair ((smoothAt_const _).mul smoothAt_snd)).comp_smoothMap (by simpa using k)
  have q : SmoothAt D R (fun z : A.X × ℝ => (1-s)*z.2) (x, 0) :=
    (smoothAt_const _).mul smoothAt_snd

  have i : speed D id x = (0, (1 : ℝ)) := by
    rw [smoothAt_id.speed_eq, d_id]; rfl
  rw [i, ← speed_retime s k]
  conv_rhs =>
    lhs
    erw [p.fst.speed_pair p.snd]
  refine (p.fst.speed_pair (p.snd.add q)).trans ?_
  erw [p.snd.speed_add q, speed_depth]
  refine Prod.ext (show _ = _ + (1-s) • (0 :
        ModelSpace A.toOpenManifold) from by rw [smul_zero, add_zero])
    (show _ = _ + (1-s) * (1 : ℝ) from by rw [mul_one])

open TopologicalSpace

/-- A map locally injective near specified fixed points is injective on a neighborhood of their
union. -/
lemma fixed_injective {X : Type} [TopologicalSpace X] [MetrizableSpace X] {s : Set X}
    {f : X → X} (hf : ∀ x ∈ s, f x = x) (hc : ∀ x ∈ s, ContinuousAt f x)
    (hi : ∀ x ∈ s, ∃ t ∈ 𝓝 x, InjOn f t) :
    ∃ u, InjOn f u ∧ ∀ x ∈ s, u ∈ 𝓝 x := by
  let := metrizableSpaceMetric X
  let d x := dist x (f x)
  let u := {x | ∀ y, dist x y ≤ 2 * d x → f x = f y → x = y}
  refine ⟨u, ?_, ?_⟩
  · intro x hx y hy e
    wlog h : d y ≤ d x generalizing x y
    · exact (this hy hx e.symm (le_of_not_ge h)).symm
    refine hx y ?_ e
    exact (dist_triangle x (f x) y).trans (by
      rw [dist_comm (f x), e, two_mul]
      unfold d at h ⊢; rw [e] at *
      exact add_le_add le_rfl h)
  intro x hx
  obtain ⟨t, ht, it⟩ := hi x hx
  obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp ht
  have k : ContinuousAt (fun z => dist x z + 2*d z) x :=
    (continuousAt_const.dist continuousAt_id).add
      (continuousAt_const.mul (continuousAt_id.dist (hc x hx)))

  filter_upwards [ht, k.eventually (gt_mem_nhds
    (show dist x x + 2*d x < ε by simpa [d,hf x hx]))] with z hz near
  intro y hy e
  refine it hz (sub ?_) e
  rw [Metric.mem_ball, dist_comm]
  exact (dist_triangle x z y).trans_lt (((add_le_add le_rfl hy).trans_lt near))

private lemma narrow {f : A.X × ℝ → A.X × ℝ}
    (h : ∀ x, f (x, 0) = (x, 0))
    (hf : ∀ x, Manifold.Orientation.PreservesOrientationAt o o f (x, 0)) {U : Set (A.X × ℝ)}
    (hU : ∀ x, U ∈ 𝓝 (x, 0)) :
    ∃ w : Width A, w.strip ⊆ U ∧
      ∀ s ∈ Icc (0 : ℝ) 1, InjOn (normalRescale A f s) w.strip ∧
        MapsTo (normalRescale A f s) w.strip (band A) ∧
        ∀ p ∈ w.strip, Manifold.Orientation.PreservesOrientationAt o o (normalRescale A f s) p ∧
          SmoothAt (R.prod D) D (uncurry (normalRescale A f)) (s, p) := by
  let F := uncurry (normalRescale A f)
  let t := Icc (0:ℝ) 1 ×ˢ {p : A.X × ℝ | p.2 = 0}
  have local_pos :
      ∀ p ∈ t, Manifold.Orientation.PreservesOrientationAt
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation o)
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation o) («over» F) p := by
    rintro ⟨s, x, z⟩ ⟨hs, hz : z = 0⟩
    subst z
    exact (Manifold.Orientation.positiveAt_over_iff (normalRescale_sm s
          (LocalDiffeoAt.smoothAt (hf x).regular))).mpr
      (normalRescale_pos h (hf x) hs)
  have := locallyCompact A.toOpenManifold
  obtain ⟨V, inj, nh⟩ := fixed_injective (s := t) (f := «over» F)
    (by
      rintro ⟨s, x, z⟩ ⟨-, hz : z = 0⟩
      subst z
      exact Prod.ext rfl (normalRescale_axis h s x))
    (fun p hp => LocalDiffeoAt.continuous (local_pos p hp).regular)
    (fun p hp => LocalDiffeoAt.inj (local_pos p hp).regular)

  let K := {p | p ∈ V ∧ F p ∈ band A ∧
      Manifold.Orientation.PreservesOrientationAt o o (normalRescale A f p.1) p.2 ∧ SmoothAt (R.prod D) D F p}
  have axis (x : A.X) (s) (hs : s ∈ Icc (0 : ℝ) 1) : (s, x, 0) ∈ interior K := by
    rw [mem_interior_iff_mem_nhds]
    have sm : SmoothAt (R.prod D) D F (s, x, 0) :=
      normalRescale_sm s (LocalDiffeoAt.smoothAt (hf x).regular)
    have b : IsOpen (band A) := isOpen_lt continuous_snd.abs continuous_const
    refine inter_mem (nh _ ⟨hs, rfl⟩) (inter_mem (sm.continuous (b.mem_nhds ?_))
      (inter_mem (sm.near_positive (normalRescale_pos h (hf x) hs)) sm.near))
    change normalRescale A f s (x, 0) ∈ band A
    rw [normalRescale_axis h]; exact by norm_num [band]
  obtain ⟨g,hg,a,b⟩ := exists_smoothWidth A (U ∩ {p | ∀ s ∈ Icc (0:ℝ) 1, (s,p) ∈ K}) (by
    intro x
    obtain ⟨_, _, _, ov, nu, nv, j⟩ := generalized_tube_lemma isCompact_Icc
      (isCompact_singleton (x := (x, (0 : ℝ)))) (isOpen_interior (s := K)) (by
        rintro ⟨s, p⟩ ⟨hs, hp⟩
        obtain rfl := mem_singleton_iff.mp hp
        exact axis x s hs)
    exact inter_mem (hU x) (mem_of_superset (ov.mem_nhds (nv rfl))
      (fun p hp s hs => interior_subset (j ⟨nu hs, hp⟩))))

  refine ⟨⟨g, hg, a⟩, fun _ hp => (b _ hp).1, fun s hs =>
    ⟨?_, fun p hp => ((b _ hp).2 s hs).2.1, fun p hp => ((b _ hp).2 s hs).2.2⟩⟩
  exact fun _ hp _ hq e => (Prod.mk.inj
    (inj ((b _ hp).2 s hs).1 ((b _ hq).2 s hs).1 (Prod.ext rfl e))).2

private lemma lift_axis (i j : Manifold.Collars.OrientedEmbedding A.cylinder.inside B)
    (axis : ∀ x : A.X, i.f (x, (0 : Band)) = j.f (x, (0 : Band))) :
    ∃ f : A.X × ℝ → A.X × ℝ, (∀ x, f (x, 0) = (x, 0)) ∧
      (∀ x, Manifold.Orientation.PreservesOrientationAt o o f (x, 0)) ∧
      ∀ x, {p | extendBand i (f p) = extendBand j p} ∈ 𝓝 (x,0) := by
  classical
  let g (p : A.X × ℝ) : A.X × Band :=
    if k : extendBand j p ∈ range i.f then k.choose else (p.1, 0)
  have a (x : A.X) :
      Manifold.Orientation.PreservesOrientationAt o B.orientation (extendBand j) (x, 0) :=
    pos_extendBand j (by norm_num [band])
  have e (x : A.X) : i.f (x, (0 : Band)) = extendBand j (x, 0) :=
    (axis x).trans (by change _ = j.f (x, bandOrZero (0 : Band).val); rw [bandOrZero_val (0 : Band)])
  have near (x : A.X) : extendBand j =ᶠ[𝓝 (x, (0 : ℝ))] i.f ∘ g := by
    filter_upwards [(LocalDiffeoAt.continuous (a x).regular)
      (i.embedding.isOpen_range.mem_nhds ⟨_, e x⟩)] with p hp
    change extendBand j p ∈ range i.f at hp
    unfold g; rw [comp_apply, dite_eq_left hp]
    exact (Exists.choose_spec hp).symm
  refine ⟨Prod.map id Subtype.val ∘ g, ?_, ?_, ?_⟩
  · intro x
    rw [comp_apply, i.inj ((near x).eq_of_nhds.symm.trans (e x).symm)]
    rfl

  · intro x
    have k : Manifold.Orientation.PreservesOrientationAt o A.cylinder.inside.orientation g (x, 0) :=
      (i.preservesOrientation.pointwise _).of_comp_left i.inj ((a x).germ (near x))
    rw [show A.cylinder.inside.orientation = Manifold.Orientation.rightFirst A.orientation
        Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _] at k
    exact k.comp (((Manifold.Orientation.PreservesOrientation.identity _).prod
          Manifold.Orientation.positive_band_val).pointwise _)
  · intro x
    filter_upwards [near x] with p hp
    change i.f (_ , bandOrZero (g p).2.val) = extendBand j p
    rw [bandOrZero_val]
    exact hp.symm

open Real (smoothTransition) in
/-- Through the axis. -/
theorem IsotopicEmbedding.foot (i j : Manifold.Collars.OrientedEmbedding A.cylinder.inside B)
    (axis : ∀ x : A.X, i.f (x, (0 : Band)) = j.f (x, (0 : Band))) :
    IsotopicEmbedding i j := by
  obtain ⟨f, h, p, k⟩ := lift_axis i j axis
  obtain ⟨w, sub, useW⟩ := narrow h p k
  refine (w.tightens i).trans ((?_ : IsotopicEmbedding (w.tight i) (w.tight j)).trans
    (w.tightens j).symm)
  have r t := useW (smoothTransition t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨fun t => follow w (extendBand i ∘ normalRescale A f (smoothTransition t))
    (fun z hz => ((r t).2.2 z hz).1.comp (pos_extendBand i ((r t).2.1 hz)))
    ((inj_extendBand i).comp (r t).1 (r t).2.1), ?_, ?_, ?_⟩
  · refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p => ?_)
    change extendBand i (normalRescale _ _ (smoothTransition 0) _) = extendBand i (w.small.f p)
    simp only [Real.smoothTransition.zero, normalRescale, zero_mul, h,
      sub_zero, one_mul, zero_add]
    rfl
  · refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p => ?_)
    change extendBand i (normalRescale _ _ (smoothTransition 1) _) = extendBand j (w.small.f p)
    simp only [Real.smoothTransition.one, normalRescale, one_mul, sub_self, zero_mul, add_zero]
    exact sub (w.small_mem p)

  · intro z
    exact ((((smoothAt_fst.comp_smoothMap (smoothAt_real Real.smoothTransition.contDiff)).pair
      (smoothAt_snd.comp_smoothMap (smoothAt_embedding w.small))).comp_smoothMap
      (((r z.1).2.2 _ (w.small_mem z.2)).2)).comp_smoothMap
      (LocalDiffeoAt.smoothAt (pos_extendBand i ((r z.1).2.1 (w.small_mem z.2))).regular)).atPoint

private def wide {A C : Manifold.Collars.OrientedManifold n}
    (f : Manifold.Collars.OrientedEmbedding A C) :
    Manifold.Collars.OrientedEmbedding A.cylinder.inside C.cylinder.inside where
  f := Prod.map f.f id
  preservesOrientation := by
    rw [show A.cylinder.inside.orientation = Manifold.Orientation.rightFirst A.orientation
        Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _,
        show C.cylinder.inside.orientation = Manifold.Orientation.rightFirst C.orientation Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
    exact f.preservesOrientation.prod (Manifold.Orientation.PreservesOrientation.identity _)
  inj := f.inj.prodMap injective_id

private lemma IsotopicEmbedding.wide_path {A C : Manifold.Collars.OrientedManifold n}
    {f g : Manifold.Collars.OrientedEmbedding A C} (p : IsotopicEmbedding f g) :
    IsotopicEmbedding (wide f) (wide g) := by
  obtain ⟨e, a, b, h⟩ := p
  exact ⟨wide ∘ e, congrArg wide a, congrArg wide b, fun _ =>
    (((smoothAt_fst.pair smoothAt_snd.fst).comp_smoothMap (smoothAt_of_global h _)).pair smoothAt_snd.snd).atPoint⟩

theorem IsotopicEmbedding.at_foot {A C : Manifold.Collars.OrientedManifold n}
    {f g : Manifold.Collars.OrientedEmbedding A C} (p : IsotopicEmbedding f g)
    (l : Manifold.Collars.OrientedEmbedding C.cylinder.inside B)
      {i j : Manifold.Collars.OrientedEmbedding A.cylinder.inside B}
    (hi : ∀ x : A.X, i.f (x, (0 : Band)) = l.f (f.f x, (0 : Band)))
    (hj : ∀ x : A.X, j.f (x, (0 : Band)) = l.f (g.f x, (0 : Band))) :
    IsotopicEmbedding i j := by
  exact (foot i ((wide f).comp l) hi).trans
    ((p.wide_path.compose (refl l)).trans (foot j _ hj).symm)

end PageFibration

end

end OAI.Geometry.ExoticSphere
