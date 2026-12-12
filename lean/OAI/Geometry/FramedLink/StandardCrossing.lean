import OAI.Geometry.Skein.FramedCurve.Pushforward
import OAI.Geometry.Skein.FramedFamily.IsotopyStability
import OAI.Geometry.Skein.FramedFamily.TubularCoordinates

/-!
An oriented box carries a standard pair of crossing strands. Perturbing the crossing parameter
produces two disjoint smooth strands with exchanged ends.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff

open Manifold.Surface (smoothCircle)

abbrev DiskVec := Skein.Euclidean 2

abbrev NormalEnd := DiskVec →L[ℝ] DiskVec

abbrev boxOrientation :=
  Manifold.Orientation.rightFirst (Manifold.Collars.euclidean 2).orientation
    Manifold.Orientation.realOrientation

abbrev BoxCoord := DiskVec × ℝ

abbrev smoothBox := (Manifold.Collars.euclidean 2).toOpenManifold.prod R

abbrev tubeOrientation :=
  Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation
    (Manifold.Collars.euclidean 2).orientation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M N : Manifold.Collars.OrientedManifold 3}

abbrev PathClass (x y : X) := Path.Homotopic.Quotient x y

abbrev BasedLoopClass (X : Type) [TopologicalSpace X] := Σ x : X, PathClass x x

/-- Same free class via conjugacy. -/
def Conjugate (d e : BasedLoopClass X) : Prop :=
  ∃ p : PathClass d.1 e.1, d.2.trans p = p.trans e.2

def postBasedLoopClass (u : C(X, Y)) (d : BasedLoopClass X) : BasedLoopClass Y := ⟨_, d.2.map u⟩

def sendBasedLoopClass (u : Manifold.Collars.OrientedEmbedding M N) :=
  postBasedLoopClass ⟨u.f, u.embedding.continuous⟩

def circleLoop : Path (spin 0) (spin 0) where
  toFun t := spin t.val
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr fun x => (spin_here x).smoothAt.continuous).comp continuous_subtype_val
  source' := rfl
  target' := by simpa using spin_period 0

def circleLoopBasedLoopClass (f : Circle → X) (cf : Continuous f) : BasedLoopClass X :=
  ⟨_, .mk (circleLoop.map cf)⟩

/-- A knot component matching a frame, with a tube in normal-coordinate order. -/
def FramedComponent (M : Manifold.Collars.OrientedManifold 3) (w : Frame M.toOpenManifold)
    (f : Circle → M.X) :
    Prop :=
  ∃ g : Circle × DiskVec → M.X,
    (∀ t, Tube tubeOrientation M.orientation f g t) ∧
    ∀ t, pullFrame (smoothCircle.prod (Manifold.Collars.euclidean 2).toOpenManifold) g w (t, 0) =
      .snd ℝ _ _

def RepresentsLink (M : Manifold.Collars.OrientedManifold 3) (w : Frame M.toOpenManifold)
    (l : List (BasedLoopClass M.X)) :
    Prop :=
  ∃ f : Fin l.length → Circle → M.X, Injective (uncurry f) ∧
    Skein.TangleCategory.support w = range (uncurry f) ∧
    (∀ i, FramedComponent M w (f i)) ∧
    ∀ i, ∃ h : Continuous (f i), Conjugate (circleLoopBasedLoopClass (f i) h) (l.get i)

def clockwiseQuarterTurn : NormalEnd :=
  zip2.toContinuousLinearMap.comp
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      zip2.symm.toContinuousLinearMap)

def cube (r : ℝ) : Set BoxCoord := {p | ‖p.1‖ < r ∧ |p.2| < r}

structure OrientedBoxIn (M : Manifold.Collars.OrientedManifold 3) (U : Set M.X) (r : ℝ)
    (f : BoxCoord → M.X) :
    Prop where
  one_lt_radius : 1 < r
  pos (p) : p ∈ cube r → Manifold.Orientation.PreservesOrientationAt boxOrientation M.orientation f p
  inj : InjOn f (cube r)
  into : MapsTo f (cube r) U

variable {ι : Type}

structure StrandFrame (r : ℝ) (w : Frame smoothBox)
    (k : ι → ℝ → DiskVec) (a : ι → ℝ → NormalEnd) : Prop where
  through (i x) : |x| < r → ∀ v : BoxCoord,
    w (k i x, x) v = a i x (v.1 - v.2 • deriv (k i) x)
  off (p : BoxCoord) : p ∈ cube r → (∀ i, p.1 ≠ k i p.2) → w p = 0

abbrev FramedStrands (M : Manifold.Collars.OrientedManifold 3) (r : ℝ) (f : BoxCoord → M.X)
    (w : Frame M.toOpenManifold) :=
  StrandFrame (ι := ι) r (pullFrame smoothBox f w)

abbrev StandardStrands (M : Manifold.Collars.OrientedManifold 3) (r : ℝ) (f : BoxCoord → M.X)
    (w : Frame M.toOpenManifold)
    (k : ι → ℝ → DiskVec) :=
  FramedStrands M r f w k (fun _ _ => clockwiseQuarterTurn)

def straightStrand : Unit → ℝ → DiskVec := fun _ _ => 0

structure FramingTwist (a : ℝ → NormalEnd) : Prop where
  smooth : ContDiff ℝ ∞ a
  pos (x) : 0 < (a x).det
  level (x : ℝ) : 1 ≤ |x| → ∀ᶠ y in 𝓝 x, a y = clockwiseQuarterTurn

structure CrossingModel where
  curve : ℝ → ℝ
  bump : ℝ → ℝ
  contour : ContDiff ℝ ∞ curve
  smooth : ContDiff ℝ ∞ bump
  center : curve =ᶠ[𝓝 0] id
  bump_zero : bump 0 = 1
  points (x : ℝ) : x ≠ 0 → 0 < curve x * x
  bound (x) : |curve x| ≤ 1
  width (x) : |bump x| ≤ 1
  rest (x : ℝ) : 1 ≤ |x| → ∀ᶠ y in 𝓝 x, bump y = 0
  δ : ℝ
  live : 0 < δ
  low : δ ≤ 1/4

def CrossingModel.strands (p : CrossingModel) (e : ℝ) : Bool → ℝ → DiskVec
  | false, x => zip2 (- (1/4) * p.curve x, e * p.bump x)
  | true, x => zip2 (1/4 * p.curve x, 0)

structure InvarianceLaws (M : Manifold.Collars.OrientedManifold 3) (U : Set M.X) (p : CrossingModel)
    {Z : Type*} (I : Frame M.toOpenManifold → Z) : Prop where
  motion (a : ℝ → Frame M.toOpenManifold) :
    CompactFamily R M.toOpenManifold seg a → I (a 0) = I (a 1)
  framingTwist {r f w v a} :
    OrientedBoxIn M U r f → CompactFraming M.toOpenManifold w → CompactFraming M.toOpenManifold v →
    EqOn w v (f '' cube 1)ᶜ →
    FramingTwist a →
    StandardStrands M r f w straightStrand →
    FramedStrands M r f v straightStrand (fun _ => a) →
    I w = I v
  cross {r f w v e} :
    OrientedBoxIn M U r f → CompactFraming M.toOpenManifold w → CompactFraming M.toOpenManifold v →
    EqOn w v (f '' cube 1)ᶜ →
    0 < e → e < p.δ →
    StandardStrands M r f w (p.strands e) →
    StandardStrands M r f v (p.strands (-e)) →
    I w = I v

structure Braid (feet : ι → DiskVec) (σ : ι → ι) (k : ι → ℝ → DiskVec) : Prop where
  smooth (i) : ContDiff ℝ ∞ (k i)
  bound (i x) : ‖k i x‖ < 1
  sep (x) : Injective (fun i => k i x)
  left (i x) : x ≤ -1 → ∀ᶠ y in 𝓝 x, k i y = feet i
  right (i x) : 1 ≤ x → ∀ᶠ y in 𝓝 x, k i y = feet (σ i)

/-- A concrete list of cycles of σ. -/
def Cycles (σ : ι → ι) (l : List (List ι)) : Prop :=
  (∀ i, i ∈ l.flatten) ∧ l.flatten.Nodup ∧
  ∀ w ∈ l, match w with
  | [] => False
  | i :: t => List.IsChain (fun a b => σ a = b) (i :: (t ++ [i]))

def productLoop {x : X} (g : ι → PathClass x x) : List ι → PathClass x x
  | [] => .refl x
  | i :: t => (g i).trans (productLoop g t)

structure LinkClassification : Prop where
  realize {M : Manifold.Collars.OrientedManifold 3} (d : BasedLoopClass M.X) : ∃ w, RepresentsLink M w [d]
  invariant {M : Manifold.Collars.OrientedManifold 3} {U : Set M.X} {p : CrossingModel} {Z : Type}
      {I : Frame M.toOpenManifold → Z} {w v l} :
    IsOpen U → Dense U → InvarianceLaws M U p I → RepresentsLink M w l → RepresentsLink M v l → I w = I v
  close {M : Manifold.Collars.OrientedManifold 3} {U : Set M.X} {ι κ : Type}
      [Finite ι] [Finite κ] [Nonempty κ]
      {x : M.X} (g : ι → PathClass x x)
      {feet : ι → DiskVec} {σ : κ → ι → ι} {k : κ → ι → ℝ → DiskVec}
      {l : κ → List (List ι)} :
    IsOpen U → Dense U →
    (∀ c, Braid feet (σ c) (k c)) →
    (∀ c, Cycles (σ c) (l c)) →
    ∃ (r : ℝ) (f : BoxCoord → M.X) (w : κ → Frame M.toOpenManifold),
      OrientedBoxIn M U r f ∧
      (∀ c, StandardStrands M r f (w c) (k c)) ∧
      (∀ c c', EqOn (w c) (w c') (f '' cube 1)ᶜ) ∧
      ∀ c, RepresentsLink M (w c) ((l c).map fun word => ⟨x, productLoop g word⟩)

lemma InvarianceLaws.post {U : Set M.X} {p : CrossingModel} {Z : Type*} {Z' : Type*}
    {I : Frame M.toOpenManifold → Z}
    (h : InvarianceLaws M U p I) (j : Z → Z') : InvarianceLaws M U p (j ∘ I) where
  motion a b := congrArg j (h.motion a b)
  framingTwist a b c d e f g := congrArg j (h.framingTwist a b c d e f g)
  cross a b c d e f g i := congrArg j (h.cross a b c d e f g i)

lemma LinkClassification.constant (t : LinkClassification) {U : Set M.X} {p : CrossingModel}
    {Z : Type*} {I : Frame M.toOpenManifold → Z} {w v l}
    (o : IsOpen U) (d : Dense U) (h : InvarianceLaws M U p I)
    (a : RepresentsLink M w l) (b : RepresentsLink M v l) : I w = I v :=
  Eq.mpr (t.invariant o d (h.post fun z => z = I v) a b) rfl

end

end OAI.Geometry.FramedLink

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

/-! Tests in a dense open suffice for tests in the whole manifold. -/

variable {M : Manifold.Collars.OrientedManifold 3} {w : Frame M.toOpenManifold}

def isotopyPlacement (M : Manifold.Collars.OrientedManifold 3) (p : CompactIsotopy M.toOpenManifold)
    (t : ℝ) :
    Manifold.Collars.OrientedEmbedding M M where
  f := p.f t
  preservesOrientation := Manifold.Orientation.PreservesOrientation.along (P := R) (fun t => p.f t)
    (isPreconnected_univ (α := ℝ))
    (fun _ _ _ => (p.smoothAt _).atPoint)
    (fun t _ => p.localDiffeoAt t)
    (mem_univ (0 : ℝ)) (mem_univ t)
    (p.start.symm ▸ Manifold.Orientation.PreservesOrientation.identity _)
  inj := (p.f t).injective

lemma slide (hw : CompactFraming M.toOpenManifold w) (p : CompactIsotopy M.toOpenManifold) :
    CompactFamily R M.toOpenManifold seg (fun t => pushFrame (isotopyPlacement M p t) w) := by
  constructor
  · rintro ⟨t, y⟩ ht
    obtain ⟨x, rfl⟩ := (p.f t).surjective y
    apply ((p.smoothAt (t, x)).fiber (p.localDiffeoAt t x) ht).regularFamily_of_pullback
    apply (hw.frameRegularity x).family.congr
    exact .of_forall fun z => (congrFun (PushesFrame.canonical (isotopyPlacement M p z.1) w).back'
        z.2).symm
  · exact ⟨_, (compact_seg.prod hw.compact).image
      (continuous_iff_continuousAt.mpr (fun z => (p.smoothAt z).continuous)), fun t ht => by
        rw [(PushesFrame.canonical ..).supp_eq]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩⟩

variable {U : Set M.X} {P : CrossingModel} {Z : Type*} {I : Frame M.toOpenManifold → Z}

lemma InvarianceLaws.ambient_isotopy_invariant (t : InvarianceLaws M U P I)
    (p : CompactIsotopy M.toOpenManifold) (hw : CompactFraming M.toOpenManifold w) :
    I w = I (pushFrame (isotopyPlacement M p 1) w) := by
  have e := (PushesFrame.canonical (isotopyPlacement M p 0) w).back'
  rw [show (isotopyPlacement M p 0).f = id from p.start, pullFrame_id] at e
  exact (congrArg I e.symm).trans (t.motion _ (slide hw p))

open Metric

lemma cube_ball (r) : cube r = ball 0 r := by
  ext; simp [cube, Prod.norm_def]

lemma cube_mono {r s} (e : r ≤ s) : cube r ⊆ cube s :=
  fun _ h => ⟨lt_of_lt_of_le h.1 e, lt_of_lt_of_le h.2 e⟩

lemma cube_open (r) : IsOpen (cube r) := cube_ball r ▸ isOpen_ball

lemma exists_compressing_isotopy {a r : ℝ} (gap : a < r) {k : BoxCoord} (hk : k ∈ cube a)
    {d : Set BoxCoord} (hd : d ∈ 𝓝 k) :
    ∃ p : CompactIsotopy smoothBox, p.Within (cube r) ∧
      MapsTo (p.f 1) (cube a) d := by
  obtain ⟨b, ab, br⟩ := exists_between gap
  have : T2Space smoothBox.X := inferInstanceAs (T2Space BoxCoord)
  have : SecondCountableTopology smoothBox.X := inferInstanceAs (SecondCountableTopology BoxCoord)
  rw [cube_ball] at hk
  obtain ⟨φ, hφ, _, off, axis⟩ := bump smoothBox
    (isOpen_ball (x := (0 : BoxCoord)) (ε := b)).isClosed_compl
    (isClosed_closedBall (x := (0 : BoxCoord)) (ε := a))
    (disjoint_left.mpr fun _ hx hy => hx (lt_of_le_of_lt hy ab))
  let q := fun z : ℝ × BoxCoord => 1 - z.1 * φ z.2
  let f := fun z : ℝ × BoxCoord => k + q z • (z.2 - k)
  have s (z) : SmoothAt ((vec ℝ).prod smoothBox) smoothBox f z := by
    have t : SmoothAt ((vec ℝ).prod smoothBox) R q z :=
      (smoothAt_const _).sub (smoothAt_fst.smul (smoothAt_snd.comp_smoothMap (hφ _)))
    exact ((smoothAt_const _).add (t.smul (smoothAt_snd.fst.sub (smoothAt_const _)))).pair
      ((smoothAt_const _).add (t.smul (smoothAt_snd.snd.sub (smoothAt_const _))))
  have ev := stable_compactIsotopy (A := smoothBox) (p := (0 : ℝ)) (f := f)
    (isCompact_closedBall (0 : BoxCoord) b) (fun z => (s z).atPoint)
    (by funext x; simp [f, q]) (.of_forall fun t (x : BoxCoord) hx => by
      have ez : φ x = 0 := subset_of_mem_nhdsSet off
        (show x ∉ ball (0 : BoxCoord) b from fun h => hx (ball_subset_closedBall (x := (0 : BoxCoord)) h))
      simp [f, q, ez])
  obtain ⟨t, ⟨tp, ts⟩, u, uw, ue⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))
      (ev.filter_mono nhdsWithin_le_nhds)).exists
  have uw' : u.Within (cube r) :=
    uw.mono (by rw [cube_ball]; exact closedBall_subset_ball br)
  have series (n : ℕ) : ∃ p : CompactIsotopy smoothBox, p.Within (cube r) ∧
      @EqOn BoxCoord BoxCoord (p.f 1) (fun x : BoxCoord => k + (1-t)^n • (x-k)) (ball 0 a) := by
    induction n with
    | zero =>
      refine ⟨_, CompactIsotopy.within_refl, fun x _ => ?_⟩
      change x = _; simp
    | succ n ih =>
      obtain ⟨p, w, e⟩ := ih
      refine ⟨_, uw'.trans w, fun x hx => ?_⟩
      change p.f 1 (u.f 1 x) = _
      have ez : φ x = 1 :=
        subset_of_mem_nhdsSet axis (ball_subset_closedBall (x := (0 : BoxCoord)) hx)
      rw [ue]
      change p.f 1 (k + (1 - t * φ x) • (x-k)) = _
      rw [ez, mul_one, e ((convex_ball _ _).add_smul_sub_mem hk hx
        (show 1-t ∈ Icc 0 1 from by constructor <;> linarith))]
      simp [pow_succ, mul_smul]
  have small : ∀ᶠ z : ℝ in 𝓝 0, ∀ x ∈ closedBall (0 : BoxCoord) a, k + z • (x-k) ∈ d := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro x _
    have c : ContinuousAt (fun z : ℝ × BoxCoord => k + z.1 • (z.2-k)) (0,x) := by fun_prop
    exact c (by simpa using hd)
  have zero : Tendsto (fun n : ℕ => (1-t)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := (zero.eventually small).exists
  obtain ⟨p, w, e⟩ := series n
  rw [cube_ball a]
  exact ⟨_, w, fun x hx => (e hx).symm ▸ hn x (ball_subset_closedBall (x := (0 : BoxCoord)) hx)⟩

lemma lift_through {f : BoxCoord → M.X} {r : ℝ}
    (o : IsOpen U) (d : Dense U) (s : OrientedBoxIn M univ r f)
    {a : ℝ} (large : 1 < a) (gap : a < r) :
    ∃ p : CompactIsotopy M.toOpenManifold, OrientedBoxIn M U a ((p.f 1) ∘ f) := by
  have im : IsOpen (f '' cube a) :=
    LocalDiffeoAt.isOpen_image (cube a) (cube_open a)
      (fun _ hx => (s.pos _ (cube_mono gap.le hx)).regular)
  have ne : (f '' cube a).Nonempty :=
    ⟨_, mem_image_of_mem f (show (0 : BoxCoord) ∈ cube a from
      cube_ball a ▸ mem_ball_self (by linarith))⟩
  obtain ⟨_, ⟨k, hk, rfl⟩, hu⟩ := d.inter_open_nonempty _ im ne
  have loc : ∀ x ∈ cube r, LocalDiffeoAt smoothBox M.toOpenManifold f x :=
    fun x hx => (s.pos x hx).regular
  obtain ⟨_, w, m⟩ := exists_compressing_isotopy gap hk
    ((loc _ (cube_mono gap.le hk)).continuous (o.mem_nhds hu))
  obtain ⟨p, _, e⟩ := w.through (cube_open r) Subset.rfl loc s.inj
  refine ⟨p, large, fun x hx => (s.pos x (cube_mono gap.le hx)).comp
    ((isotopyPlacement M p 1).preservesOrientation.pointwise _),
    (p.f 1).injective.injOn.comp (s.inj.mono (cube_mono gap.le)) (mapsTo_univ ..),
    fun x hx => ?_⟩
  rw [comp_apply, e _ x (cube_mono gap.le hx)]
  exact m hx

lemma CrossingModel.stays (p : CrossingModel) {e : ℝ} (he : |e| ≤ 1/4) (i x) :
    ‖p.strands e i x‖ < 1 := by
  have h (a b : ℝ) (ha : |a| ≤ 1/4) (hb : |b| ≤ 1/4) :
      ‖zip2 (a, b)‖ < 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' zero_lt_one]
    change ‖a‖^2 + ‖b‖^2 < (1 : ℝ)^2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg a, abs_nonneg b]
  cases i
  · apply h
    · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)]
      linarith [p.bound x]
    · rw [abs_mul]
      nlinarith [p.width x, abs_nonneg e, abs_nonneg (p.bump x)]
  · apply h
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)]
      linarith [p.bound x]
    · norm_num

variable {N : Manifold.Collars.OrientedManifold 3}

lemma carry_eqOn (j : Manifold.Collars.OrientedEmbedding M N) {v : Frame M.toOpenManifold}
    {s : Set BoxCoord} {f}
    (e : EqOn w v (f '' s)ᶜ) :
    EqOn (pushFrame j w) (pushFrame j v) ((j.f ∘ f) '' s)ᶜ := by
  intro y hy
  by_cases h : y ∈ range j.f
  · obtain ⟨x, rfl⟩ := h
    apply (placeHere j x).cancel.mp
    rw [(PushesFrame.canonical ..).back', (PushesFrame.canonical ..).back']
    apply e
    rintro ⟨z, hz, rfl⟩
    exact hy ⟨z, hz, rfl⟩
  rw [(PushesFrame.canonical ..).off _ h, (PushesFrame.canonical ..).off _ h]

lemma carry_framedStrands (j : Manifold.Collars.OrientedEmbedding M N) {r a : ℝ} {f}
    (s : OrientedBoxIn M U r f) (gap : a ≤ r) {ι : Type}
    {k : ι → ℝ → DiskVec} (bound : ∀ i x, ‖k i x‖ < 1)
    {z} (c : FramedStrands M r f w k z) :
    FramedStrands N a (j.f ∘ f) (pushFrame j w) k z := by
  have e (y) (hy : y ∈ cube r) :
      pullFrame smoothBox (j.f ∘ f) (pushFrame j w) y = pullFrame smoothBox f w y := by
    have h : LocalDiffeoAt smoothBox M.toOpenManifold f y := (s.pos y hy).regular
    rw [← h.smoothAt.pullFrame_comp (placeHere j _).smoothAt, (PushesFrame.canonical ..).back']
  constructor
  · intro i x hx v
    rw [e (k i x, x) ⟨(bound i x).trans s.one_lt_radius, hx.trans_le gap⟩]
    exact c.through i x (hx.trans_le gap) v
  · intro y hy
    rw [e _ (cube_mono gap hy)]
    exact c.off y (cube_mono gap hy)

lemma InvarianceLaws.extend_of_open_dense (t : InvarianceLaws M U P I) (o : IsOpen U)
    (d : Dense U) :
    InvarianceLaws M univ P I where
  motion := t.motion
  framingTwist s h k e z c b := by
    have zr : ∀ i x, ‖straightStrand i x‖ < 1 := by simp [straightStrand]
    obtain ⟨_, a, g⟩ := exists_between s.one_lt_radius
    obtain ⟨p, r⟩ := lift_through o d s a g
    rw [t.ambient_isotopy_invariant p h, t.ambient_isotopy_invariant p k]
    exact t.framingTwist r (h.pushesFrame _) (k.pushesFrame _) (carry_eqOn _ e) z
      (carry_framedStrands _ s g.le zr c) (carry_framedStrands _ s g.le zr b)
  cross s h k e tp tb c b := by
    obtain ⟨_, a, g⟩ := exists_between s.one_lt_radius
    obtain ⟨p, r⟩ := lift_through o d s a g
    rw [t.ambient_isotopy_invariant p h, t.ambient_isotopy_invariant p k]
    exact t.cross r (h.pushesFrame _) (k.pushesFrame _) (carry_eqOn _ e) tp tb
      (carry_framedStrands _ s g.le (P.stays (by rw [abs_of_pos tp]; exact tb.le.trans P.low)) c)
      (carry_framedStrands _ s g.le (P.stays (by rw [abs_neg, abs_of_pos tp]; exact tb.le.trans P.low)) b)

end

end OAI.Geometry.FramedLink

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

namespace StandardBraid

def tail (x : ℝ) := Real.smoothTransition (4*x - 2)

def line (x : ℝ) := x + (1-x) * tail x - (1+x) * tail (-x)

def low (x : ℝ) := Real.smoothTransition (2 - 16*x^2)

lemma line_neg (x : ℝ) : line (-x) = -line x := by
  unfold line
  rw [neg_neg]; ring

lemma tail_zero {x : ℝ} (hx : x ≤ 1/2) : tail x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma line_eq {x : ℝ} (hx : |x| ≤ 1/2) : line x = x := by
  rw [abs_le] at hx
  simp [line, tail_zero hx.2, tail_zero (by linarith : -x ≤ 1/2)]

lemma line_nonneg_case {x : ℝ} (hx : 0 ≤ x) :
    line x = 1 - (1-x) * (1-tail x) := by
  rw [line, tail_zero (by linarith : -x ≤ 1/2)]
  ring

lemma line_one {x : ℝ} (hx : 3/4 ≤ x) : line x = 1 := by
  rw [line_nonneg_case (by linarith), tail, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private lemma line_mono₀ {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    line x ≤ line y := by
  by_cases h' : 3/4 ≤ x
  · rw [line_one h', line_one (h'.trans h)]
  rw [line_nonneg_case hx, line_nonneg_case (hx.trans h)]
  exact sub_le_sub_left (mul_le_mul (by linarith)
    (sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (by linarith)) _

lemma line_mono : Monotone line := by
  intro x y h
  by_cases hx : 0 ≤ x
  · exact line_mono₀ hx h
  have side (z : ℝ) (hz : z ≤ 0) (g : x ≤ z) : line x ≤ line z := by
    rw [← neg_le_neg_iff, ← line_neg, ← line_neg]
    exact line_mono₀ (by linarith) (by linarith)
  rcases le_total y 0 with hy | hy
  · exact side _ hy h
  · exact (side _ le_rfl (by linarith)).trans (line_mono₀ le_rfl hy)

lemma line_pos (x : ℝ) (hx : 0 < x) : 0 < line x := by
  have := line_mono (min_le_left x (1/2))
  rw [line_eq (by rw [abs_of_pos (lt_min hx (by norm_num))]; exact min_le_right ..)] at this
  exact (lt_min hx (by norm_num)).trans_le this

lemma line_bound (x : ℝ) : |line x| ≤ 1 := by
  have h (y : ℝ) : line y ≤ 1 := (line_mono (le_max_left ..)).trans
    (line_one (le_max_right ..)).le
  rw [abs_le, neg_le, ← line_neg]
  exact ⟨h _, h _⟩

lemma low_one {x : ℝ} (hx : |x| ≤ 1/4) : low x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [abs_le] at hx; nlinarith)

lemma low_zero {x : ℝ} (hx : 1/2 ≤ |x|) : ∀ᶠ y in 𝓝 x, low y = 0 := by
  have h : 2 - 16*x^2 < 0 := by nlinarith [sq_abs x]
  have c : Continuous (fun y : ℝ => 2 - 16*y^2) := by fun_prop
  exact (c.continuousAt.eventually (gt_mem_nhds h)).mono
    fun _ hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)

end StandardBraid

open StandardBraid

def standardCrossing : CrossingModel where
  curve := line
  bump := low
  contour := by
    have ht : ContDiff ℝ ∞ tail := Real.smoothTransition.contDiff.comp (by fun_prop)
    unfold line; fun_prop
  smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
  center := Filter.Eventually.mono (Icc_mem_nhds (by norm_num : -(1/2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1/2))
    fun _ hx => line_eq (abs_le.mpr hx)
  bump_zero := low_one (by norm_num)
  points x hx := by
    rcases hx.lt_or_gt with h | h
    · rw [← neg_mul_neg, ← line_neg]
      exact mul_pos (line_pos _ (by linarith)) (by linarith)
    · exact mul_pos (line_pos x h) h
  bound := line_bound
  width _ := by
    rw [low, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  rest _ hx := low_zero (by linarith)
  δ := 1/4
  live := by norm_num
  low := le_rfl

lemma CrossingModel.inj_strands (p : CrossingModel) {e : ℝ} (he : e ≠ 0) (x : ℝ) :
    Injective (fun i => p.strands e i x) := by
  have h : p.strands e false x ≠ p.strands e true x := by
    intro h
    obtain ⟨h, k⟩ := Prod.mk.inj (zip2.injective h)
    by_cases hx : x = 0
    · exact he (by simpa [hx, p.bump_zero] using k)
    · have z : p.curve x = 0 := by linarith
      simpa [z] using p.points x hx
  rintro (_|_) (_|_) r
  · rfl
  · exact (h r).elim
  · exact (h r.symm).elim
  · rfl

lemma CrossingModel.smooth_leg (p : CrossingModel) (e : ℝ) (i : Bool) :
    ContDiff ℝ ∞ (p.strands e i) := by
  have := p.contour
  have := p.smooth
  change ContDiff ℝ ∞ (fun x => p.strands e i x)
  cases i <;> unfold CrossingModel.strands <;> fun_prop

namespace StandardBraid

def feet : Bool → DiskVec
  | false => zip2 (1/4,0)
  | true => zip2 (-(1/4),0)

lemma braid {e : ℝ} (he : e ≠ 0) (h : |e| ≤ 1/4) :
    Braid feet Bool.not (standardCrossing.strands e) where
  smooth := standardCrossing.smooth_leg e
  bound := standardCrossing.stays h
  sep := standardCrossing.inj_strands he
  left i x hx := by
    filter_upwards [ge_mem_nhds (by linarith : x < -(3/4)),
      low_zero (by rw [abs_of_neg (by linarith)]; linarith)] with y hy h
    have l : line y = -1 := by
      rw [← neg_neg (line y), ← line_neg, line_one (by linarith)]
    cases i <;> simp [CrossingModel.strands, feet, standardCrossing, l, h]
  right i x hx := by
    filter_upwards [le_mem_nhds (by linarith : 3/4 < x),
      low_zero (by rw [abs_of_pos (by linarith)]; linarith)] with y hy h
    cases i <;> simp [CrossingModel.strands, feet, standardCrossing, line_one hy, h]

end StandardBraid

lemma Braid.static {ι : Type} {z : ι → DiskVec} {σ k} (h : Braid z σ k) :
    Braid z id (fun i _ => z i) where
  smooth _ := contDiff_const
  bound i _ := (h.left i _ le_rfl).self_of_nhds ▸ h.bound i _
  sep _ := by
    convert h.sep (-1)
    exact (h.left _ _ le_rfl).self_of_nhds.symm
  left _ _ _ := .of_forall fun _ => rfl
  right _ _ _ := .of_forall fun _ => rfl

end

end OAI.Geometry.FramedLink
