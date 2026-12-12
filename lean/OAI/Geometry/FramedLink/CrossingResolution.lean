import OAI.Geometry.FramedLink.DoublePoints

/-!
Local coordinates model the two resolutions of a transverse crossing by standard strands. Compatible
tubular framings compare the invariant across the crossing.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

namespace CrossingModel

variable (p : CrossingModel)

def ratio (x : ℝ) := if x = 0 then (1 : ℝ) else p.curve x / x

lemma ratio_mul (x) : p.ratio x * x = p.curve x := by
  by_cases h : x = 0
  · simp [h, p.center.self_of_nhds]
  · simp [ratio, h]

lemma ratio_ne (x) : p.ratio x ≠ 0 := by
  by_cases h : x = 0
  · simp [ratio, h]
  · intro eq
    have := p.points x h
    rw [← p.ratio_mul, eq] at this
    simp at this

lemma ratio_smooth : ContDiff ℝ ∞ p.ratio := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [p.center] with y hy
    unfold ratio
    rw [hy, id_eq]
    split
    · rfl
    · exact div_self ‹_›
  refine ((p.contour.contDiffAt).div contDiffAt_id h).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds h] with y hy
  rw [ratio, ite_eq_right hy]
  rfl

def horizontal (q : BoxCoord) := q.2/2 - 2*(zip2.symm q.1).1 / p.ratio q.2

/-- Axes chart. -/
def toCrossing (q : BoxCoord) :=
  ((zip2.symm q.1).2, p.horizontal q, q.2 - p.horizontal q)

def ofCrossing (z : ℝ × ℝ × ℝ) : BoxCoord :=
  (zip2 ((z.2.2 - z.2.1) * p.ratio (z.2.1+z.2.2)/4, z.1), z.2.1+z.2.2)

lemma ofCrossing_toCrossing : LeftInverse p.ofCrossing p.toCrossing := by
  intro q
  dsimp [ofCrossing, toCrossing]
  rw [add_sub_cancel]
  refine Prod.ext (zip2.symm.injective ?_) rfl
  rw [zip2.symm_apply_apply]
  refine Prod.ext ?_ rfl
  dsimp [horizontal]
  field_simp [p.ratio_ne]
  ring

lemma toCrossing_smooth : ContDiff ℝ ∞ p.toCrossing := by
  have := p.ratio_smooth
  have h : ContDiff ℝ ∞ zip2.symm := zip2.symm.contDiff
  unfold toCrossing horizontal
  fun_prop (disch := intro; exact p.ratio_ne _)

lemma ofCrossing_smooth : ContDiff ℝ ∞ p.ofCrossing := by
  have := p.ratio_smooth
  unfold ofCrossing
  fun_prop

lemma toCrossing_here (q) : LocalDiffeoAt smoothBox triple p.toCrossing q := by
  have i : SmoothAt smoothBox (vec BoxCoord) id q :=
    smoothAt_fst.prodVec smoothAt_snd
  have j : SmoothAt triple (vec (ℝ × ℝ × ℝ)) id (p.toCrossing q) :=
    smoothAt_fst.prodVec (smoothAt_snd.fst.prodVec smoothAt_snd.snd)
  have f : SmoothAt smoothBox triple p.toCrossing q :=
    (i.post _ p.toCrossing_smooth.fst _).pair
      ((i.post _ p.toCrossing_smooth.snd.fst _).pair
        (i.post _ p.toCrossing_smooth.snd.snd _))
  have g : SmoothAt triple smoothBox p.ofCrossing (p.toCrossing q) :=
    (j.post _ p.ofCrossing_smooth.fst _).pair (j.post _ p.ofCrossing_smooth.snd _)
  exact (ImmersionAt.of_comp (by rw [p.ofCrossing_toCrossing.id]; exact localDiffeoAt_id.immersionAt) f g).localDiffeoAt rfl

lemma toCrossing_left (e x : ℝ) :
    p.toCrossing (p.strands e false x, x) = (e*p.bump x, x, 0) := by
  dsimp [strands, toCrossing, horizontal]
  rw [zip2.symm_apply_apply, ← p.ratio_mul]
  simp only [Prod.mk.injEq, true_and]
  constructor <;> field_simp [p.ratio_ne] <;> ring

lemma toCrossing_right (e x : ℝ) :
    p.toCrossing (p.strands e true x, x) = (0, 0, x) := by
  dsimp [strands, toCrossing, horizontal]
  rw [zip2.symm_apply_apply, ← p.ratio_mul]
  simp only [Prod.mk.injEq, true_and]
  constructor <;> field_simp [p.ratio_ne] <;> ring

abbrev threeDir :=
  Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
    (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation)

def reflect (z : ℝ × ℝ × ℝ) := (-z.1, z.2)

lemma reflect_reflect : LeftInverse reflect reflect :=
  fun _ => Prod.ext (neg_neg _) rfl

lemma reflect_rev : Manifold.Orientation.PreservesOrientation threeDir threeDir.neg reflect := by
  have h := Manifold.Orientation.negative_real (f := fun x => -x)
    (by fun_prop) (fun x => by simp)
  erw [← Manifold.Orientation.rightFirst_neg_left]
  exact h.prod (Manifold.Orientation.PreservesOrientation.identity
      (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation))

lemma toCrossing_orient :
    ∃ o : Manifold.Cutting.Orientation.Field triple, Manifold.Orientation.PreservesOrientation
      boxOrientation o p.toCrossing ∧ Manifold.Orientation.PreservesOrientation o o.neg
      reflect := by
  rcases Manifold.Orientation.positive_either boxOrientation threeDir p.toCrossing_here
    (inferInstance : PreconnectedSpace BoxCoord) with h|h
  · exact ⟨_, h, reflect_rev⟩
  · exact ⟨_, h, reflect_rev.neg⟩

end CrossingModel

variable {A : Manifold.Collars.OrientedManifold 1} {M : Manifold.Collars.OrientedManifold 3}
  {f : A.X → M.X}

lemma CrossingCoordinates.reflect {F i j} (r : CrossingCoordinates A M f F i j) :
    CrossingCoordinates A M f (F ∘ CrossingModel.reflect) i j :=
  { r with
    localDiffeoAt z := (r.localDiffeoAt (CrossingModel.reflect z)).comp
      (CrossingModel.reflect_rev.pointwise z).regular
    inj := r.inj.comp CrossingModel.reflect_reflect.injective
    left a := by simp [CrossingModel.reflect,r.left]
    right a := by simp [CrossingModel.reflect,r.right]
    hit z := r.hit (CrossingModel.reflect z) }

/-- Positive chart on a whole model domain. -/
structure OrientedBox (M : Manifold.Collars.OrientedManifold 3) (u : BoxCoord → M.X) : Prop where
  pos : Manifold.Orientation.PreservesOrientation boxOrientation M.orientation u
  inj : Injective u

variable {u : BoxCoord → M.X} {l : Bool → ℝ → A.X} {p : CrossingModel}

lemma OrientedBox.localDiffeoAt (h : OrientedBox M u) (z) :
    LocalDiffeoAt smoothBox M.toOpenManifold u z := (h.pos.pointwise z).regular

lemma OrientedBox.studio (h : OrientedBox M u) {r : ℝ} (hr : 1 < r) :
    OrientedBoxIn M univ r u :=
  ⟨hr, fun z _ => h.pos.pointwise z, h.inj.injOn, fun _ _ => trivial⟩

structure LocalCrossing (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3) (p : CrossingModel)
    (f : A.X → M.X) (u : BoxCoord → M.X) (l : Bool → ℝ → A.X) : Prop extends
    OrientedBox M u, UniqueDoublePoint f (l false 0) (l true 0) where
  imm (x) : ImmersionAt A.toOpenManifold M.toOpenManifold f x
  localParam (i) : Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation A.orientation (l i)
  unique : Injective (uncurry l)
  onBoxCoord (i x) : f (l i x) = u (p.strands 0 i x, x)
  hit (z a) : u z = f a → a ∈ range (uncurry l)

lemma TransverseCrossing.localCrossing [CompactSpace A.X] {J : ℝ → A.X → M.X} {t x y}
    (e : TransverseCrossing A M J t x y) (r : CoveredByCircles A) (p : CrossingModel) :
    ∃ u l, LocalCrossing A M p (J t) u l := by
  obtain ⟨o, pos, flick⟩ := p.toCrossing_orient
  obtain ⟨G, i, j, g, rfl, rfl⟩ := e.crossingCoordinates r
  obtain ⟨F, h, pf⟩ :
      ∃ F, CrossingCoordinates A M (J t) F i j ∧ Manifold.Orientation.PreservesOrientation o
        M.orientation F := by
    rcases Manifold.Orientation.positive_either o M.orientation g.localDiffeoAt
      (inferInstance : PreconnectedSpace (ℝ × ℝ × ℝ)) with a|a
    · exact ⟨G, g, a⟩
    · exact ⟨_, g.reflect, flick.comp a.negL⟩
  refine ⟨F ∘ p.toCrossing, (fun b => cond b j i),
    ⟨pos.comp pf, h.inj.comp p.ofCrossing_toCrossing.injective⟩,
    e.toUniqueDoublePoint, e.imm, ?_, ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact h.ipos
    · exact h.jpos
  · rintro ⟨_|_,a⟩ ⟨_|_,b⟩ k
    · exact Prod.ext rfl (h.ii k)
    · exact (h.sep a b k).elim
    · exact (h.sep b a k.symm).elim
    · exact Prod.ext rfl (h.ij k)
  · rintro (_|_) a
    · rw [comp_apply, p.toCrossing_left, zero_mul, h.left]
      rfl
    · rw [comp_apply, p.toCrossing_right, h.right]
      rfl
  · intro z a eq
    rcases h.hit _ _ eq with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨(false, x), rfl⟩
    · exact ⟨(true, x), rfl⟩

lemma CrossingModel.bump_zero_outside (p : CrossingModel) (i : Bool) {x : ℝ} (hx : 1 ≤ |x|) :
    ∀ᶠ y in 𝓝 x, ∀ e e', p.strands e i y = p.strands e' i y := by
  filter_upwards [p.rest x hx] with y k e e'
  cases i <;> simp [CrossingModel.strands, k]

lemma smooth_factor {m n k : ℕ} {X : OpenManifold m} {Y : OpenManifold n} {Z : OpenManifold k}
    {φ : X.X → Y.X} {x : X.X} (h : LocalDiffeoAt X Y φ x) {f : Y.X → Z.X}
    (s : SmoothAt X Z (f ∘ φ) x) : SmoothAt Y Z f (φ x) :=
  (h.localDiffeoAt_inv.smoothAt.comp_smoothMap (h.at_inv.symm ▸ s :
    SmoothAt X Z (f ∘ φ) (h.inv (φ x)))).congr
      (h.right.mono fun _ k => congrArg f k)

namespace LocalCrossing

variable (h : LocalCrossing A M p f u l)

include h
lemma localParamHere (i x) : LocalDiffeoAt R A.toOpenManifold (l i) x :=
  ((h.localParam i).pointwise x).regular

def resolve (_ : LocalCrossing A M p f u l) (e : ℝ) : A.X → M.X :=
  Function.extend (uncurry l) (fun z => u (p.strands e z.1 z.2, z.2)) f

lemma resolve_onStrand (e i x) : h.resolve e (l i x) = u (p.strands e i x, x) :=
  h.unique.extend_apply _ _ (i, x)

lemma unchangedOutside (e) {a} (ha : a ∉ range (uncurry l)) : h.resolve e a = f a :=
  Function.extend_apply' _ _ a ha

lemma resolve_zero : h.resolve 0 = f := by
  ext a
  by_cases ha : a ∈ range (uncurry l)
  · obtain ⟨⟨i, x⟩, rfl⟩ := ha
    exact (h.resolve_onStrand 0 i x).trans (h.onBoxCoord i x).symm
  exact h.unchangedOutside _ ha

lemma strandParam (e) (z a) (eq : u z = h.resolve e a) :
    a ∈ range (uncurry l) := by
  by_contra n
  exact n (h.hit z a (eq.trans (h.unchangedOutside _ n)))

def strandDomain (_ : LocalCrossing A M p f u l) (r : ℝ) : Set A.X :=
  ⋃ i, l i '' Icc (-r) r

lemma closed_strandDomain (r) : IsClosed (h.strandDomain r) :=
  (isCompact_iUnion (fun i => (isCompact_Icc : IsCompact (Icc (-r) r)).image
    (continuous_iff_continuousAt.mpr fun x => (h.localParamHere i x).continuous))).isClosed

lemma strandDomain_sub (r) : h.strandDomain r ⊆ range (uncurry l) :=
  iUnion_subset fun i _ ha => by
    obtain ⟨x, _, rfl⟩ := ha
    exact ⟨(i, x), rfl⟩

lemma in_strandDomain (i x r) : l i x ∈ h.strandDomain r ↔ |x| ≤ r := by
  constructor
  · intro a
    obtain ⟨j, y, m, eq⟩ := mem_iUnion.mp a
    have z : (j, y) = (i, x) := h.unique eq
    obtain rfl := congrArg Prod.snd z
    exact abs_le.mpr m
  exact fun k => mem_iUnion.mpr ⟨i, x, abs_le.mp k, rfl⟩

lemma offStrands {a} (ha : a ∉ h.strandDomain 1) (e) : h.resolve e a = f a := by
  by_cases b : a ∈ range (uncurry l)
  · obtain ⟨⟨i, x⟩, rfl⟩ := b
    have hx : 1 < |x| := lt_of_not_ge fun k => ha ((h.in_strandDomain _ _ _).mpr k)
    change h.resolve e (l i x) = f (l i x)
    rw [h.resolve_onStrand, h.onBoxCoord, (p.bump_zero_outside i hx.le).self_of_nhds e 0]
  exact h.unchangedOutside _ b

lemma resolution_immersed : ImmersionFamily R A M h.resolve 0 := by
  refine ⟨?_, by rw [resolve_zero]; exact h.imm⟩
  intro a
  by_cases b : a ∈ range (uncurry l)
  · obtain ⟨⟨i, x⟩, rfl⟩ := b
    apply smooth_factor ((localDiffeoAt_id (A := R) (x := 0)).prod (h.localParamHere i x))
    have s : ContDiff ℝ ∞ (fun z : ℝ × ℝ => p.strands z.1 i z.2) := by
      have := p.contour
      have := p.smooth
      cases i <;> unfold CrossingModel.strands <;> fun_prop
    have q : SmoothAt (R.prod R) smoothBox
        (fun z => (p.strands z.1 i z.2, z.2)) (0, x) :=
      ((smoothAt_fst.prodVec smoothAt_snd).post _ s _).pair smoothAt_snd
    exact (q.comp_smoothMap (h.toOrientedBox.localDiffeoAt _).smoothAt).congr
      (.of_forall fun z => (h.resolve_onStrand z.1 _ z.2).symm)
  refine ((smoothAt_snd (A := R) (B := A.toOpenManifold) (z := (0, a))).comp_smoothMap
      (h.imm a).smoothAt).congr ?_
  filter_upwards [continuous_snd.continuousAt
    ((h.closed_strandDomain 1).isOpen_compl.mem_nhds
      (show a ∉ h.strandDomain 1 from fun k => b (h.strandDomain_sub 1 k)))] with z hz
  exact (h.offStrands hz z.1).symm

lemma isolatedCrossing : IsolatedCrossing A M h.resolve 0 (l false 0) (l true 0) := by
  refine ⟨h.resolution_immersed, by rw [h.resolve_zero]; exact h.toUniqueDoublePoint, ?_⟩
  let c := p.toCrossing ∘ Function.invFun u
  have c_read (z) : c (u z) = p.toCrossing z :=
    congrArg p.toCrossing (leftInverse_invFun h.inj z)
  have s (z) : SmoothAt M.toOpenManifold triple c (u z) :=
    smooth_factor (h.toOrientedBox.localDiffeoAt z)
      ((p.toCrossing_here z).smoothAt.congr (.of_forall fun w => (c_read w).symm))
  have left (e a) : c (h.resolve e (l false a)) = (e*p.bump a, a, 0) := by
    rw [h.resolve_onStrand, c_read, p.toCrossing_left]
  have right (e b) : c (h.resolve e (l true b)) = (0, 0, b) := by
    rw [h.resolve_onStrand, c_read, p.toCrossing_right]
  let D (z : M.X × M.X) :=
    (((c z.1).1 - (c z.2).1) * (p.bump (c z.1).2.1)⁻¹,
      (c z.1).2.1 - (c z.2).2.1, (c z.2).2.2 - (c z.1).2.2)
  have nz : ∀ᶠ a in 𝓝 (0 : ℝ), p.bump a ≠ 0 :=
    p.smooth.continuous.continuousAt.eventually_ne (by rw [p.bump_zero]; simp)
  refine ⟨triple, D, (0, 0, 0), fun v => by simp [D], ?_, ?_⟩
  · have v (i) : SmoothAt M.toOpenManifold triple c (h.resolve 0 (l i 0)) := by
      rw [h.resolve_onStrand]
      exact s _
    have w := smoothAt_id (A := M.toOpenManifold.prod M.toOpenManifold)
      (x := (h.resolve 0 (l false 0), h.resolve 0 (l true 0)))
    have a := w.fst.comp_smoothMap (v false)
    have b := w.snd.comp_smoothMap (v true)
    have inv : SmoothAt R R (fun x => ((p.bump x)⁻¹ : ℝ)) (c (h.resolve 0 (l false 0))).2.1 := by
      rw [left]
      exact (smoothAt_self_iff ..).mpr (nz.mono fun _ k => p.smooth.contDiffAt.inv k)
    exact ((a.fst.sub b.fst).smul (a.snd.fst.comp_smoothMap inv)).pair
      ((a.snd.fst.sub b.snd.fst).pair (b.snd.snd.sub a.snd.snd))
  apply ((localDiffeoAt_id (A := R) (x := 0)).prod
    ((h.localParamHere false 0).prod (h.localParamHere true 0))).of_left
  filter_upwards [continuous_snd.fst.continuousAt.eventually nz] with ⟨e, a, b⟩ ha
  change D (h.resolve e (l false a), h.resolve e (l true b)) = (e, a, b)
  dsimp [D]
  rw [left, right]
  simp [mul_assoc, mul_inv_cancel₀ (ha : p.bump a ≠ 0)]

end LocalCrossing

end

end OAI.Geometry.FramedLink

/-! Graph tubes for the model boxes. Crossing a singular slice in a movie. -/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

variable {A : Manifold.Collars.OrientedManifold 1} {M : Manifold.Collars.OrientedManifold 3}
  {f : A.X → M.X}
  {u : BoxCoord → M.X} {k : ℝ → DiskVec}

def fromBoxCoord (k : ℝ → DiskVec) (z : BoxCoord) :=
  (z.2, clockwiseQuarterTurn (z.1 - k z.2))

def toBoxCoord (k : ℝ → DiskVec) (z : ℝ × DiskVec) : BoxCoord :=
  (Function.invFun clockwiseQuarterTurn z.2 + k z.1, z.1)

lemma fromBoxCoord_toBoxCoord : LeftInverse (fromBoxCoord k) (toBoxCoord k) := by
  intro z
  dsimp [fromBoxCoord, toBoxCoord]
  rw [add_sub_cancel_right, rightInverse_invFun clockwiseQuarterTurn_bij.2]

lemma toBoxCoord_fromBoxCoord : LeftInverse (toBoxCoord k) (fromBoxCoord k) := by
  intro z
  dsimp [toBoxCoord, fromBoxCoord]
  rw [leftInverse_invFun clockwiseQuarterTurn_bij.1, sub_add_cancel]

lemma fromBoxCoord_zero (x) : fromBoxCoord k (k x, x) = (x, 0) := by
  simp [fromBoxCoord]

lemma toBoxCoord_zero (x) : toBoxCoord k (x, 0) = (k x, x) := by
  rw [← fromBoxCoord_zero (k := k), toBoxCoord_fromBoxCoord]

lemma positive_fromBoxCoord (s : ContDiff ℝ ∞ k) :
    Manifold.Orientation.PreservesOrientation boxOrientation (productOrientation line)
      (fromBoxCoord k) := by
  refine Manifold.Orientation.positive_of ?_
  rintro ⟨y, x⟩
  have v := smoothAt_id (A := smoothBox) (x := (y, x))
  have g :
      SmoothAt smoothBox (Skein.TangleCategory.Euclidean 2) (fun z :
          BoxCoord => clockwiseQuarterTurn (z.1 - k z.2)) (y, x) :=
    (v.fst.sub (v.snd.post k s (Skein.TangleCategory.Euclidean 2).atlas.dim)).post _ clockwiseQuarterTurn.contDiff _
  have i := smoothAt_id (A := Skein.TangleCategory.Euclidean 2) (x := y)
  have c :=
    smoothAt_const (A := Skein.TangleCategory.Euclidean 2) (B := Skein.TangleCategory.Euclidean 2)
      (x := y) (k x)
  have p :
      Manifold.Orientation.PreservesOrientationAt (Manifold.Collars.euclidean 2).orientation
        (Manifold.Collars.euclidean 2).orientation (fun z : DiskVec => z - k x) y := by
    apply (i.sub c).positive_iff.mpr
    erw [i.d_sub c, d_id, d_const, sub_zero]
    exact OrientedIso.id
  exact (Manifold.Orientation.positiveAt_skew_left g
      (p.comp (positive_clockwiseQuarterTurn.pointwise _))
    ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).pointwise x)).comp
      ((Manifold.Orientation.positive_swap_tail_head (Manifold.Collars.euclidean 2).orientation Manifold.Orientation.realOrientation).pointwise _)

lemma d_fromBoxCoord (s : ContDiff ℝ ∞ k) (z v : BoxCoord) :
    (derivAt smoothBox (normalBundle line) (fromBoxCoord k) z v).2 =
      clockwiseQuarterTurn (v.1 - v.2 • deriv k z.2) := by
  have sk : SmoothAt R (Skein.TangleCategory.Euclidean 2) k z.2 := smoothAt_of_global s.contMDiff _
  have a := smoothAt_fst (A := Skein.TangleCategory.Euclidean 2) (B := R) (z := z)
  have b := smoothAt_snd (A := Skein.TangleCategory.Euclidean 2) (B := R) (z := z)
  have j := a.sub (b.comp_smoothMap sk)
  have g :=
    j.post clockwiseQuarterTurn clockwiseQuarterTurn.contDiff
      (Skein.TangleCategory.Euclidean 2).atlas.dim
  have h := sk.d_comp b
  erw [b.d_pair g, j.d_post clockwiseQuarterTurn _, a.d_sub (b.comp_smoothMap sk), h, d_fst, d_snd,
      d_self]
  change clockwiseQuarterTurn (_ - fderiv ℝ k z.2 v.2) = _
  rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  rfl

lemma positive_toBoxCoord (s : ContDiff ℝ ∞ k) :
    Manifold.Orientation.PreservesOrientation (productOrientation line) boxOrientation
      (toBoxCoord k) :=
  (positive_fromBoxCoord s).inverse toBoxCoord_fromBoxCoord
    (fun z => ⟨_, fromBoxCoord_toBoxCoord z⟩)

def strandTube (u : BoxCoord → M.X) (k : ℝ → DiskVec) : TubeMap line M :=
  u ∘ toBoxCoord k

lemma OrientedBox.strandTube (b : OrientedBox M u) (s : ContDiff ℝ ∞ k) :
    IsTubular line M (fun x => u (k x, x)) (strandTube u k) :=
  fun _ => ⟨((positive_toBoxCoord s).comp b.pos).pointwise _,
    .of_forall fun x => congrArg u (toBoxCoord_zero x)⟩

lemma strandTube_germ {j : ℝ → DiskVec} {x} (h : k =ᶠ[𝓝 x] j) (p) :
    strandTube (M := M) u k =ᶠ[𝓝 (x, p)] strandTube u j := by
  filter_upwards [continuous_fst.continuousAt.eventually h] with z e
  dsimp [strandTube, toBoxCoord]
  rw [e]

variable {w : Frame M.toOpenManifold}

lemma OrientedBox.through (b : OrientedBox M u) (s : ContDiff ℝ ∞ k)
    (x : ℝ) (chart :
      pullFrame (normalBundle line) (FramedLink.strandTube u k) w (x, 0) = .snd ℝ _ _)
    (v : BoxCoord) :
    pullFrame smoothBox u w (k x, x) v =
      clockwiseQuarterTurn (v.1 - v.2 • deriv k x) := by
  have h : LocalDiffeoAt smoothBox (normalBundle line) (fromBoxCoord k) (k x, x) :=
    ((positive_fromBoxCoord s).pointwise _).regular
  have g :
      SmoothAt (normalBundle line) M.toOpenManifold (FramedLink.strandTube u k) (fromBoxCoord k (k x, x)) := by
    rw [fromBoxCoord_zero]
    exact (b.strandTube s x).smoothAt
  have e : FramedLink.strandTube u k ∘ fromBoxCoord k = u :=
    funext fun z => congrArg u (toBoxCoord_fromBoxCoord z)
  rw [← e, ← h.smoothAt.pullFrame_comp g, pullFrame_eq, fromBoxCoord_zero, chart]
  exact d_fromBoxCoord s _ _

namespace LocalCrossing

variable {l : Bool → ℝ → A.X} {p : CrossingModel}
variable (h : LocalCrossing A M p f u l)

def resolutionTube (_ : LocalCrossing A M p f u l) (e : ℝ) : TubeMap A M :=
  fun z => Function.extend (uncurry l)
    (fun a => strandTube u (p.strands e a.1) (a.2, z.2)) f z.1

lemma pull_resolutionTube (e i) :
    pullTubeMap (l i) (h.resolutionTube e) = strandTube u (p.strands e i) :=
  funext fun z => h.unique.extend_apply
    (fun a => strandTube u (p.strands e a.1) (a.2, z.2)) f (i, z.1)

lemma resolution_isTube (e) {a} (ha : a ∈ h.strandDomain 2) :
    Tube (productOrientation A) M.orientation (h.resolve e) (h.resolutionTube e) a := by
  obtain ⟨⟨i, x⟩, rfl⟩ := h.strandDomain_sub 2 ha
  apply (pull_tube (B := line) ((h.localParam i).pointwise x)).mpr
  rw [pull_resolutionTube, show h.resolve e ∘ l i = _ from funext (h.resolve_onStrand e i)]
  exact h.toOrientedBox.strandTube (p.smooth_leg e i) x

lemma resolutionTube_constant_near (e e' i) {x} (hx : 1 ≤ |x|) :
    h.resolutionTube e =ᶠ[𝓝 (l i x, 0)] h.resolutionTube e' := by
  rw [show (l i x, (0 : DiskVec)) = Prod.map (l i) id (x, 0) from rfl,
    ← ((h.localParamHere i x).prod (localDiffeoAt_id (A := Skein.TangleCategory.Euclidean 2))).map]
  apply eventually_map.mpr
  change pullTubeMap (l i) (h.resolutionTube e) =ᶠ[𝓝 (x, 0)] pullTubeMap (l i) (h.resolutionTube e')
  erw [pull_resolutionTube, pull_resolutionTube]
  exact strandTube_germ ((p.bump_zero_outside i hx).mono fun _ k => k e e') _

lemma exists_resolutionTube [CompactSpace A.X] :
    ∃ g : ℝ → TubeMap A M,
      (∀ e, IsTubular A M (h.resolve e) (g e)) ∧
      (∀ e a, a ∈ h.strandDomain 2 → g e =ᶠ[𝓝 (a, 0)] h.resolutionTube e) ∧
      (∀ e e' a, a ∉ h.strandDomain 2 → g e =ᶠ[𝓝 (a, 0)] g e') := by
  classical
  obtain ⟨v, b, base⟩ := tube_extend (productOrientation A) M.orientation isCompact_univ
    (fun a _ => h.resolution_immersed.imm a) (h.closed_strandDomain 2) (subset_univ _)
    (fun _ => h.resolution_isTube 0)
  let g (e) (z : A.X × DiskVec) :=
    if z.1 ∈ h.strandDomain 2 then h.resolutionTube e z else v z
  have off (e a) (ha : a ∉ h.strandDomain 2) : g e =ᶠ[𝓝 (a, 0)] v := by
    filter_upwards [continuous_fst.continuousAt
      ((h.closed_strandDomain 2).isOpen_compl.mem_nhds ha)] with z hz
    exact ite_eq_right hz
  have fit (e a) (ha : a ∈ h.strandDomain 2) : g e =ᶠ[𝓝 (a, 0)] h.resolutionTube e := by
    obtain ⟨⟨i, x⟩, rfl⟩ := h.strandDomain_sub 2 ha
    by_cases hx : 1 ≤ |x|
    · filter_upwards [(base _ ha).symm.trans (h.resolutionTube_constant_near 0 e i hx)] with z hz
      exact ite_eq_left_iff.mpr (fun _ => hz)
    have ev : ∀ᶠ a in 𝓝 (l i x), a ∈ h.strandDomain 2 := by
      apply (h.localParamHere i x).lift
      have lt : |x| < 2 := by linarith
      exact (continuous_abs.continuousAt.eventually (gt_mem_nhds lt)).mono
        fun y hy => (h.in_strandDomain i y 2).mpr hy.le
    filter_upwards [continuous_fst.continuousAt.eventually ev] with z hz
    exact ite_eq_left hz
  refine ⟨g, ?_, fit, fun e e' a ha => (off e a ha).trans (off e' a ha).symm⟩
  intro e a
  by_cases ha : a ∈ h.strandDomain 2
  · exact (h.resolution_isTube e ha).congr (fit e a ha).symm
  apply Tube.congr _ (off e a ha).symm
  have n : a ∉ h.strandDomain 1 := by
    intro k
    obtain ⟨⟨i, x⟩, rfl⟩ := h.strandDomain_sub 1 k
    exact ha ((h.in_strandDomain i x 2).mpr (((h.in_strandDomain i x 1).mp k).trans (by norm_num)))
  refine ⟨(b a trivial).positive, ?_⟩
  filter_upwards [(b a trivial).center, (h.closed_strandDomain 1).isOpen_compl.mem_nhds n]
    with z eq zoff
  exact eq.trans ((h.offStrands zoff 0).trans (h.offStrands zoff e).symm)

lemma standardStrands {e g} (s : TubularFraming A M (h.resolve e) g w)
    (m : ∀ a, a ∈ h.strandDomain 2 → g =ᶠ[𝓝 (a, 0)] h.resolutionTube e) :
    StandardStrands M 2 u w (p.strands e) where
  through i x hx := by
    apply h.toOrientedBox.through (p.smooth_leg _ _)
    rw [← h.pull_resolutionTube]
    apply (pull_chart (B := line) ((h.localParam i).pointwise x) (w := w)
      (h.resolution_isTube e ((h.in_strandDomain i x 2).mpr hx.le)).smoothAt).mp
    exact (pullFrame_germ w (m _ ((h.in_strandDomain i x 2).mpr hx.le))).symm.trans (s.chart _)
  off z _ n := by
    rw [pullFrame_eq, s.off _]
    · rfl
    · rintro ⟨a, eq⟩
      obtain ⟨⟨i, x⟩, rfl⟩ := h.strandParam e z a eq.symm
      obtain rfl := h.inj ((h.resolve_onStrand e i x).symm.trans eq)
      exact n i rfl

lemma ends [CompactSpace A.X] {Z : Type*} {I : Frame M.toOpenManifold → Z}
    (te : InvarianceLaws M univ p I) (r : CoveredByCircles A) :
    ∃ᶠ d in 𝓝 (0 : ℝ), 0 < d ∧ value I A (h.resolve d) = value I A (h.resolve (-d)) := by
  obtain ⟨g, b, m, q⟩ := h.exists_resolutionTube
  let W e := inducedFrame A M (g e)
  have germ (e d : ℝ) (a) (ea : |e| ≤ 1/4) (out : h.resolve e a ∉ u '' cube 1) :
      g e =ᶠ[𝓝 (a, 0)] g d := by
    by_cases ha : a ∈ h.strandDomain 2
    · obtain ⟨⟨i, x⟩, rfl⟩ := h.strandDomain_sub 2 ha
      have hx : 1 ≤ |x| := le_of_not_gt fun k => out
        ⟨(p.strands e i x, x), ⟨p.stays ea i x, k⟩, (h.resolve_onStrand e i x).symm⟩
      exact ((m e _ ha).trans (h.resolutionTube_constant_near e d i hx)).trans (m d _ ha).symm
    exact q e d a ha
  have ev : ∀ᶠ d in 𝓝 (0 : ℝ), d ≠ 0 → TubularFraming A M (h.resolve d) (g d) (W d) :=
    h.isolatedCrossing.punctured.mono fun d k n => (b d).tubularFraming (k n)
  have neg : Tendsto (fun d : ℝ => -d) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  refine ((frequently_gt_nhds _).and_eventually
    ((eventually_lt_nhds p.live).and (ev.and (neg.eventually ev)))).mono ?_
  rintro d ⟨dp, ds, pos, neg'⟩
  have plus := pos dp.ne'
  have minus := neg' (neg_ne_zero.mpr dp.ne')
  refine ⟨dp, ?_⟩
  rw [te.read r plus, te.read r minus]
  apply te.cross (h.toOrientedBox.studio (by norm_num)) plus.tidy minus.tidy _
    dp ds (h.standardStrands plus (m d)) (h.standardStrands minus (m (-d)))
  intro y hy
  have bd : |d| ≤ 1/4 := by rw [abs_of_pos dp]; exact ds.le.trans p.low
  by_cases a : y ∈ range (h.resolve d)
  · obtain ⟨z, rfl⟩ := a
    exact plus.match minus (germ _ _ z bd hy)
  by_cases b : y ∈ range (h.resolve (-d))
  · obtain ⟨z, rfl⟩ := b
    exact (minus.match plus (germ _ _ z (by rwa [abs_neg]) hy)).symm
  exact (plus.off a).trans (minus.off b).symm

end LocalCrossing

variable [CompactSpace A.X] {J : ℝ → A.X → M.X}

/-- Propagation through a generic movie. -/
lemma InvarianceLaws.constant_along_family {p : CrossingModel} {Z : Type*}
    {I : Frame M.toOpenManifold → Z}
    (te : InvarianceLaws M univ p I) (r : CoveredByCircles A)
    {s : Set ℝ} (conn : IsPreconnected s)
    (film : ∀ t ∈ s, ImmersionFamily R A M J t)
    (clean : ∀ t ∈ s, ¬ Injective (J t) → ∃ x y, TransverseCrossing A M J t x y)
    {a b} (ha : a ∈ s) (hb : b ∈ s) (ia : Injective (J a)) (ib : Injective (J b)) :
    value I A (J a) = value I A (J b) := by
  refine frequent_propagate conn (fun t => Injective (J t))
    (f := fun t => value I A (J t)) ?_ ?_ ha hb ia ib
  · intro t ht
    by_cases i : Injective (J t)
    · exact fun k => k.self_of_nhds i
    obtain ⟨x, y, e⟩ := clean t ht i
    exact ((frequently_gt_nhds t).and_eventually e.isolatedCrossing.punctured).mono
      fun _ h => h.2 h.1.ne'
  intro t ht
  by_cases i : Injective (J t)
  · exact ⟨_, (te.localEq r (film t ht) i).mono fun _ k _ => k⟩
  obtain ⟨x, y, e⟩ := clean t ht i
  obtain ⟨u, l, h⟩ := e.localCrossing r p
  exact te.locally_constant_at_crossing r (film t ht) h.isolatedCrossing h.resolve_zero.symm
    (h.ends te r)

end

end OAI.Geometry.FramedLink
