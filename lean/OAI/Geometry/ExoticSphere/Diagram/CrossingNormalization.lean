import OAI.Geometry.ExoticSphere.Diagram.CrossingStencil
import OAI.Geometry.Manifold.CurveTransport

/-!
Centering a crossing and deforming its projected arms puts it in the planar template while
preserving the prescribed framing.
-/

/-! Centering and chart for a crossing. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace CrossingNormalization

abbrev Table :=
  Manifold.Orientation.VectorSpace Base (Manifold.Orientation.finrank_eq_of_basis
      Manifold.Orientation.pairBasis)

lemma xy_axis :
    Manifold.Orientation.PreservesOrientation planeOrientation
      (Manifold.Orientation.basisOrientation Manifold.Orientation.pairBasis) id := by
  have e :
      planeOrientation = Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation := by
    unfold Manifold.Orientation.leftFirst Manifold.Orientation.withSign planeOrientation; rw [ite_eq_right (by decide)]
  rw [e]
  exact Manifold.Orientation.positive_axis_prod Manifold.Orientation.realBasis
    Manifold.Orientation.realBasis

lemma axis_xy :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.basisOrientation
        Manifold.Orientation.pairBasis) planeOrientation id :=
  xy_axis.of_comp_right surjective_id (Manifold.Orientation.PreservesOrientation.identity
      planeOrientation)

lemma smooth_base {a : ℝ → Base} {t} (h : SmoothAt R floorPlane a t) :
    ∀ᶠ u in 𝓝 t, ContDiffAt ℝ ∞ a u :=
  (smoothAt_self_iff ..).mp (show SmoothAt R Table a t from h.comp_smoothMap
      (LocalDiffeoAt.smoothAt (xy_axis.regular _)))

lemma xy_positive {f : Base → Base} {x}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (p : 0 < (fderiv ℝ f x).det) :
    Manifold.Orientation.PreservesOrientationAt planeOrientation planeOrientation f x := by
  have k := Manifold.Orientation.positiveAt_axis_signed Manifold.Orientation.pairBasis h rfl p.ne'
  rw [Manifold.Orientation.withSign_yes _ p] at k
  exact ((xy_axis.pointwise x).comp k).comp (axis_xy.pointwise _)

lemma split_xy (x : Base) : x = x.1 • ((1, 0) : Base) + x.2 • ((0, 1) : Base) := by
  ext <;> simp

lemma pair_repr (x : Base) :
    Manifold.Orientation.pairBasis.repr x 0 = x.1 ∧ Manifold.Orientation.pairBasis.repr x 1 =
      x.2 := by
  rw [split_xy x]
  simp only [map_add, map_smul]
  simp

  rw [← Manifold.Orientation.pairBasis_fst, ← Manifold.Orientation.pairBasis_snd]
  simp

lemma det_pair (L : Base →L[ℝ] Base) :
    L.det = det (L (1, 0)) (L (0, 1)) := by
  change L.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix Manifold.Orientation.pairBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Manifold.Orientation.pairBasis_fst,
      Manifold.Orientation.pairBasis_snd, pair_repr, det]
  ring

lemma det_mul (L : Base →L[ℝ] Base) (x y) :
    L.det * det x y = det (L x) (L y) := by
  rw [det_pair, split_xy x, split_xy y]
  simp only [map_add, map_smul]
  simp [det]
  ring

lemma det_smul (c d : ℝ) (x y : Base) :
    det (c • x) (d • y) = c*d*det x y := by simp [det]; ring

def diagonal (b : Bool) (t : ℝ) : Base := (t, if b then -t else t)

lemma diagonal_zero (b) : diagonal b 0 = 0 := by cases b <;> simp [diagonal]

lemma diagonal_der (b t) : HasDerivAt (diagonal b) (diagonal b 1) t := by
  cases b
  · exact (hasDerivAt_id' t).prodMk (hasDerivAt_id' t)
  exact (hasDerivAt_id' t).prodMk (hasDerivAt_id' t).neg

lemma jac {F : Base → Base} {x}
    (s : DifferentiableAt ℝ F x) {a b : ℝ → Base} {c}
    (sa : DifferentiableAt ℝ a c) (sb : DifferentiableAt ℝ b c)
    (ax : a c = x) (bx : b c = x) :
    (fderiv ℝ F x).det * det (deriv a c) (deriv b c) =
      det (deriv (F ∘ a) c) (deriv (F ∘ b) c) := by
  rw [det_mul]
  exact congrArg₂ det
    (((show HasFDerivAt F (fderiv ℝ F x) (a c) from by rw [ax]; exact s.hasFDerivAt).comp_hasDerivAt c sa.hasDerivAt).deriv.symm)
    (((show HasFDerivAt F (fderiv ℝ F x) (b c) from by rw [bx]; exact s.hasFDerivAt).comp_hasDerivAt c sb.hasDerivAt).deriv.symm)

def planarInterpolation (a : Bool → ℝ → Base) (x : Base) :=
  a true ((x.1-x.2)/2) + a false ((x.1+x.2)/2) - a true 0

lemma plate_diagonal {a : Bool → ℝ → Base} (e : a true 0 = a false 0) (b) :
    planarInterpolation a ∘ diagonal b = a b := by
  funext t
  cases b <;> simp [planarInterpolation, diagonal, e, show (t+t)/2 = t by ring]

lemma plate_pos {a : Bool → ℝ → Base} (s : ∀ b, SmoothAt R floorPlane (a b) (0 : ℝ))
    (e : a true 0 = a false 0)
    (p : 0 < det (deriv (a true) 0) (deriv (a false) 0)) :
    Manifold.Orientation.PreservesOrientationAt planeOrientation planeOrientation
      (planarInterpolation a) (0 : Base) := by
  have h : ∀ᶠ y in 𝓝 (0 : Base), ContDiffAt ℝ ∞ (planarInterpolation a) y := by
    have r : ContDiff ℝ ∞ (fun x : Base => (x.1-x.2)/2) := by fun_prop
    have l : ContDiff ℝ ∞ (fun x : Base => (x.1+x.2)/2) := by fun_prop
    have R := r.continuous.continuousAt (x := 0) |>.tendsto
    have L := l.continuous.continuousAt (x := 0) |>.tendsto
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_self, zero_div] at R L
    filter_upwards [R.eventually (smooth_base (s true)),
      L.eventually (smooth_base (s false))] with y s₁ s₂
    exact ((s₁.comp y r.contDiffAt).add (s₂.comp y l.contDiffAt)).sub contDiffAt_const

  refine xy_positive h ?_
  have k := jac (h.self_of_nhds.differentiableAt (by decide))
    (diagonal_der true 0).differentiableAt (diagonal_der false 0).differentiableAt
    (diagonal_zero _) (diagonal_zero _)
  rw [(diagonal_der ..).deriv, (diagonal_der ..).deriv, plate_diagonal e, plate_diagonal e] at k
  exact pos_of_mul_pos_left (k.symm ▸ p) (by norm_num [det, diagonal])

lemma warp {t : ℝ} (m : t ∈ Ioo 0 1) :
    ∃ p : Manifold.Collars.IncreasingDiffeo, p (-1) = 0 ∧ p 1 = 1 ∧ p 0 = t := by
  obtain ⟨p, l, c⟩ := Manifold.Collars.IncreasingDiffeo.through (by norm_num : (-1 : ℝ) < 0) m.1
  obtain ⟨q, _, r⟩ := Manifold.Collars.IncreasingDiffeo.through zero_lt_one m.2
  obtain ⟨a, x, y, u, v, k, h⟩ := Manifold.Collars.IncreasingDiffeo.splice p q zero_lt_one (by rw [c, r]; exact m.2)
  exact ⟨a, (k _ (by linarith)).trans l, (h _ v.le).trans r, (k _ u.le).trans c⟩

def branch (w : CrossingArcs) (i : Fin 3) (b : Bool) : ℝ → Solid :=
  if b then w.a i else w.b i

lemma bend {w : CrossingArcs} (h : w.Proper) (i b) : w.prism.Elbow (branch w i b) := by
  cases b
  · exact h.under i
  · exact h.over i

lemma trace {w : CrossingArcs} (i) :
    w.trace i = ⋃ b, branch w i b '' seg := by ext; simp [CrossingArcs.trace,branch,or_comm]

variable {w : CrossingArcs}

lemma trace_mem {t} (m : t ∈ seg) (w : CrossingArcs) (i b) :
    branch w i b t ∈ w.trace i := by
  rw [trace]; exact mem_iUnion.mpr ⟨b, t, m, rfl⟩

lemma trace_height (h : w.Proper) {i x} (m : x ∈ w.trace i) :
    x.2 ∈ w.prism.z.op := by
  rw [trace] at m
  obtain ⟨b, t, s, rfl⟩ := mem_iUnion.mp m
  exact (bend h i b).height _ s

structure CenteredParams (w : CrossingArcs) where
  proper : w.Proper
  parametrization : Bool → Manifold.Collars.IncreasingDiffeo
  left (b) : parametrization b (-1) = 0
  right (b) : parametrization b 1 = 1
  only : ∀ x ∈ seg, ∀ y ∈ seg,
    shadow (w.a 1) x = shadow (w.b 1) y ↔
    x = parametrization true 0 ∧ y = parametrization false 0
  gap : (w.b 1 (parametrization false 0)).2 < (w.a 1 (parametrization true 0)).2
  sign : 0 < det (vel (w.a 1) (parametrization true 0)) (vel (w.b 1) (parametrization false 0))

lemma centeredParams (h : w.Proper) : Nonempty (CenteredParams w) := by
  obtain ⟨t, m, u, n, k, g, s⟩ := h.cross
  obtain ⟨p, l, r, rfl⟩ := warp m
  obtain ⟨q, l', r', rfl⟩ := warp n
  refine ⟨h, fun b => if b then p else q, ?_, ?_, k, g, s⟩
  · rintro (_|_)
    · exact l'
    exact l
  rintro (_|_)
  · exact r'
  exact r

namespace CenteredParams
variable (h : CenteredParams w)

def arm (b : Bool) := branch w 1 b ∘ h.parametrization b

def line (b : Bool) := shadow (h.arm b)

def interpolatedChart := planarInterpolation h.line

lemma interval (b) {t} (m : |t| ≤ 1) : h.parametrization b t ∈ seg :=
  ⟨(h.left _).symm.trans_le ((h.parametrization b).mono (abs_le.mp m).1),
    ((h.parametrization b).mono (abs_le.mp m).2).trans_eq (h.right _)⟩

lemma center (b) : h.parametrization b 0 ∈ seg := h.interval b (by norm_num)

lemma trace_iff {x} :
    x ∈ w.trace 1 ↔ ∃ b t, |t| ≤ 1 ∧ x = h.arm b t := by
  constructor
  · intro m
    rw [trace] at m
    obtain ⟨b, t, n, rfl⟩ := mem_iUnion.mp m
    obtain ⟨u, rfl⟩ := (h.parametrization b).onto t
    exact ⟨b, u, abs_le.mpr
      ⟨(h.parametrization b).strict.le_iff_le.mp ((h.left _).trans_le n.1),
       (h.parametrization b).strict.le_iff_le.mp (n.2.trans_eq (h.right _).symm)⟩, rfl⟩
  rintro ⟨b, t, m, rfl⟩
  exact trace_mem (h.interval b m) _ _ _

lemma smoothAt (b) {t : ℝ} (m : |t| ≤ 1) : SmoothAt R ambientSpace (h.arm b) t :=
  ((h.parametrization b).localDiffeoAt t).smoothAt.comp_smoothMap ((bend h.proper 1 b).smooth _
      (h.interval b m))

lemma imm (b) {t : ℝ} (m : |t| ≤ 1) : ImmersionAt R floorPlane (h.line b) t := by
  change ImmersionAt R floorPlane (shadow (branch w 1 b) ∘ h.parametrization b) _
  exact ((bend h.proper 1 b).flat.reg _ (h.interval b m)).comp
    ((h.parametrization b).localDiffeoAt t).immersionAt

lemma floor (b) {t} (m : |t| < 1) : h.line b t ∈ w.prism.floor :=
  (bend h.proper 1 b).inner
    ⟨(h.left _).symm.trans_lt ((h.parametrization b).strict (abs_lt.mp m).1),
     ((h.parametrization b).strict (abs_lt.mp m).2).trans_eq (h.right _)⟩

lemma meet : h.line true 0 = h.line false 0 :=
  (h.only _ (h.center _) _ (h.center _)).mpr ⟨rfl, rfl⟩

lemma exact_diagonal (b t) : h.interpolatedChart (diagonal b t) = h.line b t :=
  congrFun (plate_diagonal h.meet b) t

lemma zero (b) : h.interpolatedChart 0 = h.line b 0 := diagonal_zero b ▸ h.exact_diagonal b 0

lemma der (b) :
    deriv (h.line b) 0 =
      deriv (h.parametrization b) 0 • vel (branch w 1 b) (h.parametrization b 0) :=
  deriv.scomp _ ((smooth_base ((bend h.proper 1 b).smooth _
    (h.center b)).fst).self_of_nhds.differentiableAt (by decide)) ((h.parametrization b).diff _)

lemma pos :
    Manifold.Orientation.PreservesOrientationAt planeOrientation planeOrientation
      h.interpolatedChart (0 : Base) := by
  refine plate_pos (fun b => (h.imm b (by norm_num)).smoothAt) h.meet ?_
  rw [der, der, det_smul]
  exact mul_pos (mul_pos ((h.parametrization _).speed _) ((h.parametrization _).speed _)) h.sign

lemma same (b) {t u} (m : |t| ≤ 1) (n : |u| ≤ 1) (e : h.line b t = h.line b u) :
    t = u :=
  (h.parametrization b).inj ((bend h.proper 1 b).flat.inj (h.interval b m) (h.interval b n) e)

lemma near (b) {s : Set Base} (hs : s ∈ 𝓝 (0 : Base)) :
    ∀ᶠ x in 𝓝 (h.interpolatedChart 0), ∀ t, |t| ≤ 1 → h.line b t = x → diagonal b t ∈ s := by
  obtain ⟨u, l, o, m⟩ := mem_nhds_iff.mp hs
  have c : Continuous (diagonal b) :=
    continuous_iff_continuousAt.mpr fun _ => (diagonal_der ..).continuousAt
  have k := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).inter_right (o.preimage c).isClosed_compl
  have z := k.image_of_continuousOn (f := h.line b) (fun _ n =>
    (h.imm b (abs_le.mpr n.1)).smoothAt.continuous.continuousWithinAt)
  refine eventually_of_mem (z.isClosed.isOpen_compl.mem_nhds ?_) ?_
  · rintro ⟨t, ⟨n, v⟩, e⟩
    rw [h.zero b] at e
    rw [h.same b (abs_le.mpr n) (by norm_num) e] at v
    exact v (by simpa [diagonal_zero])
  rintro x hx t n e
  exact l (by_contra fun q => hx ⟨_, ⟨abs_le.mp n, q⟩, e⟩)

end CenteredParams

def cross : Set Base := {x | ∃ b t, |t| ≤ 1 ∧ x = diagonal b t}

lemma CenteredParams.inj_cross (h : CenteredParams w) : InjOn h.interpolatedChart cross := by
  have off {t u} (m : |t| ≤ 1) (n : |u| ≤ 1) (e : h.line true t = h.line false u) :
      diagonal true t = diagonal false u := by
    obtain ⟨a, b⟩ := (h.only _ (h.interval _ m) _ (h.interval _ n)).mp e
    rw [(h.parametrization _).inj a, (h.parametrization _).inj b, diagonal_zero, diagonal_zero]
  rintro _ ⟨b, t, m, rfl⟩ _ ⟨c, u, n, rfl⟩ e
  rw [h.exact_diagonal, h.exact_diagonal] at e
  cases b <;> cases c
  · rw [h.same _ m n e]
  · exact (off n m e.symm).symm
  · exact off m n e
  · rw [h.same _ m n e]

structure CrossingWindow (w : CrossingArcs) extends CenteredParams w where
  radius : ℝ
  radius_pos : 0 < radius
  small : 4*radius < 1
  pos_sq : ∀ x ∈ square (4*radius), Manifold.Orientation.PreservesOrientationAt planeOrientation planeOrientation toCenteredParams.interpolatedChart x
  floor_sq : MapsTo toCenteredParams.interpolatedChart (square (4*radius)) w.prism.floor
  inj : InjOn toCenteredParams.interpolatedChart (square (4*radius) ∪ cross)
  rounding : ℝ → ℝ
  rounded : SmoothedAbs (radius/4) rounding

lemma crossingWindow (g : w.Proper) : Nonempty (CrossingWindow w) := by
  obtain ⟨h⟩ := centeredParams g
  have a := LocalDiffeoAt.immersionAt h.pos.regular
  obtain ⟨u, m, j⟩ := a.local_inj
  have near :
      ∀ᶠ x in 𝓝 (0 : Base), Manifold.Orientation.PreservesOrientationAt planeOrientation
        planeOrientation h.interpolatedChart x ∧
      h.interpolatedChart x ∈ w.prism.floor ∧ x ∈ u ∧ ∀ y ∈ cross, h.interpolatedChart y = h.interpolatedChart x → y = x := by
    filter_upwards [h.pos.eventually, a.smoothAt.continuous.eventually (w.prism.floor_open.mem_nhds
      (by rw [h.zero true]; exact h.floor true (by norm_num))), m,
      a.smoothAt.continuous.eventually (eventually_all.mpr (fun b => h.near b m))] with x p l k t
    refine ⟨p, l, k, ?_⟩
    rintro _ ⟨b, s, n, rfl⟩ e
    exact j (t b s n (by rwa [h.exact_diagonal] at e)) k e
  obtain ⟨s, p, l, d⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    ((eventually_lt_nhds zero_lt_one).and (square_small near))).exists
  obtain ⟨r, rfl⟩ : ∃ r, s = 4*r := ⟨s/4, by ring⟩
  obtain ⟨f, hf⟩ := smoothedAbs_exists (by linarith : 0 < r/4)
  refine ⟨h, r, by linarith, l, fun _ n => (d n).1, fun _ n => (d n).2.1, ?_, f, hf⟩
  rintro x (k|k) y (n|n)
  · exact j (d k).2.2.1 (d n).2.2.1
  · exact fun e => ((d k).2.2.2 y n e.symm).symm
  · exact (d n).2.2.2 x k

  exact h.inj_cross k n

def projectedTrace (w : CrossingArcs) (i : Fin 3) : Set Base := Prod.fst '' w.trace i

lemma projectedTrace_eq (w : CrossingArcs) (i) :
    projectedTrace w i = ⋃ b, shadow (branch w i b) '' seg := by
  rw [projectedTrace, trace, image_iUnion]
  simp only [shadow, image_comp]

lemma diagonal_exists {x : Base} (e : |x.1| = |x.2|) :
    ∃ b, x = diagonal b x.1 := by
  rcases abs_eq_abs.mp e.symm with q|q
  · exact ⟨false, Prod.ext rfl q⟩
  exact ⟨true, Prod.ext rfl q⟩

namespace CrossingWindow
variable (a : CrossingWindow w)

def sheet (i : Fin 3) : Set Base := {x | x ∈ square 1 ∧ planarStencil a.rounding true i x}

def target (i : Fin 3) : Set Base := a.interpolatedChart '' a.sheet i

def hole : Set Base := a.interpolatedChart '' window (a.radius/4)

def image : Set Base := a.interpolatedChart '' square (4*a.radius)

lemma scale : a.radius/4 < 4*a.radius := by linarith [a.radius_pos]

lemma small' : a.radius/4 ≤ 1 := (a.scale.trans a.small).le

lemma hole_sub : window (a.radius/4) ⊆ square (4*a.radius) :=
  (window_sub _).trans (square_mono a.scale.le)

lemma lane_sheet (i b) {t} (m : |t| ≤ 1) : lane a.rounding i b t ∈ a.sheet i :=
  ⟨a.rounded.lane_square i b a.small' m, a.rounded.style_lane ..⟩

lemma sheet_one : a.sheet 1 = cross := by
  ext x
  constructor
  · rintro ⟨m, e⟩
    obtain ⟨b, h⟩ := diagonal_exists (x := x) e

    exact ⟨b, x.1, (mem_square.mp m).1, h⟩
  rintro ⟨b, t, m, rfl⟩
  exact a.lane_sheet 1 b m

lemma target_one : a.target 1 = projectedTrace w 1 := by
  rw [target, a.sheet_one]
  ext x
  constructor
  · rintro ⟨_, ⟨b, t, m, rfl⟩, rfl⟩
    exact ⟨_, a.trace_iff.mpr ⟨b, t, m, rfl⟩, (a.exact_diagonal b t).symm⟩
  · rintro ⟨y, m, rfl⟩
    obtain ⟨b, t, n, rfl⟩ := a.trace_iff.mp m
    exact ⟨_, ⟨b, t, n, rfl⟩, a.exact_diagonal b t⟩

lemma off {x} (m : x ∉ a.hole) (i) :
    x ∈ a.target i ↔ x ∈ a.target 1 := by
  constructor
  · rintro ⟨y, ⟨h, e⟩, rfl⟩
    exact ⟨y, ⟨h, (a.rounded.off_style (fun n => m ⟨_, n, rfl⟩) i).mp e⟩, rfl⟩
  rintro ⟨y, ⟨h, e⟩, rfl⟩
  exact ⟨y, ⟨h, (a.rounded.off_style (fun n => m ⟨_, n, rfl⟩) i).mpr e⟩, rfl⟩

lemma sheet_sub (i) : a.sheet i ⊆ square (4*a.radius) ∪ cross := by
  intro x m
  by_cases n : x ∈ window (a.radius/4)
  · exact Or.inl (a.hole_sub n)
  exact Or.inr (a.sheet_one ▸ (show x ∈ a.sheet 1 from
    ⟨m.1, (a.rounded.off_style n i).mp m.2⟩))

lemma read (i) {x} (m : x ∈ square (4*a.radius)) :
    a.interpolatedChart x ∈ a.target i ↔ planarStencil a.rounding true i x := by
  constructor
  · rintro ⟨y, h, e⟩
    rw [← a.inj (a.sheet_sub i h) (Or.inl m) e]
    exact h.2
  exact fun h => ⟨_, ⟨square_mono a.small.le m, h⟩, rfl⟩

lemma hole_iff {x} (m : x ∈ square (4*a.radius)) :
    a.interpolatedChart x ∈ a.hole ↔ x ∈ window (a.radius/4) := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨y, h, e⟩
  rwa [← a.inj (Or.inl (a.hole_sub h)) (Or.inl m) e]

lemma floor_lane (i b) {t} (m : |t| < 1) :
    a.interpolatedChart (lane a.rounding i b t) ∈ w.prism.floor := by
  rcases a.sheet_sub i (a.lane_sheet i b m.le) with h|⟨c,u,n,e⟩
  · exact a.floor_sq h
  have k := a.rounded.lane_window i b a.small' m
  rw [e] at k
  rw [e, a.exact_diagonal]
  exact a.floor c (mem_window.mp k).1

lemma lane_imm (i b) {t : ℝ} (m : |t| ≤ 1) :
    ImmersionAt R floorPlane (a.interpolatedChart ∘ lane a.rounding i b) t := by
  let f := lane a.rounding i b
  have r := a.rounded.lane_imm i b t
  by_cases h : f t ∈ square (4*a.radius)
  · exact (LocalDiffeoAt.immersionAt (a.pos_sq _ h).regular).comp r
  let g := Prod.fst ∘ f
  have v : ∀ᶠ u in 𝓝 t, ∃ c, f u = diagonal c (g u) := by
    filter_upwards [r.smoothAt.continuous.eventually
        ((square_compact _).isClosed.isOpen_compl.mem_nhds h)] with u n
    exact diagonal_exists ((a.rounded.off_style (fun k => n (a.hole_sub k)) i).mp
        (a.rounded.style_lane ..))
  obtain ⟨c, e⟩ := v.self_of_nhds
  have germ : f =ᶠ[𝓝 t] diagonal c ∘ g := by
    have ne : f t ≠ diagonal (!c) (g t) := by
      intro e'
      have z : g t = 0 := by
        have p := congrArg Prod.snd (e.symm.trans e')
        cases c <;> simp [diagonal] at p <;> linarith
      rw [e, z, diagonal_zero, mem_square] at h
      exact h (by simp [a.radius_pos.le])
    have d : ContinuousAt (diagonal (!c) ∘ g) t :=
      (diagonal_der ..).continuousAt.comp r.smoothAt.fst.continuous
    let : T2Space floorPlane.X := inferInstanceAs (T2Space Base)
    filter_upwards [v, (r.smoothAt.continuous.prodMk_nhds d).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds ne)] with u k n
    obtain ⟨q, p⟩ := k
    have : q = c ∨ q = !c := by cases q <;> cases c <;> simp
    rcases this with rfl|rfl
    · exact p
    · exact (n p).elim

  have s : SmoothAt R floorPlane (diagonal c) (g t) := by
    cases c
    · exact smoothAt_id.pair smoothAt_id
    exact smoothAt_id.pair smoothAt_id.neg
  have j := ImmersionAt.of_comp (r.congr germ) r.smoothAt.fst s
  have l : |g t| ≤ 1 := (mem_square.mp (a.lane_sheet i b m).1).1
  refine ((a.imm c l).comp j).congr ?_
  filter_upwards [germ] with u k
  exact (a.exact_diagonal c (g u)).symm.trans (congrArg _ k.symm)

def arc (i : Fin 3) (b : Bool) : ℝ → Base :=
  (a.interpolatedChart ∘ lane a.rounding i b) ∘ scaleInterval 1

lemma stick_chunk (i b) : EmbeddedArc floorPlane .edge (a.arc i b) :=
  ⟨fun _ m => (a.lane_imm i b (dial_le zero_lt_one m)).comp (dial_here zero_lt_one _).immersionAt,
   (a.inj.mono (a.sheet_sub i)).comp (a.rounded.lane_chunk zero_lt_one i b).inj
     (fun _ m => a.lane_sheet i b (dial_le zero_lt_one m))⟩

lemma stick_sep {i : Fin 3} (n : i ≠ 1) :
    Disjoint (a.arc i true '' seg) (a.arc i false '' seg) := by
  apply disjoint_left.mpr
  rintro _ ⟨t, h, rfl⟩ ⟨s, k, e⟩
  exact a.rounded.lane_sep n _ _ ((a.inj.mono (a.sheet_sub i))
    (a.lane_sheet i _ (dial_le zero_lt_one h)) (a.lane_sheet i _ (dial_le zero_lt_one k)) e.symm)

lemma target_eq_union (i) : a.target i = ⋃ b, a.arc i b '' seg := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨y, ⟨m, h⟩, rfl⟩
    obtain ⟨b, e⟩ := a.rounded.lane_of_style i h
    obtain ⟨t, k, p⟩ : track i y ∈ scaleInterval 1 '' seg :=
      (dial_image zero_lt_one).symm ▸ abs_le.mp (track_le i m)
    exact ⟨b, t, k, by simp [arc, p, e]⟩
  rintro ⟨b, t, m, rfl⟩
  exact ⟨_, a.lane_sheet i b (dial_le zero_lt_one m), rfl⟩

lemma tips (i b) :
    a.arc i b 0 = shadow (branch w i b) 0 ∧
    a.arc i b 1 = shadow (branch w i b) 1 := by
  have l c : a.interpolatedChart (lane a.rounding 1 c (-1)) = (branch w 1 c 0).1 := by
    simpa only [CenteredParams.line, CenteredParams.arm, shadow, comp_apply,
        a.left] using! a.exact_diagonal c (-1)
  have r c : a.interpolatedChart (lane a.rounding 1 c 1) = (branch w 1 c 1).1 := by
    simpa only [CenteredParams.line, CenteredParams.arm, shadow, comp_apply,
        a.right] using! a.exact_diagonal c 1
  obtain ⟨⟨n, o, p, q⟩, s, t, u, v⟩ := a.rounded.tips zero_lt_one a.small'
  obtain ⟨e, f, g, h⟩ := a.proper.later
  obtain ⟨e', f', g', h'⟩ := a.proper.earlier

  fin_cases i <;> cases b <;>
    simp [arc, dial_zero, dial_one, shadow, branch, n, o, p, q, s, t, u, v, l, r, e, f, g, h, e',
        f', g', h']

lemma pool_in : a.image ⊆ w.prism.floor := a.floor_sq.image_subset

lemma hole_in : a.hole ⊆ a.image := image_mono a.hole_sub

lemma pool_compact : IsCompact a.image :=
  (square_compact _).image_of_continuousOn
    (fun _ m => (LocalDiffeoAt.continuous (a.pos_sq _ m).regular).continuousWithinAt)

end CrossingWindow
end CrossingNormalization
end Diagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace CrossingNormalization
open Manifold.PlanarIsotopy

abbrev planeToComplex : Base ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
local instance : T2Space floorPlane.X := inferInstanceAs (T2Space Base)

lemma plane {u s t : Set Base} (b : BoundedDomain (planeToComplex '' u))
    (a : ProperCurve floorPlane u s) (a' : ProperCurve floorPlane u t)
    (g : MeetsBoundary u s) (g' : MeetsBoundary u t) (e : s =ᶠ[𝓝ˢ uᶜ] t)
    (pairs : ∀ x y, PairedEnds u s x y → PairedEnds u t x y) :
    IsotopicWithin floorPlane u s t := by
  have i x : ImmersionAt floorPlane ComplexPlane planeToComplex x :=
    LocalDiffeoAt.immersionAt (Manifold.Orientation.positive_complex.regular x)
  have j := planeToComplex.injective
  have c := planeToComplex.continuous
  have off {z : Set Base} : MapsTo planeToComplex (z \ u) (planeToComplex '' u)ᶜ :=
    fun _ m n => m.2 (j.mem_set_image.mp n)
  have dry : MapsTo planeToComplex.symm (planeToComplex '' u)ᶜ uᶜ :=
    fun _ m n => m ⟨_, n, planeToComplex.apply_symm_apply _⟩
  have inv (z : Set Base) : planeToComplex.symm '' (planeToComplex '' z) = z := by
    rw [← image_comp, show planeToComplex.symm ∘ planeToComplex =
        id from funext planeToComplex.symm_apply_apply, image_id]
  suffices d :
      IsotopicWithin ComplexPlane (planeToComplex '' u) (planeToComplex '' s)
        (planeToComplex '' t) by
    have f x : Skein.FramedFamily.LocalDiffeoAt ComplexPlane floorPlane planeToComplex.symm x :=
      (Manifold.Orientation.positive_complex.inverse planeToComplex.symm_apply_apply planeToComplex.surjective).regular x
    simpa only [inv] using! d.embed f planeToComplex.symm.injective
  refine match_properCurve b
    (a.image (fun x _ => i x) j.injOn (fun _ _ => j.mem_set_image))
    (a'.image (fun x _ => i x) j.injOn (fun _ _ => j.mem_set_image))
    (g.image c.continuousOn off) (g'.image c.continuousOn off) ?_ ?_

  · filter_upwards [(planeToComplex.symm.continuous.tendsto_nhdsSet dry).eventually e] with x h
    apply propext
    change x ∈ planeToComplex '' s ↔ x ∈ planeToComplex '' t
    rw [← planeToComplex.apply_symm_apply x, j.mem_set_image, j.mem_set_image]
    exact iff_of_eq h
  intro x y k
  have l := k.image planeToComplex.symm.continuous.continuousOn
    (fun _ h => dry h.2) planeToComplex.symm.injective.injOn
  rw [inv] at l
  rw [← planeToComplex.apply_symm_apply x, ← planeToComplex.apply_symm_apply y]
  exact (pairs _ _ l).image c.continuousOn off j.injOn

lemma basin_floor (k : Prism) : BoundedDomain (planeToComplex '' k.floor) := by
  apply boundedDomain_convex (planeToComplex.isOpenMap _ k.floor_open)
  · exact ((nonempty_Ioo.mpr k.x.lt).prod (nonempty_Ioo.mpr k.y.lt)).image _
  · exact ((convex_Ioo k.x.lo k.x.hi).prod (convex_Ioo k.y.lo k.y.hi)).linear_image
      planeToComplex.toLinearEquiv.toLinearMap
  · have c : IsCompact k.base := isCompact_Icc.prod isCompact_Icc
    exact (c.image planeToComplex.continuous).isBounded.subset (image_mono k.floor_sub)

lemma pairwise_of_bool {s : Bool → Set Base} (d : Disjoint (s true) (s false)) :
    Pairwise (Function.onFun Disjoint s) := by
  rintro (_|_) (_|_) n
  · exact (n rfl).elim
  · exact d.symm
  · exact d
  · exact (n rfl).elim

lemma paired {u : Set Base} (b : BoundedDomain (planeToComplex '' u)) {f g : Bool → ℝ → Base}
    (p : ∀ i, ProperArc floorPlane u (f i)) (q : ∀ i, ProperArc floorPlane u (g i))
    (d : Disjoint (f true '' seg) (f false '' seg))
    (d' : Disjoint (g true '' seg) (g false '' seg))
    (ends : ∀ i, g i 0 = f i 0 ∧ g i 1 = f i 1)
    (same : (⋃ i, f i '' seg) =ᶠ[𝓝ˢ uᶜ] (⋃ i, g i '' seg)) :
    IsotopicWithin floorPlane u (⋃ i, f i '' seg) (⋃ i, g i '' seg) := by
  have a := ProperCurve.iUnion (fun i => (p i).properCurve) (pairwise_of_bool d)
  refine plane b a (ProperCurve.iUnion (fun i => (q i).properCurve) (pairwise_of_bool d'))
    (MeetsBoundary.iUnion (fun i => (p i).meetsBoundary))
    (MeetsBoundary.iUnion (fun i => (q i).meetsBoundary)) same ?_
  intro x y k
  obtain ⟨i, h⟩ := mem_iUnion.mp k.1.1

  have eq := a.eq_component (p i).properCurve (p i).embeddedArc.connected.isPreconnected h
    (subset_iUnion (fun j => f j '' seg) i)
  have dry : g i '' seg \ u = f i '' seg \ u := by
    rw [(q i).ends_eq, (p i).ends_eq, (ends i).1, (ends i).2]
  have xg : x ∈ g i '' seg \ u := by rw [dry]; exact ⟨h,k.1.2⟩
  have yg : y ∈ g i '' seg \ u := by rw [dry,eq]; exact k.2.1
  exact ⟨⟨mem_iUnion.mpr ⟨i, xg.1⟩, xg.2⟩,
    ⟨(q i).embeddedArc.connected.isPreconnected.subset_connectedComponentIn xg.1
      (subset_iUnion (fun j => g j '' seg) i) yg.1, yg.2⟩, k.2.2⟩

variable {w : CrossingArcs}

namespace CrossingWindow
variable (a : CrossingWindow w)

lemma isotopic {i : Fin 3} (n : i ≠ 1)
    (near : projectedTrace w i =ᶠ[𝓝ˢ w.prism.floorᶜ] projectedTrace w 1) :
    IsotopicWithin floorPlane w.prism.floor (projectedTrace w i) (a.target i) := by
  have eq : projectedTrace w i =ᶠ[𝓝ˢ w.prism.floorᶜ] a.target i := by
    rw [← a.target_one] at near
    refine near.trans (eventually_of_mem (a.pool_compact.isClosed.isOpen_compl.mem_nhdsSet.mpr
      (compl_subset_compl.mpr a.pool_in)) (fun x m => ?_))
    exact propext (a.off (fun k => m (a.hole_in k)) i).symm

  rw [projectedTrace_eq, a.target_eq_union] at eq ⊢
  refine paired (basin_floor _) ?_ ?_ (a.proper.separate i n) (a.stick_sep n) (a.tips i) eq
  · intro b
    have h := bend a.proper i b
    exact ⟨h.flat, h.left, h.right, h.inner⟩
  intro b
  exact ⟨a.stick_chunk i b, (a.tips i b).1 ▸ (bend a.proper i b).left,
    (a.tips i b).2 ▸ (bend a.proper i b).right, fun _ m => a.floor_lane i b (dial_lt zero_lt_one m)⟩

end CrossingWindow

variable {M : OpenManifold 3} {o : Orientation.Field M}

abbrev Cast (o : Orientation.Field M) (L : Fin 3 → Ribbon M) (w : CrossingArcs) (f : Solid → M.X) :=
  RepresentsCrossing o (fun i => (L i).s) (fun i => (L i).v) w f

def ConsistentFraming (L : Fin 3 → Ribbon M) (x : M.X) : Prop :=
  ∀ i, x ∈ (L i).s → ∀ j, x ∈ (L j).s ∧ (L i).v x = (L j).v x

structure PlanarAdjustment (o : Orientation.Field M) (L : Fin 3 → Ribbon M) (w : CrossingArcs)
    (f : Solid → M.X)
    extends CrossingWindow w where
  cast : Cast o L w f
  core : Set Base
  compact : IsCompact core
  sub : core ⊆ w.prism.floor
  enough : toCrossingWindow.image ⊆ core
  consistentFraming : ∀ x ∈ w.prism.block, x.1 ∉ core → ConsistentFraming L (f x)
  q : Fin 3 → CompactIsotopy floorPlane
  within (i) : (q i).Within core
  final_image (i) : (q i).f 1 '' projectedTrace w i = toCrossingWindow.target i
  one : q 1 = CompactIsotopy.refl floorPlane

variable {L : Fin 3 → Ribbon M} {f : Solid → M.X}

lemma consistentFraming_near (h : Cast o L w f) :
    ∀ᶠ x in 𝓝ˢ (f '' w.prism.center)ᶜ, ConsistentFraming L x := by
  filter_upwards [eventually_all.mpr h.outside] with x e
  intro i m j
  have n := (e i).1.mp m
  exact ⟨(e j).1.mpr n, ((e i).2 n).trans ((e j).2 n).symm⟩

lemma consistentFraming_core (h : Cast o L w f) :
    ∃ k : Set Base, IsCompact k ∧ k ⊆ w.prism.floor ∧
      (∀ x ∈ w.prism.block, x.1 ∉ k → ConsistentFraming L (f x)) ∧
      ∀ i, projectedTrace w i =ᶠ[𝓝ˢ w.prism.floorᶜ] projectedTrace w 1 := by
  obtain ⟨u, op, sub, good⟩ := mem_nhdsSet_iff_exists.mp (consistentFraming_near h)
  have c : ContinuousOn f w.prism.block :=
    fun _ m => (h.smoothAt m).continuous.continuousWithinAt

  let k := Prod.fst '' (w.prism.block ∩ f ⁻¹' uᶜ)
  have cp : IsCompact k :=
    (w.prism.compact.of_isClosed_subset (c.preimage_isClosed_of_isClosed
      w.prism.compact.isClosed op.isClosed_compl) inter_subset_left).image continuous_fst
  have l : k ⊆ w.prism.floor := by
    rintro _ ⟨x, ⟨m, n⟩, rfl⟩
    obtain ⟨y, k, e⟩ := compl_subset_comm.mp sub n
    rw [← h.inj (w.prism.sub k) m e]
    exact k.1
  have ok (x) (m : x ∈ w.prism.block) (n : x.1 ∉ k) : ConsistentFraming L (f x) :=
    good (by_contra fun z => n ⟨x, ⟨m, z⟩, rfl⟩)
  have e {x : Base} (n : x ∉ k) {i j} (m : x ∈ projectedTrace w i) : x ∈ projectedTrace w j := by
    obtain ⟨y, t, rfl⟩ := m
    have b := h.proper.within i t
    exact ⟨_, (h.screen j _ b).mp (ok y b n i (h.maps t) j).1, rfl⟩
  exact ⟨_, cp, l, ok, fun _ => eventually_of_mem (cp.isClosed.isOpen_compl.mem_nhdsSet.mpr
    (compl_subset_compl.mpr l)) (fun _ n => propext ⟨e n, e n⟩)⟩

lemma planarAdjustment (h : Cast o L w f) : Nonempty (PlanarAdjustment o L w f) := by
  obtain ⟨a⟩ := crossingWindow h.proper
  obtain ⟨k, c, l, good, e⟩ := consistentFraming_core h
  have d (i) : ∃ q : CompactIsotopy floorPlane, q.f 1 '' projectedTrace w i = a.target i ∧
      (i = 1 → q = CompactIsotopy.refl floorPlane) ∧ q.Within w.prism.floor := by
    by_cases n : i = 1
    · subst i
      exact ⟨CompactIsotopy.refl _, (image_id _).trans a.target_one.symm, fun _ => rfl,
          CompactIsotopy.within_refl⟩
    obtain ⟨q, m, r⟩ := a.isotopic n (e i)
    exact ⟨q, r, fun x => (n x).elim, m⟩
  choose q endq one s g cp supp using d
  exact ⟨a, h, (a.image ∪ k) ∪ (⋃ i, s i),
    (a.pool_compact.union c).union (isCompact_iUnion cp),
    union_subset (union_subset a.pool_in l) (iUnion_subset g),
    fun _ x => Or.inl (Or.inl x),
    fun x m n => good x m (fun z => n (Or.inl (Or.inr z))),
    q, fun i => ⟨_, (subset_iUnion s i).trans subset_union_right, cp i, supp i⟩, endq, one 1 rfl⟩

end CrossingNormalization
end Diagram

end

end OAI.Geometry.ExoticSphere
