import OAI.Geometry.ExoticSphere.Diagram.CrossingHeight
import OAI.Geometry.ExoticSphere.Diagram.GraphDeformation

/-!
In a diagonal crossing chart the fitted strand profiles give a deformation from the crossing to the
standard local configuration.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

namespace ChartCoefficients

lemma profile (k : ℝ) (p : 0 < k) :
    ∃ h : ℝ → ℝ, (∀ x ≤ -k, h x = 0) ∧ (∀ x, k ≤ x → h x = 1/2) ∧
      (∀ x < 0, h x ∈ Ico 0 (1/4)) ∧ (∀ x, 0 < x → h x ∈ Ioc (1/4) (1/2)) ∧
      h 0 = 1/4 ∧ 0 < deriv h 0 ∧ ∀ x, SmoothAt R R h x := by
  obtain ⟨f, s, m, l, r⟩ := real_bump (u := Iic 0) (v := Ici k)
    isClosed_Iic isClosed_Ici (disjoint_left.mpr (fun _ a b => p.not_ge (b.trans a)))
  have lo {x} (n : x ≤ 0) : f x = 0 := (l.filter_mono (nhds_le_nhdsSet n)).eq_of_nhds
  have hi {x} (n : k ≤ x) : f x = 1 := (r.filter_mono (nhds_le_nhdsSet n)).eq_of_nhds
  let a : ℝ := 1 / (8*k)
  have ap : 0 < a := by unfold a; positivity
  have ak : a*k = 1/8 := by unfold a; field_simp [p.ne']
  let g := fun x : ℝ => 1/4 + a*x
  let h := fun x : ℝ => mix (f x) (mix (f (-x)) (g x) 0) (1/2)

  have e : h =ᶠ[𝓝 (0 : ℝ)] g := by
    have l' := l.filter_mono (nhds_le_nhdsSet (show (0 : ℝ) ≤ 0 from le_rfl))
    have t : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
    filter_upwards [l', t.eventually l'] with x i j
    simp [h, mix, i, j]
  have L x (n : x ≤ -k) : h x = 0 := by simp [h,lo (n.trans (by linarith)),hi (le_neg.mpr n),mix]
  have right_eq x (n : k ≤ x) : h x = 1/2 := by simp [h,hi n,mix]
  refine ⟨h, L, right_eq, ?_, ?_, by rw [e.eq_of_nhds]; simp [g], ?_, ?_⟩
  · intro x n
    rcases le_or_gt x (-k) with q|q
    · rw [L x q]; norm_num
    have e : h x = mix (f (-x)) (g x) 0 := by simp [h,lo n.le,mix]
    rw [e]
    have b : g x ∈ Ico 0 (1/4) := by constructor <;> dsimp [g] <;> nlinarith
    exact mix_convex (convex_Ico ..) (m _) b (by norm_num)
  · intro x n
    rcases le_or_gt k x with q|q
    · rw [right_eq x q]; norm_num
    have e : h x = mix (f x) (g x) (1/2) := by simp [h,lo (show -x ≤ 0 by linarith),mix]
    rw [e]
    exact mix_convex (convex_Ioc ..) (m _) (by constructor <;> dsimp [g] <;> nlinarith) (by norm_num)

  · rw [e.deriv_eq, (((hasDerivAt_id' _).const_mul a).const_add (1/4)).deriv, mul_one]
    exact ap
  · intro x
    exact mix_smoothAt (s x)
      (mix_smoothAt (smoothAt_id.neg.comp_smoothMap (s _))
        ((smoothAt_const (1/4 : ℝ) (B := R)).add ((smoothAt_const a).mul smoothAt_id))
        (smoothAt_const _))
      (smoothAt_const _)

lemma bendProfile_of_embeddedCircle (d : ℝ → ℝ) (w : SmoothedAbs (1/4) d) :
    ∃ m : BendProfile, m.roundedAbs = d := by
  have e x (l : 1/4 ≤ |x|) : d x = |x| := w.collar x (by linarith)
  have j x (l : |x| ≤ 1/4) : d x ≤ 1/4 := by
    rcases l.eq_or_lt with q|q
    · rw [e x q.ge, q]
    exact (w.small x q).le
  obtain ⟨y, mem, g⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : -(1/4 : ℝ) ≤ 1/4)) (f := d)
    (fun x _ => (w.smooth x).continuous.continuousWithinAt)
  let k := d y / 2
  have kp : 0 < k := half_pos (w.pos _)
  have kd x : k < d x := by
    apply (half_lt_self (w.pos y)).trans_le
    rcases le_total |x| (1/4) with l|l
    · exact g (abs_le.mp l)
    rw [e _ l]
    exact (j _ (abs_le.mpr mem)).trans l
  obtain ⟨h, L, H, N, P, Z, D, S⟩ := profile k kp

  obtain ⟨f, u, M, l, r⟩ := real_bump isClosed_Iic isClosed_Ici
    (show Disjoint (Iic (1/4 : ℝ)) (Ici (1/2)) from disjoint_left.mpr
      (fun _ a b => (by norm_num : (1/4:ℝ) < 1/2).not_ge (b.trans a)))
  let s := fun x => mix (f (d x)) 2 (2*d x)
  have lo x (n : |x| ≤ 1/4) : s x = 2 := by
    have v : f (d x) = 0 := (l.filter_mono (nhds_le_nhdsSet (j x n))).eq_of_nhds
    simp [s, v, mix]
  have hi x (n : 1/2 ≤ |x|) : s x = 2*|x| := by
    have v : f |x| = 1 := (r.filter_mono (nhds_le_nhdsSet n)).eq_of_nhds
    simp [s, e x (by linarith), v, mix]
  have bounds x (n : |x| ≤ 1) : s x ∈ Icc (max (1/2) (2*|x|)) 2 := by
    have t : 2 ∈ Icc (max (1/2) (2*|x|)) 2 := ⟨max_le (by norm_num) (by linarith),le_rfl⟩
    rcases le_total |x| (1/4) with q|q
    · rwa [lo _ q]
    exact mix_convex (convex_Icc ..) (M _) t (by rw [e x q]; exact ⟨max_le
      (by linarith) le_rfl,by linarith⟩)

  have bot x : 1/2 ≤ s x ∧ 2*|x| ≤ s x := by
    rcases le_total |x| 1 with n|n
    · exact max_le_iff.mp (bounds _ n).1
    rw [hi _ (by linarith)]
    exact ⟨by linarith, le_rfl⟩
  exact ⟨⟨d, s, k, kd, w.even, e, j, hi, fun x l => (bounds x l).2,
    fun x => (bot x).1, fun x => (bot x).2, kp, w.smooth,
    fun x => mix_smoothAt ((w.smooth x).comp_smoothMap (u _)) (smoothAt_const _)
      ((smoothAt_const (B := R) (2 : ℝ)).mul (w.smooth x)),
    h, L, H, N, P, Z, D, S⟩, rfl⟩

lemma bendProfile {d : ℝ → ℝ} {r : ℝ} (p : 0 < r) (w : SmoothedAbs (r/4) d) :
    ∃ m : BendProfile, ∀ x, d (r*x) = r * m.roundedAbs x := by
  let g := fun x => r⁻¹ * d (r*x)
  have n : SmoothedAbs (1/4) g := by
    refine ⟨fun x => (smoothAt_const (B := R) (r⁻¹ : ℝ)).mul
      (((smoothAt_const r (B := R)).mul smoothAt_id).comp_smoothMap (w.smooth _)),
      fun x => by simp [g,w.even],fun x => mul_pos (inv_pos.mpr p) (w.pos _),
      ?_, ?_⟩
    · intro x l
      have t : (r/4)/2 ≤ |r*x| := by rw [abs_mul,abs_of_pos p]; nlinarith
      dsimp [g]; rw [w.collar _ t, abs_mul, abs_of_pos p, inv_mul_cancel_left₀ p.ne']

    · intro x l
      dsimp [g]
      rw [inv_mul_lt_iff₀ p, ← mul_div_assoc, mul_one]
      exact w.small _ (by rw [abs_mul, abs_of_pos p]; nlinarith)
  obtain ⟨m, e⟩ := bendProfile_of_embeddedCircle g n
  exact ⟨m, fun x => by rw [e]; dsimp [g]; rw [mul_inv_cancel_left₀ p.ne']⟩

lemma safe_norm {v} (l : ‖v‖ < 1) : safe v := fun i => (coord_bound v i).trans_lt l

lemma blend_ne {t} (r : t ∈ seg) {u v a b : Skein.Euclidean 2} (i)
    (f : u i < v i) (g : a i < b i) :
    blend t u a ≠ blend t v b := by
  have l : 0 < (1-t)*(v i-u i)+t*(b i-a i) :=
    mix_convex (convex_Ioi (0 : ℝ)) r (sub_pos.mpr f) (sub_pos.mpr g)
  intro e
  have z := congrArg (fun v : Skein.Euclidean 2 => v i) e
  change (1-t)*u i + t*a i = (1-t)*v i + t*b i at z
  linarith!

variable (m : BendProfile)

def top : PairPlan := fun b x => horizontalNormal (sideSign b * (m.roundedAbs x / m.stretch x))

lemma safe_top (b x) : safe (top m b x) := by
  apply safe_norm
  rw [top, norm_y, abs_mul, abs_sideSign, one_mul, abs_of_pos (div_pos (m.roundedAbs_pos x)
        (m.stretch_pos x)),
    div_lt_one (m.stretch_pos _)]
  rcases le_total |x| (1/4) with n|n
  · linarith [m.roundedAbs_le _ n, m.stretch_ge x]
  rw [m.roundedAbs_eq _ n]
  linarith [m.stretch_big x]

lemma top_right (b x) (l : 1/2 ≤ |x|) : top m b x = strandCenter b := by
  rw [top, m.roundedAbs_eq _ (by linarith), m.stretch_eq _ l, strandCenter, rowHeight,
    show |x| / (2 * |x|) = 1/2 by rw [div_eq_iff (by linarith)]; ring]

lemma graphDeformation_top : GraphDeformation (top m) (fun b _ => strandCenter b) where
  dom_f b x _ := by
    unfold top horizontalNormal
    simp_rw [div_eq_mul_inv]
    exact (((smoothAt_const (B := R) (sideSign b)).mul ((m.smooth_roundedAbs _).mul
      ((m.smooth_stretch _).inv (m.stretch_pos x).ne'))).pair (smoothAt_const (B := R) (0 : ℝ))).comp_smoothMap (smoothAt_zip _)
  dom_g _ _ _ := smoothAt_const _
  safe_f _ _ _ := safe_top m _ _
  safe_g _ _ _ := safe_norm (by rw [norm_strandCenter]; norm_num)
  agree _ _ _ := top_right m _ _
  inj t x r _ := by
    refine Bool.injective_iff.mpr (blend_ne r 0 ?_ ?_)
    · change -1 * (m.roundedAbs x / m.stretch x) < 1 * _
      linarith [div_pos (m.roundedAbs_pos x) (m.stretch_pos x)]
    · change rowHeight false < rowHeight true
      norm_num [rowHeight, sideSign]

lemma entryPoint_on_top (b) : follows (top m) (entryPoint b) :=
  ⟨b, (top_right m b _ (by norm_num [axisCoord])).symm⟩

lemma follows_top (p : Solid) :
    follows (top m) p ↔ |m.stretch (axisCoord p) * p.1.2| = m.roundedAbs (axisCoord p) ∧ p.2 = 0 := by
  have l : |p.1.2| = m.roundedAbs (axisCoord p) / m.stretch (axisCoord p) ↔ |m.stretch (axisCoord p) * p.1.2| = m.roundedAbs (axisCoord p) := by
    rw [eq_div_iff (m.stretch_pos _).ne', abs_mul, abs_of_pos (m.stretch_pos _), mul_comm]

  rw [← l, abs_eq (div_nonneg (m.roundedAbs_pos _).le (m.stretch_pos _).le)]
  simp [follows, top, horizontalNormal, sideSign, normalCoords]
  tauto

def dive (z : Bool → ℝ → ℝ) : PairPlan :=
  fun b x => zip2 (sideSign b * (-x / m.stretch x), z b x)

lemma graphDeformation_dive {e} {z : Bool → ℝ → ℝ}
    (s : ∀ b, ∀ x : ℝ, |x| ≤ 1 → SmoothAt R R (z b) x)
    (bnd : ∀ b x, |x| ≤ 1 → |z b x| < 1)
    (l : ∀ b x, |x| ≤ 1 → 1/2 ≤ |x| → z b x = 0)
    (gap : z (!e) 0 < z e 0) :
    GraphDeformation (dive m z) (m.twistedCenter e) where
  dom_f b x k := by
    unfold dive
    simp_rw [div_eq_mul_inv]
    exact (((smoothAt_const (B := R) (sideSign b)).mul (smoothAt_id.neg.mul
      ((m.smooth_stretch _).inv (m.stretch_pos x).ne'))).pair (s b x k)).comp_smoothMap (smoothAt_zip _)
  dom_g _ _ _ := m.smoothAt_twistedCenter ..
  safe_f b x k i := by
    fin_cases i
    · change |sideSign b * (-x / m.stretch x)| < 1
      rw [abs_mul, abs_sideSign, one_mul, abs_div, abs_neg, abs_of_pos (m.stretch_pos x),
          div_lt_one (m.stretch_pos x)]
      linarith [m.stretch_big x, m.stretch_pos x]
    exact bnd b x k
  safe_g _ _ _ := safe_norm (by rw [m.norm_twistedCenter]; norm_num)

  agree b x k w := by
    rw [dive, l b _ k w]
    rcases le_abs.mp w with p|p
    · have : -x / m.stretch x = -(1/2) := by
        rw [div_eq_iff (m.stretch_pos x).ne', m.stretch_eq _ w, abs_of_pos (by linarith)]
        ring
      rw [this, m.twistedCenter_east _ _ _ (m.k_half.trans p), strandCenter, rowHeight,
          sideSign_not, neg_mul, mul_neg]
    · have : -x / m.stretch x = 1/2 := by
        rw [div_eq_iff (m.stretch_pos x).ne', m.stretch_eq _ w, abs_of_neg (by linarith)]
        ring
      rw [this, m.twistedCenter_west _ _ _ (le_neg.mp (m.k_half.trans p))]
  inj t x r _ := by
    apply Bool.injective_iff.mpr
    have n : m.twistedCenter e false x 0 = -(m.twistedCenter e true x 0) :=
      congrArg (fun v : Skein.Euclidean 2 => v 0) (m.twistedCenter_not e true x)
    rcases lt_trichotomy x 0 with a|a|a
    · exact blend_ne r 0
        (show -1 * (-x / m.stretch x) < 1 * _ by linarith [div_pos (neg_pos.mpr a) (m.stretch_pos x)])
        (by linarith [m.twistedCenter_left e x a])
    · subst x
      cases e
      · refine (blend_ne r 1 ?_ ?_).symm
        · exact gap
        · rw [(m.twistedCenter_zero ..).2, (m.twistedCenter_zero ..).2]; norm_num [rowHeight, sideSign]

      · refine blend_ne r 1 ?_ ?_
        · exact gap
        · rw [(m.twistedCenter_zero ..).2, (m.twistedCenter_zero ..).2]; norm_num [rowHeight, sideSign]
    · refine (blend_ne r 0 ?_ ?_).symm
      · change 1 * (-x / m.stretch x) < -1 * _
        linarith [div_neg_of_neg_of_pos (neg_neg_of_pos a) (m.stretch_pos x)]
      · linarith [m.twistedCenter_right e x a]

end ChartCoefficients
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

/-! ## Setting the field in a diagonal `CrossingBump` -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open CrossingNormalization

abbrev exitPoint := point (3/4) (rowHeight false) 0

variable {M : OpenManifold 3} {o : Orientation.Field M} {z : Fin 3 → Ribbon M}

def Parted (c : Chart o) (b : Ribbon M) :=
  c.f exitPoint ∉ connectedComponentIn b.s (c.f (entryPoint false))

namespace DiagonalChart
open ChartCoefficients

def axis (e : Bool) (x y : ℝ) : Base := if e then (x, y) else (-y, x)

variable (a : CrossingBump o z) (m : BendProfile) (e : Bool)

def floor (p : Base) := axis e (a.radius*p.1) (a.radius*(m.stretch p.1*p.2))

def lift (p : Solid) : Solid := (floor a m e p.1, p.2)

lemma inj : Injective (lift a m e) := by
  rintro ⟨⟨x, y⟩, h⟩ ⟨⟨u, v⟩, k⟩ t
  have l : x = u ∧ m.stretch x * y = m.stretch u * v ∧ h = k := by
    cases e <;> simp [lift, floor, axis, a.radius_pos.ne'] at t <;> tauto
  obtain ⟨rfl, w, rfl⟩ := l
  rw [mul_left_cancel₀ (m.stretch_pos _).ne' w]

lemma within {p} (h : p ∈ cube.block) : lift a m e p ∈ band a.radius := by
  have t : |a.radius*p.1.1| ≤ a.radius := by
    rw [abs_mul, abs_of_pos a.radius_pos]
    exact mul_le_of_le_one_right a.radius_pos.le (axle_le h)

  have u : |a.radius*(m.stretch p.1.1*p.1.2)| ≤ a.radius*2 := by
    rw [abs_mul, abs_of_pos a.radius_pos, abs_mul, abs_of_pos (m.stretch_pos _)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right
      (m.stretch_pos p.1.1).le (abs_le.mpr h.1.2)).trans (m.stretch_le _ (axle_le h))) a.radius_pos.le
  refine ⟨mem_square.mpr ?_, h.2⟩
  cases e <;> dsimp [lift, floor, axis] <;> (try rw [abs_neg]) <;>
    constructor <;> linarith [a.radius_pos]

lemma positive (p : Base) :
    Manifold.Orientation.PreservesOrientationAt planeOrientation planeOrientation
      (floor a m e) p := by
  have s : ContDiff ℝ ∞ m.stretch := contDiff_iff_contDiffAt.mpr
    (fun x => ((smoothAt_self_iff ..).mp (m.smooth_stretch x)).self_of_nhds)
  have st : ContDiff ℝ ∞ (floor a m e) := by
    cases e <;> unfold floor axis <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  refine xy_positive (Eventually.of_forall fun _ => st.contDiffAt) ?_
  obtain ⟨x, y⟩ := p
  have dx := (st.differentiable (by decide) (x, y)).hasFDerivAt
  have hx := dx.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hy := dx.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

  have c := ((hasDerivAt_id' x).const_mul a.radius)
  have d := (((s.differentiable (by decide) x).hasDerivAt.mul_const y).const_mul a.radius)
  have v := hasDerivAt_const y (a.radius*x)
  have w := (((hasDerivAt_id' y).const_mul (m.stretch x)).const_mul a.radius)
  rw [det_pair]
  cases e
  · rw [hx.unique (d.neg.prodMk c), hy.unique (w.neg.prodMk v)]
    simp only [det, mul_one, mul_zero, mul_neg, sub_neg_eq_add, zero_add]
    exact mul_pos a.radius_pos (mul_pos a.radius_pos (m.stretch_pos _))
  · rw [hx.unique (c.prodMk d), hy.unique (v.prodMk w)]
    simp only [det, mul_one, mul_zero, sub_zero]
    exact mul_pos a.radius_pos (mul_pos a.radius_pos (m.stretch_pos _))

lemma posLift (p) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation spaceOrientation (lift a m e) p :=
  (positive a m e p.1).prod ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.realOrientation).pointwise p.2)

def field : OrientedCubeChart o where
  f := a.chart ∘ lift a m e
  positive p h := (posLift a m e p).comp (a.positive _ (within _ _ _ h))
  inj := a.inj.comp (inj a m e).injOn (fun _ h => within a m e h)

lemma high (i p) (h : p ∈ cube.block) (v : (field a m e).f p ∈ (z i).s) :
    (z i).v ((field a m e).f p) = derivAt ambientSpace M (field a m e).f p vertical := by
  have s := LocalDiffeoAt.smoothAt (posLift a m e p).regular
  have r : derivAt ambientSpace ambientSpace (lift a m e) p Diagram.vertical = vertical := by
    simpa using vertical_affine s (c := floor a m e p.1) (b := 0) (r := 1)
      (fun _ => by rw [one_mul, zero_add]; rfl)
  dsimp [field]
  have l := within a m e h
  rw [a.up _ _ l v, (LocalDiffeoAt.smoothAt (a.positive _ l).regular).d_comp s]
  exact congrArg (derivAt ambientSpace M a.chart _) r.symm

lemma covers_in (p q h : ℝ)
    (l : |p| ≤ a.radius/4) (u : |q| ≤ a.radius/4) (b : h ∈ sides.cl) :
    a.chart (axis e p q, h) ∈ (field a m e).f '' centralSlab := by
  let x := p/a.radius
  let y := (q/a.radius)/m.stretch x
  have t : |x| ≤ 1/4 := by
    rw [show x = _ from rfl, abs_div, abs_of_pos a.radius_pos, div_le_iff₀ a.radius_pos]
    linarith
  have v : |y| ≤ 1 := by
    rw [show y = _ from rfl, abs_div, abs_of_pos (m.stretch_pos _), div_le_iff₀ (m.stretch_pos _),
      abs_div, abs_of_pos a.radius_pos, div_le_iff₀ a.radius_pos]
    nlinarith [a.radius_pos, m.stretch_ge x]

  refine ⟨point x y h, ⟨⟨⟨abs_le.mp (t.trans (by norm_num)), abs_le.mp v⟩, b⟩,
    t.trans (by norm_num)⟩,?_⟩
  have r : a.radius*x = p := by dsimp [x]; field_simp [a.radius_pos.ne']
  have w : a.radius*(m.stretch x*y) = q := by dsimp [y]; field_simp [a.radius_pos.ne',(m.stretch_pos x).ne']
  simp [field, lift, floor, r, w]

lemma same (i j) : Change (field a m e) (z i) (z j) := by
  have sub : a.chart '' (square (a.radius/4) ×ˢ sides.cl) ⊆ (field a m e).f '' centralSlab := by
    rintro _ ⟨⟨⟨p, q⟩, h⟩, ⟨n, b⟩, rfl⟩
    have ⟨l, u⟩ := mem_square.mp n
    cases e
    · simpa [axis] using covers_in a m false q (-p) h u (by rwa [abs_neg]) b
    · exact covers_in a m true p q h l u b
  intro x n
  have k := a.off x (fun v => n (sub v))
  by_cases m : x ∈ (z i).s
  · exact (k i m j).2
  rw [(z i).zero _ m, (z j).zero x (fun y => m (k j y i).1)]

def smoothingIndex (e : Bool) : Fin 3 := if e then 0 else 2

lemma print_flat {i} (n : i ≠ 1) (p) (h : p ∈ cube.block) :
    (field a m e).f p ∈ (z i).s ↔ planarStencil a.rounding true i (floor a m e p.1) ∧ p.2 = 0 := by
  dsimp [field]
  rw [a.support_iff _ _ (within a m e h)]
  constructor
  · rintro ⟨b, t, q⟩
    change planarStencil _ _ _ (lift a m e p).1 ∧ (lift a m e p).2 = _
    rw [q]
    exact ⟨a.rounded.style_lane .., a.level _ _ _ (Or.inl n)⟩
  rintro ⟨l, k⟩
  obtain ⟨b, q⟩ := a.rounded.lane_of_style _ l
  exact ⟨b, _, Prod.ext q.symm (k.trans (a.level _ _ _ (Or.inl n)).symm)⟩

variable {a m} (matchD : ∀ x, a.rounding (a.radius*x) = a.radius*m.roundedAbs x)

include matchD in
lemma throughLanes :
    SupportedInCube (field a m e) (z (DiagonalChart.smoothingIndex e)) (follows (top m)) where
  up := high a m e _
  support_iff p h := by
    rw [print_flat a m e (by cases e <;> decide) p h, follows_top]
    cases e <;>
      simp [DiagonalChart.smoothingIndex, planarStencil, Diagram.smoothingIndex, floor, axis,
          axisCoord, abs_mul, abs_of_pos a.radius_pos,
        matchD, a.radius_pos.ne']

include matchD in
lemma bent :
    SupportedInCube (field a m e) (z (DiagonalChart.smoothingIndex (!e))) m.smoothingSupport where
  up := high a m e _
  support_iff p h := by
    rw [print_flat a m e (by cases e <;> decide) p h]
    cases e <;>
      simp [DiagonalChart.smoothingIndex, planarStencil, Diagram.smoothingIndex, floor, axis,
          BendProfile.smoothingSupport, axisCoord, abs_mul,
        abs_of_pos a.radius_pos, a.rounded.even, matchD, a.radius_pos.ne']

variable (a m)

def strandIndex (e b : Bool) := if e then b else !b

def first (b : Bool) (x : ℝ) := if e then a.radius*x else sideSign b*(a.radius*x)

def height (b : Bool) (x : ℝ) := a.branchHeight 1 (strandIndex e b) (first a e b x)

lemma size (b x) : |first a e b x| = a.radius*|x| := by
  cases e <;> simp [first,abs_mul,abs_sideSign,abs_of_pos a.radius_pos]

lemma bound (b x) (l : |x| ≤ 1) : |first a e b x| ≤ 4*a.radius := by
  rw [size]; nlinarith [a.radius_pos]

lemma drop : GraphDeformation (dive m (height a e)) (m.twistedCenter e) := by
  apply graphDeformation_dive
  · intro b x l
    have h := (smoothAt_const a.radius (B := R)).mul (smoothAt_id (x := x))
    have s : SmoothAt R R (first a e b) x := by
      cases e
      · exact (smoothAt_const (sideSign b) (B := R)).mul h
      · exact h
    exact s.comp_smoothMap (a.smooth 1 _ _ (bound a e b x l))
  · exact fun b x l => a.bound _ _ _ (bound a e b x l)
  · intro b x l n
    exact a.level _ _ _ (Or.inr ⟨by rw [size]; nlinarith [a.radius_pos], bound _ _ _ _ l⟩)
  · cases e <;> simpa [height,strandIndex,first] using a.gap

lemma mem_crossing_lane (p : Base) (b : Bool) (t : ℝ) :
    floor a m e p = lane a.rounding 1 (strandIndex e b) t ↔
      p.2 = sideSign b * (-p.1 / m.stretch p.1) ∧ t = first a e b p.1 := by
  have J := a.radius_pos.ne'
  have K := (m.stretch_pos p.1).ne'
  cases e <;> cases b <;>
    simp only [floor,axis,lane,strandIndex,first,sideSign,Bool.not_false,Bool.not_true,
      ↓reduceIte, Prod.mk.injEq, one_mul, neg_mul, Bool.false_eq_true, ← neg_div, eq_div_iff K]

  all_goals
    constructor
    · rintro ⟨h, k⟩
      exact ⟨mul_left_cancel₀ J (by linarith only [h, k]), by linarith only [h, k]⟩
    · rintro ⟨h, k⟩
      have l := congrArg (fun x => a.radius*x) h
      constructor <;> linarith only [l, k]

lemma cross : SupportedInCube (field a m e) (z 1) (follows (dive m (height a e))) where
  up := high a m e _
  support_iff p h := by
    dsimp [field]
    rw [a.support_iff _ _ (within a m e h)]
    constructor
    · rintro ⟨j, t, Q⟩
      obtain ⟨b, rfl⟩ : ∃ b, strandIndex e b = j :=
        ⟨strandIndex e j, by cases e <;> cases j <;> rfl⟩
      obtain ⟨l, rfl⟩ := (mem_crossing_lane a m e p.1 b t).mp (congrArg Prod.fst Q)
      have k := congrArg Prod.snd Q
      exact ⟨b, congrArg zip2 (Prod.ext l k)⟩
    · rintro ⟨b, w⟩
      have l := congrArg (fun v : Skein.Euclidean 2 => v 0) w
      have k := congrArg (fun v : Skein.Euclidean 2 => v 1) w
      exact ⟨_, _, Prod.ext ((mem_crossing_lane a m e p.1 b _).mpr ⟨l, rfl⟩) k⟩

variable {a m e}

lemma edge {c : OrientedCubeChart o} {i j : Ribbon M} {S T}
    (u : SupportedInCube c i S) (v : SupportedInCube c j T) (same : Change c i j)
    (s : ∀ p, S p → ‖normalCoords p‖ ≤ 1) (t : ∀ p, T p → ‖normalCoords p‖ ≤ 1) :
    Away c.cylinderChart i j := by
  intro y n
  by_cases l : y ∈ c.f '' centralSlab
  swap; · exact same l
  obtain ⟨p, ⟨h, k⟩, rfl⟩ := l
  have m (w : ‖normalCoords p‖ ≤ 1) : False :=
    n ⟨p, ⟨⟨axle_le h, w⟩, k⟩, rfl⟩
  rw [i.zero _ (fun x => m (s _ ((u.support_iff _ h).mp x))),
    j.zero _ (fun x => m (t _ ((v.support_iff _ h).mp x)))]

variable [T2Space M.X]

include matchD in
lemma crossingAndResolution (e : Bool) :
    let c := (field a m e).cylinderChart
    ∃ A P, CrossingAndResolution 1 c m e A P (z (DiagonalChart.smoothingIndex (!e))) ∧
      Ribbon.Isotopic (z (DiagonalChart.smoothingIndex e)) A ∧ Ribbon.Isotopic (z 1) P ∧
      (Split c (z (DiagonalChart.smoothingIndex e)) → Split c A) := by
  have u := throughLanes e matchD
  have b := bent e matchD
  have p := DiagonalChart.cross a m e
  have W := graphDeformation_top m
  have V := drop a m e

  have f : ∀ p, ThroughLanes p → ‖normalCoords p‖ ≤ 1 := by
    rintro p ⟨b, h⟩; rw [h, norm_strandCenter]; norm_num
  refine ⟨_, _, ⟨(W.supportedInCube u).supportInChart, (V.supportedInCube p).supportInChart,
        b.supportInChart, ?_, ?_⟩,
    W.move u, V.move p, W.after_split u (entryPoint_on_top m)⟩
  · refine edge (W.supportedInCube u) (V.supportedInCube p)
      ((W.change u).symm.trans ((same a m e _ _).trans (V.change p))) f ?_
    rintro p ⟨b, h⟩; rw [h, m.norm_twistedCenter]; norm_num
  · exact edge (W.supportedInCube u) b ((W.change u).symm.trans (same a m e _ _)) f
      (fun _ h => (m.B_norm h).trans (by norm_num))

omit [T2Space M.X] in
lemma dual : Parted (field a m true).cylinderChart (z 2) →
    Split (field a m false).cylinderChart (z 2) := by
  have h : lift a m false (entryPoint false) = lift a m true exitPoint := by
    norm_num [lift, floor, axis, exitPoint, entryPoint, rowHeight, sideSign,
      m.stretch_eq _ (by norm_num : (1/2:ℝ) ≤ |3/4|),
      m.stretch_eq _ (by norm_num : (1/2:ℝ) ≤ |-(3/4)|)]

  have k : lift a m false (entryPoint true) = lift a m true (entryPoint false) := by
    norm_num [lift, floor, axis, entryPoint, rowHeight, sideSign,
      m.stretch_eq _ (by norm_num : (1/2:ℝ) ≤ |-(3/4)|)]
  dsimp [Split, Parted, OrientedCubeChart.cylinderChart, field]
  rw [h, k]
  exact id

end DiagonalChart

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
