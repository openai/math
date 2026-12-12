import OAI.Geometry.ExoticSphere.Diagram.FramedTubes

/-!
An oriented tube follows the curved smoothing and agrees with the prescribed strand framing at both
ends.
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

lemma sideSign_sideSign (a) (x : ℝ) : sideSign a * (sideSign a * x) = x := by
  cases a <;> simp [sideSign]

def radialFactor (v : Skein.Euclidean 2) : ℝ := 1 - 2 * v 1

lemma radialFactor_zero : radialFactor 0 = 1 := by simp [radialFactor]

lemma smoothAt_radialFactor (x) : SmoothAt (TangleCategory.Euclidean 2) R radialFactor x :=
  (smoothAt_const (B := R) (1 : ℝ)).sub
    ((smoothAt_const (B := R) (2 : ℝ)).mul (smoothAt_unzip x).snd)

lemma smoothAt_divide {n} {A : OpenManifold n} {x : A.X} {f g : A.X → ℝ}
    (a : SmoothAt A R f x) (b : SmoothAt A R g x) (ne : g x ≠ 0) :
    SmoothAt A R (fun y => f y / g y) x := by
  simp_rw [div_eq_mul_inv]; exact a.mul (b.inv ne)

namespace BendProfile
variable (m : BendProfile)

def inverseRescale (x q z : ℝ) : Solid := point x (q / m.stretch x) z

def rescaledOrdinate (p : Solid) := m.stretch (axisCoord p) * p.1.2

lemma rescaledOrdinate_inverseRescale (x q z) : m.rescaledOrdinate (m.inverseRescale x q z) = q :=
  mul_div_cancel₀ q (m.stretch_pos x).ne'

lemma inverseRescale_eta (p : Solid) :
    m.inverseRescale (axisCoord p) (m.rescaledOrdinate p) p.2 = p :=
  Prod.ext (Prod.ext rfl (mul_div_cancel_left₀ _ (m.stretch_pos _).ne')) rfl

lemma smoothAt_inverseRescale {n} {A : OpenManifold n} {r : A.X} {x q z : A.X → ℝ}
    (a : SmoothAt A R x r) (b : SmoothAt A R q r) (c : SmoothAt A R z r) :
    SmoothAt A ambientSpace (fun y => m.inverseRescale (x y) (q y) (z y)) r :=
  (a.pair (smoothAt_divide b (a.comp_smoothMap (m.smooth_stretch _)) (m.stretch_pos _).ne')).pair c

lemma smoothAt_rescaledOrdinate (p) : SmoothAt ambientSpace R m.rescaledOrdinate p :=
  ((smoothAt_axisCoord p).comp_smoothMap (m.smooth_stretch _)).mul smoothAt_fst.snd

def bentTube (a : Bool) (r : ℝ × Skein.Euclidean 2) : Solid :=
  let k := radialFactor r.2
  let q := sideSign a * r.1 * k
  m.inverseRescale (sideSign a * m.roundedAbs q / k) q (r.2 0)

lemma smoothAt_bentTube (a) {r} (n : radialFactor r.2 ≠ 0) :
    SmoothAt LocalCrossings.CylinderModel ambientSpace (m.bentTube a) r := by
  have k : SmoothAt LocalCrossings.CylinderModel R (fun r => radialFactor r.2) r :=
    smoothAt_snd.comp_smoothMap (smoothAt_radialFactor _)
  have c := smoothAt_const (A := LocalCrossings.CylinderModel) (B := R) (x := r) (sideSign a)
  have q := (c.mul smoothAt_fst).mul k
  exact m.smoothAt_inverseRescale (smoothAt_divide
      (c.mul (q.comp_smoothMap (m.smooth_roundedAbs _))) k n) q
    (smoothAt_snd.comp_smoothMap (smoothAt_unzip _)).fst

def slopeRatio (a : Bool) (p : Solid) :=
  sideSign a * m.roundedAbs (m.rescaledOrdinate p) / axisCoord p

lemma sideSign_roundedAbs_ne (a q) : sideSign a * m.roundedAbs q ≠ 0 :=
  mul_ne_zero (abs_pos.mp (by rw [abs_sideSign]; exact zero_lt_one)) (m.roundedAbs_pos _).ne'

lemma axle_bentTube_ne (a) {r : ℝ × Skein.Euclidean 2} (n : radialFactor r.2 ≠ 0) :
    axisCoord (m.bentTube a r) ≠ 0 :=
  div_ne_zero (m.sideSign_roundedAbs_ne _ _) n

lemma slopeRatio_bentTube (a r) : m.slopeRatio a (m.bentTube a r) = radialFactor r.2 := by
  unfold slopeRatio bentTube
  dsimp only
  rw [m.rescaledOrdinate_inverseRescale]
  exact div_div_cancel₀ (m.sideSign_roundedAbs_ne _ _)

def chord (a : Bool) (p : Solid) : ℝ × Skein.Euclidean 2 :=
  (sideSign a * m.rescaledOrdinate p / m.slopeRatio a p, zip2 (p.2, (1 - m.slopeRatio a p)/2))

lemma chord_bentTube (a) {r : ℝ × Skein.Euclidean 2} (n : radialFactor r.2 ≠ 0) :
    m.chord a (m.bentTube a r) = r := by
  rw [chord, m.slopeRatio_bentTube, bentTube]
  dsimp only
  rw [m.rescaledOrdinate_inverseRescale, ← mul_assoc, sideSign_sideSign, mul_div_cancel_right₀ _ n,
    show (1 - radialFactor r.2)/2 = r.2 1 by unfold radialFactor; ring]
  exact Prod.ext rfl (zip2_eta _)

lemma smoothAt_chord (a) {p} (n : axisCoord p ≠ 0) :
    SmoothAt ambientSpace LocalCrossings.CylinderModel (m.chord a) p := by
  have c := smoothAt_const (A := ambientSpace) (B := R) (x := p) (sideSign a)
  have h := m.smoothAt_rescaledOrdinate p
  have k : SmoothAt ambientSpace R (m.slopeRatio a) p :=
    smoothAt_divide (c.mul (h.comp_smoothMap (m.smooth_roundedAbs _))) (smoothAt_axisCoord _) n
  exact (smoothAt_divide (c.mul h) k (div_ne_zero (m.sideSign_roundedAbs_ne _ _) n)).pair
    ((smoothAt_snd.pair (smoothAt_divide ((smoothAt_const (B := R) (1 : ℝ)).sub k) (smoothAt_const (B := R) (2 : ℝ)) (by norm_num))).comp_smoothMap (smoothAt_zip _))

lemma here_bentTube (a) {r} (n : radialFactor r.2 ≠ 0) :
    LocalDiffeoAt LocalCrossings.CylinderModel ambientSpace (m.bentTube a) r := by
  have e : id =ᶠ[𝓝 r] m.chord a ∘ m.bentTube a :=
    (((smoothAt_snd (A := R) (z := r)).comp_smoothMap (smoothAt_radialFactor _)).continuous.eventually_ne n).mono fun _ k => (m.chord_bentTube a k).symm
  exact (ImmersionAt.of_comp (localDiffeoAt_id.immersionAt.congr e)
    (m.smoothAt_bentTube a n) (m.smoothAt_chord a (m.axle_bentTube_ne a n))).localDiffeoAt rfl

lemma upper_bentTube (a u v) (l : 1/2 ≤ sideSign a * u) (g : 1/2 ≤ radialFactor v) :
    m.bentTube a (u, v) = straightTubeMap true (u, v) := by
  have n : 0 < radialFactor v := by linarith
  have b : 0 < sideSign a * u := by linarith
  have e : |u| = sideSign a * u := by
    rw [← abs_of_pos b, abs_mul, abs_sideSign, one_mul]
  have h : 1/4 ≤ sideSign a * u * radialFactor v := by nlinarith
  rw [bentTube]
  dsimp only
  rw [m.roundedAbs_eq _ (h.trans (le_abs_self _)), abs_of_pos (mul_pos b n),
    ← mul_assoc, sideSign_sideSign, mul_div_cancel_right₀ _ n.ne', straightTubeMap_apply, inverseRescale,
    m.stretch_eq _ (by rwa [e]),e]
  refine Prod.ext (Prod.ext rfl ((div_eq_iff (mul_ne_zero two_ne_zero b.ne')).mpr ?_)) rfl
  change sideSign a * u * (1 - 2 * v 1) = (1 * (1/2) - v 1) * (2 * _)
  ring

lemma lower_bentTube (a u v) (l : sideSign a * u ≤ -(1/2)) (g : 1/2 ≤ radialFactor v) :
    m.bentTube a (u, v) = straightTubeMap false (-u, flipUnit v) := by
  have n : 0 < radialFactor v := by linarith
  have b : sideSign a * u < 0 := by linarith
  have e : |-u| = -(sideSign a * u) := by
    rw [← abs_of_neg b, abs_mul, abs_sideSign, one_mul, abs_neg]
  have h : 1/4 ≤ -(sideSign a * u * radialFactor v) := by nlinarith

  rw [bentTube]
  dsimp only
  rw [m.roundedAbs_eq _ (h.trans (neg_le_abs _)), abs_of_neg (mul_neg_of_neg_of_pos b n),
    mul_neg, ← mul_assoc, sideSign_sideSign, neg_div, mul_div_cancel_right₀ _ n.ne',
    straightTubeMap_apply,inverseRescale,m.stretch_eq _ (by rw [e]; linarith),e]
  refine Prod.ext (Prod.ext rfl
    ((div_eq_iff (mul_ne_zero two_ne_zero (neg_ne_zero.mpr b.ne))).mpr ?_)) rfl
  change sideSign a * u * (1 - 2 * v 1) = (-1 * (1/2) - - v 1) * (2 * _)
  ring

private lemma solid_radialFactor (x : ℝ) :
    ∀ᶠ y in 𝓝 (x, (0 : Skein.Euclidean 2)), 1/2 ≤ radialFactor y.2 :=
  ((smoothAt_snd (A := R)).comp_smoothMap (smoothAt_radialFactor _)).continuous.eventually
    (eventually_ge_nhds (by change (1/2 : ℝ) < radialFactor 0; rw [radialFactor_zero]; norm_num))

private lemma solid_arm (a : Bool) (x : ℝ) :
    ContinuousAt (fun y : ℝ × Skein.Euclidean 2 => sideSign a * y.1) (x, 0) :=
  continuousAt_const.mul continuous_fst.continuousAt

lemma high_bentTube (a u) (l : 1/2 < sideSign a * u) :
    m.bentTube a =ᶠ[𝓝 (u, 0)] straightTubeMap true :=
  (((solid_arm a u).eventually (eventually_ge_nhds l)).and (solid_radialFactor u)).mono
    fun y k => m.upper_bentTube a y.1 y.2 k.1 k.2

lemma low_bentTube (a u) (l : sideSign a * u < -(1/2)) :
    m.bentTube a =ᶠ[𝓝 (u, 0)] straightTubeMap false ∘ Prod.map Neg.neg flipUnit :=
  (((solid_arm a u).eventually (eventually_le_nhds l)).and (solid_radialFactor u)).mono
    fun y k => m.lower_bentTube a y.1 y.2 k.1 k.2

lemma here_on_bentTube (a u) :
    LocalDiffeoAt LocalCrossings.CylinderModel ambientSpace (m.bentTube a) (u, 0) :=
  m.here_bentTube a (by change radialFactor 0 ≠ 0; rw [radialFactor_zero]; exact one_ne_zero)

lemma pos_bentTube (a u) :
    Manifold.Orientation.PreservesOrientationAt rodDir spaceOrientation (m.bentTube a) (u, 0) := by
  let v := sideSign a * 1
  let j (x : ℝ) := (x, (0 : Skein.Euclidean 2))
  have st := (framed_tubes.pos true v).germ
    (m.high_bentTube a v (by rw [show v = _ from rfl, sideSign_sideSign]; norm_num)).symm
  exact st.extend (isPreconnected_range (f := j) (continuous_id.prodMk continuous_const))
    (by rintro _ ⟨x, rfl⟩; exact m.here_on_bentTube a x)
    (mem_range_self v) (mem_range_self u)

lemma high_roundedAbs (a u v) (l : 1/2 < sideSign a * u) :
    derivAt LocalCrossings.CylinderModel ambientSpace (m.bentTube a) (u, 0) (0, v) =
      axialPoint 0 (quarterTurn v) := by
  rw [d_congr (m.high_bentTube a u l), straightTubeMap_d]

lemma low_roundedAbs (a u v) (l : sideSign a * u < -(1/2)) :
    derivAt LocalCrossings.CylinderModel ambientSpace (m.bentTube a) (u, 0) (0, v) =
      axialPoint 0 (quarterTurn (flipUnit v)) := by
  let b := straightTubeMap false
  have e : (fun w => m.bentTube a (u, w)) =ᶠ[𝓝 0] (fun v => b (-u, v)) ∘ flipUnit :=
    (m.low_bentTube a u l).comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have s : SmoothAt LocalCrossings.CylinderModel ambientSpace b (-u, flipUnit 0) :=
    by rw [map_zero]; exact LocalDiffeoAt.smoothAt (framed_tubes.pos false _).regular
  have sf : SmoothAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) flipUnit 0 :=
    smoothAt_id.post _ flipUnit.contDiff _
  have dv :
      derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) flipUnit 0 v =
        flipUnit v := by
    erw [d_self, flipUnit.hasFDerivAt.fderiv]; rfl
  rw [← (m.here_on_bentTube _ _).smoothAt.d_slice,
    d_congr e, s.slice.d_comp sf, ContinuousLinearMap.comp_apply, dv, s.d_slice]
  exact straightTubeMap_d ..

lemma lick (a u z) :
    m.bentTube a (u, zip2 (z, 0)) =
      m.inverseRescale (sideSign a * m.roundedAbs (sideSign a * u)) (sideSign a * u) z := by
  simp [bentTube, radialFactor, zip2_fst, zip2_snd]

lemma bentTube_core (a u) : core (m.bentTube a) u =
    m.inverseRescale (sideSign a * m.roundedAbs (sideSign a * u)) (sideSign a * u) 0 := by
  rw [core, ← zip2_zero, m.lick]

lemma lick_roundedAbs (a u) :
    derivAt LocalCrossings.CylinderModel ambientSpace (m.bentTube a) (u, 0) (0, firstUnit) =
      vertical := by
  let z := (core (m.bentTube a) u).1
  have e : (fun t => firstAxisRestriction (m.bentTube a) (u, t)) = (fun t => (z, id t)) :=
    funext fun t => (m.lick a u t).trans (by dsimp [z]; rw [m.bentTube_core]; rfl)
  erw [← (m.here_on_bentTube _ _).smoothAt.normalVelocity_eq,
    normalVelocity, speed, e, (smoothAt_const (B := floorPlane) _).d_pair smoothAt_id, d_const, d_id]
  rfl

lemma bentTube_x (a u) :
    axisCoord (core (m.bentTube a) u) = sideSign a * m.roundedAbs (sideSign a * u) := by
  rw [bentTube_core]; rfl

lemma bentTube_r (a u) : |axisCoord (core (m.bentTube a) u)| = m.roundedAbs (sideSign a * u) := by
  rw [bentTube_x, abs_mul, abs_sideSign, one_mul, abs_of_pos (m.roundedAbs_pos _)]

lemma bentTube_q (a u) : m.rescaledOrdinate (core (m.bentTube a) u) = sideSign a * u := by
  rw [bentTube_core, rescaledOrdinate_inverseRescale]

lemma bentTube_k (a u) : m.parameter < sideSign a * axisCoord (core (m.bentTube a) u) := by
  rw [bentTube_x, sideSign_sideSign]
  exact m.parameter_lt_roundedAbs _

lemma bentTube_sign {a b} {u v} (e : core (m.bentTube a) u = core (m.bentTube b) v) : a = b := by
  have l := e ▸ m.bentTube_k a u
  have r := m.bentTube_k b v
  cases a <;> cases b <;> try rfl
  all_goals simp [sideSign] at l r; linarith [m.parameter_pos]

lemma bentTube_support_iff (a u) : m.smoothingSupport (core (m.bentTube a) u) := by
  constructor
  · change _ = m.roundedAbs (m.rescaledOrdinate _)
    rw [bentTube_q, bentTube_r]
  · rw [bentTube_core]; rfl

lemma bentTube_framedTubes : FramedTubes m.smoothingSupport m.bentTube where
  pos := m.pos_bentTube
  vector := m.lick_roundedAbs
  support_iff p := by
    refine ⟨fun h => ?_, by rintro ⟨_, _, rfl⟩; exact m.bentTube_support_iff ..⟩
    obtain ⟨a,e⟩ : ∃ a, sideSign a * |axisCoord p| = axisCoord p :=
      (le_total 0 (axisCoord p)).elim (fun l => ⟨true, by simp [sideSign, abs_of_nonneg l]⟩)
        (fun l => ⟨false, by simp [sideSign, abs_of_nonpos l]⟩)
    have v : |axisCoord p| = m.roundedAbs (m.rescaledOrdinate p) := h.1
    exact ⟨a, sideSign a * m.rescaledOrdinate
        p, by rw [bentTube_core, sideSign_sideSign, ← v, e, ← h.2, inverseRescale_eta]⟩
  unique {a b u v} e := by
    obtain rfl := m.bentTube_sign e
    refine ⟨rfl, ?_⟩
    rw [← sideSign_sideSign a u, ← bentTube_q m a u, e, bentTube_q, sideSign_sideSign]
  short a u := m.B_norm (m.bentTube_support_iff a u)
  depth a u := by
    rw [bentTube_r]
    have e : |sideSign a * u| = |u| := by rw [abs_mul,abs_sideSign,one_mul]
    rcases le_total (1/4) |sideSign a * u| with l|l
    · rw [m.roundedAbs_eq _ l, e]
    rw [max_eq_left (by linarith [m.roundedAbs_le _ l]), max_eq_left (by linarith)]

end BendProfile

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
