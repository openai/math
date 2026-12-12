import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Skein.EnhancedSewing.ClosedFilms

/-!
A chord homotopy in the normal coordinates of a torus sheet has a unique crossing.
-/

/-! The `cross` normal coordinates are a chord homotopy joining `-1` to the negative of a unit
vector. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace AnnularWords
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.SeparatingCut.Phases (unitDirection inPlane contAt_unitDirection)
open scoped _root_.Manifold ContDiff

namespace TorusSheets

open scoped Real

def loopAt (r : ℝ) : Circle := Circle.exp (2*π*r)

lemma loopAt_continuous : Continuous loopAt := by
  unfold loopAt; fun_prop

lemma loopAt_zero : loopAt 0 = 1 := by simp [loopAt]

lemma loopAt_one : loopAt 1 = 1 := by simp [loopAt, Circle.exp_two_pi]

lemma loopAt_one_sub (r : ℝ) : loopAt (1-r) = (loopAt r)⁻¹ := by
  rw [loopAt, mul_sub, Circle.exp_sub, ← loopAt, loopAt_one, one_div]
  rfl

lemma loopAt_half : loopAt (1/2) = -1 := by
  apply Circle.ext
  rw [loopAt, show 2*π*(1/2) = π by ring, Circle.coe_exp]
  simp

lemma loopAt_eq {r : ℝ} (h : r ∈ Icc 0 1) :
    loopAt r = -1 ↔ r = 1/2 := by
  have m {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) (e : loopAt x = -1) : x = 1/2 := by
    have g := Circle.arg_exp (x := 2*π*x)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [← loopAt, e, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] at g
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linarith
  refine ⟨fun e => ?_, fun e => e ▸ loopAt_half⟩
  by_cases hr : r ≤ 1/2
  · exact m h.1 hr e
  have n : loopAt (1-r) = -1 := by
    rw [loopAt_one_sub, e]; apply Circle.ext; simp
  linarith [m (sub_nonneg.mpr h.2) (by linarith) n]

/-- Coordinates are (time,turns). -/
def cross (x : ℝ × ℝ) : Skein.Euclidean 2 :=
  inPlane.symm ((x.1 : ℂ) * (1 - loopAt x.2) - 1)

lemma cross_zero {t r : ℝ} (ht : t ∈ Icc 0 1) (hr : r ∈ Icc 0 1) :
    cross (t, r) = 0 ↔ t = 1/2 ∧ r = 1/2 := by
  simp only [cross, map_eq_zero_iff _ inPlane.symm.injective]
  constructor
  · intro e
    have g : (t : ℂ) * loopAt r = -((1-t : ℝ) : ℂ) := by
      push_cast; linear_combination -e
    have h := congrArg norm g
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at h
    have : t = 1/2 := by linarith
    subst t
    refine ⟨rfl, (loopAt_eq hr).mp ?_⟩
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_one]
    push_cast at g
    linear_combination 2*g
  rintro ⟨rfl, rfl⟩
  rw [loopAt_half]
  push_cast
  simp
  ring

lemma cross_smooth : ContDiff ℝ ∞ cross := by
  unfold cross loopAt
  simp only [Circle.coe_exp, ←Complex.ofRealCLM_apply]
  exact inPlane.symm.contDiff.comp (by fun_prop)

lemma cross_jet (v : ℝ × ℝ) :
    fderiv ℝ cross (1/2, 1/2) v =
      inPlane.symm (((2*v.1 : ℝ) : ℂ) + ((π*v.2 : ℝ) : ℂ) * Complex.I) := by
  let x : ℝ × ℝ := (1/2, 1/2)
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_fst
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_snd.const_mul (𝕜 := ℝ) (2*π))
  have d := inPlane.symm.hasFDerivAt.comp x
    ((h₁.mul ((h₂.mul_const Complex.I).cexp.const_sub 1)).sub_const 1)
  refine (DFunLike.congr_fun d.fderiv v).trans ?_
  simp only [x, comp_apply, Complex.ofRealCLM_apply, ← Circle.coe_exp]
  rw [← loopAt, loopAt_half]
  rw [ContinuousLinearMap.comp_apply]
  change inPlane.symm _ = _
  apply congrArg inPlane.symm
  simp
  ring

lemma cross_jet_coords (v : ℝ × ℝ) :
    (fderiv ℝ cross (1/2, 1/2) v) 0 = 2*v.1 ∧
    (fderiv ℝ cross (1/2, 1/2) v) 1 = π*v.2 := by
  rw [cross_jet, show inPlane.symm = Complex.orthonormalBasisOneI.repr from rfl,
    Complex.orthonormalBasisOneI_repr_apply]
  simp

/-- Outside winding and on the initial end the chord is constant. -/
def phase (x : ℝ × ℝ) : Circle :=
  -unitDirection (cross x)

lemma turn_inPlane (z : Circle) :
    unitDirection (inPlane.symm z) = z := by
  apply Circle.ext
  rw [SeparatingCut.Phases.coe_unitDirection (by simp)]
  simp

lemma phase_left (r : ℝ) : phase (0, r) = 1 := by
  rw [phase, cross]
  convert neg_neg (1 : Circle) using 1
  apply congrArg Neg.neg
  convert turn_inPlane (-1) using 3
  simp

lemma phase_right (r : ℝ) : phase (1, r) = loopAt r := by
  rw [phase, cross]
  convert neg_neg (loopAt r) using 1
  apply congrArg Neg.neg
  convert turn_inPlane (-loopAt r) using 3
  simp

lemma phase_unit (t : ℝ) {r : ℝ} (h : loopAt r = 1) :
    phase (t, r) = 1 := by
  rw [← phase_left r]
  simp [phase, cross, h]

section Charts

/-- Spatial and spacetime models, independent of orientation. -/
abbrev cylinder := Manifold.TorusGluing.smoothTorus.prod openBand

abbrev spacetime := TorusSheets.cylinder.prod openUnitInterval

def height (x : TorusSheets.cylinder.X) : ℝ := x.2.val

def time (x : spacetime.X) : ℝ := x.2.val

lemma smooth_band (w : Band) : SmoothAt openBand R Subtype.val w :=
  (show LocalDiffeoAt openBand R Subtype.val w from Manifold.Orientation.positive_band_val.regular
      w).smoothAt

lemma smooth_pos (t : OpenUnit) : SmoothAt openUnitInterval R Subtype.val t :=
  (show LocalDiffeoAt openUnitInterval R Subtype.val
      t from Manifold.Orientation.positive_pos_val.regular t).smoothAt

lemma smooth_height (x) : SmoothAt TorusSheets.cylinder R height x :=
  (smooth_band _).comp smoothAt_snd

lemma smooth_time (x) : SmoothAt spacetime R time x :=
  (smooth_pos _).comp smoothAt_snd

lemma height_continuous : Continuous height :=
  continuous_iff_continuousAt.mpr (fun x => (smooth_height x).continuous)

lemma time_continuous : Continuous time :=
  continuous_iff_continuousAt.mpr (fun x => (smooth_time x).continuous)

lemma d_height (x) (v : ModelSpace TorusSheets.cylinder) :
    derivAt TorusSheets.cylinder R height x v = v.2 := by
  have q : derivAt openBand R Subtype.val x.2 = .id ℝ ℝ := Orientation.mfderiv_band x.2
  have e := (smooth_band x.2).d_comp (A := TorusSheets.cylinder) (x := x) smoothAt_snd
  rw [q, d_snd] at e
  exact DFunLike.congr_fun e v

lemma d_time (x) (v : ModelSpace spacetime) :
    derivAt spacetime R time x v = v.2 := by
  have q : derivAt openUnitInterval R Subtype.val x.2 = .id ℝ ℝ := Orientation.mfderiv_pos x.2
  have e := (smooth_pos x.2).d_comp (A := spacetime) (x := x) smoothAt_snd
  rw [q, d_snd] at e
  exact DFunLike.congr_fun e v

lemma affine_jet {f : spacetime.X → ℝ} {a : spacetime.X → ℝ} {x : spacetime.X}
    (ha : SmoothAt spacetime R a x) (m c : ℝ)
    (e : f =ᶠ[𝓝 x] (fun y => c + m*a y)) :
    SmoothAt spacetime R f x ∧ ∀ v, (show ℝ from derivAt spacetime R f x v) =
      m*(show ℝ from derivAt spacetime R a x v) := by
  let g (u : ℝ) : ℝ := c + m*u
  have hg : SmoothAt R R g (a x) := by
    rw [smoothAt_self_iff]
    exact .of_forall fun _ => (show ContDiff ℝ ∞ g by unfold g; fun_prop).contDiffAt
  refine ⟨(hg.comp ha).congr e.symm, fun v => ?_⟩
  erw [d_congr (show f =ᶠ[𝓝 x] (g ∘ a) from e), hg.d_comp ha, d_self]
  have jet : HasFDerivAt g (m • ContinuousLinearMap.id ℝ ℝ) (a x) :=
    ((hasFDerivAt_id _).const_mul m).const_add c
  rw [jet.fderiv]
  rfl

end Charts

def ramp (w : ℝ) : ℝ := min 1 (max 0 (1/2 + 2*w))

lemma ramp_continuous : Continuous ramp := by unfold ramp; fun_prop

lemma ramp_mem (w) : ramp w ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

lemma ramp_left {w} (h : w ≤ -1/4) : ramp w = 0 := by
  rw [ramp, max_eq_left (by linarith), min_eq_right zero_le_one]

lemma ramp_right {w} (h : 1/4 ≤ w) : ramp w = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

lemma ramp_half {w} : ramp w = 1/2 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ by norm_num [ramp]⟩
  unfold ramp at h
  rcases min_choice 1 (max 0 (1/2 + 2*w)) with e | e <;> rw [e] at h
  · linarith
  rcases max_choice 0 (1/2 + 2*w) with e | e <;> rw [e] at h <;> linarith

lemma ramp_germ : ramp =ᶠ[𝓝 0] fun w => 1/2 + 2*w := by
  filter_upwards [Ioo_mem_nhds (show -1/4 < (0 : ℝ) by norm_num)
    (show (0:ℝ) < 1/4 by norm_num)] with w hw
  rw [ramp, max_eq_right (by linarith [hw.1]), min_eq_right (by linarith [hw.2])]

inductive Profile
  | up | down | peak

namespace Profile

def heightRamp : Profile → ℝ → ℝ
  | up => ramp
  | down => fun w => 1 - ramp w
  | peak => fun w => ramp (1/2 - |w|)

lemma heightRamp_continuous (s) : Continuous (heightRamp s) := by
  cases s
  · exact ramp_continuous
  · exact continuous_const.sub ramp_continuous
  · exact ramp_continuous.comp (by fun_prop)

variable (s : Profile)

lemma heightRamp_mem (w) : s.heightRamp w ∈ Icc 0 1 := by
  cases s
  · exact ramp_mem _
  · rw [heightRamp]
    obtain ⟨a, b⟩ := ramp_mem w
    constructor <;> linarith
  · exact ramp_mem _

lemma up_half (w) : up.heightRamp w = 1/2 ↔ w = 0 := ramp_half

lemma down_half (w) : down.heightRamp w = 1/2 ↔ w = 0 := by
  rw [heightRamp, ← ramp_half]
  constructor <;> intro <;> linarith

lemma peak_half (w) : peak.heightRamp w = 1/2 ↔ w = -(1/2) ∨ w = 1/2 := by
  rw [heightRamp, ramp_half, sub_eq_zero, eq_comm,
    abs_eq (by norm_num : (0:ℝ) ≤ 1/2), or_comm]

lemma peak_far {w} (h : 3/4 ≤ |w|) : peak.heightRamp w = 0 :=
  ramp_left (by linarith)

lemma unit_far {w} (h : 3/4 ≤ |w|) : loopAt (s.heightRamp w) = 1 := by
  have e : loopAt (ramp w) = 1 := by
    rcases le_abs.mp h with k|k
    · rw [ramp_right (by linarith), loopAt_one]
    · rw [ramp_left (by linarith), loopAt_zero]
  cases s
  · exact e
  · rw [heightRamp, loopAt_one_sub, e, inv_one]
  · rw [peak_far h, loopAt_zero]

def slope : Profile → ℝ → ℝ
  | up => fun _ => 2
  | down => fun _ => -2
  | peak => fun w => if w < 0 then 2 else -2

lemma slope_ne (w) : s.slope w ≠ 0 := by
  by_cases h : w < 0 <;> cases s <;> norm_num [slope, h]

lemma heightRamp_germ {w} (h : s.heightRamp w = 1/2) :
    ∃ c, s.heightRamp =ᶠ[𝓝 w] fun y => c + s.slope w * y := by
  cases s
  · rw [(up_half _).mp h]; exact ⟨_, ramp_germ⟩
  · rw [(down_half _).mp h]
    refine ⟨1/2, ?_⟩
    filter_upwards [ramp_germ] with y hy
    simp [heightRamp, slope, hy]
    ring
  have t : Tendsto (fun y : ℝ => 1/2 - |y|) (𝓝 w) (𝓝 0) := by
    rw [heightRamp, ramp_half] at h
    exact h ▸ (show Continuous (fun y : ℝ => 1/2 - |y|) by fun_prop).continuousAt
  refine ⟨3/2, ?_⟩
  have e : peak.heightRamp =ᶠ[𝓝 w] fun y => 1/2 + 2*(1/2 - |y|) :=
    ramp_germ.comp_tendsto t
  rcases (peak_half _).mp h with rfl|rfl
  · have h₀ : -(1/2:ℝ) < 0 := by norm_num
    filter_upwards [e, Iio_mem_nhds h₀] with y ey hy
    rw [ey, abs_of_neg hy]
    norm_num [slope]
    ring
  · have h₀ : (0:ℝ) < 1/2 := by norm_num
    filter_upwards [e, Ioi_mem_nhds h₀] with y ey hy
    rw [ey, abs_of_pos hy]
    norm_num [slope]
    ring

end Profile

/-! ## Frames -/

def timeRamp (t : ℝ) : ℝ := ramp (t-1/2)

lemma timeRamp_continuous : Continuous timeRamp :=
  ramp_continuous.comp (continuous_id.sub continuous_const)

lemma timeRamp_left {t} (h : t ≤ 1/4) : timeRamp t = 0 := ramp_left (by linarith)

lemma timeRamp_right {t} (h : 3/4 ≤ t) : timeRamp t = 1 := ramp_right (by linarith)

lemma timeRamp_half (t) : timeRamp t = 1/2 ↔ t = 1/2 := ramp_half.trans sub_eq_zero

def normalizedTime (x : spacetime.X) : ℝ := timeRamp (time x)

lemma clock_continuous : Continuous normalizedTime := timeRamp_continuous.comp time_continuous

lemma clock_mem (x) : normalizedTime x ∈ Icc 0 1 := ramp_mem _

namespace Profile
variable (s : Profile)

def heightProfile (x : spacetime.X) := s.heightRamp (height x.1)

def param (x : spacetime.X) := (normalizedTime x, s.heightProfile x)

lemma advance_continuous : Continuous s.heightProfile :=
  s.heightRamp_continuous.comp (height_continuous.comp continuous_fst)

lemma param_continuous : Continuous s.param := clock_continuous.prodMk s.advance_continuous

def normalMap (x : spacetime.X) : Skein.Euclidean 2 := cross (s.param x)

lemma normalMap_continuous : Continuous s.normalMap :=
  cross_smooth.continuous.comp s.param_continuous

lemma normalMap_zero (x) :
    s.normalMap x = 0 ↔ time x = 1/2 ∧ s.heightRamp (height x.1) = 1/2 := by
  rw [normalMap, param, heightProfile, cross_zero (clock_mem _) (s.heightRamp_mem _),
      normalizedTime, timeRamp_half]

lemma jet_param {x} (h : s.normalMap x = 0) :
    SmoothAt spacetime (vec (ℝ × ℝ)) s.param x ∧ ∀ (v : ModelSpace spacetime),
    derivAt spacetime (vec (ℝ × ℝ)) s.param x v =
      (2* (show ℝ from v.2), s.slope (height x.1)* (show ℝ from v.1.2)) := by
  obtain ⟨hd, he⟩ := (s.normalMap_zero x).mp h
  have t : Tendsto (fun y => time y - 1/2) (𝓝 x) (𝓝 0) :=
    (sub_eq_zero.mpr hd) ▸ (time_continuous.sub continuous_const).continuousAt
  obtain ⟨ct, dt⟩ := affine_jet (f := normalizedTime) (smooth_time x) 2 (-1/2) (by
    filter_upwards [ramp_germ.comp_tendsto t] with y hy
    change normalizedTime y = 1/2 + 2*(time y - 1/2) at hy
    rw [hy]; ring)
  have a := (smooth_height x.1).comp (A := spacetime) (x := x) smoothAt_fst
  obtain ⟨c, e⟩ := s.heightRamp_germ he
  obtain ⟨ce, de⟩ := affine_jet (f := s.heightProfile) a _ c (e.comp_tendsto a.continuous)
  refine ⟨ct.prodVec ce, fun v => ?_⟩
  unfold param
  rw [ct.d_prodVec ce]
  change (derivAt spacetime R normalizedTime x v, derivAt spacetime R s.heightProfile x v) = _
  dsimp only at dt de
  erw [dt, d_time, de, (smooth_height x.1).d_comp smoothAt_fst, d_fst,
    ContinuousLinearMap.comp_apply, d_height]
  rfl

lemma smooth_normalMap {x} (h : s.normalMap x = 0) :
    SmoothAt spacetime (TangleCategory.Euclidean 2) s.normalMap x :=
  (s.jet_param h).1.post _ cross_smooth _

lemma jet_normalMap {x} (h : s.normalMap x = 0) (v : ModelSpace spacetime) :
    (show Skein.Euclidean 2 from derivAt spacetime (TangleCategory.Euclidean 2) s.normalMap x v) 0 =
      4 * (show ℝ from v.2) ∧
    (show Skein.Euclidean 2 from derivAt spacetime (TangleCategory.Euclidean 2) s.normalMap x v) 1 =
      π * s.slope (height x.1) * (show ℝ from v.1.2) := by
  dsimp only
  have g : SmoothAt (vec (ℝ × ℝ)) (TangleCategory.Euclidean 2) cross (s.param x) :=
    (smoothAt_self_iff ..).mpr (.of_forall (fun _ => cross_smooth.contDiffAt))
  obtain ⟨cs, ds⟩ := s.jet_param h
  obtain ⟨hd, he⟩ := (s.normalMap_zero x).mp h
  have p : s.param x = (1/2, 1/2) := Prod.ext ((timeRamp_half _).mpr hd) he
  rw [show s.normalMap = cross ∘ s.param from rfl, g.d_comp cs]
  erw [ContinuousLinearMap.comp_apply, d_self, p, ds, (cross_jet_coords _).1,
      (cross_jet_coords _).2]
  constructor <;> dsimp only <;> ring

lemma onto_normalMap {x} (h : s.normalMap x = 0) :
    Surjective (derivAt spacetime (TangleCategory.Euclidean 2) s.normalMap x) := by
  intro y
  change Skein.Euclidean 2 at y
  let d' : ℝ := π * s.slope (height x.1)
  have e : d' ≠ 0 := mul_ne_zero Real.pi_pos.ne' (s.slope_ne _)
  refine ⟨((0, y 1 / d'), y 0 / (4 : ℝ)), ?_⟩
  change Eq (α := Skein.Euclidean 2) _ y
  ext i
  fin_cases i
  · exact (s.jet_normalMap h _).1.trans (mul_div_cancel₀ _ (by norm_num))
  · exact (s.jet_normalMap h _).2.trans (mul_div_cancel₀ _ e)

open Classical in
def frame : Frame spacetime := fun x =>
  if s.normalMap x = 0 then derivAt spacetime (TangleCategory.Euclidean 2) s.normalMap x else 0

lemma frame_supp (x) : x ∈ TangleCategory.support s.frame ↔ s.normalMap x = 0 := by
  constructor
  · contrapose!
    intro h k
    exact k (by rw [frame, ite_eq_right h])
  · intro h k
    obtain ⟨z, nz⟩ := exists_ne (0 : Skein.Euclidean 2)
    obtain ⟨v, hv⟩ := s.onto_normalMap h z
    rw [frame, ite_eq_left h] at k
    exact nz (hv.symm.trans (DFunLike.congr_fun k v))

lemma frame_eq {x} (h : x ∈ TangleCategory.support s.frame) :
    s.frame x = derivAt spacetime (TangleCategory.Euclidean 2) s.normalMap x := by
  rw [frame, ite_eq_left ((s.frame_supp x).mp h)]

lemma frame_nice (x) : RegularFrameAt spacetime s.frame x := by
  by_cases h : s.normalMap x = 0
  · exact ⟨_, s.smooth_normalMap h, .of_forall (fun y =>
      ⟨(s.frame_supp y).symm, fun g =>
        ⟨(s.frame_eq g).symm ▸ s.onto_normalMap ((s.frame_supp y).mp g), (s.frame_eq g).symm⟩⟩)⟩
  refine ⟨_, smoothAt_const (s.normalMap x), ?_⟩
  filter_upwards [s.normalMap_continuous.continuousAt.eventually (isOpen_ne.mem_nhds h)] with y hy
  have g := mt (s.frame_supp y).mp hy
  exact ⟨iff_of_false h g, fun k => (g k).elim⟩

lemma frame_normal {x} (h : x ∈ TangleCategory.support s.frame) : NormalEquation s.frame x s.normalMap :=
  ⟨(s.smooth_normalMap ((s.frame_supp _).mp h)).cOneAt, .of_forall (fun y =>
    (s.frame_supp y).mp), (s.frame_eq h).symm⟩

lemma frame_phase {k : spacetime.X → Circle} (c : Continuous k) :
    CompatiblePhase .lifted s.frame univ (fun x => phase (s.param x) * k x) := by
  rw [compatiblePhase_lit_iff (fun x _ _ => s.frame_nice x)]
  intro x _
  have g : (phaseLine spacetime s.frame).SectionWithinAt (unitDirection ∘ s.normalMap) univ x := by
    by_cases h : x ∈ TangleCategory.support s.frame
    · exact ((s.frame_nice x).phase h (s.frame_normal h)).within _
    apply ((phaseLine_off h).within univ).sectionWithinAt_iff_ratio.mpr
    rw [div_one]
    exact ((contAt_unitDirection (mt (s.frame_supp x).mpr h)).comp
        s.normalMap_continuous.continuousAt).continuousWithinAt
  apply g.sectionWithinAt_iff_ratio.mpr
  have e : (fun y => phase (s.param y) * k y) / (unitDirection ∘ s.normalMap) = fun y => -k y := by
    funext y
    change -unitDirection (s.normalMap y) * k y / unitDirection (s.normalMap y) = _
    apply Circle.ext
    rw [Circle.coe_div, div_eq_iff (Circle.coe_ne_zero _)]
    simp [mul_comm]
  rw [e]
  exact c.neg.continuousAt.continuousWithinAt

end Profile
end TorusSheets
end AnnularWords

end

end OAI.Geometry.ExoticSphere
