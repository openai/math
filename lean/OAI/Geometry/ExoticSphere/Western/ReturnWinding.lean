import OAI.Geometry.ExoticSphere.PageFibration.ProjectedLoops
import OAI.Geometry.ExoticSphere.Western.ThroughLinks

/-!
Explicit lifts of return arcs prescribe their winding around the two holes.
-/

/-! In the Q page, choose a return from the second end to the first, whose regular projection in
the raw orbit chart has sweeps −1/2 at the designated hole and +1/2 at the other. Real rays
at the ends of this projected chord are negative and positive, respectively. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.ThroughLinks.ReturnArc
open PageFibration PageFibration.PuncturedDisk
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

structure ParametrizedReturn (k b : Bool) (f : ℝ → ℂ) : Prop where
  left : f 0 = cutCircle b (spin (endpoint k))
  right : f 1 = cutCircle b 1
  smoothAt : ∀ t ∈ seg, SmoothAt R ComplexPlane f t
  regular : MapsTo f seg (part k b).regular
  reed : ProperArc ComplexPlane (Manifold.PlanarIsotopy.openDisk ((part k b).radiusAtHeight (cut b))) ((part k b).baseMap ∘ f)

/-- For Q, exact sweeps at holes. -/
structure PrescribedWinding (k i : Bool) (f : ℝ → ℂ) :
    Prop extends ParametrizedReturn k true f where
  sweep : ∀ j, Winding ((rightModel k).hole j) ((rightModel k).baseMap ∘ f)
    (if j = i then -1/2 else 1/2)

variable {k b i : Bool} {f c : ℝ → ℂ}

lemma read_pool (k b : Bool) (z : ℂ) :
    (part k b).baseMap z ∈ Manifold.PlanarIsotopy.openDisk ((part k b).radiusAtHeight (cut b)) ↔ z ∈
      Manifold.PlanarIsotopy.openDisk (PageCharts.radius b) := by
  cases b
  · rfl
  cases k
  · rw [Manifold.PlanarIsotopy.mem_openDisk, Manifold.PlanarIsotopy.mem_openDisk]
    change ‖z^2‖ < (PageCharts.radius true)^2 ↔ _
    rw [norm_pow, sq_lt_sq₀ (norm_nonneg _) (PageCharts.radius_oriented _).le]
  rfl

lemma ParametrizedReturn.page (h : ParametrizedReturn k b f) :
    ProperArc ComplexPlane (Manifold.PlanarIsotopy.openDisk (PageCharts.radius b)) f := by
  refine ⟨⟨?_, fun _ hx _ hy e => h.reed.embeddedArc.inj hx hy (congrArg (part k b).baseMap e)⟩,
    (read_pool ..).not.mp h.reed.left, (read_pool ..).not.mp h.reed.right,
    fun _ ht => (read_pool ..).mp (h.reed.maps ht)⟩
  exact fun t ht => (h.reed.embeddedArc.reg t ht).of_comp (h.smoothAt t ht)
    (baseMap_localDiffeoAt (h.regular ht)).smoothAt

lemma ParametrizedReturn.footprint (h : ParametrizedReturn k b f) (y) :
    cutCircle b y ∈ f '' seg ↔ y = 1 ∨ y = spin (endpoint k) := by
  suffices (PageCharts.cutCircle b y) ∈ f '' seg \ Manifold.PlanarIsotopy.openDisk
      (PageCharts.radius b) ↔ _ by
    simpa [boundaryCircle_not (cutCircle_lip b y)] using this
  rw [h.page.ends_eq,
    h.left, h.right, mem_insert_iff, mem_singleton_iff, (cutCircle_inj b).eq_iff,
    (cutCircle_inj b).eq_iff, or_comm]

lemma parametrizedReturn_P {s : Set ℂ} (k : Bool) (h : SeparatesPoles (PageCharts.radius false) s)
    (l : cutCircle false (spin (endpoint k)) ∈ s)
    (r : cutCircle false 1 ∈ s) :
    ∃ f, ParametrizedReturn k false f ∧ f '' seg = s := by
  have n : cutCircle false (spin (endpoint k)) ≠ cutCircle false 1 := fun e =>
    points_ne k (Prod.ext rfl ((cutCircle_inj _ e).symm))
  obtain ⟨f, u, E⟩ := h.properArc
  have a : cutCircle false (spin (endpoint k)) = f 0 ∨ cutCircle false (spin (endpoint k)) = f 1 :=
    u.ends_eq.subset ⟨E.symm.subset l, boundaryCircle_not (cutCircle_lip ..)⟩
  have g : cutCircle false 1 = f 0 ∨ cutCircle false 1 = f 1 :=
    u.ends_eq.subset ⟨E.symm.subset r, boundaryCircle_not (cutCircle_lip ..)⟩
  suffices ∃ f, ProperArc ComplexPlane (Manifold.PlanarIsotopy.openDisk
        (PageCharts.radius false)) f ∧ f '' seg = s ∧
      f 0 = cutCircle false (spin (endpoint k)) ∧ f 1 = cutCircle false 1 by
    obtain ⟨f, u, rfl, x, y⟩ := this
    exact ⟨f, ⟨x, y, fun t ht => (u.embeddedArc.reg t ht).smoothAt,
      fun _ ht => ⟨(return_cutDisk h (mem_image_of_mem _ ht)).2,
        by intro e; cases e⟩,u⟩,rfl⟩
  rcases a with a|a <;> rcases g with g|g
  · exact False.elim (n (a.trans g.symm))
  · exact ⟨_, u, E, a.symm, g.symm⟩

  · exact ⟨_,u.flip,(image_comp ..).trans (by rw [show CurveShape.edge.flip '' seg = seg
      from CurveShape.edge.flip_bij.image_eq, E]),
      (congrArg f CurveShape.flip_zero).trans a.symm, (congrArg f CurveShape.flip_one).trans g.symm⟩
  exact False.elim (n (a.trans g.symm))

/-! Ends in the Q disk. -/

def lipRadius (k : Bool) := (rightModel k).radiusAtHeight (cut true)

lemma lipRadius_large (k) : 9 < lipRadius k :=
  rad_hi _ (wide_of (seamInterval_of (cut_mem true)))

lemma read_foot (k : Bool) (y) :
    (rightModel k).baseMap (cutCircle true y) = polarPoint (y ^ multiplicity k) (lipRadius k) := by
  cases k
  · exact square_outer y _
  · rw [multiplicity]; simp only [↓reduceIte, pow_one]; rfl

lemma begin_ray (k) :
    (rightModel k).baseMap (cutCircle true 1) = (lipRadius k : ℂ) := by
  rw [read_foot]; simp [polarPoint, Complex.real_smul]

lemma end_ray (k) :
    (rightModel k).baseMap (cutCircle true (spin (endpoint k))) = -(lipRadius k : ℂ) := by
  have e : ((spin (endpoint k)) ^ multiplicity k) = -1 := by
    have p := orbitAngle_head k 0
    simpa [orbitAngle, p₁] using congrArg Inv.inv p
  rw [read_foot, e]
  simp [polarPoint, Complex.real_smul]

lemma ray_positive {x : ℝ} (h : 0 < x) : unitDirection x = 1 :=
  (by simpa [polarPoint, Complex.real_smul] using unitDirection_polarPoint 1 h)

lemma ray_negative {x : ℝ} (h : 0 < x) : unitDirection (- (x : ℂ)) = -1 :=
  (by simpa [polarPoint, Complex.real_smul] using unitDirection_polarPoint (-1) h)

lemma cap_sweep (k : Bool) (c₀ : c 0 = lipRadius k)
    (c₁ : c 1 = - (lipRadius k : ℂ))
    (m : ∀ t ∈ seg, lipRadius k ≤ ‖c t‖) {d}
    (w : Winding 0 c d) (j : Bool) : Winding ((rightModel k).hole j) c d := by
  obtain ⟨u, hu, e⟩ : ∃ u ∈ Icc (-1 : ℝ) 1, (rightModel k).hole j = (u : ℂ) := by
    cases j
    · cases k
      · exact ⟨0, by norm_num, Complex.ofReal_zero.symm⟩
      · exact ⟨-1, by norm_num, by rw [Complex.ofReal_neg, Complex.ofReal_one]; rfl⟩
    · exact ⟨1, by norm_num, Complex.ofReal_one.symm⟩
  let p (s : ℝ) := ((s*u : ℝ) : ℂ)
  have h (s) (hs : s ∈ seg) : |s*u| < lipRadius k := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_le.mpr hu)).trans_lt
      (lt_trans (by norm_num) (lipRadius_large k))

  have n (s) (hs : s ∈ seg) (t) (ht : t ∈ seg) : c t ≠ p s :=
    fun l => (h s hs).not_ge (by simpa [l, p] using m t ht)
  have rays (s) (hs : s ∈ seg) :
      directionFrom (p s) (c 0) = 1 ∧ directionFrom (p s) (c 1) = -1 := by
    obtain ⟨l, r⟩ := abs_lt.mp (h s hs)
    unfold directionFrom p
    rw [c₀, c₁, ← neg_add', ← Complex.ofReal_sub, ← Complex.ofReal_add]
    exact ⟨ray_positive (by linarith), ray_negative (by linarith)⟩
  rw [show _ = p 1 from e.trans (by simp [p])]
  refine ⟨w.continuous, fun ⟨_, ht, l⟩ => n _ seg_one _ ht l, ?_⟩
  apply AngleChange.homotopy (h := fun s => directionFrom (p s) ∘ c)
  · simpa [p] using w.angleChange
  · have ct : ContinuousOn (fun z => c z.2 - p z.1) (seg ×ˢ seg) :=
      (w.continuous.comp continuousOn_snd (fun _ hz => hz.2)).sub (by unfold p; fun_prop)
    exact fun z hz => ((smoothAt_unitDirection (sub_ne_zero.mpr
            (n _ hz.1 _ hz.2))).continuous.comp_continuousWithinAt
      (f := fun z : ℝ × ℝ => c z.2 - p z.1) (ct z hz))
  · intro s hs
    simp only [comp_apply, (rays s hs).1, (rays s hs).2, (rays _ seg_zero).1, (rays _ seg_zero).2]

/-- Close a profiled return by a cap of measured sweep. -/
lemma PrescribedWinding.wind (h : PrescribedWinding k i f)
    (c₀ : c 0 = lipRadius k) (c₁ : c 1 = -(lipRadius k : ℂ))
    (m : ∀ t ∈ seg, lipRadius k ≤ ‖c t‖)
    {d} (w : Winding 0 c d) (j : Bool) :
    Winding ((rightModel k).hole j) (concat ((rightModel k).baseMap ∘ f) c)
      ((if j = i then -1/2 else 1/2) + d) :=
  (h.sweep j).concat (cap_sweep k c₀ c₁ m w j)
    (by rw [comp_apply, h.right, c₀, begin_ray])

private noncomputable def arc (k : Bool) (t : ℝ) :=
  cutCircle true (spin ((endpoint k - 1)*t))

private lemma arc₀ (k : Bool) : arc k 0 = cutCircle true 1 := by
  simp [arc, PageFibration.spin_zero]

private lemma arc₁ (k : Bool) : arc k 1 = cutCircle true (spin (endpoint k)) := by
  simp [arc, PageFibration.spin_sub, spin_one]

private lemma arc_continuous (k : Bool) : Continuous (arc k) := by
  change Continuous (fun t => PageCharts.radius true • ((spin ((endpoint k - 1)*t)) : ℂ))
  exact (continuous_const (y := PageCharts.radius true)).smul
    (spin_cont.comp (continuous_const.mul continuous_id)).subtype_val

private lemma arc_wind (h : PrescribedWinding k i f) (j : Bool) :
    Winding ((rightModel k).hole j) ((rightModel k).baseMap ∘ concat f (arc k))
      (if j = i then -1 else 0) := by
  have p : 0 < lipRadius k := by linarith [lipRadius_large k]
  have form (t : ℝ) :
      ((rightModel k).baseMap ∘ arc k) t = polarPoint (spin (-1/2*t)) (lipRadius k) := by
    rw [comp_apply, arc, read_foot]
    cases k
    · rw [show multiplicity false = 2 from rfl, sq, ← PageFibration.spin_add]
      simp only [endpoint, Bool.false_eq_true,↓reduceIte]
      ring_nf
    rw [show multiplicity true = 1 from rfl, pow_one]; norm_num [endpoint]
  have n t : ‖((rightModel k).baseMap ∘ arc k) t‖ = lipRadius k :=
    (congrArg norm (form t)).trans (polarPoint_norm _ p.le)
  rw [concat_post, show (if j = i then (-1 : ℝ) else 0) =
    (if j = i then -1/2 else 1/2)+-1/2 by split <;> norm_num]
  apply h.wind (by rw [comp_apply, arc₀, begin_ray]) (by rw [comp_apply, arc₁, end_ray])
    (fun t _ => (n t).ge)
  refine ⟨?_, ?_, fun t => -1/2*t, by fun_prop, ?_, by simp⟩
  · rw [funext form]
    exact ((continuous_const (y := lipRadius k)).smul (spin_cont.comp (continuous_const.mul
      continuous_id)).subtype_val).continuousOn
  · rintro ⟨t, _, e⟩; exact p.ne (by rw [← n t, e, norm_zero])
  intro t _
  simp only [comp_apply, directionFrom, sub_zero]
  exact (congrArg unitDirection (form t)).trans (unitDirection_polarPoint _ p)

lemma ParametrizedReturn.omits (h : ParametrizedReturn k b f) (j) :
    pole j ∈ Manifold.PlanarIsotopy.openDisk (PageCharts.radius b) \ f '' seg := by
  refine ⟨Manifold.PlanarIsotopy.mem_openDisk.mpr (by rw [norm_pole]; exact radius_one b), ?_⟩
  rintro ⟨_, t, e⟩
  exact (twicePuncturedDisk_iff.mp (h.regular t).1).2 j e

private lemma exists_commonWinding (h : ParametrizedReturn k true f)
    (m : -1 ∈ connectedComponentIn (Manifold.PlanarIsotopy.openDisk (PageCharts.radius true) \ f ''
          seg) 1) :
    ∃ d : ℤ, Winding 1 (concat f (arc k)) d ∧ Winding (-1) (concat f (arc k)) d := by
  have e := h.right.trans (arc₀ k).symm
  have a := h.omits true
  have off :
      Manifold.PlanarIsotopy.openDisk (PageCharts.radius true) \ f '' seg ⊆
        (concat f (arc k) '' seg)ᶜ := by
    rw [concat_image e]
    rintro x hx (g | ⟨t,_,rfl⟩)
    · exact hx.2 g
    exact boundaryCircle_not (cutCircle_lip ..) hx.1
  obtain ⟨r, w⟩ := has_winding (p := 1)
    (concat_continuous h.page.embeddedArc.ct (arc_continuous k).continuousOn e) (off a)
  have op : IsOpen (Manifold.PlanarIsotopy.openDisk (PageCharts.radius true) \ f '' seg) :=
    Metric.isOpen_ball.sdiff (isCompact_Icc.image_of_continuousOn h.page.embeddedArc.ct).isClosed
  have s : concat f (arc k) 0 = concat f (arc k) 1 := by
    rw [concat_zero, concat_one, h.left, arc₁]
  obtain ⟨d, rfl⟩ := w.int s

  exact ⟨d, w, w.across s
    (op.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr a))
    (mem_connectedComponentIn a) m ((connectedComponentIn_subset ..).trans off)⟩

lemma PrescribedWinding.essential (ok : k = false → i = true) (h : PrescribedWinding k i f)
    (ch : DiskArc (PageCharts.radius true) (f '' seg)) :
    SeparatesPoles (PageCharts.radius true) (f '' seg) := by
  refine ⟨ch, h.omits true, h.omits false, ?_⟩
  intro m
  obtain ⟨d, u, v⟩ := exists_commonWinding h.toParametrizedReturn m
  cases k
  · obtain rfl := ok rfl
    have eq : -1 = (d : ℝ) + d := by
      apply (arc_wind h true).angleChange.unique
      refine (u.angleChange.mul v.angleChange).congr ?_
      intro t ht
      change directionFrom 1 _ * directionFrom (-1) _ = directionFrom 1 (_^2)
      have e (z : ℂ) : z^2 - 1 = (z-1)*(z - -1) := by ring
      unfold directionFrom
      rw [e, unitDirection_mul (sub_ne_zero.mpr (u.ne ht)) (sub_ne_zero.mpr (v.ne ht))]
    have : -1 = d + d := by exact_mod_cast eq
    omega
  · have eq := ((arc_wind h true).unique u).trans ((arc_wind h false).unique v).symm
    cases i <;> norm_num at eq

end Western.ThroughLinks.ReturnArc

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.ThroughLinks.ReturnArc
open PageFibration PageFibration.PuncturedDisk
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

namespace LiftedArc

def sign (b : Bool) : ℝ := if b then 1 else -1

def pivot (b : Bool) : ℂ := if b then -Complex.I else Complex.I

def turns (b : Bool) (z : ℂ) :=
  (pivot b * z).arg / (2*Real.pi) - (pivot b).arg / (2*Real.pi)

lemma positive (b) {x : ℝ} (h : 0 < x) : turns b x = 0 := by
  rw [turns, Complex.arg_mul_real h, sub_self]

lemma negative (b) {x : ℝ} (h : 0 < x) : turns b (-x) = sign b / 2 := by
  rw [turns, mul_neg, ← neg_mul, Complex.arg_mul_real h]
  cases b <;> simp [pivot, sign] <;> field_simp <;> ring

lemma turns_continuous {b z} (s : pivot b * z ∈ Complex.slitPlane) :
    ContinuousAt (turns b) z :=
  (((Complex.continuousAt_arg s).comp (f := fun z => pivot b * z)
    (continuousAt_const.mul continuousAt_id)).div_const _).sub continuousAt_const

lemma spin_arg {z : ℂ} (n : z ≠ 0) :
    spin (z.arg / (2 * Real.pi)) = unitDirection z := by
  apply Subtype.ext
  rw [unitDirection_val n]
  change Complex.exp _ = _
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact (eq_div_iff (by exact_mod_cast (norm_pos_iff.mpr n).ne')).mpr
    (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])

lemma spin_turns (b) {z : ℂ} (n : z ≠ 0) : spin (turns b z) = unitDirection z := by
  have e : pivot b ≠ 0 := by cases b <;> simp [pivot]
  rw [turns, PageFibration.spin_sub, spin_arg (mul_ne_zero e n), spin_arg e, unitDirection_mul e n]
  simp

open Real (smoothTransition)

def height (i : Bool) (x : ℝ) :=
  sign i * (2 * smoothTransition x - 1) * smoothTransition (4 - x^2)

lemma height_cut (i) {x} (h : 2 ≤ |x|) : LiftedArc.height i x = 0 := by
  rw [LiftedArc.height, smoothTransition.zero_of_nonpos (show 4 - x^2 ≤ 0 by nlinarith [sq_abs x]),
    mul_zero]

lemma height_bound (i x) : |height i x| ≤ 1 := by
  rw [LiftedArc.height,abs_mul,abs_mul,show |sign i| = 1 by cases i <;> simp [sign],one_mul]
  have lo := smoothTransition.nonneg x
  have hi := smoothTransition.le_one x
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;>
    linarith))).trans ((abs_of_nonneg (smoothTransition.nonneg _)).trans_le
      (smoothTransition.le_one _))

lemma height_smooth (i) : ContDiff ℝ ∞ (LiftedArc.height i) :=
  (contDiff_const.mul ((contDiff_const.mul smoothTransition.contDiff).sub
    contDiff_const)).mul (smoothTransition.contDiff.comp (by fun_prop))

lemma height_hole (k i j) :
    LiftedArc.height i ((rightModel k).hole j).re = sign (i == j) := by
  have left : ((rightModel k).hole false).re ∈ Icc (-1 : ℝ) 0 := by
    cases k <;> norm_num [rightModel, PuncturedDisk.hole, PuncturedDisk.left, show PuncturedDisk.rightProduct ≠ rightCable by decide]
  cases j
  · rw [LiftedArc.height, smoothTransition.zero_of_nonpos left.2,
      smoothTransition.one_of_one_le (by nlinarith [left.1,left.2])]
    cases i <;> norm_num [sign]
  · change LiftedArc.height i 1 = _
    rw [LiftedArc.height, smoothTransition.one_of_one_le le_rfl,
      smoothTransition.one_of_one_le (by norm_num)]
    cases i <;> norm_num [sign]

def graph (i : Bool) (x : ℝ) : ℂ := ⟨x, LiftedArc.height i x⟩

lemma graph_cut (i) {x} (h : 2 ≤ |x|) : graph i x = x :=
  Complex.ext rfl (height_cut i h)

lemma graph_short (i) {x : ℝ} (h : |x| < 2) : ‖graph i x‖ < 3 := by
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    (add_lt_add_of_lt_of_le h (height_bound i x) |>.trans_le (by norm_num))

lemma graph_smooth (i) : ContDiff ℝ ∞ (graph i) := by
  have e : graph i = fun x : ℝ => x + (LiftedArc.height i x : ℂ) * Complex.I :=
    funext (fun x => Complex.ext (by simp [graph]) (by simp [graph]))
  rw [e]
  exact Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
    (height_smooth i)).mul contDiff_const)

lemma hole_real (k j) :
    ∃ a ∈ Icc (-1 : ℝ) 1, (rightModel k).hole j = (a : ℂ) := by
  refine ⟨((rightModel k).hole j).re, abs_le.mp ?_, ?_⟩
  · exact (Complex.abs_re_le_norm _).trans ((rightModel k).hole_norm j)
  · cases j
    · cases k
      · rfl
      · change (-1 : ℂ) = _
        change (-1 : ℂ) = ((-1 : ℝ) : ℂ)
        simp
    rfl

lemma graph_slit (k i j x) :
    pivot (i == j) * (graph i x - (rightModel k).hole j) ∈ Complex.slitPlane := by
  obtain ⟨a, _, e⟩ := hole_real k j
  have c := height_hole k i j
  rw [e, Complex.ofReal_re] at c
  rw [e]
  by_cases h : x = a
  · left; rw [h]; cases b : (i == j) <;> simp [pivot, graph, c, b, sign]
  right
  cases (i == j)
  · simpa [pivot, graph, sub_eq_zero] using h
  · simpa [pivot, graph, sub_eq_zero] using Ne.symm h

lemma graph_ne (k i j x) : graph i x ≠ (rightModel k).hole j :=
  fun e => Complex.slitPlane_ne_zero (graph_slit k i j x) (by rw [e, sub_self, mul_zero])

def scale (k : Bool) : ℝ → ℝ :=
  fun t => (2*t-1)*lipRadius k

lemma scale₀ (k) : scale k 0 = -lipRadius k := by simp [scale]

lemma scale₁ (k) : scale k 1 = lipRadius k := by unfold scale; ring

lemma scale_pos (k t) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (scale k) t := by
  apply Manifold.Orientation.positiveAt_real
  · exact Eventually.of_forall fun _ => by unfold scale; fun_prop
  erw [(((hasDerivAt_id' t).const_mul 2).sub_const 1 |>.mul_const
    (lipRadius k)).deriv]
  linarith [lipRadius_large k]

lemma scale_strict (k) : StrictMono (scale k) :=
  fun _ _ h => (mul_lt_mul_of_pos_right (by linarith) (by linarith [lipRadius_large k]))

lemma scale_image (k) :
    scale k '' seg = Icc (-lipRadius k) (lipRadius k) := by
  rw [← scale₀, ← scale₁]
  exact Subset.antisymm ((scale_strict k).monotone.mapsTo_Icc.image_subset)
    (intermediate_value_Icc zero_le_one (by unfold scale; fun_prop))

def detour (k i : Bool) := graph i ∘ scale k

lemma detour₀ (k i) : detour k i 0 = -(lipRadius k : ℂ) := by
  rw [detour, comp_apply, scale₀, graph_cut, Complex.ofReal_neg]
  rw [abs_neg]
  linarith [le_abs_self (lipRadius k), lipRadius_large k]

lemma detour₁ (k i) : detour k i 1 = (lipRadius k : ℂ) := by
  rw [detour, comp_apply, scale₁, graph_cut]
  linarith [le_abs_self (lipRadius k), lipRadius_large k]

lemma detour_smoothAt (k i t) : SmoothAt R ComplexPlane (detour k i) t :=
  (smoothAt_of_global (A := R) (B := ComplexPlane) (graph_smooth i).contMDiff _).comp
    (smoothAt_of_preservesOrientation (scale_pos k t))

lemma detour_piece (k i) :
    ProperArc ComplexPlane (Manifold.PlanarIsotopy.openDisk (lipRadius k)) (detour k i) := by
  refine ⟨⟨fun t _ => ?_, fun x _ y _ e => (scale_strict k).injective
    (congrArg Complex.re e)⟩, ?_, ?_, ?_⟩
  · have p : ImmersionAt R R (Complex.re ∘ detour k i) t :=
      LocalDiffeoAt.immersionAt (scale_pos k t).regular
    exact p.of_comp (detour_smoothAt ..)
      (smoothAt_of_global Complex.reCLM.contDiff.contMDiff _)
  · rw [detour₀, Manifold.PlanarIsotopy.mem_openDisk]
    simpa using (le_abs_self (lipRadius k)).not_gt
  · rw [detour₁, Manifold.PlanarIsotopy.mem_openDisk]
    simpa using (le_abs_self (lipRadius k)).not_gt
  · intro t m
    rw [Manifold.PlanarIsotopy.mem_openDisk, detour, comp_apply]
    rcases lt_or_ge |scale k t| 2 with h|h
    · exact (graph_short i h).trans (lt_trans (by norm_num) (lipRadius_large k))
    rw [graph_cut _ h, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨(scale₀ k).symm.trans_lt (scale_strict k m.1),
      (scale_strict k m.2).trans_eq (scale₁ k)⟩

lemma detour_sweep (k i j) :
    Winding ((rightModel k).hole j) (detour k i) (if j = i then -1/2 else 1/2) := by
  have ct : Continuous (detour k i) :=
    continuous_iff_continuousAt.mpr fun _ => (detour_smoothAt ..).continuous
  refine ⟨ct.continuousOn, ?_, fun t => turns (i == j) (detour k i t - (rightModel k).hole j),
    ?_, ?_, ?_⟩
  · rintro ⟨_, _, e⟩; exact graph_ne k i j _ e
  · exact fun t _ => ((turns_continuous (graph_slit k i j (scale k t))).comp
      (f := fun t => detour k i t - (rightModel k).hole j)
      (ct.continuousAt.sub continuousAt_const)).continuousWithinAt
  · exact fun _ _ => (spin_turns _ (sub_ne_zero.mpr (graph_ne k i j _))).symm
  obtain ⟨a, ha, e⟩ := hole_real k j
  dsimp
  rw [e, detour₁, detour₀, ← Complex.ofReal_sub, ← neg_add', ← Complex.ofReal_add,
    positive _ (by linarith [ha.2, lipRadius_large k]),
    negative _ (by linarith [ha.1,lipRadius_large k])]
  cases i <;> cases j <;> norm_num [sign]

/-! Square lift, and radiality. -/

def branch (k : Bool) (z : ℂ) : ℂ :=
  if k then z else polarPoint (spin (turns false z / 2)) (Real.sqrt ‖z‖)

lemma read_branch (k) (z) : (rightModel k).baseMap (branch k z) = z := by
  cases k
  · change (polarPoint _ _)^2 = z
    by_cases h : z = 0
    · subst z; simp [polarPoint]
    have e : spin (turns false z / 2)^2 = unitDirection z := by
      rw [sq, ← PageFibration.spin_add, add_halves, spin_turns _ h]
    calc
      _ = polarPoint (spin (turns false z / 2)^2) ‖z‖ := by
        rw [polarPoint, polarPoint, Complex.real_smul, mul_pow, ← Complex.ofReal_pow,
          Real.sq_sqrt (norm_nonneg _)]
        simp [Complex.real_smul]
      _ = z := by rw [e,polarPoint_unitDirection]
  rfl

lemma radius_pow (k : Bool) :
    lipRadius k = (rightModel k).powRad (PageCharts.radius true) := by cases k <;> rfl

lemma branch_right (k : Bool) {x : ℝ} (h : 0 < x) :
    branch k ((rightModel k).powRad x) = polarPoint 1 x := by
  cases k
  · change polarPoint (spin (turns false ((x^2 : ℝ) : ℂ) / 2)) _ = _
    rw [positive _ (by positivity)]
    rw [Complex.norm_real, Real.norm_eq_abs, show (rightModel false).powRad x = x^2 from rfl,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_sq h.le, zero_div, PageFibration.spin_zero]
  · change (x : ℂ) = _
    simp [polarPoint, Complex.real_smul]

lemma branch_left (k : Bool) {x : ℝ} (h : 0 < x) :
    branch k (-(↑((rightModel k).powRad x))) = polarPoint (spin (endpoint k)) x := by
  cases k
  · change polarPoint (spin (turns false (-((x^2 : ℝ) : ℂ)) / 2)) _ = _
    rw [negative _ (by positivity), norm_neg, Complex.norm_real, Real.norm_eq_abs,
      show (rightModel false).powRad x = x^2 from rfl,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_sq h.le]
    rw [show endpoint false = sign false / 2 / 2 + 1 by norm_num [endpoint,sign],
      PageFibration.spin_add, spin_one, mul_one]
  · change -(x : ℂ) = polarPoint (spin (1/2)) _
    rw [spin_half]
    simp [polarPoint, Complex.real_smul]

def path (k i) := branch k ∘ detour k i

lemma path_proj (k i) : (rightModel k).baseMap ∘ path k i = detour k i :=
  funext fun _ => read_branch ..

lemma path_continuous (k i) (ok : k = false → i = true) :
    Continuous (path k i) := by
  have c : Continuous (detour k i) :=
    continuous_iff_continuousAt.mpr fun _ => (detour_smoothAt ..).continuous
  cases k with
  | true => exact c
  | false =>
    obtain rfl := ok rfl
    have ct : Continuous (turns false ∘ detour false true) := by
      apply continuous_iff_continuousAt.mpr
      refine fun t => (turns_continuous ?_).comp c.continuousAt

      have u := graph_slit false true false (scale false t)
      rw [show (rightModel false).hole false = 0 from rfl, sub_zero] at u
      exact u
    exact c.norm.sqrt.smul (spin_cont.comp (ct.div_const _)).subtype_val

lemma detour_disk (k i) {t} (h : t ∈ seg) : detour k i t ∈ (rightModel k).disk := by
  refine (rightModel k).disk_iff.mpr ⟨lt_of_le_of_lt ?_ ((rightModel k).rad_in
    (seamInterval_of (cut_mem true))), fun j => graph_ne k i j _⟩
  have p : 0 < lipRadius k := by linarith [lipRadius_large k]
  change _ ≤ lipRadius k
  rcases h.1.eq_or_lt with rfl|l
  · rw [detour₀, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]
  rcases h.2.eq_or_lt with rfl|r
  · rw [detour₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]
  exact (Manifold.PlanarIsotopy.mem_openDisk.mp ((detour_piece k i).maps ⟨l, r⟩)).le

lemma path_regular (k i) : MapsTo (path k i) seg (rightModel k).regular := by
  intro t h
  cases k
  · obtain ⟨a, b⟩ : path false i t ∈ PageCharts.twicePuncturedDisk ∧ path false i t ≠ 0 :=
      square_disk.mp (by
        change ((rightModel false).baseMap ∘ path false i) t ∈ _
        rw [path_proj]
        exact detour_disk false i h)
    exact ⟨a, fun _ => b⟩
  · exact ⟨detour_disk true i h, fun e => by cases e⟩

private lemma lift_smoothAt {f : ℝ → ℂ} {g : ℂ → ℂ} {x}
    (c : Continuous f) (i : Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane g (f x))
      (s : SmoothAt R ComplexPlane (g ∘ f) x) :
    SmoothAt R ComplexPlane f x := by
  obtain ⟨r, v, e⟩ := i.immersionAt.ret
  apply (v.comp (B := ComplexPlane) (f := g ∘ f) s).congr
  exact c.continuousAt.eventually e

lemma profile (k i) (ok : k = false → i = true) :
    PrescribedWinding k i (path k i) := by
  refine ⟨⟨?_, ?_, ?_, path_regular k i, ?_⟩, ?_⟩
  · rw [path, comp_apply, detour₀, radius_pow, branch_left _ (PageCharts.radius_oriented _)]
    rfl
  · rw [path, comp_apply, detour₁, radius_pow, branch_right _ (PageCharts.radius_oriented _)]
    rfl
  · intro t h
    apply lift_smoothAt (path_continuous k i ok) (baseMap_localDiffeoAt (path_regular k i h))
    rw [path_proj]; exact detour_smoothAt ..
  · change ProperArc ComplexPlane _ ((rightModel k).baseMap ∘ path k i)
    rw [path_proj]; exact detour_piece ..
  · intro j; rw [path_proj]; exact detour_sweep ..

lemma outer_detour (k i) {s : ℝ} (l : 3 < s) (u : s ≤ lipRadius k) :
    detour k i '' seg ∩ boundaryCircle s = {(s : ℂ), -(s : ℂ)} := by
  rw [detour, image_comp, scale_image]
  have a : 0 ≤ s := by linarith
  apply Subset.antisymm
  · rintro _ ⟨⟨x, _, rfl⟩, h⟩
    rw [mem_boundaryCircle] at h
    rcases lt_or_ge |x| 2 with t|t
    · exact ((graph_short i t).not_ge (l.trans_eq h.symm).le).elim
    rw [graph_cut i t] at h ⊢
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rcases abs_choice x with e|e
    · left; rw [←h, e]
    · right; exact show (x : ℂ) = -s from by rw [←h,e,Complex.ofReal_neg,neg_neg]
  · have p : (s : ℂ) ∈ boundaryCircle s := mem_boundaryCircle.mpr (by simp [a])
    have t : 2 ≤ |s| := by linarith [le_abs_self s]
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨⟨⟨s, ⟨by linarith, u⟩, graph_cut i t⟩, p⟩,
      ⟨⟨-s, ⟨by linarith, by linarith⟩,
        (graph_cut i (by rwa [abs_neg])).trans (Complex.ofReal_neg _)⟩,
        by rw [mem_boundaryCircle,norm_neg]; exact mem_boundaryCircle.mp p⟩⟩

lemma radial (k i x) {s} (l : 3 < s) (u : s ≤ PageCharts.radius true) :
    polarPoint x s ∈ path k i '' seg ↔ x = 1 ∨ x = spin (endpoint k) := by
  have p : 0 < s := by linarith
  have l' : 3 < (rightModel k).powRad s := by unfold powRad; split; nlinarith; exact l
  have u' : (rightModel k).powRad s ≤ lipRadius k := by
    rw [radius_pow]; unfold powRad; split
    · exact pow_le_pow_left₀ p.le u _
    exact u
  have lift :
      polarPoint x s ∈ path k i '' seg ↔
      polarPoint x s ∈ branch k '' (detour k i '' seg ∩ boundaryCircle ((rightModel k).powRad s)) := by
    rw [path, image_comp]
    refine ⟨?_, fun m => image_mono inter_subset_left m⟩
    rintro ⟨y, m, e⟩
    refine ⟨y, ⟨m, ?_⟩, e⟩
    rw [← read_branch k y, e, mem_boundaryCircle]
    cases k
    · exact (norm_pow _ _).trans (congrArg (· ^ 2) (polarPoint_norm _ p.le))
    exact polarPoint_norm _ p.le
  have inj : Injective (fun y => polarPoint y s) := (show LeftInverse unitDirection _
    from fun _ => unitDirection_polarPoint _ p).injective
  rw [lift, outer_detour _ _ l' u', image_insert_eq, image_singleton, branch_right _ p,
    branch_left _ p, mem_insert_iff, mem_singleton_iff]
  exact or_congr inj.eq_iff inj.eq_iff

end LiftedArc

lemma ParametrizedReturn.sub {k b f} (h : ParametrizedReturn k b f) : f '' seg ⊆ cutDisk b := by
  rintro _ ⟨t, m, rfl⟩
  rcases m.1.eq_or_lt with rfl|l
  · rw [h.left]; exact cutCircle_cutDisk ..
  rcases m.2.eq_or_lt with rfl|r
  · rw [h.right]; exact cutCircle_cutDisk ..
  exact ⟨Metric.ball_subset_closedBall (h.page.maps ⟨l, r⟩), (h.regular m).1⟩

lemma return_Q (k i : Bool) (ok : k = false → i = true) :
    ∃ f, PrescribedWinding k i f ∧ SeparatesPoles (PageCharts.radius true) (f '' seg) := by
  have h := LiftedArc.profile k i ok
  refine ⟨_, h, h.essential ok ?_⟩
  have r := h.page
  refine ⟨⟨r.properCurve, radius_oriented _, h.toParametrizedReturn.sub.trans inter_subset_left,
        ?_⟩,
    r.embeddedArc.connected, ⟨_, mem_image_of_mem _ seg_zero, r.left⟩⟩
  have l : 3 < PageCharts.radius true := lt_of_lt_of_le (by norm_num) (radius_bounds _).1
  filter_upwards [Ioc_mem_nhdsLE l] with s hs x
  rw [LiftedArc.radial _ _ _ hs.1 hs.2, LiftedArc.radial _ _ _ l le_rfl]

end Western.ThroughLinks.ReturnArc

end

end OAI.Geometry.ExoticSphere
