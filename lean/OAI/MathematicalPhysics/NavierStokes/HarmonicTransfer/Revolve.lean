module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus

/-!
# Revolving a meridian-plane diffeomorphism

Point-set, regularity and determinant identities through the axis. Use
of **area** as coordinate makes the determinant computation polynomial;
regular division by area for the transverse multiplier. Also jet and
parameter estimates.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Revolve
open Analysis.AsymptoticField Meridian Set Filter Topology
open scoped FastCol
variable [Scale]

/-- Localized (unit ball) area-preserving diffeomorphism respecting the axis. -/
structure IsPair (f b : Plane → Plane) : Prop where
  reg : Regular f
  regular_back : Regular b
  left (p) : b (f p) = p
  right (p) : f (b p) = p
  axis {p} : p.1 = 0 → (f p).1 = 0
  axis_back {p} : p.1 = 0 → (b p).1 = 0
  outside {p} : 1 < ‖p‖ → f p = p
  det (p) : jac f p = 1

def project (x : AsymptoticVector3) : Plane := (area x, x 2)

/-- Two points with the same horizontal direction (including axial case). -/
def Ray (x y : AsymptoticVector3) := ∃ a : 𝓡, 0 < a ∧ hor y = a • hor x

lemma area_smul {x y : AsymptoticVector3} {a : 𝓡} (e : hor y = a • hor x) :
    area y = a ^ 2 * area x := by
  have h₀ : y 0 = a * x 0 := congrFun e 0
  have h₁ : y 1 = a * x 1 := congrFun e 1
  rw [area, h₀, h₁, area]
  ring

lemma Ray.trans {x y z} (h : Ray x y) (h' : Ray y z) : Ray x z :=
  let ⟨_, ha, ea⟩ := h
  let ⟨_, hb, eb⟩ := h'
  ⟨_, mul_pos hb ha, by rw [eb, ea, smul_smul]⟩

lemma Ray.symm {x y} (h : Ray x y) : Ray y x :=
  let ⟨_, ha, ea⟩ := h
  ⟨_, inv_pos.mpr ha, by rw [ea, inv_smul_smul₀ ha.ne']⟩

lemma Ray.smul {x y} (h : Ray x y) {b : 𝓡} (hb : 0 ≤ b)
    (ey : area y = b ^ 2 * area x) : hor y = b • hor x := by
  obtain ⟨a, ha, e⟩ := h
  rw [e]
  by_cases hx : area x = 0
  · have h0 := area_eq_zero.mp hx
    have : hor x = 0 := by
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2
    simp [this]
  · rw [(sq_eq_sq₀ ha.le hb).mp (mul_right_cancel₀ hx ((area_smul e).symm.trans ey))]

lemma Ray.unique {x y} (h : Ray x y) (e : project x = project y) :
    x = y := by
  apply ext_hor _ (congrArg Prod.snd e)
  simpa using (h.smul zero_le_one (by rw [one_pow, one_mul]; exact congrArg Prod.fst e.symm)).symm

/-- Ratio of area coordinates (output to input), extended through zero radius,
defined by integrating the first partial. -/
def factor (f : Plane → Plane) (p : Plane) : 𝓡 :=
  intervalIntegral 0 1 fun t => (dirDerivWithin univ (1, 0) f (t * p.1, p.2)).1

def root (f : Plane → Plane) (p : Plane) := csqrt (factor f p)

/-- Space lift which keeps the azimuth angle (see `ray` and `polar_lift`). -/
def lift (f : Plane → Plane) (x : AsymptoticVector3) : AsymptoticVector3 :=
  mk3 (root f (project x) • hor x) (f (project x)).2

lemma regular_project : Regular project :=
  (Asymptotic.RegOn.area RegularOn.id).prod (RegularOn.id.apply 2)

lemma cdat_project (x v : AsymptoticVector3) :
    HasRegularDerivAlongAt x v project (dArea x v, v 2) :=
  (Asymptotic.CDAt.area HasRegularDerivAlongAt.id).prod (HasRegularDerivAlongAt.id.apply 2)

variable {f b : Plane → Plane}

lemma regular_factor (hf : Regular f) : Regular (factor f) := by
  refine RegularOn.ci ?_ (.const 0) (.const 1) (.of_isOpen isOpen_univ)
    uniqueDiffOn_univ
  exact (hf.cd uniqueDiffOn_univ (1, 0)).fst.after (by fun_prop)

namespace IsPair

lemma symm (h : IsPair f b) : IsPair b f := by
  refine ⟨h.regular_back, h.reg, h.right, h.left, h.axis_back, h.axis, ?_, ?_⟩
  · intro p hp
    simpa only [h.outside hp] using h.left p
  · intro p
    have e := jac_comp ((h.reg.regAt univ_mem).diff (p := b p))
      (h.regular_back.regAt univ_mem).diff
    simp only [h.right, jac_id, h.det, one_mul] at e
    exact e.symm

variable (h : IsPair f b)
include h

lemma area_eq (p : Plane) : factor f p * p.1 = (f p).1 := by
  have ni : NearlyInternalOn (fun t => (dirDerivWithin univ (1, 0) f (t, p.2)).1) (uIcc 0 p.1) :=
    (h.reg.cd uniqueDiffOn_univ (1, 0)).fst.ni.after (NearlyInternalOn.id.prod (.const _))
  have e := (intervalIntegral_unit ni).symm.trans (intervalIntegral_eq_sub
    (h.reg.fst.ni.after (NearlyInternalOn.id.prod (.const p.2)))
    fun t _ => ((ContinuousLinearMap.fst 𝓡 𝓡 𝓡).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_dirDerivWithin_left (p := (t, p.2)) (h.reg.regAt univ_mem).diff)).hasDerivWithinAt)
  rw [mul_comm]
  simpa [factor, h.axis (p := (0, p.2)) rfl] using e

lemma cancel_factor (p : Plane) : factor b (f p) * factor f p = 1 := by
  let S : Set Plane := {0}ᶜ ×ˢ univ
  have hd : Dense S := (dense_compl_singleton 0).prod dense_univ
  have eq : EqOn (fun q => factor b (f q) * factor f q) (fun _ => 1) S := by
    intro q hq
    exact mul_right_cancel₀ (show q.1 ≠ 0 from hq.1) (by
      rw [mul_assoc, h.area_eq, h.symm.area_eq, h.left, one_mul])
  exact eq.closure (continuousOn_univ.mp
    (((regular_factor h.regular_back).after h.reg).mul (regular_factor h.reg)).diff.continuousOn)
      continuous_const (hd p)

lemma pos (p : Plane) : 0 < factor f p := by
  by_contra! hn
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝓡 1
  have idle : f (a, p.2) = (a, p.2) := h.outside (ha.trans_le (norm_fst_le (a, p.2)))
  have endv : factor f (a, p.2) = 1 :=
    mul_right_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans ha)) (by
      simpa only [idle, one_mul] using h.area_eq (a, p.2))
  have ni : NearlyInternalOn (fun t => factor f (t, p.2)) (uIcc p.1 a) :=
    (regular_factor h.reg).ni.after (by fun_prop)
  obtain ⟨t, _, ht, -⟩ := ni.hit hn (endv.symm ▸ zero_le_one)
  have e := h.cancel_factor (t, p.2)
  rw [ht, mul_zero] at e
  exact zero_ne_one e

lemma sq_root (p : Plane) : root f p ^ 2 = factor f p :=
  sq_csqrt (h.pos p).le

lemma pos_root (p : Plane) : 0 < root f p :=
  csqrt_pos.mpr (h.pos p)

lemma cancel_root (p : Plane) : root b (f p) * root f p = 1 := by
  apply (sq_eq_sq₀ (mul_nonneg (h.symm.pos_root _).le (h.pos_root _).le) zero_le_one).mp
  rw [mul_pow, h.sq_root, h.symm.sq_root, h.cancel_factor, one_pow]

lemma regular_root : Regular (root f) :=
  (regular_factor h.reg).csqrt fun p _ => h.pos p

lemma regular_lift : Regular (lift f) :=
  RegOn.mk3 ((h.regular_root.after regular_project).smul (RegularOn.id.clm hor))
    (h.reg.snd.after regular_project)

lemma project_lift (x : AsymptoticVector3) : project (lift f x) = f (project x) :=
  Prod.ext ((area_smul (x := x) (hor_mk3 _ _)).trans (by rw [h.sq_root]; exact h.area_eq _)) rfl

lemma ray (x : AsymptoticVector3) : Ray x (lift f x) := ⟨_, h.pos_root _, hor_mk3 _ _⟩

lemma left_lift (x : AsymptoticVector3) : lift b (lift f x) = x :=
  ((h.ray x).trans (h.symm.ray _)).symm.unique (by rw [h.symm.project_lift, h.project_lift, h.left])

lemma idle {x : AsymptoticVector3} (hx : f (project x) = project x) : lift f x = x :=
  (h.ray x).symm.unique ((h.project_lift x).trans hx)

lemma polar_lift (z θ : 𝓡) {a : 𝓡} (ha : 0 ≤ a) :
    lift f (polar z θ a) = polar (f (a, z)).2 θ (f (a, z)).1 := by
  have hp : project (polar z θ a) = (a, z) := Prod.ext (area_polar _ _ ha) rfl
  have hpos : 0 ≤ 2 * (f (a, z)).1 := by
    rw [← h.area_eq]
    exact mul_nonneg zero_le_two (mul_nonneg (h.pos _).le ha)
  have e : csqrt (2 * (f (a, z)).1) = root f (a, z) * csqrt (2 * a) := by
    apply (sq_eq_sq₀ (csqrt_nonneg _) (mul_nonneg (h.pos_root _).le (csqrt_nonneg _))).mp
    rw [sq_csqrt hpos, mul_pow, sq_csqrt (mul_nonneg zero_le_two ha),
      h.sq_root, ← h.area_eq, mul_left_comm]
  rw [lift, hp]
  simp only [mk3, Pi.smul_apply, hor_zero, hor_one, polar_zero, polar_one]
  rw [polar, e]
  simp only [smul_eq_mul, mul_assoc]

lemma dirDerivWithin_fst (p v : Plane) :
    (dirDerivWithin univ v f p).1 =
      2 * root f p * dirDerivWithin univ v (root f) p * p.1 + root f p ^ 2 * v.1 := by
  rw [← ((h.reg.regAt univ_mem).cdat v).fst.2]
  have e : (fun q => (f q).1) = fun q => root f q ^ 2 * q.1 :=
    funext fun q => by rw [h.sq_root, h.area_eq]
  rw [e]
  simpa using (((h.regular_root.regAt (x := p) univ_mem).cdat v).pow
    2 |>.mul HasRegularDerivAlongAt.id.fst).2

lemma dirDerivWithin_lift (x v : AsymptoticVector3) :
    let p := project x
    let w : Plane := (dArea x v, v 2)
    let r := dirDerivWithin univ w (root f) p
    dirDerivWithin univ v (lift f) x =
      ![r * x 0 + root f p * v 0, r * x 1 + root f p * v 1, (dirDerivWithin univ w f p).2] := by
  have r := (cdat_project x v).after _ (h.regular_root.regAt univ_mem)
  have z := (cdat_project x v).after _ (h.reg.regAt univ_mem)
  exact ((r.mul (HasRegularDerivAlongAt.id.apply 0)).vecCons
    ((r.mul (HasRegularDerivAlongAt.id.apply 1)).vecCons (z.snd.vecCons .vecEmpty))).2

/-- Lifted Jacobian for (value of root, its two partials, two partials of height). -/
private def matrix (x : AsymptoticVector3) (m a b c d : 𝓡) : Matrix (Fin 3) (Fin 3) 𝓡 :=
  Matrix.of fun i j =>
    let r := dArea x (asymptoticUnitVec j) * a + asymptoticUnitVec j 2 * b
    ![r * x 0 + m * asymptoticUnitVec j 0, r * x 1 + m * asymptoticUnitVec j 1,
      dArea x (asymptoticUnitVec j) * c + asymptoticUnitVec j 2 * d] i

omit h in
private lemma det_matrix (x : AsymptoticVector3) (m a b c d : 𝓡) :
    (matrix x m a b c d).det =
      (2 * m * a * area x + m ^ 2) * d - c * (2 * m * b * area x) := by
  simp [Matrix.det_fin_three, matrix, dArea, area, asymptoticUnitVec]
  ring

lemma det_lift (x : AsymptoticVector3) : (jacobianWithin univ (lift f) x).det = 1 := by
  let p := project x
  have eq : jacobianWithin univ (lift f) x = matrix x (root f p)
      (dirDerivWithin univ (1, 0) (root f) p) (dirDerivWithin univ (0, 1) (root f) p)
      (dirDerivWithin univ (1, 0) f p).2 (dirDerivWithin univ (0, 1) f p).2 := by
    ext i j
    rw [jacobianWithin_apply, h.dirDerivWithin_lift]
    simp only [dirDerivWithin_univ]
    rw [plane_apply _ (dArea x (asymptoticUnitVec j), asymptoticUnitVec j 2),
      plane_apply _ (dArea x (asymptoticUnitVec j), asymptoticUnitVec j 2)]
    rfl
  rw [eq, det_matrix, show area x = p.1 from rfl]
  simpa only [jac, ← dirDerivWithin_univ, wedge,
    h.dirDerivWithin_fst, mul_one, mul_zero, add_zero] using h.det p

end IsPair

/-! ## Estimates -/

local notation "box(" r ")" => (Set.ofPred fun v => ‖v‖ ≤ r)

lemma project_unit {x : AsymptoticVector3} : ‖project x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [Prod.norm_def, project, norm_area_eq, norm_asymptoticVector3_max,
    max_le_iff, sq_le_one_iff₀ (by positivity), ← max_le_iff]

lemma offset_project {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1) {x : AsymptoticVector3} (hx : ‖x‖ ≤ 1) :
    CJetOffset box(r) project x r :=
  ((area_offset x hr h ((norm_le_pi_norm x 0).trans hx) ((norm_le_pi_norm x 1).trans hx)).mono
    (mul_one _).le).prod_same ((cart_coord_jet x 2 hr).toOffset hr)

lemma IsPair.outside_lift (h : IsPair f b) {x : AsymptoticVector3} (hx : 1 < ‖x‖) : lift f x = x :=
  h.idle (h.outside (not_le.mp (mt project_unit.mp hx.not_ge)))

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {F B : X → Plane → Plane}

/-- Joint near-internality of the plane maps implies the same for their
lifts, given uniform smooth control (the integral here involves derivatives). -/
lemma ni_lift {S : Set X} {s A : ℝ} (hs : 0 < s)
    (hn : NearlyInternalOn (fun p => F p.1 p.2) (S ×ˢ univ))
    (hr : ∀ i ∈ S, Regular (F i))
    (hj : ∀ i ∈ S, ∀ p, PositiveOrderJetBound box(s) (F i) p box(A)) :
    NearlyInternalOn (fun p => lift (F p.1) p.2) (S ×ˢ univ) := by
  have nr : NearlyInternalOn (fun p => root (F p.1) p.2) (S ×ˢ univ) := by
    unfold root factor
    apply NearlyInternalOn.csqrt
    apply NearlyInternalOn.intervalIntegral_const
    refine (hn.dirDerivWithin_of_map_ball hr hj hs (1, 0)).fst.comp
      (f := fun p : (X × Plane) × 𝓡 => (p.1.1, p.2 * p.1.2.1, p.1.2.2)) (by fun_prop) ?_
    exact fun _ h => ⟨h.1.1, trivial⟩
  have h : NearlyInternalOn (fun p => (p.1, project p.2)) (S ×ˢ univ) :=
    NearlyInternalOn.id.fst.prod (regular_project.ni.after NearlyInternalOn.id.snd)
  exact NearlyInternalOn.mk3
    ((nr.comp h fun _ h => ⟨h.1, trivial⟩).smul (NearlyInternalOn.id.snd.clm hor))
    (hn.snd.comp h fun _ h => ⟨h.1, trivial⟩)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

open Function (uncurry)

private lemma factor_formula (hf : Regular (uncurry F)) (q : X × Plane) :
    factor (F q.1) q.2 =
      intervalIntegral 0 1 fun t => (dirDerivWithin univ (0, 1, 0)
        (uncurry F) (q.1, t * q.2.1, q.2.2)).1 := by
  rw [factor]
  congr 1
  funext t
  exact congrArg Prod.fst ((hf.regAt univ_mem).dirDerivWithin_right _)

private lemma regular_integrand (hf : Regular (uncurry F)) :
    RegularOn (fun p : (X × Plane) × 𝓡 =>
      (dirDerivWithin univ (0, 1, 0) (uncurry F) (p.1.1, p.2 * p.1.2.1, p.1.2.2)).1)
      (univ ×ˢ uIcc 0 1) :=
  (hf.cd uniqueDiffOn_univ (0, 1, 0)).fst.after (by fun_prop)

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma regular_factor_joint (hf : Regular (uncurry F)) :
    Regular (fun q : X × Plane => factor (F q.1) q.2) := by
  simp_rw [factor_formula hf]
  refine RegularOn.ci ?_ (.const 0) (.const 1) (.of_isOpen isOpen_univ) uniqueDiffOn_univ
  exact regular_integrand hf

lemma regular_root_joint (hf : Regular (uncurry F)) (h : ∀ i, IsPair (F i) (B i)) :
    Regular (fun q : X × Plane => root (F q.1) q.2) :=
  (regular_factor_joint hf).csqrt fun _ _ => (h _).pos _

lemma regular_lift_joint (hf : Regular (uncurry F)) (h : ∀ i, IsPair (F i) (B i)) :
    Regular (fun q : X × AsymptoticVector3 => lift (F q.1) q.2) := by
  have p : Regular (fun q : X × AsymptoticVector3 => (q.1, project q.2)) :=
    RegularOn.id.fst.prod (regular_project.after RegularOn.id.snd)
  have r := (regular_root_joint hf h).after p
  exact RegOn.mk3 (r.smul (RegularOn.id.snd.clm hor)) (hf.snd.after p)

variable {s : ℝ}

lemma jet_factor_joint (hs : 0 < s) (hf : Regular (uncurry F))
    (jf : ∀ q, PositiveOrderJetBound box(s) (uncurry F) q box(1)) (q : X × Plane) :
    JetBound box(s) (fun p : X × Plane => factor (F p.1) p.2) q s⁻¹ := by
  simp_rw [factor_formula hf]
  apply JetBound.mono (A := ‖(1 : 𝓡) - 0‖ * s⁻¹) _ (by simp)
  refine JetBound.ci (regular_integrand hf) isOpen_univ (mem_univ q) ?_
  intro t ht
  have j := CJetOffset.id_box q hs.le
  have j' := (j.snd.fst.const_mul t).mono
    (mul_le_of_le_one_left hs.le (by simpa using dc_norm_step ht))
  have jm := j.fst.prod_same (j'.prod_same j.snd.snd)
  refine (((jf _).dirDerivWithin_ball hs (0, 1, 0)).fst.comp jm.toMap).mono ?_
  simp [Prod.norm_def]

section
variable (hs : 0 < s) (hs' : s ≤ 1)
variable (hf : Regular (uncurry F)) (hb : Regular (uncurry B)) (h : ∀ i, IsPair (F i) (B i))
variable (jf : ∀ q, PositiveOrderJetBound box(s) (uncurry F) q box(1))
variable (jb : ∀ q, PositiveOrderJetBound box(s) (uncurry B) q box(1))
include hs hs' hf hb h jf jb

lemma jet_root_joint (q : X × Plane) :
    JetBound box(s ^ 3) (fun p => root (F p.1) p.2) q s⁻¹ := by
  have j := jet_factor_joint hs hf jf q
  have low : s ≤ ‖factor (F q.1) q.2‖ := by
    rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hs), inv_mul_cancel₀ hs.ne',
      ← norm_one (α := 𝓡), ← (h q.1).cancel_factor q.2, norm_mul]
    exact mul_le_mul_of_nonneg_right (jet_factor_joint hs hb jb (q.1, F q.1 q.2)).norm
      (norm_nonneg _)
  have j' := j.toOffset.toMap.shrink_ball (pow_pos hs 2) (pow_le_one₀ hs.le hs')
  rw [← pow_succ, sq, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one] at j'
  have jp := ((j'.toOffset hs.le).mono low).cjet le_rfl
  refine (jp.csqrt ((h _).pos _) le_rfl).mono ?_
  change ‖root _ _‖ ≤ _
  apply le_of_sq_le_sq _ (inv_pos.mpr hs).le
  rw [← norm_pow, (h q.1).sq_root]
  exact j.norm.trans (le_self_pow₀ ((one_le_inv₀ hs).mpr hs') (by decide))

/-- Quantitative form, allowing a loss in the directional width
(a fixed power cost on derivatives). Regular division to get
`factor` costs a derivative, hence range bound `‖factor‖ ≤ s⁻¹`.
Likewise for the inverse, giving `‖factor‖ ≥ s`. Thus the root has
natural relative estimates on width `s³`; then allow for its size. -/
lemma jet_lift_joint (q : X × AsymptoticVector3) :
    PositiveOrderJetBound box(s ^ 4) (fun p => lift (F p.1) p.2) q box(1) := by
  have hp := pow_pos hs 3
  have hp' := pow_le_one₀ hs.le hs' (n := 3)
  have hi := (one_le_inv₀ hs).mpr hs'
  suffices j : PositiveOrderJetBound box(s ^ 3) (fun p => lift (F p.1) p.2) q box(s⁻¹) by
    simpa [← pow_succ', hs.ne'] using j.shrink_ball hs hs'
  have ji := CJetOffset.id_box q hp.le
  by_cases hx : 1 < ‖q.2‖
  · refine (ji.snd.mono (hp'.trans hi)).toMap.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hx] with p hp
    exact (h _).outside_lift hp
  push Not at hx
  have jm := (ji.fst.prod_same ((offset_project hp.le hp' hx).comp ji.snd.toMap)).toMap
  have r := (jet_root_joint hs hs' hf hb h jf jb _).comp jm
  have x := (ji.snd.mono hp').cjet hx
  have low : s ^ 3 ≤ s := pow_le_of_le_one hs.le hs' (by decide)
  have w := ((jf _).toOffset zero_le_one).comp (jm.mono fun _ h => le_trans h low)
  exact (CJetOffset.mk3_same
    ((r.smul (CJet.hor x)).mono (mul_one _).le).toOffset (w.snd.mono hi)).toMap

end

lemma IsPair.jet_lift (h : IsPair f b)
    (jf : ∀ p, PositiveOrderJetBound box(1) f p box(1))
    (jb : ∀ p, PositiveOrderJetBound box(1) b p box(1)) (x : AsymptoticVector3) :
    PositiveOrderJetBound box(1) (lift f) x box(1) := by
  have j := jet_lift_joint (F := fun _ : 𝓡 => f) (B := fun _ => b) zero_lt_one le_rfl
    (h.reg.after RegularOn.id.snd) (h.regular_back.after RegularOn.id.snd) (fun _ => h)
    (fun q => (((jf _).toOffset zero_le_one).comp_ball (varJet q).snd).toMap)
    (fun q => (((jb _).toOffset zero_le_one).comp_ball (varJet q).snd).toMap) (0, x)
  rw [one_pow] at j
  exact ((j.toOffset zero_le_one).comp_ball
    ((CJetOffset.const_unit 0).prod_same (varJet x))).toMap

end HarmonicTransfer.Revolve

end

end OAI.MathematicalPhysics.NavierStokes
