module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.TaylorAPI

/-!
# True cuts

For the vertex timing probes, it is useful to allow the source point,
the target point **and** the reference time to vary. Here we package:

* exact departure and arrival covector formulas (via the tautological
  form);
* quantitative comparison with empty cylinder cuts;
* comparison with approximate eikonal solutions;
* higher regularity allowed by transversality in a reflected metric.

For the role of similar cuts for patching a gauge in ADS (our argument only needs to align selected sheets).

Always take the **positive** Hamiltonian. `s` indicates positive or
negative direction *in time*. Thus with `s = .neg` the starting covector
points roughly opposite to the spatial direction from source to target.

Use `[CutTheory]`; obtain a working radius via
`obtain ⟨ρ,C,h⟩ := CutTheory.radius`. Then for any metric obeying
`Mild g ρ`, `h.cuts` gives exact local data and `h.compare` the max principle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Matrix Filter
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Ray

/-! ## Cuts -/

/-- A ray chord, from `q` at time `t` to `y` at time `b`, with
spatial frame covectors `ξ,η` at the two endpoints. -/
structure Join (g : Metric) (t : ℝ) (q y : S3) (b : ℝ) (ξ η : V 3) : Prop where
  ne : ξ ≠ 0
  flow : Ray.flow g .pos t b (q,ξ) = (y,η)

def Short (s : Sense) (t b : ℝ) : Prop := s.val * (b - t) ∈ Icc 0 2.6

open Classical in
/-- Arrival time of the short chord. Used only with length
and metric assumptions as in `CutRadius`, ensuring existence
and uniqueness. -/
def arrival (g : Metric) (s : Sense) (t : ℝ) (q y : S3) : ℝ :=
  epsilon (fun b => Short s t b ∧ ∃ ξ η, Join g t q y b ξ η)

def arc (q y : S3) : ℝ := S3.chi (y * q⁻¹)
/-- Gradient (in frame) of `arc` with respect to the target,
for arc strictly between `0` and `π`. -/
def heading (q y : S3) : V 3 := dir (S3.log (y * q⁻¹))

abbrev CutArgs := ℝ × V 4 × V 4

def liftArrival (g : Metric) (s : Sense) (x : CutArgs) : ℝ :=
  arrival g s x.1 (unit x.2.1) (unit x.2.2)

def liftError (g : Metric) (s : Sense) (x : CutArgs) : ℝ :=
  liftArrival g s x - (x.1 + s.val * arc (unit x.2.1) (unit x.2.2))

def frameGrad (A : S3 → ℝ) (y : S3) : V 3 :=
  fun i => fderiv ℝ (A ∘ unit) y.1 (frame y.1 (Pi.single i 1))

def dSource (g : Metric) (s : Sense) (t : ℝ) (q y : S3) : V 3 :=
  frameGrad (fun z => arrival g s t z y) q

def dTarget (g : Metric) (s : Sense) (t : ℝ) (q y : S3) : V 3 :=
  frameGrad (arrival g s t q) y

/-- Data at a single cut. -/
structure Cut (g : Metric) (s : Sense) (t : ℝ) (q y : S3) (E : ℝ) : Prop where
  short : Short s t (arrival g s t q y)
  join : ∃ ξ η, Join g t q y (arrival g s t q y) ξ η
  unique {b ξ η} : Join g t q y b ξ η → Short s t b → b = arrival g s t q y
  cont : ContinuousAt (liftArrival g s) (t,q.1,y.1)
  cd : q ≠ y → ContDiffAt ℝ 2 (liftArrival g s) (t,q.1,y.1)
  d {ξ η} : q ≠ y → Join g t q y (arrival g s t q y) ξ η →
    ∀ u v w, Ham g .pos (arrival g s t q y) (y,η) *
      fderiv ℝ (liftArrival g s) (t,q.1,y.1) (u,v,w) =
    Ham g .pos t (q,ξ) * u - ξ ⬝ᵥ coframe q.1 v + η ⬝ᵥ coframe y.1 w
  error : |arrival g s t q y - (t + s.val * arc q y)| ≤ E * arc q y
  source_err : q ≠ y → ‖dSource g s t q y + s.val • heading q y‖ ≤ E
  target_err : q ≠ y → ‖dTarget g s t q y - s.val • heading q y‖ ≤ E
  d_error : q ≠ y → ‖fderiv ℝ (liftError g s) (t,q.1,y.1)‖ ≤ E

/-! ## Approximate eikonal -/

def annulus (q : S3) (l r : ℝ) : Set S3 :=
  {y | arc q y ∈ Icc l r}

def conormal (A : S3 → ℝ) (y : S3) : V 4 :=
  vecT (-1) (frameGrad A y)

def defect (g : Metric) (A : S3 → ℝ) (y : S3) : ℝ :=
  conormal A y ⬝ᵥ ((g (A y,y))⁻¹ *ᵥ conormal A y)

/-- Approximate eikonal solution in an annulus. If it includes the
pole, we require only continuity there. -/
structure Graph (g : Metric) (s : Sense) (q : S3) (l r : ℝ) (A : S3 → ℝ) (δ : ℝ) : Prop where
  cont : ContinuousOn A (annulus q l r)
  diff {y} : y ∈ annulus q l r → q ≠ y → DifferentiableAt ℝ (A ∘ unit) y.1
  grad {y} : y ∈ annulus q l r → q ≠ y → ‖frameGrad A y - s.val • heading q y‖ ≤ 0.01
  residual {y} : y ∈ annulus q l r → q ≠ y → |defect g A y| ≤ δ

/-! ## Uniform statements -/

structure Mild (g : Metric) (ε : ℝ) : Prop where
  good : Good g
  small : Small g 2 ε

/-- Conclusions at a sufficiently small radius `ρ` in metric space.
`precise` gives estimates scaling with the actual metric error `ε`,
uniformly even for short arcs. -/
structure CutRadius (ρ C : ℝ) : Prop where
  pos : 0 < ρ
  cpos : 0 < C
  fine : C * ρ ≤ 0.01
  precise {g ε} : Mild g ε → ε ≤ ρ → ∀ (s : Sense) (t : ℝ) {q y : S3}, arc q y ≤ 2.3 →
    Cut g s t q y (C * ε)
  /-- Max principle; `w` can be either the inner or outer radius. -/
  compare {g s q l r A B δ w} :
    Mild g ρ → 0 ≤ l → r ≤ 2.3 → 0 ≤ δ → w ∈ ({l,r} : Set ℝ) →
    Graph g s q l r A δ → Graph g s q l r B δ →
    (∀ y, arc q y = w → |A y - B y| ≤ δ) →
    ∀ y ∈ annulus q l r, |A y - B y| ≤ C * δ
  /-- Variant using only metric estimates on the graph. -/
  compare_local {g h s q l r A B δ w} :
    0 ≤ l → r ≤ 2.3 → 0 ≤ δ → w ∈ ({l,r} : Set ℝ) →
    Graph g s q l r A δ → Graph h s q l r B δ →
    (∀ y, arc q y = w → |A y - B y| ≤ δ) →
    (∀ y ∈ annulus q l r, q ≠ y →
      ‖g (A y,y) - ESU.eta‖ ≤ ρ ∧ ‖h (B y,y) - ESU.eta‖ ≤ ρ ∧
      ‖g (A y,y) - h (B y,y)‖ ≤ δ + ρ * |A y - B y|) →
    ∀ y ∈ annulus q l r, |A y - B y| ≤ C * δ
  /-- Stability, allowing a relative time shift. -/
  stable {g h t δ} (u : ℝ) :
    Mild g ρ → Mild h ρ →
    (∀ b, |b - t| ≤ 2.6 → ∀ y, ‖g (b,y) - h (b + u,y)‖ ≤ δ) →
    ∀ (s : Sense) {q y : S3}, arc q y ≤ 2.3 →
      |arrival g s t q y + u - arrival h s (t + u) q y| ≤ C * δ

/-- Germ regularity at a possibly wall target, for an interior source.
The sign in `extension` has nothing to do with the ray direction;
it specifies which hemisphere to extend from. -/
structure CutGerm (f : CutArgs → ℝ) (x : CutArgs) (k : ℕ) (E : ℝ) : Prop where
  cd : ContDiffAt ℝ 3 f x
  off : reQ x.2.2 ≠ 0 → ContDiffAt ℝ ∞ f x ∧ jnorm k f x ≤ E
  extension (s : Sense) :
    ∃ F : CutArgs → ℝ, jnorm k F x ≤ E ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y ∧ (0 ≤ s.val * reQ y.2.2 → f y = F y)

end Ray

open Ray

class CutTheory : Prop where
  radius : ∃ ρ C, CutRadius ρ C
  /-- Through second derivatives on non-short arcs, still
  requiring only C² on the input. -/
  jets (r : ℝ) (hr : 0 < r) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {g ε}, Mild g ε → ε ≤ ρ →
      ∀ (s : Sense) (t : ℝ) {q y : S3}, arc q y ∈ Icc r 2.3 →
        jnorm 2 (liftError g s) (t,q.1,y.1) ≤ C*ε
  /-- With estimates also on side extensions, higher derivatives
  when source is off wall (transverse crossings only). These are
  themselves side estimates (in target), with C³ regularity even
  through the wall. -/
  germ (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {g ε}, Mild g ε → ε ≤ ρ →
      Cover (g - empty) (k+4) ε →
      ∀ (s : Sense) (t : ℝ) {q y : S3}, arc q y ∈ Icc r 2.3 → r ≤ |S3.z q| →
        CutGerm (liftError g s) (t,q.1,y.1) k (C*ε)

namespace Ray
open scoped RealArith

variable {ρ C : ℝ} {g : Metric} {s : Sense} {t : ℝ} {q y : S3}

/-! ## Arc -/

lemma arc_eq (q y : S3) : arc q y = Real.arccos (y.1 ⬝ᵥ q.1) := by
  rw [← re_mulQ_conj]; rfl

lemma arc_comm (q y : S3) : arc q y = arc y q := by rw [arc_eq, arc_eq, dotProduct_comm]

lemma continuous_arc : Continuous (fun p : S3 × S3 => arc p.1 p.2) := by
  simp_rw [arc_eq]
  exact (continuous_snd.subtype_val.dotProduct continuous_fst.subtype_val).arccos

lemma arc_self (q : S3) : arc q q = 0 := by rw [arc_eq, q.2, Real.arccos_one]

lemma arc_nonneg (q y : S3) : 0 ≤ arc q y := S3.chi_nonneg _

lemma arc_one (y : S3) : arc 1 y = S3.chi y := by rw [arc, inv_one, mul_one]

lemma arc_mirror (q y : S3) : arc (S3.mirror q) (S3.mirror y) = arc q y := by
  rw [arc_eq, arc_eq]
  change Real.arccos (-conjQ y.1 ⬝ᵥ -conjQ q.1) = _
  rw [neg_dotProduct, dotProduct_neg, neg_neg, dot_conjQ]

lemma exp_heading (h : arc q y < π) :
    S3.exp (arc q y • heading q y) * q = y := by
  unfold heading
  unfold arc at h ⊢
  rw [← S3.rad_log h, rad_smul_dir, S3.exp_log h, inv_mul_cancel_right]

lemma arc_zero_iff : arc q y = 0 ↔ q = y := by
  refine ⟨fun h => ?_, fun e => e ▸ arc_self _⟩
  simpa only [h, zero_smul, S3.exp_zero, one_mul] using
    exp_heading (h.trans_lt Real.pi_pos)

lemma arc_pos (hne : q ≠ y) : 0 < arc q y :=
  lt_of_le_of_ne (arc_nonneg ..) (Ne.symm (arc_zero_iff.not.mpr hne))

lemma rad_heading (hne : q ≠ y) (h : arc q y < π) : rad (heading q y) = 1 :=
  rad_dir (rad_pos_iff.mp (by rw [S3.rad_log h]; exact arc_pos hne))

lemma arc_polar {r : ℝ} (u : S2) (hr : r ∈ Icc 0 π) :
    arc 1 (S3.polar r u) = r := by
  rw [arc_one, S3.chi, S3.z_polar, Real.arccos_cos hr.1 hr.2]

lemma heading_of_exp {r : ℝ} {u : V 3} (hu : rad u = 1) (hr : r ∈ Ioo 0 π)
    (he : S3.exp (r • u) * q = y) : heading q y = u := by
  have h : rad (r • u) = r := by rw [rad_smul, hu, mul_one, abs_of_pos hr.1]
  rw [heading, ← he, mul_inv_cancel_right,
    S3.log_exp (h.trans_lt hr.2), dir, h, inv_smul_smul₀ hr.1.ne']

lemma dir_log (x : S3) : dir (S3.log x) = dir (S3.xyz x) := by
  rw [S3.log]
  rcases (S3.chi_le_pi x).eq_or_lt with h|h
  · have hz := S3.sin_chi x
    rw [h, Real.sin_pi] at hz
    rw [rad_eq_zero.mp hz.symm, smul_zero]
  exact dir_smul (inv_pos.mpr (sinc_pos (S3.chi_nonneg x) h)) _

lemma rad_xyz_dist (x y : S3) : rad (S3.xyz x - S3.xyz y) ≤ rad (x.1 - y.1) := by
  have hz (w : V 4) : rad (imQ w) ≤ rad w := by
    rw [rad, rad, dot_Q w]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_self_nonneg _))
  exact hz (x.1 - y.1)

private lemma dir_dist (v w : V 3) (hw : rad w = 1) :
    ‖dir v - w‖ ≤ 2 * rad (v - w) := by
  have h : ‖dir v‖ ≤ 1 := by
    by_cases e : v = 0
    · rw [e, dir_zero, norm_zero]; exact zero_le_one
    exact (norm_le_rad _).trans (rad_dir e).le
  have e : dir v - v = (1 - rad v) • dir v := by rw [sub_smul, one_smul, rad_smul_dir]
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans (add_le_add ?_ (norm_le_rad _))
  rw [e, norm_smul, Real.norm_eq_abs]
  have hr := abs_rad_sub_rad_le v w
  rw [hw, abs_sub_comm] at hr
  simpa only [mul_one] using mul_le_mul hr h (norm_nonneg _) (rad_nonneg _)

lemma heading_wall (q : S3) (hy : S3.z y = 0) :
    ‖heading q y - S3.xyz y‖ ≤ 4 * ‖q.1 - (1:S3).1‖ := by
  have h : rad (S3.xyz y) = 1 := by
    rw [← S3.sin_chi, S3.chi, hy, Real.arccos_zero, Real.sin_pi_div_two]
  rw [heading, dir_log, show (4:ℝ) = 2 * 2 from by norm_num, mul_assoc]
  refine (dir_dist _ _ h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (rad_xyz_dist ..).trans ?_
  have he (z : S3) : rad ((y * q⁻¹).1 - (y * z⁻¹).1) = rad (q.1 - z.1) := by
    rw [S3.val_mul, S3.val_mul, rad_mulQ_sub]
    change rad (conjQL q.1 - conjQL z.1) = _
    rw [← map_sub, rad, rad]
    exact congrArg _ (dot_conjQ _ _)
  have he1 := he 1
  rw [inv_one, mul_one] at he1
  rw [he1]
  exact (rad_le _).trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))

lemma heading_polar {r : ℝ} (u : S2) (hr : r ∈ Ioo 0 π) :
    heading 1 (S3.polar r u) = u.1 := by
  have hu := rad_eq_one.mpr u.2
  have h : rad (r • u.1) = r := by rw [rad_smul, hu, mul_one, abs_of_pos hr.1]
  apply heading_of_exp hu hr
  rw [mul_one]
  exact S3.ext_xyz_z
    (by rw [S3.xyz_exp, S3.xyz_polar, h, smul_smul, sinc_mul_self])
    (by rw [S3.z_exp, S3.z_polar, h])

/-! ## Covectors -/

lemma Ham_smul (g : Metric) (s : Sense) (t : ℝ) (p : Point) {r : ℝ} (hr : 0 ≤ r) :
    Ham g s t (p.1,r • p.2) = r * Ham g s t p := by
  simp only [Ham, hroot_smul _ _ hr]
  exact mul_left_comm ..

lemma Good.Ham_pos (hg : Good g) (t : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    0 < Ham g .pos t p :=
  mul_pos (show (0:ℝ) < 1 from zero_lt_one) ((hg.reg _).base.hroot_pos _ hp)

variable {b : ℝ} {ξ η : V 3}

namespace Join

variable [FlowTheory] (hj : Join g t q y b ξ η) (hg : Good g)
include hj hg

lemma end_ne : η ≠ 0 := by
  have h := hg.flow_ne (p := (q,ξ)) .pos t b hj.ne
  rwa [hj.flow] at h

lemma symm : Join g b y q t η ξ :=
  ⟨hj.end_ne hg, by rw [← hj.flow, hg.flow_cancel _ _ _ hj.ne]⟩

lemma energy : 0 < Ham g .pos b (y,η) :=
  hg.Ham_pos b (hj.end_ne hg)

lemma smul {r : ℝ} (hr : 0 < r) : Join g t q y b (r • ξ) (r • η) := by
  refine ⟨smul_ne_zero hr.ne' hj.ne, ?_⟩
  have h := hg.flow_smul (p := (q,ξ)) .pos t b hj.ne hr
  rwa [hj.flow] at h

end Join

lemma liftArrival_source (g : Metric) (s : Sense) (t : ℝ) (y : S3) :
    ((fun q => arrival g s t q y) ∘ unit) = fun z => liftArrival g s (t,z,y.1) := by
  ext z
  simp [liftArrival]

lemma liftArrival_target (g : Metric) (s : Sense) (t : ℝ) (q : S3) :
    arrival g s t q ∘ unit = fun z => liftArrival g s (t,q.1,z) := by
  ext z
  simp [liftArrival]

lemma liftArrival_incl (g : Metric) (s : Sense) (t : ℝ) (q y : S3) :
    liftArrival g s (t,q.1,y.1) = arrival g s t q y := by simp [liftArrival]

namespace Cut

variable {E : ℝ} (hc : Cut g s t q y E)
include hc

lemma continuousAt : ContinuousAt (arrival g s t q) y := by
  rw [show arrival g s t q = fun z => liftArrival g s (t,q.1,z.1) from
    funext fun z => (liftArrival_incl ..).symm]
  exact hc.cont.comp (f := fun z : S3 => (t,q.1,z.1))
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuous_subtype_val.continuousAt))

lemma self (hc' : q = y) : arrival g s t q y = t := by
  have h := hc.error
  rwa [arc_zero_iff.mpr hc', mul_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at h

lemma join_one [FlowTheory] (hg : Good g) :
    ∃ ξ η, Join g t q y (arrival g s t q y) ξ η ∧
      Ham g .pos (arrival g s t q y) (y,η) = 1 := by
  obtain ⟨u,v,h⟩ := hc.join
  have e := h.energy hg
  refine ⟨_,_, h.smul hg (inv_pos.mpr e), ?_⟩
  exact (Ham_smul _ _ _ (y,v) (inv_nonneg.mpr e.le)).trans (inv_mul_cancel₀ e.ne')

variable (hne : q ≠ y)
include hne

lemma diff : DifferentiableAt ℝ (liftArrival g s) (t,q.1,y.1) :=
  (hc.cd hne).differentiableAt (by decide)

lemma diff_target : DifferentiableAt ℝ (arrival g s t q ∘ unit) y.1 := by
  rw [liftArrival_target]
  exact (hc.diff hne).comp y.1 (f := fun z => (t,q.1,z))
    ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))

lemma source (hj : Join g t q y (arrival g s t q y) ξ η) :
    Ham g .pos (arrival g s t q y) (y,η) • dSource g s t q y = -ξ := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, dSource, frameGrad, liftArrival_source]
  let v := frame q.1 (Pi.single i 1)
  have h := (HasTan.const q.1 v t).prod ((HasTan.id _ _).prod (HasTan.const _ _ y.1))
  rw [(h.comp (g := liftArrival g s) ⟨hc.diff hne,rfl⟩).eq, hc.d hne hj]
  have hq : q.1 ≠ 0 := incl_ne (t,q)
  simp [v, coframe_zero, coframe_frame hq]

lemma target (hj : Join g t q y (arrival g s t q y) ξ η) :
    Ham g .pos (arrival g s t q y) (y,η) • dTarget g s t q y = η := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, dTarget, frameGrad, liftArrival_target]
  let w := frame y.1 (Pi.single i 1)
  have h := (HasTan.const y.1 w t).prod ((HasTan.const _ _ q.1).prod (HasTan.id _ _))
  rw [(h.comp (g := liftArrival g s) ⟨hc.diff hne,rfl⟩).eq, hc.d hne hj]
  have hy : y.1 ≠ 0 := incl_ne (t,y)
  simp [w, coframe_zero, coframe_frame hy]

variable [FlowTheory] (hg : Good g)
include hg

lemma canonical :
    Join g t q y (arrival g s t q y) (-dSource g s t q y) (dTarget g s t q y) ∧
    Ham g .pos (arrival g s t q y) (y,dTarget g s t q y) = 1 := by
  obtain ⟨u,v,hj,he⟩ := hc.join_one hg
  have hu := hc.source hne hj
  have hv := hc.target hne hj
  rw [he, one_smul] at hu hv
  rw [hu, hv, neg_neg]
  exact ⟨hj,he⟩

lemma residual : defect g (arrival g s t q) y = 0 := by
  let p : ESU := (arrival g s t q y,y)
  have e : conormal (arrival g s t q) y = rootCov (g p) .pos (dTarget g s t q y) := by
    rw [conormal, ← (hc.canonical hne hg).2]
    rfl
  rw [defect, e]
  exact (hg.reg p).null _ _

end Cut

/-! ## Using a radius -/

lemma Graph.mono {l r : ℝ} {A : S3 → ℝ} {δ ε : ℝ} (h : Graph g s q l r A δ) (hle : δ ≤ ε) :
    Graph g s q l r A ε :=
  ⟨h.cont, h.diff, h.grad, fun hy he => (h.residual hy he).trans hle⟩

lemma Mild.mono {δ ε : ℝ} (h : Mild g δ) (hle : δ ≤ ε) : Mild g ε :=
  ⟨h.good, fun x lo hi => (h.small x lo hi).trans hle⟩

lemma Mild.empty : Mild empty 0 := by
  refine ⟨empty_good, fun x _ _ => ?_⟩
  rw [sub_self, jnorm_le_iff]
  simp

open Ultra in
lemma Close.mild [ShortTheory] {g : Hy Metric} (hg : Close g) (hρ : 0 < ρ) :
    Ev (Mild g ρ) := by
  filter_upwards [hg.good, hg.small ρ hρ] with i h1 h2
  exact ⟨h1,h2⟩

/-- Build graphs from cut conclusions; useful also while assembling
an admissible radius. -/
lemma graph_of_cuts [FlowTheory] {E l r : ℝ} (hf : E ≤ 0.01) (hg : Good g)
    (h : ∀ y ∈ annulus q l r, Cut g s t q y E) :
    Graph g s q l r (arrival g s t q) 0 where
  cont y hy := (h y hy).continuousAt.continuousWithinAt
  diff hy := (h _ hy).diff_target
  grad hy he := ((h _ hy).target_err he).trans hf
  residual hy he := by rw [(h _ hy).residual he hg, abs_zero]

namespace CutRadius

variable (h : CutRadius ρ C) (hg : Mild g ρ)
include h hg

lemma cuts (s : Sense) (t : ℝ) (ha : arc q y ≤ 2.3) :
    Cut g s t q y (C * ρ) :=
  h.precise hg le_rfl s t ha

lemma self (s : Sense) (t : ℝ) (q : S3) : arrival g s t q q = t :=
  (h.cuts hg (q := q) (y := q) s t (by rw [arc_self]; norm_num)).self rfl

lemma graph [FlowTheory] (s : Sense) (t : ℝ) (q : S3) (l : ℝ) {r : ℝ} (hr : r ≤ 2.3) :
    Graph g s q l r (arrival g s t q) 0 :=
  graph_of_cuts h.fine hg.good fun _ hy => h.cuts hg s t (hy.2.trans hr)

lemma arrival_unique [FlowTheory] {r : ℝ} (hr : r ≤ 2.3)
    {A : S3 → ℝ} (ha : Graph g s q 0 r A 0) (hv : A q = t)
    (hy : arc q y ≤ r) :
    arrival g s t q y = A y := by
  have bd (z) (hz : arc q z = 0) : |arrival g s t q z - A z| ≤ 0 := by
    rw [← arc_zero_iff.mp hz, h.self hg, hv, sub_self, abs_zero]
  have e := h.compare hg le_rfl hr le_rfl (mem_insert _ _)
    (h.graph hg s t q 0 hr) ha bd y ⟨arc_nonneg ..,hy⟩
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at e

lemma stability {g' : Metric} (hg' : Mild g' ρ) {δ : ℝ}
    (he : ∀ b, |b - t| ≤ 2.6 → ∀ y, ‖g (b,y) - g' (b,y)‖ ≤ δ)
    (s : Sense) (ha : arc q y ≤ 2.3) :
    |arrival g s t q y - arrival g' s t q y| ≤ C * δ := by
  simpa only [add_zero] using
    h.stable (t := t) 0 hg hg' (δ := δ) (by simpa only [add_zero]) s ha

omit hg

lemma empty_cut (s : Sense) (t : ℝ) (ha : arc q y ≤ 2.3) :
    Cut empty s t q y 0 := by
  simpa only [mul_zero] using h.precise Mild.empty h.pos.le s t ha

lemma arrival_empty (s : Sense) (t : ℝ) (ha : arc q y ≤ 2.3) :
    arrival empty s t q y = t + s.val * arc q y := by
  have e := (h.empty_cut s t ha).error
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at e

lemma target_empty (s : Sense) (t : ℝ) (ha : arc q y ≤ 2.3) (hne : q ≠ y) :
    dTarget empty s t q y = s.val • heading q y := by
  have e := (h.empty_cut s t ha).target_err hne
  rwa [norm_le_zero_iff, sub_eq_zero] at e

include hg

/-- Exact agreement assuming null conormals along an empty sheet.
The sign is on the spatial slots (time component `-1`). -/
lemma aligned [FlowTheory] {r : ℝ} (hr : r ≤ 2.3)
    (hn : ∀ z : S3, q ≠ z → arc q z ≤ r →
      let p := vecT (-1) (s.val • heading q z)
      p ⬝ᵥ ((g (t + s.val * arc q z,z))⁻¹ *ᵥ p) = 0)
    (hy : arc q y ≤ r) :
    arrival g s t q y = t + s.val * arc q y := by
  have he := Mild.empty.mono h.pos.le
  rw [← h.arrival_empty _ _ (hy.trans hr)]
  refine h.arrival_unique hg hr ?_ (h.self he ..) hy
  let G := h.graph he s t q 0 hr
  refine ⟨G.cont, G.diff, G.grad, ?_⟩
  intro z hz hne
  have ha := hz.2.trans hr
  rw [abs_nonpos_iff, defect, h.arrival_empty _ _ ha, conormal,
    ← show dTarget empty s t q z = frameGrad _ _ from rfl,
    h.target_empty s t ha hne]
  exact hn z hne hz.2

end CutRadius

/-! ## Transferring arrivals -/

/-- Conformal change with controlled time orientation (we allow a sign
to convert past/future applications). No smallness of spatial displacement
is needed; e.g., includes mirror symmetry. -/
structure Oriented (g h : Metric) (ψ : ESU → ESU) (σ : Sense) : Prop where
  gauge (x : ESU) : GaugeAt g h ψ x
  rate (t : ℝ) {p : Point} : p.2 ≠ 0 → |gaugeRate g .pos ψ t p - σ.val| ≤ 0.01

variable {h : Metric} {ψ : ESU → ESU} {σ : Sense}

lemma Oriented.rate_pos (ho : Oriented g h ψ σ) (t : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    0 < σ.val * gaugeRate g .pos ψ t p := by
  have e := abs_le.mp (ho.rate t hp)
  norm_num at e
  cases σ <;> simp only [Sense.val] at * <;> rarith [e.1, e.2]

variable [FlowTheory]

lemma Join.map [GaugeTheory] (hj : Join g t q y b ξ η)
    (hg : Good g) (hh : Good h) (ho : Oriented g h ψ σ) :
    Join h (ψ (t,q)).1 (ψ (t,q)).2 (ψ (b,y)).2 (ψ (b,y)).1
      (σ.val • (gaugePt g .pos ψ t (q,ξ)).2)
      (σ.val • (gaugePt g .pos ψ b (y,η)).2) := by
  have hn : (gaugePt g .pos ψ t (q,ξ)).2 ≠ 0 := by
    obtain ⟨_,hc⟩ := (ho.gauge (t,q)).change hg hh
    exact hc.cot_ne _ hj.ne
  have nz : σ.val ≠ 0 := abs_pos.mp (by rw [Sense.abs_val]; exact zero_lt_one)
  refine ⟨smul_ne_zero nz hn, ?_⟩
  have e := hg.flow_gauge hh ψ .pos σ t b (p := (q,ξ)) hj.ne
    (fun _ _ => ho.gauge _) (by
      intro u _
      rw [Sense.val, one_mul]
      exact ho.rate_pos u (hg.flow_ne .pos t u hj.ne))
  rw [hj.flow] at e
  cases σ with
  | pos =>
    rw [Sense.val, one_smul, one_smul]
    exact e
  | neg =>
    rw [Sense.val, neg_one_smul, neg_one_smul]
    exact (hh.flow_neg .neg (gaugeTime ψ t (q,ξ)) (gaugeTime ψ b (y,η)) hn).trans
      (by rw [e]; rfl)

lemma Join.time (hj : Join g t q y b ξ η) (hg : Good g) (ho : Oriented g h ψ σ) :
    |(ψ (b,y)).1 - (ψ (t,q)).1 - σ.val * (b - t)| ≤ 0.01 * |b - t| := by
  have e := norm_of_deriv (a := t) (b := b)
    (f := fun u => gaugeTime ψ u (Ray.flow g .pos t u (q,ξ)) -
      (ψ (t,q)).1 - σ.val * (u - t))
    (fun u => gaugeRate g .pos ψ u (Ray.flow g .pos t u (q,ξ)) - σ.val)
    (by
      intro u _
      have d := hg.gaugeTime_deriv .pos t u (p := (q,ξ)) hj.ne
        ((ho.gauge _).cd.differentiableAt (by decide))
      refine (d.sub_const _).sub ?_
      simpa only [mul_one] using ((hasDerivAt_id' u).sub_const t).const_mul σ.val)
    (fun u _ => ho.rate u (hg.flow_ne .pos t u hj.ne))
    (by rw [hg.flow_self .pos t hj.ne, gaugeTime, sub_self, sub_self, mul_zero, sub_zero])
  rwa [hj.flow] at e

omit [FlowTheory] in
lemma Short.abs (hs : Short s t b) : |b - t| = s.val * (b - t) := by
  simpa only [abs_mul, Sense.abs_val, one_mul] using abs_of_nonneg hs.1

omit [FlowTheory] in
lemma CutRadius.abs (h : CutRadius ρ C) (hg : Mild g ρ) (s : Sense) (t : ℝ)
    (ha : arc q y ≤ 2.3) : |arrival g s t q y - t| ≤ 2.4 := by
  have e := ((h.cuts hg s t ha).error).trans
    (mul_le_mul h.fine ha (arc_nonneg ..) (by norm_num))
  have a : |s.val * arc q y| ≤ 2.3 := by
    rwa [abs_mul, Sense.abs_val, abs_of_nonneg (arc_nonneg ..), one_mul]
  rw [← sub_sub] at e
  rw [← sub_add_cancel (_ - _) (s.val * arc q y)]
  exact (abs_add_le _ _).trans ((add_le_add e a).trans (by norm_num))

lemma CutRadius.gauge [GaugeTheory] (hρ : CutRadius ρ C) (hg : Mild g ρ) (hh : Mild h ρ)
    (ho : Oriented g h ψ σ) {s' : Sense} (hs : s'.val = σ.val * s.val)
    (ha : arc q y ≤ 2.3)
    (ha' : arc (ψ (t,q)).2 (ψ (arrival g s t q y, y)).2 ≤ 2.3) :
    arrival h s' (ψ (t,q)).1 (ψ (t,q)).2 (ψ (arrival g s t q y,y)).2 =
      (ψ (arrival g s t q y,y)).1 := by
  have hc := hρ.cuts hg s t ha
  obtain ⟨u,v,hj⟩ := hc.join
  refine ((hρ.cuts hh s' (ψ (t,q)).1 ha').unique (hj.map hg.good hh.good ho) ?_).symm
  let a := arrival g s t q y
  let T := s'.val * ((ψ (a,y)).1 - (ψ (t,q)).1)
  have he : |T - (|a-t|)| ≤ 0.01 * |a-t| := by
    have hval : s'.val * (σ.val * (a-t)) = |a-t| := by
      rw [hs, mul_mul_mul_comm, ← sq, val_sq, one_mul]
      exact hc.short.abs.symm
    unfold T
    rw [← hval, ← mul_sub, abs_mul, Sense.abs_val, one_mul, hval]
    exact hj.time hg.good ho
  have ha0 := abs_nonneg (a-t)
  have ha1 : |a-t| ≤ 2.4 := hρ.abs hg s t ha
  change 0 ≤ T ∧ T ≤ 2.6
  norm_num at ha1 he ⊢
  constructor <;> rarith [(abs_le.mp he).1,(abs_le.mp he).2,ha0,ha1]

omit [FlowTheory] in
lemma SpatialSym.oriented {A : ESU → Mat 4 4} {φ : Point → Point}
    (ha : SpatialSym ψ A φ) (hg : Good g)
    (he : ∀ x, (A x)ᵀ * h (ψ x) * A x = g x) :
    Oriented g h ψ .pos where
  gauge := ha.gaugeAt he
  rate t p hp := by
    rw [gaugeRate, ha.jac, ha.rate_eq (hg.reg _) _ _ hp]
    norm_num [Sense.val]

lemma CutRadius.mirror [GaugeTheory] (hρ : CutRadius ρ C) (hg : Mild g ρ)
    (he : ∀ x, (ESU.mirrorRot x)ᵀ * g (ESU.mirror x) * ESU.mirrorRot x = g x)
    (s : Sense) (t : ℝ) (ha : arc q y ≤ 2.3) :
    arrival g s t (S3.mirror q) (S3.mirror y) = arrival g s t q y :=
  hρ.gauge (s := s) (t := t) hg hg (mirrorSym.oriented hg.good he) (one_mul _).symm ha
    ((arc_mirror q y).trans_le ha)

end Ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
