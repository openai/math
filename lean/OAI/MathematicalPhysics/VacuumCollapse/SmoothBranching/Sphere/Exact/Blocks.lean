module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DampingCycleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashSphereAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.ClearanceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Ray formulas in symmetric chambers

For SB Xc (cf. V.C5). In chamber variables away from the axis the metric
takes a particularly simple double-null-like form. The Killing integrals
give all the tracing laws. At a potential radial turning point we also use
a radial deformation to exclude constant radius.

* `Polar` data: profile in a radial chamber, with a null `s` coordinate
  and radial profile height `y`. `σ` is sign of chamber time vs `s`.
* `Lit`: a ray point with the profile metric. We avoid second derivatives
  of profile quantities. `speed_sq`: the radial potential formula.
* `Chamber`: steady metric which fits on an interval. Energy and spatial
  angular momentum are constant, the latter through center by continuity.
* `Chamber.no_hill`: at a regular radial turn in negative increasing
  profile, no local maximum of radius.
* `Wheel`: stationary sheet formed at a root.
  `Ring`: it is the only trapping in its block — for a simple
  attractive/repulsive sheet, consider a radial maximum on an appropriate
  future or past cluster set; in nonnegative profile simply take both a
  minimum and a maximum.
* `ink`: tracing through a compact span. `Crosses`: elementary tool to
  locate the crossing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith

section
open SmoothBranching.Extensions

open Bichar _root_.Filter _root_.Set
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def energy (g : Met) (t : ℝ) (e : Phase) : ℝ := cov g t e 0

def J (e : Phase) : V 3 := -(e.1 ⨯₃ e.2)

structure Polar where
  σ : ℝ
  height : ℝ → ℝ
  q : ℝ → ℝ
  lag : ℝ → ℝ
  area : V 4 → ℝ

def ang (x u v : V 3) : ℝ :=
  (u ⬝ᵥ v - (dir x ⬝ᵥ u) * (dir x ⬝ᵥ v)) / rad x ^ 2

def T : V 4 := tx 1 0

namespace Polar

variable (p : Polar)

def y (x : V 3) := p.height (rad x)

def Q (x : V 3) := p.q (p.y x)

def dy (x : V 3) (v : V 4) :=
  deriv p.height (rad x) * (dir x ⬝ᵥ sp v)

def ds (x : V 3) (v : V 4) :=
  p.σ * v 0 - deriv p.lag (p.y x) * p.dy x v

def form (x : V 3) (u v : V 4) :=
  2 * p.Q x * p.ds x u * p.ds x v - p.ds x u * p.dy x v - p.dy x u * p.ds x v +
    ang x (sp u) (sp v)

structure Fits (g : Met) (t : ℝ) (x : V 3) : Prop where
  ne : x ≠ 0
  sign : p.σ * p.σ = 1
  height : DifferentiableAt ℝ p.height (rad x)
  height_ne : deriv p.height (rad x) ≠ 0
  q : DifferentiableAt ℝ p.q (p.y x)
  area : DifferentiableAt ℝ p.area (tx t x)
  pos : 0 < p.area (tx t x)
  eq (u v : V 4) : bil (g (tx t x)) u v = p.area (tx t x) * p.form x u v

lemma T_form (x : V 3) (u : V 4) :
    p.form x u T = p.σ * (2 * p.Q x * p.ds x u - p.dy x u) := by
  simp [form, T, ang, ds, dy]
  rarith

lemma dy_T (x : V 3) : p.dy x T = 0 := by simp [T, dy]

lemma ds_T (x : V 3) : p.ds x T = p.σ := by rw [ds, dy_T, mul_zero, sub_zero]; exact mul_one _

lemma ds_of_dy_zero {x : V 3} {u : V 4} (h : p.dy x u = 0) (h' : u 0 = 1) :
    p.ds x u = p.σ := by rw [ds, h, h', mul_zero, sub_zero, mul_one]

lemma dir_x (x : V 3) : dir x ⬝ᵥ x = rad x := by
  by_cases h : x = 0
  · simp [h]
  conv_lhs => rhs; rw [← rad_smul_dir x]
  rw [dotProduct_smul, rad_eq_one.mp (rad_dir h), smul_eq_mul, mul_one]

lemma ang_x (x u : V 3) : ang x u x = 0 := by
  rw [ang, dir_x, dotProduct_comm (dir x), mul_comm, ← smul_eq_mul, ← dotProduct_smul,
    rad_smul_dir, sub_self, zero_div]

lemma fits_tt {p : Polar} {g : Met} {t : ℝ} {x : V 3} (h : p.Fits g t x) :
    bil (g (tx t x)) T T = p.area (tx t x) * (2 * p.Q x) := by
  rw [h.eq, T_form, ds_T, dy_T, sub_zero, mul_left_comm p.σ, h.sign, mul_one]

end Polar

lemma dot_inj {d : ℕ} {x y : V d} (h : ∀ z, z ⬝ᵥ x = z ⬝ᵥ y) : x = y := by
  funext i
  simpa using h (Pi.single i 1)

def vec (g : Met) (t : ℝ) (e : Phase) : V 4 := tang (g (tx t e.1)) e.2

namespace Polar

variable (p : Polar)

def factor (g : Met) (t : ℝ) (e : Phase) :=
  (-(aff (g (tx t e.1)) e.2 * p.area (tx t e.1)))⁻¹

def speed (g : Met) (t : ℝ) (e : Phase) := p.dy e.1 (vec g t e)

structure Lit (g : Met) (t : ℝ) (e : Phase) : Prop extends p.Fits g t e.1 where
  dom : (t, e) ∈ domain g

namespace Lit

variable {p} {g : Met} {t : ℝ} {e : Phase} (h : p.Lit g t e)
include h

lemma aff : Bichar.aff (g (tx t e.1)) e.2 < 0 := aff_neg h.dom.1.sliced h.dom.2

lemma positive : 0 < p.factor g t e :=
  inv_pos_of_pos (neg_pos_of_neg (mul_neg_of_neg_of_pos h.aff h.pos))

lemma wav (v : V 4) :
    p.factor g t e * (cov g t e ⬝ᵥ v) = -p.form e.1 (vec g t e) v := by
  have hn := mul_ne_zero h.aff.ne h.pos.ne'
  rw [cov, wav_dot h.dom.1.sliced h.dom.2, h.eq, factor, inv_neg, neg_mul, ← mul_assoc
    (Bichar.aff _ _), inv_mul_cancel_left₀ hn]
  rfl

lemma null : p.form e.1 (vec g t e) (vec g t e) = 0 :=
  (mul_eq_zero.mp ((h.eq ..).symm.trans (tang_null h.dom.1.sliced h.dom.2))).resolve_left h.pos.ne'

lemma time :
    p.factor g t e * energy g t e =
      p.σ * (p.speed g t e - 2 * p.Q e.1 * p.ds e.1 (vec g t e)) := by
  have a := h.wav T
  rw [T_form, ← mul_neg, neg_sub, T, Bichar.dot_tx, dotProduct_zero,
    add_zero, mul_one] at a
  exact a

lemma angular :
    p.factor g t e • J e =
      (rad e.1)⁻¹ • (dir e.1 ⨯₃ sp (vec g t e)) := by
  apply dot_inj
  intro a
  have hx : dir e.1 ⬝ᵥ a ⨯₃ e.1 = 0 := by
    rw [dir, smul_dotProduct, dot_cross_self, smul_zero]
  have hv := h.wav (tx 0 (a ⨯₃ e.1))
  rw [Bichar.dot_tx_zero, cov, sp_wav] at hv
  simp only [form, ds, dy, sp_tx, tx_zero, hx, ang, mul_zero, sub_zero, zero_add] at hv
  rw [triple_product_permutation, triple_product_permutation (sp _)] at hv
  rw [J, dotProduct_smul, dotProduct_neg, smul_neg, smul_eq_mul, hv, neg_neg, dir, smul_cross,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_two, div_eq_mul_inv,
    mul_inv]
  rarith

lemma ang_sq :
    ang e.1 (sp (vec g t e)) (sp (vec g t e)) =
      p.factor g t e ^ 2 * rad (J e) ^ 2 := by
  rw [← mul_pow, ← abs_of_pos h.positive, ← rad_smul, h.angular, rad_sq, smul_dotProduct,
    dotProduct_smul, cross_dot_cross, rad_eq_one.mp (rad_dir h.ne), dotProduct_comm
    (sp (vec g t e)) (dir e.1), smul_eq_mul, smul_eq_mul, ang, div_eq_mul_inv, sq, mul_inv]
  rarith

lemma velocity_dir :
    fderiv ℝ dir e.1 (sp (vec g t e)) = p.factor g t e • J e ⨯₃ dir e.1 := by
  rw [fderiv_dir h.ne, ← smul_cross, h.angular, smul_cross, cross_cross_eq_smul_sub_smul,
    rad_eq_one.mp (rad_dir h.ne), one_smul, dotProduct_comm]

lemma speed_sq :
    (p.speed g t e)^2 =
      p.factor g t e ^ 2 * ((energy g t e)^2 + 2 * p.Q e.1 * rad (J e)^2) := by
  rw [mul_add, ← mul_pow, h.time, mul_pow p.σ, sq p.σ, h.sign]
  have n := h.null
  rw [form, h.ang_sq] at n
  unfold speed
  rarith [n * (p.Q e.1)]

section

variable (h0 : p.speed g t e = 0)
include h0

lemma at_turn : p.factor g t e ^ 2 * rad (J e) ^ 2 = -2 * p.Q e.1 := by
  unfold speed at h0
  have n := h.null
  rw [form, h.ang_sq, ds_of_dy_zero p h0 rfl, h0, mul_assoc (2 * p.Q _), h.sign] at n
  rarith [n]

lemma energy_turn :
    p.factor g t e * energy g t e = -2 * p.Q e.1 := by
  rw [h.time, h0, ds_of_dy_zero p h0 rfl, zero_sub, mul_neg, mul_left_comm, h.sign,
    mul_one, neg_mul]

lemma zero_vel (hz : p.Q e.1 = 0) : sp (vec g t e) = 0 := by
  have hd : dir e.1 ⬝ᵥ sp (vec g t e) = 0 := (mul_eq_zero.mp h0).resolve_left h.height_ne
  have a := h.at_turn h0
  rw [← h.ang_sq, ang, hd, mul_zero, sub_zero, hz, mul_zero, div_eq_zero_iff] at a
  have := a.resolve_right (pow_ne_zero _ (rad_eq_zero.not.mpr h.ne))
  exact rad_eq_zero.mp (sq_eq_zero_iff.mp ((rad_sq _).trans this))

lemma radial_turn :
    p.factor g t e * (e.2 ⬝ᵥ e.1) =
      (p.σ + 2 * p.Q e.1 * p.σ * deriv p.lag (p.y e.1)) *
        (deriv p.height (rad e.1) * rad e.1) := by
  have hv := h.wav (tx 0 e.1)
  rw [Bichar.dot_tx_zero, cov, sp_wav] at hv
  unfold speed at h0
  rw [hv, form, ds_of_dy_zero p h0 rfl, h0, sp_tx, ang_x, ds, tx_zero, dy, sp_tx, dir_x]
  rarith

end
end Lit
end Polar

/-! ## Conservation -/

variable {p : Polar} {g : Met} {s t : ℝ} {e : Phase}

/-- Momentum variation by an infinitesimal spatial deformation. -/
lemma deformation (he : (t, e) ∈ domain g)
    {x v : ℝ → V 3} {x' v' : V 3} {d : ℝ} (hx : HasDerivAt x x' 0) (hv : HasDerivAt v v' 0)
    (xe : x 0 = e.1) (ve : v 0 = (field g (t, e)).1)
    (hd : HasDerivAt (fun h => bil (g (tx t (x h))) (tx 1 (v h)) (tx 1 (v h))) d 0) :
    (field g (t, e)).2 ⬝ᵥ x' + e.2 ⬝ᵥ v' = aff (g (tx t e.1)) e.2 / 2 * d := by
  have gr : Regular g (tx t e.1) := he.1
  have hg := (gr.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 t).tx hx) (congrArg _ xe.symm)
  have hw := (hasDerivAt_const 0 (1 : ℝ)).tx hv
  have eq := hd.unique (hg.bil hw hw)
  rw [Function.comp_apply, xe, ve, bil_comm gr.sliced.isSymm (tx 0 v')] at eq
  have ov := wav_dot gr.sliced he.2 (tx 0 v')
  change _ ⬝ᵥ _ = _ * bil _ (tx 1 (field g (t, e)).1) _ at ov
  rw [Bichar.dot_tx_zero, sp_wav] at ov
  change force g (tx t e.1) e.2 ⬝ᵥ _ + _ = _
  rw [gr.force he.2, ov, eq, hamVar]
  change -(_ * bil _ (tx 1 (field g (t, e)).1) (tx 1 (field g (t, e)).1)) + _ = _
  rarith

lemma Polar.form_spin (p : Polar) (x v a : V 3) :
    p.form (spin a x) (tx 1 (spin a v)) (tx 1 (spin a v)) =
      p.form x (tx 1 v) (tx 1 v) := by
  simp only [form, Q, y, ds, dy, ang, dir, rad_spin, tx_zero, sp_tx, ← spin_smul, spin_dot]

def torque (g : Met) (t : ℝ) (e : Phase) : V 3 :=
  (field g (t, e)).1 ⨯₃ e.2 + e.1 ⨯₃ (field g (t, e)).2

lemma torque_zero_of_fits (he : (t, e) ∈ domain g) (h : ∀ a, p.Fits g t (spin a e.1)) :
    torque g t e = 0 := by
  apply dot_inj
  intro a
  let v := (field g (t, e)).1
  have l : p.Lit g t e := ⟨by simpa only [spin_zero] using h 0, he⟩
  have hb (b : V 3) :
      bil (g (tx t (spin b e.1))) (tx 1 (spin b v)) (tx 1 (spin b v)) = 0 := by
    rw [(h b).eq, p.form_spin]
    exact mul_eq_zero_of_right _ l.null
  have eq := deformation he (spin_orbit 0 a e.1) (spin_orbit 0 a v)
    (by rw [zero_smul, spin_zero]) (by rw [zero_smul, spin_zero])
    (d := 0) (by simp_rw [hb]; exact hasDerivAt_const _ _)
  rw [zero_smul, spin_zero, spin_zero, triple_product_permutation,
    triple_product_permutation e.2, mul_zero] at eq
  rw [torque, dotProduct_add, dotProduct_zero, add_comm]
  exact eq

open Geometry

def belt (I : Set ℝ) : Set (V 4) := {z | rad (sp z) ∈ I}

structure Polar.Chamber (p : Polar) (g : Met) (I : Set ℝ) : Prop where
  zone : IsOpen I
  steady : SteadyMetric g
  regular {z : V 4} : rad (sp z) ∈ I → Regular g z
  fits {t x} : rad x ∈ I → x ≠ 0 → p.Fits g t x

variable {I : Set ℝ}

lemma Polar.Chamber.torque_zero (h : p.Chamber g I) (he : (t, e) ∈ domain g) (hi : rad e.1 ∈ I) :
    torque g t e = 0 := by
  have key (x : V 3) (hx : rad x ∈ I) (hn : x ≠ 0) : torque g t (x, e.2) = 0 := by
    have hd : (t, x, e.2) ∈ domain g :=
      ⟨h.regular (by rwa [sp_tx]), he.2⟩
    exact torque_zero_of_fits hd (fun a => h.fits (by rwa [rad_spin])
      (rad_eq_zero.not.mp (by rw [rad_spin]; exact rad_eq_zero.not.mpr hn)))
  by_cases hx : e.1 ≠ 0
  · exact key _ hi hx
  have xid : Tendsto (fun x => x) (𝓝[≠] e.1) (𝓝 e.1) := nhdsWithin_le_nhds
  have hf : Tendsto (fun x => field g (t, x, e.2)) (𝓝[≠] e.1) (𝓝 (field g (t, e))) :=
    (cd1_field he).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (xid.prodMk_nhds tendsto_const_nhds))
  have ht : Tendsto (fun x => torque g t (x, e.2)) (𝓝[≠] e.1) (𝓝 (torque g t e)) :=
    (tendsto_cross ((continuous_fst.tendsto _).comp hf) tendsto_const_nhds).add
      (tendsto_cross xid ((continuous_snd.tendsto _).comp hf))
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [xid.eventually ((continuous_rad.tendsto e.1) (h.zone.mem_nhds hi)),
    self_mem_nhdsWithin] with x hx' hn
  exact (key x hx' (by rw [← not_not.mp hx]; exact hn)).symm

lemma const_uIcc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    (h : ∀ u ∈ uIcc s t, HasDerivAt f 0 u) : f t = f s :=
  let k := constant_of_has_deriv_right_zero (a := min s t) (b := max s t)
    (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  (k _ right_mem_uIcc).trans (k _ left_mem_uIcc).symm

lemma belt_tx {x : V 3} : tx t x ∈ belt I ↔ rad x ∈ I := by simp [belt]

lemma Polar.Chamber.J_const (h : p.Chamber g I) (ht : Through g (belt I) s e t) :
    J (ray g s e t) = J e := by
  rw [const_uIcc (f := fun u => J (ray g s e u)) (s := s) (t := t) ?_, ray_self]
  intro u hu
  have hl := ht.lives.sub hu
  have hd : HasDerivAt (fun u => J (ray g s e u)) (-torque g u (ray g s e u)) u :=
    (hasDerivAt_cross hl.deriv.fst hl.deriv.snd).neg
  rwa [h.torque_zero hl.finish (belt_tx.mp (ht.mem u hu)), neg_zero] at hd

lemma live_near (ht : Lives g s e t) : ∀ᶠ u in 𝓝 t, Lives g s e u :=
  (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually ht.eventually

lemma energy_const (h : SteadyMetric g) (ht : Lives g s e t) :
    energy g t (ray g s e t) = energy g s e := by
  rw [const_uIcc (f := fun u => energy g u (ray g s e u)) (s := s) (t := t) ?_, ray_self]
  intro u hu
  have hl := ht.sub hu
  let x := (ray g s e u).1
  have hz : fderiv ℝ g (tx u x) (tx 1 0) = 0 := by
    apply ((hl.finish.1.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).tx (hasDerivAt_const _ x))).unique
    refine (hasDerivAt_const u (g (tx 0 x))).congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro t
    simpa only [Function.comp_apply, zero_add] using
      ((shift_tx t g 0 x).symm.trans (congrFun (h t) _))
  have hd := pushCov_dot hl.finish.1 hl.finish.2 (tx 1 0)
  rw [Bichar.dot_tx, dotProduct_zero, add_zero, mul_one, hz, hamVar_zero, neg_zero] at hd
  exact (hasDerivAt_pi.mp hl.deriv_cov 0).congr_deriv hd

/-! ## Turning points -/

lemma open_belt (hi : IsOpen I) : IsOpen (belt I) :=
  hi.preimage (continuous_rad.comp continuous_sp)

lemma through_near {U : Set (V 4)} (ho : IsOpen U) (ht : Through g U s e t) :
    ∀ᶠ u in 𝓝 t, Through g U s e u :=
  (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually
    (ht.eventually ho)

lemma rad_deriv (ht : Lives g s e t) (hne : (ray g s e t).1 ≠ 0) :
    HasDerivAt (fun u => rad (ray g s e u).1)
      (dir (ray g s e t).1 ⬝ᵥ sp (vec g t (ray g s e t))) t := by
  rw [vec, sp_tang, ← fderiv_rad hne]
  exact (differentiableAt_rad hne).hasFDerivAt.comp_hasDerivAt _ ht.deriv.fst

namespace Polar

lemma Fits.speed_deriv (hf : p.Fits g t (ray g s e t).1) (ht : Lives g s e t) :
    HasDerivAt (fun u => p.y (ray g s e u).1) (p.speed g t (ray g s e t)) t :=
  hf.height.hasDerivAt.comp_of_eq _ (rad_deriv ht hf.ne) rfl

lemma rest (he : (t, e) ∈ domain g) (hn : e.1 ≠ 0)
    (hm : IsLocalExtr (fun u => rad (ray g t e u).1) t) :
    p.speed g t e = 0 := by
  have h := hm.hasDerivAt_eq_zero (rad_deriv (lives_refl he) (by rwa [ray_self]))
  rw [ray_self] at h
  rw [speed, dy, h, mul_zero]

def rate (p : Polar) (r : ℝ) := deriv p.q (p.height r) * deriv p.height r

lemma Fits.q_deriv {x : V 3} (h : p.Fits g t x) :
    HasDerivAt (p.q ∘ p.height) (p.rate (rad x)) (rad x) :=
  h.q.hasDerivAt.comp_of_eq _ h.height.hasDerivAt rfl

private lemma scale {x v : V 3} {b : ℝ} (hs : p.σ * p.σ = 1)
    (hz : dir x ⬝ᵥ v = 0) (hb : 0 < b) :
    p.form (b • x) (tx 1 (b • v)) (tx 1 (b • v)) =
      2 * (p.q ∘ p.height) (b * rad x) + ang x v v := by
  simp only [form, ds, dy, Q, y, sp_tx, tx_zero, ang, dir_smul hb, dotProduct_smul, hz, smul_zero,
    mul_zero, zero_mul, sub_zero, rad_smul, abs_of_pos hb, mul_one]
  rw [mul_assoc (2 * _), hs, mul_one, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_pow,
    ← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero _ hb.ne')]
  rfl

private lemma Chamber.radial_nonzero (c : p.Chamber g I)
    (h : p.Lit g t e) (hi : rad e.1 ∈ I) (hz : p.speed g t e = 0)
    (hp : 0 < p.rate (rad e.1)) :
    (field g (t, e)).2 ⬝ᵥ e.1 + e.2 ⬝ᵥ (field g (t, e)).1 ≠ 0 := by
  let v := (field g (t, e)).1
  have hv : dir e.1 ⬝ᵥ v = 0 := by
    rw [speed, dy, vec, sp_tang] at hz
    exact (mul_eq_zero.mp hz).resolve_left h.height_ne
  have hd := (hasDerivAt_id' (0 : ℝ)).const_add 1
  have hs (w : V 3) : HasDerivAt (fun a : ℝ => (1 + a) • w) w 0 := by
    simpa using hd.smul_const w
  have hx := (hasDerivAt_const (0 : ℝ) t).tx (hs e.1)
  have ha := h.area.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by simp)
  have hb := h.toFits.q_deriv.comp_of_eq 0 (hd.mul_const (rad e.1)) (by simp)
  have hm := ha.mul ((hb.const_mul 2).add_const (ang e.1 v v))
  have hh := scale h.sign hv zero_lt_one
  rw [one_smul, one_smul, show (tx 1 v) = vec g t e from rfl, h.null, one_mul, Function.comp_apply] at hh
  simp only [Function.comp_apply, add_zero, one_mul, one_smul, ← hh, mul_zero, zero_add] at hm
  rw [deformation h.dom (hs e.1) (hs v) (by simp) (by simp [v])
    (hm.congr_of_eventuallyEq ?_)]
  · exact mul_ne_zero (div_ne_zero h.aff.ne (by norm_num)) (mul_ne_zero h.pos.ne'
      (mul_ne_zero (by norm_num) (mul_ne_zero hp.ne' (rad_eq_zero.not.mpr h.ne))))
  have near : ∀ᶠ a : ℝ in 𝓝 0, rad ((1+a) • e.1) ∈ I :=
    (hs e.1).continuousAt ((continuous_rad.tendsto _) (c.zone.mem_nhds (by simpa)))
  filter_upwards [near, hd.continuousAt.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))]
    with a hi' hp'
  rw [(c.fits hi' (smul_ne_zero hp'.ne' h.ne)).eq, scale h.sign hv hp']
  rfl

private lemma smaller {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (hp : 0 < d) :
    ∀ᶠ y in 𝓝 x, y < x → f y < f x := by
  have hn := (hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hp)
  filter_upwards [eventually_nhdsWithin_iff.mp hn] with y hy he
  have a : 0 < slope f x y := hy he.ne
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr he), zero_mul] at a
  exact sub_neg.mp a

lemma Lit.nonpos (h : p.Lit g t e) (hz : p.speed g t e = 0) : p.Q e.1 ≤ 0 := by
  have a : 0 ≤ -2 * p.Q e.1 := h.at_turn hz ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rarith [a]

/-- A radial turning point in a strictly increasing negative profile
cannot be a maximum. -/
lemma Chamber.no_hill (c : p.Chamber g I) (he : (t, e) ∈ domain g)
    (hi : rad e.1 ∈ I) (hn : e.1 ≠ 0) (hq : p.Q e.1 < 0) (hp : 0 < p.rate (rad e.1)) :
    ¬ IsLocalMax (fun u => rad (ray g t e u).1) t := by
  intro hm
  have h : p.Lit g t e := ⟨c.fits hi hn, he⟩
  have hz : p.speed g t e = 0 := rest he hn (.inr hm)
  have ht : 0 < -2 * p.Q e.1 := by rarith [hq]
  have en : energy g t e ≠ 0 :=
    right_ne_zero_of_mul (show p.factor g t e * energy g t e ≠ 0 by rw [h.energy_turn hz]; exact ht.ne')
  have jp : 0 < rad (J e) ^ 2 :=
    pos_of_mul_pos_right ((h.at_turn hz).symm ▸ ht) (sq_nonneg _)
  have hs : energy g t e ^ 2 + 2 * p.Q e.1 * rad (J e) ^ 2 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 h.positive.ne')
    rw [← h.speed_sq, hz, sq, mul_zero]
  have through := through_near (open_belt c.zone) (through_refl he (belt_tx.mpr hi))
  let z := ray g t e
  have zt : z t = e := ray_self ..
  have hd : HasDerivAt z (field g (t, e)) t := by
    simpa only [ray_self] using (lives_refl he).deriv
  have hx : Tendsto (fun u => (z u).1) (𝓝 t) (𝓝 e.1) :=
    by simpa only [zt] using (deriv_fst hd).continuousAt.tendsto
  have near : ∀ᶠ u in 𝓝 t, (z u).2 ⬝ᵥ (z u).1 = e.2 ⬝ᵥ e.1 := by
    filter_upwards [through, hm, hx.eventually (eventually_ne_nhds hn),
      ((continuous_rad.tendsto _).comp hx).eventually (smaller h.toFits.q_deriv hp)]
      with u hu hm' hn' smaller'
    have h' : p.Lit g u (z u) := ⟨c.fits (belt_tx.mp hu.finish) hn', hu.lives.finish⟩
    have E : energy g u (z u) = _ := energy_const c.steady hu.lives
    have L : J (z u) = _ := c.J_const hu
    have a := h'.speed_sq
    rw [E, L] at a
    have b := nonneg_of_mul_nonneg_right (a ▸ sq_nonneg _) (sq_pos_of_pos h'.positive)
    have ql : p.Q e.1 ≤ p.Q (z u).1 :=
      (mul_le_mul_iff_left₀ jp).mp (by rarith [b, hs])
    have r : rad (z u).1 = rad e.1 := by
      change rad (z u).1 ≤ rad (z t).1 at hm'
      rw [zt] at hm'
      exact hm'.eq_or_lt.resolve_right (fun hh => (smaller' hh).not_ge ql)
    have eq : p.Q (z u).1 = p.Q e.1 := by rw [Q, Q, y, y, r]
    rw [eq, hs, mul_zero] at a
    have hz' := sq_eq_zero_iff.mp a
    have f := h'.energy_turn hz'
    rw [eq, E, ← h.energy_turn hz] at f
    apply mul_left_cancel₀ h'.positive.ne'
    rw [h'.radial_turn hz', eq, mul_right_cancel₀ en f, h.radial_turn hz, y, y, r]
  have q := ((deriv_snd hd).dotProduct hd.fst).unique
    ((hasDerivAt_const t (e.2 ⬝ᵥ e.1)).congr_of_eventuallyEq near)
  rw [zt] at q
  exact c.radial_nonzero h hi hz hp q

/-! ## Constant horizon sheets -/

structure Wheel (p : Polar) (g : Met) (I : Set ℝ) (R d κ : ℝ) : Prop
    extends p.Chamber g I where
  here : R ∈ I
  pos : 0 < R
  zero : p.q (p.height R) = 0
  k : p.σ * deriv p.q (p.height R) = κ
  unit : |d| = 1
  side : 0 < d * (p.σ * deriv p.height R)

variable {R d κ : ℝ} {x : V 3}

lemma Fits.timeSq (h : p.Fits g 0 x) :
    timeSq g x = p.area (tx 0 x) * (2 * p.Q x) := by
  rw [← fits_tt h, T, tx_single_zero, bil_single]
  rfl

namespace Wheel

open Geometry.Sheet

variable (w : p.Wheel g I R d κ)
include w

lemma at_fits (t : ℝ) (hx : rad x = R) : p.Fits g t x :=
  w.fits (hx.symm ▸ w.here) (rad_pos_iff.mp (hx.symm ▸ w.pos))

lemma at_zero (hx : rad x = R) : p.Q x = 0 := by rw [Q, y, hx, w.zero]

lemma radial (t : ℝ) (hx : rad x = R) (v : V 3) :
    bil (g (tx t x)) T (tx 0 v) =
      -(p.σ * deriv p.height R) * p.area (tx t x) * (dir x ⬝ᵥ v) := by
  rw [(w.at_fits t hx).eq, form, w.at_zero hx, ds_T, dy_T, dy, hx]
  simp only [T, ang, sp_tx, zero_dotProduct, dotProduct_zero]
  rarith

lemma sq : d ^ 2 = 1 := by rw [← sq_abs, w.unit, one_pow]

lemma rad_unit (hx : rad x = 1) : rad (R • x) = R := by
  rw [rad_smul, abs_of_pos w.pos, hx, mul_one]

lemma sphere_facts [CSSAPI] : (sphere R d).CSS g ∧ ∀ x, (sphere R d).wind g x = 0 := by
  apply sphere_css w.pos w.unit w.steady
  intro x hx
  have hr := w.rad_unit hx
  have h := w.at_fits 0 hr
  refine ⟨w.regular (by rw [sp_tx, hr]; exact w.here), ?_, _, mul_pos w.side h.pos, fun v => ?_⟩
  · rw [h.timeSq, w.at_zero hr, mul_zero, mul_zero]
  · change bil _ T _ = _
    rw [w.radial 0 hr, dir_smul w.pos, dir_eq hx]
    rw [← mul_assoc (-d), ← mul_assoc (-d), neg_mul d d, ← pow_two, w.sq, neg_one_mul]

lemma css [CSSAPI] : (sphere R d).CSS g := w.sphere_facts.1
lemma wind [CSSAPI] (x : V 3) : (sphere R d).wind g x = 0 := w.sphere_facts.2 x

lemma periodic {P : ℝ} (hp : 0 < P) : (sphere R d).Periodic g P := ⟨hp, w.steady _, rfl⟩

lemma time_deriv (hx : rad x = 1) :
    fderiv ℝ (timeSq g) (R • x) x = p.area (tx 0 (R • x)) * (2 * p.rate R) := by
  have hr := w.rad_unit hx
  have h := w.at_fits 0 hr
  have hb : HasDerivAt (fun a : ℝ => a • x) x R := by simpa using (hasDerivAt_id' R).smul_const x
  have hq := h.q_deriv
  rw [hr] at hq
  have hh := (h.area.hasFDerivAt.comp_hasDerivAt R ((hasDerivAt_const _ _).tx hb)).mul
    (hq.const_mul 2)
  simp only [Function.comp_apply, w.zero, mul_zero, zero_add] at hh
  have reg : Regular g (tx 0 (R • x)) := w.regular (by rw [sp_tx, hr]; exact w.here)
  have hd : DifferentiableAt ℝ (timeSq g) (R • x) :=
    (entryL (0 : Fin 4) (0 : Fin 4)).differentiableAt.comp _ <|
      (reg.cd.differentiableAt (by decide)).comp _
        ((differentiableAt_const 0).tx differentiableAt_id)
  apply (hd.hasFDerivAt.comp_hasDerivAt R hb).unique
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds w.pos, w.zone.mem_nhds w.here] with r hr hi
  have er : rad (r • x) = r := by rw [rad_smul, abs_of_pos hr, hx, mul_one]
  rw [Function.comp_apply, (w.fits (er.symm ▸ hi) (rad_pos_iff.mp (er.symm ▸ hr))).timeSq,
    Q, y, er]
  rfl

lemma grav (x : V 3) : (sphere R d).grav g x = κ := by
  let a := angle x
  have ha : rad a = 1 := rad_angle _
  have hr := w.rad_unit ha
  have h := w.at_fits 0 hr
  change -(fderiv ℝ (timeSq g) (R • a) a) / (2 * bil _ T (tx 0 a)) = _
  rw [w.time_deriv ha, pt, sphere_phase]
  change _ / (2 * bil (g (tx 0 (R • a))) _ _) = _
  rw [w.radial 0 hr, dir_smul w.pos, dir_eq ha, rad_eq_one.mp ha, mul_one]
  rw [div_eq_iff (mul_ne_zero (by norm_num) (mul_ne_zero
    (neg_ne_zero.mpr (right_ne_zero_of_mul w.side.ne')) h.pos.ne')), rate, ← w.k]
  rarith [h.sign * (2 * p.area (tx 0 (R • a)) * deriv p.q (p.height R) * deriv p.height R)]

variable [CSSAPI]

lemma round {σ : ℝ} (hσ : |σ| = 1) (hs : σ * κ < 0) :
    (sphere R d).Gentle g σ |κ| ∧ ∀ j, (sphere R d).Strict g σ j :=
  w.css.laws.round (fun x _ => w.wind x) (fun x _ => w.grav x) hσ hs

lemma step (s x t) (hx : rad x = 1) : (sphere R d).step g s x t = x :=
  (w.css.laws.orbit hx (w.wind x)).step s t

lemma m (s x t) (hx : rad x = 1) :
    (sphere R d).m g s x t = Real.exp (κ * (t-s)) := by
  rw [w.css.laws.mult hx (w.wind x), w.grav]

omit [CSSAPI] in
lemma defect (he : (t, e) ∈ domain g) (hr : rad e.1 = R) (hz : p.speed g t e = 0) :
    (sphere R d).defect t (normed e) = 0 := by
  have h : p.Lit g t e := ⟨w.at_fits t hr, he⟩
  have v := h.zero_vel hz (w.at_zero hr)
  have et : tang (g (tx t e.1)) e.2 = T := by
    rw [vec, sp_tang] at v
    rw [tang, T, v]
  let A := -(aff (g (tx t e.1)) e.2)
  let B := p.area (tx t e.1)
  let c := p.σ * deriv p.height R
  have eq : e.2 = (A * (c * B)) • dir e.1 := by
    apply dot_inj
    intro y
    have a := wav_dot he.1.sliced he.2 (tx 0 y)
    rw [et, w.radial _ hr, Bichar.dot_tx_zero, sp_wav] at a
    rw [dotProduct_comm _ e.2, a, dotProduct_smul, smul_eq_mul, dotProduct_comm y]
    unfold A B c
    rarith
  have he' : e.2 = (A * (d * c * B)) • d • dir e.1 := by
    rw [eq, smul_smul]
    congr 1
    rarith [w.sq * (A*c*B)]
  have u : rad (d • dir e.1) = 1 := by rw [rad_smul, w.unit, rad_dir h.ne, one_mul]
  apply sub_eq_zero.mpr
  change (rad e.1, dir e.2) = (R, d • angle (angle e.1))
  rw [angle_angle, angle_eq_dir h.ne, hr, he', dir_smul
    (mul_pos (neg_pos.mpr h.aff) (mul_pos w.side h.pos)), dir_eq u]

end Wheel

open Geometry.Sheet

/-- A compact block containing a single root. Away from the root,
a negative profile has to be strictly increasing with radius. -/
structure Ring (p : Polar) (g : Met) (I : Set ℝ) (R d κ : ℝ) (K : Set (V 3)) : Prop
    extends p.Wheel g I R d κ where
  compact : IsCompact K
  inside {x : V 3} : x ∈ K → rad x ∈ I
  unique {x : V 3} : x ∈ K → x ≠ 0 → p.Q x = 0 → rad x = R
  rising {x : V 3} : x ∈ K → x ≠ 0 → p.Q x < 0 → 0 < p.rate (rad x)
  center : 0 ∈ K → timeSq g 0 ≠ 0

namespace Ring

variable {K : Set (V 3)} (w : p.Ring g I R d κ K)
include w

lemma domain_of_mem {e : Phase} (h : e.1 ∈ K) (hu : rad e.2 = 1) :
    (0,e) ∈ domain g :=
  ⟨w.regular (by rw [sp_tx]; exact w.inside h),
    rad_pos_iff.mp (hu.symm ▸ zero_lt_one)⟩

private lemma hill_ne {e : Phase} (he : (0,e) ∈ domain g) (h : e.1 ∈ K)
    (hm : IsLocalMax (fun u => rad (ray g 0 e u).1) 0) : e.1 ≠ 0 := by
  intro h0
  have hx : (fun u => (ray g 0 e u).1) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hm] with u hu
    rw [ray_self, h0, rad_zero] at hu
    exact rad_eq_zero.mp (le_antisymm hu (rad_nonneg _))
  have a := (deriv_fst (lives_refl he).deriv).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hx)
  rw [ray_self] at a
  change Bichar.vel (g (tx 0 e.1)) e.2 = 0 at a
  have hn := tang_null he.1.sliced he.2
  rw [tang, a, tx_single_zero, bil_single, h0] at hn
  exact w.center (h0 ▸ h) hn

lemma hill {e : Phase} (he : (0,e) ∈ domain g) (h : e.1 ∈ K)
    (hm : IsLocalMax (fun u => rad (ray g 0 e u).1) 0) :
    rad e.1 = R := by
  have hn := w.hill_ne he h hm
  have hz : p.speed g 0 e = 0 := rest he hn (.inr hm)
  have hi := w.inside h
  have hl : p.Lit g 0 e := ⟨w.fits hi hn, he⟩
  rcases (hl.nonpos hz).eq_or_lt with eq|lt
  · exact w.unique h hn eq
  · exact (w.no_hill he hi hn lt (w.rising h hn lt) hm).elim

variable [RayAPI]

private lemma limit_point (ht : ∀ t, Through g {z | sp z ∈ K} s e t) {l : Filter ℝ}
    [l.NeBot] (hl : ∀ u : ℝ, Tendsto (fun t => u + t) l l)
    (f : V 3 → ℝ) (hf : Continuous f) :
    ∃ z : Phase, z.1 ∈ K ∧ rad z.2 = 1 ∧ MapClusterPt z l (pRay g s e) ∧
      (∀ z' : Phase, MapClusterPt z' l (pRay g s e) → f z'.1 ≤ f z.1) ∧
      IsLocalMax (fun u => f (ray g 0 z u).1) 0 := by
  let P := pRay g s e
  let B := K ×ˢ {x : V 3 | rad x = 1}
  have hp (t) : P t ∈ B := by
    have h : sp (tx t (P t).1) ∈ K := (ht t).finish
    exact ⟨by rwa [sp_tx] at h, (ht t).lives.rad_pRay⟩
  have b : IsCompact B := w.compact.prod (isCompact_rad_eq _)
  have sub : {z | MapClusterPt z l P} ⊆ B := by
    intro z hz
    by_contra ho
    obtain ⟨t, h⟩ := (MapClusterPt.frequently hz
      (p := (· ∉ B)) (b.isClosed.isOpen_compl.mem_nhds ho)).exists
    exact h (hp t)
  obtain ⟨z₀, _, hz₀⟩ := b.exists_mapClusterPt (f := l) (u := P)
    (le_principal_iff.mpr (show ∀ᶠ t in l, P t ∈ B from .of_forall hp))
  obtain ⟨z, hz, hm⟩ := (b.of_isClosed_subset isClosed_setOfPred_clusterPt sub).exists_isMaxOn
    ⟨z₀, hz₀⟩ (hf.comp continuous_fst).continuousOn
  obtain ⟨hx, hp⟩ := sub hz
  refine ⟨z, hx, hp, hz, fun _ h => hm h, ?_⟩
  filter_upwards [live_near (lives_refl (w.domain_of_mem hx hp))] with u hu
  rw [ray_self]
  change f (pRay g 0 z u).1 ≤ f z.1
  apply hm (a := pRay g 0 z u)
  apply MapClusterPt.of_comp (hl u)
  have hv : ContinuousAt (fun y => pRay g 0 y u) z :=
    ((RayAPI.cd hu).1.continuousAt.comp (f := fun y => (0,y,u)) (continuousAt_const.prodMk
      (continuousAt_id.prodMk continuousAt_const)) :)
  have E : P ∘ (fun t => u + t) = (fun y => pRay g 0 y u) ∘ P := by
    funext t
    have a := pRay_shift t g 0 (P t) u
    rw [w.steady, zero_add] at a
    change P (u+t) = pRay g 0 (P t) u
    exact (a.trans ((ht t).lives.p_comp (ht (u+t)).lives)).symm
  rw [E]
  exact MapClusterPt.continuousAt_comp (u := P) (f := fun y => pRay g 0 y u) hv hz

lemma only_double (hn : ∀ x ∈ K, x ≠ 0 ∧ 0 ≤ p.Q x) :
    (sphere R d).Only g {z | sp z ∈ K} := by
  intro s e ht
  have hl : ∀ u : ℝ, Tendsto (fun t => u + t) ⊤ ⊤ := fun _ => tendsto_top
  obtain ⟨x, hx, xp, _, xm, hill⟩ := w.limit_point ht hl rad continuous_rad
  have rx := w.hill (w.domain_of_mem hx xp) hx hill
  obtain ⟨y, hy, yp, _, ym, hall⟩ := w.limit_point ht hl (fun x => -rad x) continuous_rad.neg
  have dy := w.domain_of_mem hy yp
  have hmin : IsLocalMin (fun u => rad (ray g 0 y u).1) 0 :=
    hall.mono (fun _ he => neg_le_neg_iff.mp he)
  obtain ⟨ny, qy⟩ := hn _ hy
  have l : p.Lit g 0 y := ⟨w.fits (w.inside hy) ny, dy⟩
  have ry := w.unique hy ny (le_antisymm (l.nonpos (rest dy ny (.inl hmin))) qy)
  have all (t : ℝ) : rad (ray g s e t).1 = R := by
    have h : MapClusterPt (pRay g s e t) ⊤ (pRay g s e) := by
      apply mapClusterPt_iff_frequently.mpr
      intro U hU
      apply Filter.Frequently.filter_mono _ (le_top (a := pure t))
      exact frequently_pure.mpr (mem_of_mem_nhds hU)
    change rad (pRay g s e t).1 = R
    exact le_antisymm ((xm _ h).trans rx.le) (ry.ge.trans (neg_le_neg_iff.mp (ym _ h)))
  have hr := all s
  rw [ray_self] at hr
  have he := (ht s).lives.start
  refine w.defect he hr (rest he (rad_pos_iff.mp (hr.symm ▸ w.pos)) (.inr (.of_forall ?_)))
  exact fun t => le_of_eq ((all t).trans (all s).symm)

omit w [RayAPI] in
private lemma clock {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (s : ℝ) :
    ∃ l : Filter ℝ, l.NeBot ∧ (∀ u : ℝ, Tendsto (fun t => u + t) l l) ∧
      ∀ᶠ t in l, 0 ≤ σ * (s - t) := by
  rcases hσ with rfl|rfl
  · exact ⟨atTop, inferInstance, fun _ => (OrderIso.addLeft _).tendsto_atTop,
      (eventually_ge_atTop s).mono (fun _ h => by rarith [h])⟩
  · exact ⟨atBot, inferInstance, fun _ => (OrderIso.addLeft _).tendsto_atBot,
      (eventually_le_atBot s).mono (fun _ h => by rarith [h])⟩

lemma only [CSSAPI] [BasinAPI] (hk : κ ≠ 0) :
    (sphere R d).Only g {z | sp z ∈ K} := by
  intro s e ht
  obtain ⟨σ, hσ, hs⟩ : ∃ σ, (σ = -1 ∨ σ = 1) ∧ σ * κ < 0 := by
    rcases hk.lt_or_gt with h|h
    · exact ⟨1, .inr rfl, by rarith [h]⟩
    · exact ⟨-1, .inl rfl, by rarith [h]⟩
  have st := (w.round (by rcases hσ with rfl|rfl <;> simp) hs).2 1
  obtain ⟨l,hl,hsh,ha⟩ := clock hσ s
  obtain ⟨x, hx, xp, xc, _, hm⟩ := w.limit_point ht hsh rad continuous_rad
  have dom := w.domain_of_mem hx xp
  have hr := w.hill dom hx hm
  have ne := rad_pos_iff.mp (hr.symm ▸ w.pos)
  let D := (sphere R d).defect 0
  have dz : D x = 0 := by
    rw [← normed_eq xp]
    exact w.defect dom hr (rest dom ne (.inr hm))
  have cx : ContinuousAt D x := by
    have eq (y : Phase) : D y = (rad y.1, y.2) - (R, d • angle y.1) := by
      change _ - (_, d • angle (angle y.1)) = _
      rw [angle_angle]
      rfl
    simp_rw [show D = _ from funext eq]
    have h := ((contDiffAt_angle (k := 1) ne).continuousAt.comp (f := Prod.fst)
      continuousAt_fst).const_smul d
    exact (((continuous_rad.comp continuous_fst).continuousAt).prodMk continuousAt_snd).sub
      (continuousAt_const.prodMk h)
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨δ, hδ, stable⟩ := w.css.valid.attract (w.periodic zero_lt_one) hσ st ε hε
  obtain ⟨t, ht', htσ⟩ := ((xc.frequently (cx.norm.eventually
    (gt_mem_nhds (show ‖D x‖ < δ by rwa [dz, norm_zero])))).and_eventually ha).exists
  have bound := ((stable t (ray g s e t) (ht t).lives.finish.2 ht'.le).1 s htσ).2
  rwa [pRay, (ht t).lives.back] at bound

end Ring

end Polar

/-! ## Angular tracing

For a known profile `q`, integrate the angle explicitly against increasing
profile level. `ink` runs the rotation backwards; membership in a traced
packet is an equality with `ink`.
-/

def ink (q : ℝ → ℝ) (σ : ℝ) (j : V 3) (y : ℝ) (θ : V 3) :=
  spin ((-(σ * travel q j y)) • j) θ

variable {q : ℝ → ℝ} {σ b : ℝ} {j : V 3}

lemma ink_eq {y : ℝ} {θ u : V 3} :
    ink q σ j y θ = u ↔ θ = spin ((σ * travel q j y) • j) u := by
  rw [ink]
  constructor <;> rintro rfl <;> simp only [spin_spin, add_neg_cancel, neg_add_cancel,
    zero_smul, spin_zero]

lemma ink_base (q) (σ) (j) (θ) : ink q σ j (-7) θ = θ := by
  rw [ink, travel_base, mul_zero, neg_zero, zero_smul, spin_zero]

structure Flux (g : Met) (t : ℝ) (e : Phase) (j : V 3) : Prop where
  ne : energy g t e ≠ 0
  eq : J e = |energy g t e| • j
  safe : Safe j

lemma Flux.through (h : Flux g s e j) (c : p.Chamber g I) (ht : Through g (belt I) s e t) :
    Flux g t (ray g s e t) j := by
  refine ⟨?_, ?_, h.safe⟩ <;> rw [energy_const c.steady ht.lives]
  · exact h.ne
  · exact (c.J_const ht).trans h.eq

namespace Polar.Lit

lemma pace_identity (h : p.Lit g t e) (hf : Flux g t e j)
    (hq : Span q b) {y} (hy : y ∈ Icc (-7) b) (hqy : q y = p.Q e.1) :
    pace q (j ⬝ᵥ j) y * |p.speed g t e| = p.factor g t e * |energy g t e| := by
  have hr := hq.positive hy hf.safe
  rw [pace, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hr).ne']
  refine (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg h.positive.le (abs_nonneg _)))).mp ?_
  rw [sq_abs, h.speed_sq, hf.eq, rad_smul, abs_abs, mul_pow, sq_abs, rad_sq, mul_pow,
    Real.sq_sqrt hr.le, mul_pow, sq_abs, hqy]
  rarith

lemma speed_ne (h : p.Lit g t e) (hf : Flux g t e j)
    (hq : Span q b) {y} (hy : y ∈ Icc (-7) b) (hqy : q y = p.Q e.1) :
    p.speed g t e ≠ 0 := by
  intro hz
  have a := h.pace_identity hf hq hy hqy
  rw [hz, abs_zero, mul_zero] at a
  exact (mul_ne_zero h.positive.ne' (abs_ne_zero.mpr hf.ne)) a.symm

lemma dir_deriv (h : p.Lit g t (ray g s e t)) (ht : Lives g s e t) :
    HasDerivAt (fun u => dir (ray g s e u).1)
      (p.factor g t (ray g s e t) • J (ray g s e t) ⨯₃ dir (ray g s e t).1) t := by
  rw [← h.velocity_dir, vec, sp_tang]
  exact (differentiableAt_dir h.ne).hasFDerivAt.comp_hasDerivAt t ht.deriv.fst

lemma ink_deriv (h : p.Lit g t (ray g s e t)) (ht : Lives g s e t)
    (hf : Flux g t (ray g s e t) j) (hq : Span q b)
    {y : ℝ → ℝ} {v : ℝ} (hy : y t ∈ Icc (-7) b)
    (hqy : q (y t) = p.Q (ray g s e t).1) (hd : HasDerivAt y v t)
    (hs : σ * v = |p.speed g t (ray g s e t)|) :
    HasDerivAt (fun u => ink q σ j (y u) (dir (ray g s e u).1)) 0 t := by
  have a := ((hq.travel_deriv hy hf.safe).comp t hd).const_mul σ
  refine (hasDerivAt_spin a.neg (h.dir_deriv ht) j).congr_deriv ?_
  rw [mul_left_comm σ _ v, hs, h.pace_identity hf hq hy hqy, hf.eq, smul_cross, smul_smul,
    neg_smul, neg_add_cancel]
  exact rad_eq_zero.mp ((rad_spin _ 0).trans rad_zero)

end Polar.Lit

/-! ## Crossing a radius threshold -/

/-- Above a threshold `a`, radius has no critical points. Thus
the outer portion, if any, is strictly outgoing. -/
structure Crosses (s t a : ℝ) (r : ℝ → ℝ) : Prop where
  below : r s < a
  cont : ContinuousOn r (uIcc s t)
  slope {u} : u ∈ uIcc s t → a ≤ r u → ∃ v, v ≠ 0 ∧ HasDerivAt r v u

namespace Crosses

variable {r : ℝ → ℝ} {a u : ℝ} (h : Crosses s t a r)
include h

lemma sub (hu : u ∈ uIcc s t) : Crosses s u a r :=
  ⟨h.below, h.cont.mono (uIcc_subset_uIcc_left hu),
    fun hv => h.slope (uIcc_subset_uIcc_left hu hv)⟩

lemma above (hu : u ∈ uIcc s t) (ha : a ≤ r u) : r u ≤ r t := by
  obtain ⟨w, hw, hm⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc) h.cont
  by_contra! hlt
  have hl := ha.trans (hm hu)
  have e := ne_of_apply_ne r (h.below.trans_le hl).ne
  have f := ne_of_apply_ne r (hlt.trans_le (hm hu)).ne
  have hint : uIcc s t ∈ 𝓝 w := by
    rcases le_total s t with g|g
    · rw [uIcc_of_le g] at *
      exact Icc_mem_nhds (hw.1.lt_of_ne e) (hw.2.lt_of_ne f.symm)
    · rw [uIcc_of_ge g] at *
      exact Icc_mem_nhds (hw.1.lt_of_ne f) (hw.2.lt_of_ne e.symm)
  obtain ⟨v, hv, hd⟩ := h.slope hw hl
  exact hv ((hm.isLocalMax hint).hasDerivAt_eq_zero hd)

lemma below_of_end {b} (hab : a ≤ b) (ht : r t < b) (hu : u ∈ uIcc s t) : r u < b := by
  by_contra! hu'
  exact ht.not_ge (hu'.trans (h.above hu (hab.trans hu')))

lemma tail (hu : u ∈ uIcc s t) (ha : a ≤ r u)
    {v} (hv : v ∈ uIcc u t) : r u ≤ r v := by
  refine (h.sub (uIcc_subset_uIcc_right hu hv)).above ?_ ha
  rcases le_total s t with g|g
  · rw [uIcc_of_le g] at hu
    rw [uIcc_of_le hu.2] at hv
    exact mem_uIcc_of_le hu.1 hv.1
  · rw [uIcc_of_ge g] at hu
    rw [uIcc_of_ge hu.1] at hv
    rw [uIcc_comm]
    exact mem_uIcc_of_le hv.2 hu.2

lemma hit (ht : a ≤ r t) : ∃ u ∈ uIcc s t, r u = a :=
  intermediate_value_uIcc h.cont (mem_uIcc_of_le h.below.le ht)

lemma direction (ht : a ≤ r t) {v} (hd : HasDerivAt r v t) :
    (s < t ∧ 0 < v) ∨ (t < s ∧ v < 0) := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  obtain ⟨_, hn, ha⟩ := h.slope right_mem_uIcc ht
  obtain rfl := ha.unique hd
  have late (x) (hx : x ∈ uIcc s t) : r x ≤ r t :=
    (le_total a (r x)).elim (h.above hx) (·.trans ht)
  rcases (ne_of_apply_ne r (h.below.trans_le ht).ne).lt_or_gt with lt|lt
  · refine .inl ⟨lt, lt_of_le_of_ne
      (ge_of_tendsto (hs.mono_left (nhdsLT_le_nhdsNE _)) ?_) hn.symm⟩
    filter_upwards [Ioo_mem_nhdsLT lt] with x hx
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (late x (mem_uIcc_of_le hx.1.le hx.2.le)))
      (sub_nonpos.mpr hx.2.le)
  · refine .inr ⟨lt, lt_of_le_of_ne
      (le_of_tendsto (hs.mono_left (nhdsGT_le_nhdsNE _)) ?_) hn⟩
    filter_upwards [Ioo_mem_nhdsGT lt] with x hx
    rw [slope_def_field]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (late x ?_)) (sub_nonneg.mpr hx.1.le)
    rw [uIcc_of_ge lt.le]
    exact ⟨hx.1.le, hx.2.le⟩

end Crosses

end

/-!
# Chambers at the spherical model

Realize the polar metric format above. Establish the arena and
damping estimates at both ends. Construct release at I. At the split
anchor after recharting, verify the strict edge at the new root and
clearance of the band around the split point.
-/

open scoped DecArith

open Set Filter Bichar Geometry Cyl
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

private lemma dot_down (g : SO) (x y : V 3) :
    ((SO.up g)ᵀ *ᵥ x) ⬝ᵥ ((SO.up g)ᵀ *ᵥ y) =
      x ⬝ᵥ y - (SO.ang g ⬝ᵥ x) * (SO.ang g ⬝ᵥ y) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, eq_sub_iff_add_eq.mpr (SO.decomp g y)]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x (SO.ang g), mul_comm]

variable {M : Met} {z : V 4}

def via (p : Portal) (q : ℝ → ℝ) (area : V 4 → ℝ) : Polar :=
  ⟨p.σ,p.height,q,p.lag,area⟩

private lemma fits {p : Portal} {q : ℝ → ℝ} {a : V 4 → ℝ} (hz : sp z ≠ 0)
    (hy : p.GoodAt 1 (p.y z))
    (hq : DifferentiableAt ℝ q (p.y z))
    (ha : DifferentiableAt ℝ a z)
    (h : ∀ {t g}, p.panel.atFrame t g = z → FrameEq (M z) (p.panel.frame t g) (q t.2) (a z)) :
    (via p q a).Fits M (z 0) (sp z) := by
  have r := hy.radius_y hz
  obtain ⟨g, hg⟩ := hy.exists_atFrame hz
  have eq := h hg
  refine ⟨hz, hy.sign, ?_, ?_, hq, ?_, ?_, ?_⟩
  · rw [← r]
    exact hy.height.differentiableAt_one
  · rw [← r]
    exact left_ne_zero_of_mul (hy.deriv_mul.trans_ne one_ne_zero)
  · rw [tx_sp]
    exact ha
  · rw [tx_sp]
    exact eq.pos
  intro u v
  rw [tx_sp]
  have back (x) := hy.frame_back (t := p.loc z) g x
  conv_lhs => rw [←back u, ←back v]
  have d := hy.dir_atFrame (p.loc z) g
  rw [hg] at d
  rw [eq.bil_mulVec, Portal.back, Portal.back, bil_baseMat, smul_dotProduct,
    dotProduct_smul, dot_down, smul_eq_mul, smul_eq_mul, ← mul_assoc (_⁻¹),
    ← sq, inv_pow, ← div_eq_inv_mul]
  rw [show (p.loc z).2 = p.y z from rfl, r, ← d]
  rfl

lemma css_back {g : Fabric} (hc : ∀ {r : ℝ}, 0 < r → ∀ x, g (r • x) = g x) (c : Ch) :
    SteadyMetric (back c g) := by
  intro a
  funext z
  rw [Bichar.shift, back_shift, funext (hc (Real.exp_pos _))]

def east (S : Stage) := via S.i S.qI (S.bI ∘ S.i.y)
def west (S : Stage) := via S.e S.qE (S.bE ∘ S.e.y)
def disk (S : Stage) := via S.d S.qE (fun z => S.bE (S.d.y z) * frost (ofD z))

private lemma fits_tx {p : Polar} {t : ℝ} {x : V 3} {c : Set ℝ}
    (h : ∀ z : V 4, rad (sp z) ∈ c → sp z ≠ 0 → p.Fits M (z 0) (sp z)) :
    rad x ∈ c → x ≠ 0 → p.Fits M t x := by
  simpa using h (tx t x)

open scoped ContDiff

lemma two_more (n : ℕ) : ((n+2 : ℕ) : ℕ∞ω) ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one (Stage.one_le n))

section

variable {S : Stage} {n : ℕ} (H : S.Valid n)
include H

lemma cd : ContDiffOn ℝ 2 S.g X :=
  fun _ hz => ((H.g_cd hz).of_le (by exact_mod_cast (Nat.le_trans (by decide : 2 ≤ 3) H.order))).contDiffWithinAt

lemma chamber_i : (east S).Chamber (gi S.g) (Iio 0.14) where
  zone := isOpen_Iio
  steady := css_back H.css _
  regular hz := H.base.regular_i (cd H) (le_of_lt hz)
  fits := fits_tx (by
    intro z hz hn
    have hy : S.i.y z < S.Y - S.h := H.tv_i (by
      rw [← Stage.i_radius, H.sound_i.radius_y hn]
      exact (le_of_lt hz).trans (by norm_num))
    have ok := H.ok_i hy
    refine fits hn ok ((H.qI_cd hy).differentiableAt (two_more n))
      (((H.bI_cd hy).differentiableAt (two_more n)).comp z (ok.smoothY hn).differentiableAt_one) ?_
    rintro t g rfl
    rw [Function.comp_apply, ok.y_atFrame]
    rw [ok.y_atFrame] at hy
    exact H.eq_i hy g)

lemma chamber_e : (west S).Chamber (ge S.g) (Ioo 0.112 0.3) where
  zone := isOpen_Ioo
  steady := css_back H.css _
  regular hz := H.base.regular_e (cd H) hz.1.le
  fits := fits_tx (by
    intro z hz hn
    rw [← H.sound_e.radius_y hn] at hz
    have h1 := le_trans (by norm_num : (0.111 : ℝ) ≤ 0.112) hz.1.le
    have hy := H.tv_e h1
    have ok := H.ok_e hy
    refine fits hn ok ((H.qE_cd hy).differentiableAt (two_more n))
      (((H.bE_cd hy).differentiableAt (two_more n)).comp z (ok.smoothY hn).differentiableAt_one) ?_
    rintro t g rfl
    rw [Function.comp_apply, ok.y_atFrame]
    rw [ok.y_atFrame] at h1 hz
    exact (H.view_e' ⟨h1, hz.2.le⟩ g).toFrameEq)

omit H in
lemma radius_d (y : ℝ) : S.d.radius y = diskRadius (S.e.radius y) := mul_comm _ _

lemma tv_d {y} (h : S.d.radius y ≤ diskRadius 0.112) :
    y < S.Y - S.c := by
  rw [radius_d, diskRadius_strictAntiOn.le_iff_ge (H.sound_e.pos _) (by norm_num)] at h
  exact H.tv_e (le_trans (by norm_num) h)

lemma chamber_d [FrostAPI] :
    (disk S).Chamber (gd S.g) (Iio (diskRadius 0.112)) where
  zone := isOpen_Iio
  steady := css_back H.css _
  regular hz := H.base.regular_d (cd H) (le_of_lt hz)
  fits := fits_tx (by
    intro z hz hn
    rw [← H.sound_d.radius_y hn] at hz
    have hy := tv_d H (le_of_lt hz)
    have ok := H.ok_d hy
    refine fits hn ok ((H.qE_cd hy).differentiableAt (two_more n)) ?_ ?_
    · exact (((H.bE_cd hy).differentiableAt (two_more n)).comp z
        (ok.smoothY hn).differentiableAt_one).mul
        (((FrostAPI.smooth (place_ne .d z)).comp z
          (contDiff_place .d).contDiffAt).differentiableAt (by decide))
    rintro t g rfl
    rw [ok.y_atFrame] at hy ⊢
    rw [← H.atFrameD hy g]
    exact H.eq_d hy g)

omit H in
private lemma time_axis (g : Fabric) (c : Ch)
    (h : c.sgn • place c (tx 0 0) = tx 1 0) :
    timeSq (back c g) 0 = met g (place c (tx 0 0)) 0 0 := by
  rw [timeSq, ← bil_single (back c g _), ← tx_single_zero, back, bil_pull, frame, scaleLog, tx_zero,
    mul_zero, neg_zero, Real.exp_zero, one_smul, jac_place_time, mul_one, h,
    tx_single_zero 1, bil_single]

private lemma center_i : timeSq (gi S.g) 0 < 0 := by
  rw [gi, time_axis S.g .i (by rw [place, ofI_axis]; simp [tx_single_zero, Pi.single_neg])]
  rw [place, H.axisI_eq (by rw [sp_tx, rad_zero]; norm_num), Stage.axisI]
  change S.CI ^ 2 * -1 < 0
  rw [mul_neg_one, neg_lt_zero]
  exact sq_pos_of_pos H.CI_pos

private lemma center_d : timeSq (gd S.g) 0 < 0 := by
  rw [gd, time_axis S.g .d (by rw [place, ofD_axis]; simp)]
  rw [place, H.axisE_eq, Matrix.smul_apply, eta_zero, smul_eq_mul, mul_neg_one, neg_lt_zero]
  exact sq_pos_of_pos H.CE_pos

lemma dh_i {r} (hr : 0 < r) (hy : S.height r < S.Y - S.h) :
    0 < deriv S.height r := by
  have d := (H.ok_i hy).deriv_mul
  rw [Stage.i_height, Stage.i_radius, H.radius_height hr] at d
  exact (mul_pos_iff_of_pos_right (H.dradius_pos hy)).mp (d.symm ▸ zero_lt_one)

open Damping

private lemma i_band {x} (hx : x ∈ coreI) (hn : x ≠ 0) :
    S.height (rad x) < S.Y - S.h :=
  H.tv_i ((H.radius_height (rad_pos_iff.mpr hn)).trans_le
    (le_trans (show rad x ≤ 0.138 from hx) (by norm_num)))

lemma ring_i : (east S).Ring (gi S.g) (Iio 0.14) 0.1 1 S.shot.κ coreI where
  toChamber := chamber_i H
  here := show (0.1:ℝ) < 0.14 by norm_num
  pos := by norm_num
  zero := by change S.qI (S.height _) = 0; rw [H.height_c]; exact H.double.qI_c
  k := by
    change 1 * deriv S.qI (S.height _) = _
    rw [one_mul, H.height_c]
    exact (H.double.frozenI _ H.double.c_lt).dq.deriv
  unit := abs_one
  side := by
    change 0 < 1 * (1 * deriv S.height _)
    rw [H.dheight_mark (by constructor <;> norm_num)]
    norm_num
  compact := isCompact_coreI
  inside hx := lt_of_le_of_lt (show _ ≤ (0.138:ℝ) from hx) (by norm_num)
  center _ := (center_i H).ne
  unique {x} hx hn hz := by
    have he : S.height (rad x) = S.c := by
      by_contra! hh
      rcases hh.lt_or_gt with hh|hh
      · exact (H.double.qI_neg _ hh).ne hz
      · exact (H.double.qI_pos _ hh (i_band H hx hn)).ne' hz
    rw [← H.radius_height (rad_pos_iff.mpr hn), he, H.radius_c]
  rising {x} hx hn hq := by
    have hy := i_band H hx hn
    have he : S.height (rad x) ≤ S.c :=
      le_of_not_gt fun h => lt_asymm hq (H.double.qI_pos _ h hy)
    exact mul_pos (((H.double.frozenI _ hy).dq.deriv).symm ▸ neg_pos.mpr (H.double.kI_neg _ he))
      (dh_i H (rad_pos_iff.mpr hn) hy)

omit H in
lemma compact_ring (r R : ℝ) : IsCompact {x : V 3 | rad x ∈ Icc r R} :=
  (isCompact_rad_le R).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ h => h.2)

omit H in
private lemma radius_lt : radiusD < diskRadius 0.112 :=
  diskRadius_strictAntiOn (show (0:ℝ) < 0.112 by norm_num)
    (show (0:ℝ) < 0.115 by norm_num) (by norm_num)

private lemma d_mono : StrictMono S.d.radius := by
  intro y z h
  rw [radius_d, radius_d]
  exact diskRadius_strictAntiOn (H.sound_e.pos _) (H.sound_e.pos _) (H.radius_e_anti h)

private lemma d_zone {y} (hy : y ≤ 0) :
    S.d.radius y < diskRadius 0.112 := by
  apply ((d_mono H).monotone hy).trans_lt
  rw [radius_d, H.radius_zero]
  exact diskRadius_strictAntiOn (by norm_num) (by norm_num) (by norm_num)

private lemma dr_d {y} (hy : y < S.Y - S.c) :
    0 < deriv S.d.radius y := by
  have ne := right_ne_zero_of_mul ((H.ok_d hy).deriv_mul.trans_ne one_ne_zero)
  exact lt_of_le_of_ne ((d_mono H).monotone.deriv_nonneg) (Ne.symm ne)

private lemma dh_d {y} (hy : y < S.Y - S.c) :
    0 < deriv S.d.height (S.d.radius y) :=
  (mul_pos_iff_of_pos_right (dr_d H hy)).mp ((H.ok_d hy).deriv_mul.symm ▸ zero_lt_one)

variable [FrostAPI]

private lemma d_wheel {y k} (hy : y ≤ 0) (hq : S.qE y = 0)
    (hd : deriv S.qE y = -k) :
    (disk S).Wheel (gd S.g) (Iio (diskRadius 0.112)) (S.d.radius y) (-1) k where
  toChamber := chamber_d H
  here := d_zone H hy
  pos := H.sound_d.pos _
  zero := by
    change S.qE (S.d.height _) = 0
    rwa [H.sound_d.height_radius]
  k := by
    change -1 * deriv S.qE (S.d.height _) = k
    rw [H.sound_d.height_radius, hd, neg_mul_neg, one_mul]
  unit := by simp
  side := by
    change 0 < -1 * (-1 * _)
    rw [neg_one_mul, neg_one_mul, neg_neg]
    exact dh_d H (by rarith [hy,H.length_large])

variable (hm : S.m = 0)
include hm

omit [FrostAPI] in
private lemma d_inner_facts {x} (hx : rad x ≤ S.d.radius (-1)) (hn : x ≠ 0)
    (hq : (disk S).Q x ≤ 0) :
    S.d.height (rad x) ≤ -3 := by
  have h : S.d.height (rad x) ≤ -1 := by
    rwa [← (d_mono H).le_iff_le, H.sound_d.radius_height (rad_pos_iff.mpr hn)]
  exact le_of_not_gt fun he => (H.qE_pos_double hm he (by rarith [h,H.length_large])
    (ne_of_lt (by rarith [h]))).not_ge hq

private lemma inner :
    (disk S).Ring (gd S.g) (Iio (diskRadius 0.112)) (S.d.radius (-3)) (-1)
      (-(0.0001 * S.shot.κ)) {x | rad x ≤ S.d.radius (-1)} where
  toWheel := d_wheel H (by norm_num) H.qE_root (by rw [neg_neg]; exact H.dqE_root)
  compact := isCompact_rad_le _
  inside hx := lt_of_le_of_lt (show _ ≤ S.d.radius (-1) from hx) (d_zone H (by norm_num))
  center _ := (center_d H).ne
  unique {x} hx hn hz := by
    have e := d_inner_facts H hm hx hn hz.le
    have ey := e.eq_or_lt.resolve_right (fun h => (H.qE_left h).ne hz)
    rw [← H.sound_d.radius_height (rad_pos_iff.mpr hn), ey]
  rising {x} hx hn hq := by
    have e := d_inner_facts H hm hx hn hq.le
    have dh := dh_d H (e.trans_lt (by rarith [H.length_large]))
    rw [H.sound_d.radius_height (rad_pos_iff.mpr hn)] at dh
    exact mul_pos (H.dqE_left e) dh

omit [FrostAPI] in
private lemma d_outer_facts {x} (hx : rad x ∈ Icc (S.d.radius (-1)) radiusD) :
    (x ≠ 0 ∧ 0 ≤ (disk S).Q x) ∧ ((disk S).Q x = 0 → rad x = S.d.radius 0) := by
  have hr := (H.sound_d.pos _).trans_le hx.1
  have e := H.sound_d.radius_height hr
  have lo := (d_mono H).le_iff_le.mp (hx.1.trans e.ge)
  have hi := tv_d H (e.le.trans (hx.2.trans radius_lt.le))
  by_cases hz : S.d.height (rad x) = 0
  · refine ⟨⟨rad_pos_iff.mp hr, ?_⟩, fun _ => hz ▸ e.symm⟩
    change 0 ≤ S.qE (S.d.height _)
    rw [hz, H.qE_zero, hm]
  · have hp := H.qE_pos_double hm (by rarith [lo]) hi hz
    exact ⟨⟨rad_pos_iff.mp hr, hp.le⟩, fun eq => (hp.ne' eq).elim⟩

private lemma outer :
    (disk S).Ring (gd S.g) (Iio (diskRadius 0.112)) (S.d.radius 0) (-1) 0
      {x | rad x ∈ Icc (S.d.radius (-1)) radiusD} where
  toWheel := d_wheel H le_rfl (H.qE_zero.trans hm) (by rw [neg_zero,H.dqE_zero])
  compact := compact_ring _ _
  inside hx := hx.2.trans_lt radius_lt
  center _ := (center_d H).ne
  unique hx _ := (d_outer_facts H hm hx).2
  rising hx _ hq := ((d_outer_facts H hm hx).1.2.not_gt hq).elim

omit [FrostAPI] in
private lemma d_split (z : V 4) (hz : rad (sp z) = S.d.radius (-1)) :
    (Cone.ofSlice (gd S.g z)).temporal ((-1:ℝ) • tx 0 (sp z)) := by
  have hn := rad_pos_iff.mp (hz.symm ▸ H.sound_d.pos _)
  obtain ⟨t,g,rfl⟩ : ∃ t g, S.d.panel.atFrame t g = z :=
    ⟨_, H.sound_d.exists_atFrame hn⟩
  rw [H.sound_d.rad_atFrame] at hz
  have e := (d_mono H).injective hz
  have hy : t.2 < S.Y - S.c := by rarith [e,H.length_large]
  have he : 0.111 ≤ S.e.radius t.2 :=
    calc
      _ ≤ S.e.radius 0 := by rw [H.radius_zero]; norm_num
      _ ≤ _ := H.radius_e_anti.antitone (by rarith [e])
  rw [Portal.sp_atFrame, ← tx_smul, mul_zero, smul_smul]
  exact (H.ok_d hy).radial_temporal (H.view_d he g)
    (H.qE_pos_double hm (by rarith [e]) hy (by rw [e]; norm_num)) (by
      rw [Stage.d_σ]
      rarith [mul_pos (dr_d H hy) (H.sound_d.pos t.2)])

end

open Damping Geometry.Sheet

variable {S : Stage} {n : ℕ}
section
variable [CSSAPI]

section

variable [CycleAPI] {ν : ℝ}

lemma Polar.Ring.calm {p : Polar} {I : Set ℝ} {K : Set (V 3)} {R d κ : ℝ}
    (w : p.Ring M I R d κ K) (hk : |κ| < ν)
    (ho : (sphere R d).Only M {z | sp z ∈ K}) :
    Calm ν M K :=
  Calm.of_sheet w.compact (fun _ h => w.regular (w.inside h)) w.css.valid
    (w.periodic zero_lt_one) w.step w.m hk ho

variable [Sheet.RayAPI] [BasinAPI]

lemma calm_i (H : S.Valid n) (hv : S.shot.κ < ν) :
    Calm ν (gi S.g) coreI :=
  (ring_i H).calm ((abs_of_pos H.double.κ_pos).trans_lt hv)
    ((ring_i H).only H.double.κ_pos.ne')

lemma calm_d [FrostAPI] (H : S.Valid n) (hm : S.m = 0) (hv : 0.0001 * S.shot.κ < ν) :
    Calm ν (gd S.g) coreD := by
  have hp : 0 < 0.0001 * S.shot.κ := mul_pos (by norm_num) H.double.κ_pos
  refine Calm.split ((inner H hm).calm (by rwa [abs_neg,abs_of_pos hp])
      ((inner H hm).only (neg_lt_zero.mpr hp).ne))
    ((outer H hm).calm ((abs_zero).trans_lt (hp.trans hv))
      ((outer H hm).only_double (fun _ hx => (d_outer_facts H hm hx).1)))
    (H.sound_d.pos _) (d_split H hm)

end

variable (H : S.Valid n)
include H

omit [CSSAPI] in
lemma cd3 : ContDiffOn ℝ 3 S.g X :=
  fun _ hz => ((H.g_cd hz).of_le (by exact_mod_cast H.order)).contDiffWithinAt

lemma round_i : (sphere 0.1 1).Gentle (gi S.g) (-1) S.shot.κ ∧
    ∀ j, (sphere 0.1 1).Strict (gi S.g) (-1) j := by
  have hp := H.double.κ_pos
  simpa only [abs_of_pos hp] using
    (ring_i H).round (show |(-1:ℝ)| = 1 by simp) (by rarith [hp])

lemma arena [Sheet.RayAPI] [BasinAPI] {P : ℝ} (hp : 0 < P) :
    (sphere 0.1 1).Arena (gi S.g) P 0.138 S.shot.κ where
  setting := {
    valid := (ring_i H).css.valid
    periodic := (ring_i H).periodic hp
    facing := fun _ _ => by rw [sphere_facing]; exact zero_lt_one
    inside := fun _ _ => show (0.1:ℝ) ∈ Ioo 0 0.138 by constructor <;> norm_num
    setup := H.base.setup_i (cd H) (by constructor <;> norm_num)
    cd := fun _ _ => (contDiff_back (by decide) (cd3 H) _).contDiffAt
  }
  gentle := (round_i H).1
  only := by
    have : shell 0 0.138 = {z | sp z ∈ coreI} := Set.ext fun z =>
      and_iff_right (rad_nonneg (sp z))
    rw [this]
    exact (ring_i H).only H.double.κ_pos.ne'

end

/-! ## Signals and anchor -/

open World
open Lor (ofSlice PathTheory)

lemma vertical_zero {x} (h : timeSq M x < 0) :
    (ofSlice M).time (tx 0 x) T :=
  ⟨show bil (M _) T T < 0 by rw [T,tx_single_zero,bil_single]; exact h, zero_lt_one⟩

namespace Polar

lemma Fits.vertical {p : Polar} {x} (h : p.Fits M 0 x) (hq : p.Q x < 0) :
    (ofSlice M).time (tx 0 x) (tx 1 0) :=
  vertical_zero (h.timeSq.trans_lt (mul_neg_of_pos_of_neg h.pos
    (mul_neg_of_pos_of_neg (by norm_num) hq)))

lemma Fits.outward {p : Polar} {θ : V 3} {r} (hr : 0 < r) (hθ : rad θ = 1)
    (h : p.Fits M 0 (r • θ))
    (hs : 0 < p.σ * deriv p.height r) (hl : 0 < deriv p.lag (p.height r)) :
    ∃ u, (ofSlice M).time (tx 0 (r • θ)) (tx u θ) := by
  have hw : rad (r • θ) = r := by rw [rad_smul, hθ, mul_one, abs_of_pos hr]
  obtain ⟨a, ha, hh⟩ : ∃ a : ℝ, 0 < a ∧ p.Q (r • θ) * a < p.σ * deriv p.height r :=
    ((frequently_gt_nhds (0 : ℝ)).and_eventually
      ((continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds
        ((mul_zero _).trans_lt hs)))).exists
  let u := a + deriv p.lag (p.height r) * (p.σ * deriv p.height r)
  refine ⟨u, ?_, add_pos ha (mul_pos hl hs)⟩
  have dd : dir (r • θ) = θ := by rw [dir, hw, inv_smul_smul₀ hr.ne']
  have ang0 : ang (r • θ) θ θ = 0 := by
    rw [ang, dd, rad_eq_one.mp hθ, mul_one, sub_self, zero_div]
  have dy0 : p.dy (r • θ) (tx u θ) = deriv p.height r := by
    rw [dy, sp_tx, hw, dd, rad_eq_one.mp hθ, mul_one]
  have ds0 : p.ds (r • θ) (tx u θ) = p.σ * a := by
    rw [ds, y, dy0, hw, tx_zero]
    unfold u
    rarith [h.sign * (deriv p.lag (p.height r) * deriv p.height r)]
  rw [h.eq, form, ds0, dy0, sp_tx, ang0]
  apply mul_neg_of_pos_of_neg h.pos
  rarith [h.sign * (p.Q (r • θ) * a * a), hh * ha]

end Polar

lemma release [FlashLensAPI] (H : S.Valid n) : Signal.HasRelease (gi S.g) := by
  refine FlashLensAPI.radial (chamber_i H).steady
    (H.base.setup_i (cd H) (by constructor <;> norm_num [rim])) ?_
  intro θ hθ r hr
  rcases hr.1.eq_or_lt with e|p
  · rw [← e, zero_smul]
    exact go_vertical ((chamber_i H).regular (by norm_num))
      (vertical_zero (center_i H)) θ
  have hi := hr.2.trans_lt (show rim < 0.14 by norm_num [rim])
  have hy : S.radius (S.height r) ≤ 0.141 :=
    (H.radius_height p).trans_le (hi.le.trans (by norm_num))
  have e : rad (r • θ) = r := by rw [rad_smul, hθ, mul_one, abs_of_pos p]
  exact Polar.Fits.outward p hθ
    ((chamber_i H).fits (show _ < _ from e.trans_lt hi) (rad_pos_iff.mp (e.symm ▸ p)))
    (mul_pos zero_lt_one (dh_i H p (H.tv_i hy))) (H.lagI_deriv hy).1

/-! ## Rechart goes through polar format -/

namespace Polar

def neck (p : Polar) (R : Rechart) : Polar :=
  ⟨p.σ, p.height ∘ R.r, p.q, p.lag, p.area ∘ R.onE⟩

variable {p : Polar} {R : Rechart} {x : V 3} {t : ℝ}

private lemma neck_dot (hx : x ≠ 0) (v : V 3) :
    dir x ⬝ᵥ (fderiv ℝ R.space x v) = deriv R.r (rad x) * (dir x ⬝ᵥ v) := by
  rw [R.fderiv_space hx]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    rad_eq_one.mp (rad_dir hx), mul_one, sub_self, mul_zero, add_zero]

private lemma neck_ang (hx : x ≠ 0) (v w : V 3) :
    ang (R.space x) (fderiv ℝ R.space x v) (fderiv ℝ R.space x w) = ang x v w := by
  have hr := rad_pos_iff.mpr hx
  rw [ang, ang, R.dir_space, R.rad_space]
  let D := fderiv ℝ R.space x
  have e : D v ⬝ᵥ D w - (dir x ⬝ᵥ D v) * (dir x ⬝ᵥ D w) =
      (R.r (rad x) / rad x)^2 * (v ⬝ᵥ w - (dir x ⬝ᵥ v)*(dir x ⬝ᵥ w)) := by
    unfold D
    rw [neck_dot hx, neck_dot hx, R.fderiv_space hx, R.fderiv_space hx]
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, rad_eq_one.mp (rad_dir hx),
      dotProduct_comm v (dir x)]
    rarith
  rw [e, div_pow, div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _
    (pow_ne_zero 2 (R.r_pos.mpr hr).ne')]

lemma Fits.neck {g : Fabric} (h : p.Fits (ge g) t (R.space x)) :
    (p.neck R).Fits (ge (R.fabric g)) t x := by
  have hx := R.space_eq_zero.not.mp h.ne
  have dh := h.height
  have hp := h.height_ne
  rw [R.rad_space] at dh hp
  have dr := dh.hasDerivAt.comp (rad x) (R.hasDerivAt_r _)
  have ey : p.y (R.space x) = (p.neck R).y x := by rw [y,R.rad_space]; rfl
  refine ⟨hx, h.sign, dr.differentiableAt,
    dr.deriv.trans_ne (mul_ne_zero hp (R.deriv_r_pos _).ne'),
    ey ▸ h.q, ?_, ?_, ?_⟩
  · have ha := h.area
    rw [← R.onE_tx] at ha
    exact ha.comp _ (R.diff_onE _)
  · change 0 < p.area (R.onE _)
    rw [R.onE_tx]
    exact h.pos
  intro u v
  have et (w : V 4) : sp (jacmat R.onE (tx t x) *ᵥ w) = fderiv ℝ R.space x (sp w) := by
    rw [jacmat_mulVec,R.fderiv_onE,sp_tx,sp_tx]
  have dy' (w : V 4) :
      p.dy (R.space x) (jacmat R.onE (tx t x) *ᵥ w) = (p.neck R).dy x w := by
    rw [dy, et, R.rad_space, R.dir_space, neck_dot hx, ← mul_assoc, ← dr.deriv]
    rfl
  rw [R.ge_fabric_apply, bil_pull, R.onE_tx, h.eq, form, ds, ds, dy', dy', Q,
    R.jac_onE_time, R.jac_onE_time, ey, et, et, neck_ang hx, ← R.onE_tx]
  rfl

end Polar

private lemma chord {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (df : ∀ x ∈ Icc 0 h, DifferentiableAt ℝ f x)
    (d0 : deriv f 0 = 0)
    (c : ∀ x ∈ Icc 0 h, 0.49 < deriv (deriv f) x) :
    0 < deriv f h ∧ ∀ x ∈ Ico 0 h, f x - 0.245*x^2 < f h - 0.245*h^2 := by
  have d (x) (hx : x ∈ Icc 0 h) :=
    ((differentiableAt_of_deriv_ne_zero ((show (0:ℝ) < 0.49 by norm_num).trans
      (c x hx)).ne').hasDerivAt).sub ((hasDerivAt_id' x).const_mul 0.49)
  have m : StrictMonoOn (deriv f - (fun x => 0.49*x)) (Icc 0 h) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt) (by
        intro x hx; rw [(d x (interior_subset hx)).deriv]; rarith [c x (interior_subset hx)])
  have dm {x} (hx : x ∈ Ioc 0 h) : 0.49*x < deriv f x := by
    have e := m (left_mem_Icc.mpr hh.le) (Ioc_subset_Icc_self hx) hx.1
    simp only [Pi.sub_apply,d0,mul_zero,sub_self] at e
    exact sub_pos.mp e
  have d1 (x) (hx : x ∈ Icc 0 h) :=
    (df x hx).hasDerivAt.sub ((hasDerivAt_pow 2 x).const_mul 0.245)
  have m1 : StrictMonoOn (f - (fun x => 0.245*x^2)) (Icc 0 h) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (d1 x hx).continuousAt.continuousWithinAt) (by
        intro x hx; rw [(d1 x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        rw [show 2-1=(1:ℕ) by decide, Nat.cast_ofNat, pow_one]
        darith [dm (Ioo_subset_Ioc_self hx)])
  exact ⟨(mul_pos (by norm_num) hh).trans (dm ⟨hh,le_rfl⟩),
    fun x hx => m1 (Ico_subset_Icc_self hx) (right_mem_Icc.mpr hh.le) hx.2⟩

structure Split (S : Stage) (R : Rechart) : Prop where
  valid : ∃ n, S.Valid n
  base : Base (R.fabric S.g)
  fix : R.r 0.17 = 0.17
  bounds : radius S R ∈ Ioo 0.16 0.17
  zero : S.qE S.h = 0
  post : ∀ y ∈ Ico 0 S.h, S.qE y < 0
  rate : 0 < deriv S.qE S.h

section

variable (H : S.Valid n)
include H

private lemma qE_pos {y} (hy : S.h < y) (h : y < S.Y - S.c) : 0 < S.qE y := by
  rw [H.qE_eq (by darith [hy,H.h_nonneg,H.b_pos]) h]
  exact H.double.qE_pos _ hy h

lemma split {μ C : ℝ}
    (hm : S.m = -μ^2) (hC : 1000 ≤ C) (hs : μ*C / (35*S.b) ∈ Ioo 0 1)
    (hb : Base ((Rechart.neck (μ*C / (35*S.b))).fabric S.g)) :
    let R := Rechart.neck (μ*C / (35*S.b))
    Split S R ∧ S.h = C*μ * (0.17 - radius S R) := by
  intro R
  have cp : 0 < C := by rarith [hC]
  have bp := mul_pos (show (0:ℝ) < 35 by norm_num) H.b_pos
  have hp := (mul_pos_iff_of_pos_right cp).mp ((div_pos_iff_of_pos_right bp).mp hs.1)
  obtain ⟨hh, hz⟩ := H.double.h_split (by rw [hm]; exact neg_lt_zero.mpr (sq_pos_of_pos hp))
  have hi : S.h < S.Y - S.c := by darith [H.length_large,H.h_lt,H.b_lt]
  have eq (x) (hx : x ∈ Icc 0 S.h) : S.qE =ᶠ[𝓝 x] S.shot.E.q := by
    filter_upwards [Ioo_mem_nhds
      (show -1.5*S.b < x by darith [hx.1,H.b_pos]) (hx.2.trans_lt hi)]
      with y hy using H.qE_eq hy.1 hy.2
  have zh := (eq _ (right_mem_Icc.mpr hh.le)).eq_of_nhds.trans hz
  have convex (x) (hx : x ∈ Icc 0 S.h) : 0.49 < deriv (deriv S.qE) x := by
    rw [(eq x hx).deriv.deriv_eq]
    exact (H.double.convex x (by rw [abs_of_nonneg hx.1]; darith [hx.2,H.h_lt,H.b_pos])).1
  obtain ⟨rate, c⟩ := chord hh (fun _ hx =>
    (H.qE_cd (hx.2.trans_lt hi)).differentiableAt (two_more n)) H.dqE_zero convex
  have post (x) (hx : x ∈ Ico 0 S.h) : S.qE x < 0 := by
    darith [c x hx, zh, mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hx.1 hh.le)]
  have small : S.h < 3 * μ := by
    have l := c 0 ⟨le_rfl, hh⟩
    rw [H.qE_zero,hm,zh] at l
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    darith [l,sq_nonneg μ]
  have p := mul_pos cp hp
  have bd : 0.17-S.h/(C*μ) ∈ Ioo 0.16 0.17 := by
    rw [mem_Ioo, lt_sub_comm, div_lt_iff₀ p, sub_lt_self_iff]
    exact ⟨by darith [small,mul_le_mul_of_nonneg_right hC hp.le,hp], div_pos hh p⟩
  have e : radius S R = 0.17-S.h/(C*μ) := by
    apply R.strictMono_r.injective
    change R.r (R.symm.r (S.e.radius S.h)) = (Rechart.neck _).r _
    rw [R.r_symm_r, Rechart.neck_r hs ⟨by darith [bd.1],by darith [bd.2]⟩,
      H.radius_neck (by rw [abs_of_pos hh]; darith [H.h_lt,H.b_pos])]
    darith [congrArg (· * ((35*S.b)⁻¹)) (div_mul_cancel₀ S.h p.ne')]
  have fix : R.r 0.17 = 0.17 := by
    unfold R
    rw [Rechart.neck_r hs (by constructor <;> norm_num),sub_self,mul_zero,add_zero]
  exact ⟨⟨⟨_,H⟩,hb,fix,e.symm ▸ bd,zh,post,rate⟩,
    by rw [e,sub_sub_cancel, mul_div_cancel₀ _ p.ne']⟩

end

namespace Split

variable {R : Rechart} (s : Split S R)

private abbrev I := Ioo (0.112:ℝ) 0.3
private abbrev p (S : Stage) (R) := (west S).neck R
private abbrev g (S : Stage) (R : Rechart) := ge (R.fabric S.g)

private lemma move {r} (hr : r ∈ I) : R.r r ∈ I :=
  ⟨(R.r_left (by norm_num)).symm.trans_lt (R.strictMono_r hr.1),
    (R.strictMono_r hr.2).trans_eq (R.r_right (by norm_num))⟩

private lemma band : Icc rim stop ⊆ I :=
  fun _ h => ⟨lt_of_lt_of_le (by norm_num [rim]) h.1,
    lt_of_le_of_lt h.2 (by norm_num [stop])⟩

include s

private lemma cd : ContDiffOn ℝ 2 (R.fabric S.g) X := by
  obtain ⟨n,H⟩ := s.valid
  intro z hz
  exact (R.cd_fabric (by decide) hz ((H.g_cd (R.map_ne_zero hz)).of_le
    (by exact_mod_cast (Nat.le_trans (by decide : 2 ≤ 3) H.order)))).contDiffWithinAt

private lemma setup : Setup (g S R) rim stop :=
  s.base.setup_e s.cd (by constructor <;> norm_num [rim]) (by constructor <;> norm_num [stop])

private lemma chamber : (p S R).Chamber (g S R) I where
  zone := isOpen_Ioo
  steady := by
    obtain ⟨n,H⟩ := s.valid
    have f := R.isCSS (g := S.g) (fun _ ha => funext (H.css ha))
    exact css_back (fun ha => congrFun (f _ ha)) _
  regular hz := s.base.regular_e s.cd hz.1.le
  fits hx hn := by
    obtain ⟨n,H⟩ := s.valid
    apply Polar.Fits.neck
    exact (chamber_e H).fits (by rw [R.rad_space]; exact move hx) (R.space_eq_zero.not.mpr hn)

private lemma range : radius S R ∈ Ioo rim stop :=
  ⟨lt_trans (by norm_num [rim]) s.bounds.1,
    s.bounds.2.trans (by norm_num [stop])⟩

private lemma turn : (p S R).height (radius S R) = S.h := by
  obtain ⟨n,H⟩ := s.valid
  change S.e.height (R.r (R.symm.r (S.e.radius _))) = _
  rw [R.r_symm_r, H.sound_e.height_radius]

private lemma height {r} (hr : r ∈ I) :
    deriv (p S R).height r < 0 ∧ 0 < deriv (p S R).lag ((p S R).height r) := by
  obtain ⟨n,H⟩ := s.valid
  have m := move (R := R) hr
  have e := H.sound_e.radius_height ((show (0:ℝ)<0.112 by norm_num).trans m.1)
  have hi := (show (0.111:ℝ) ≤ 0.112 by norm_num).trans (m.1.le.trans e.ge)
  refine ⟨?_, (H.lagE_deriv hi).1⟩
  have hy := H.tv_e hi
  have dh := (H.ok_e hy).height.differentiableAt_one
  have hd := (H.ok_e hy).deriv_mul
  rw [e] at hd dh
  have neg : deriv S.e.height (R.r r) < 0 := lt_of_not_ge fun hn => by
    rarith [mul_nonpos_of_nonneg_of_nonpos hn (H.dradius_e_neg hy).le,hd]
  exact (dh.hasDerivAt.comp r (R.hasDerivAt_r _)).deriv.trans_lt
    (mul_neg_of_neg_of_pos neg (R.deriv_r_pos _))

private lemma wheel :
    (p S R).Wheel (g S R) I (radius S R) 1 (-deriv S.qE S.h) where
  toChamber := s.chamber
  here := band (Ioo_subset_Icc_self s.range)
  pos := rim_pos.trans s.range.1
  zero := by rw [s.turn]; exact s.zero
  k := by rw [s.turn]; exact neg_one_mul _
  unit := abs_one
  side := mul_pos zero_lt_one (mul_pos_of_neg_of_neg
    (show (-1:ℝ) < 0 by norm_num) (s.height (band (Ioo_subset_Icc_self s.range))).1)

private lemma pre {x} (lo : rim ≤ rad (sp x)) (hi : rad (sp x) < radius S R) :
    RadialAt (g S R) x := by
  apply (R.radialAt _ _).mpr
  obtain ⟨n,H⟩ := s.valid
  have hlo : 0.111 ≤ rad (sp (R.onE x)) := by
    rw [R.sp_onE, R.rad_space]
    exact (show (0.111:ℝ) ≤ 0.112 by norm_num).trans
      (move (band ⟨lo,(hi.trans s.range.2).le⟩)).1.le
  have hp := (show (0:ℝ) < 0.111 by norm_num).trans_le hlo
  apply (radialAt_iff hp).mpr
  have e := H.sound_e.radius_y (rad_pos_iff.mp hp)
  have hy : S.h < S.e.y (R.onE x) := by
    rw [← H.radius_e_anti.lt_iff_gt, e, R.sp_onE, R.rad_space]
    exact (R.strictMono_r hi).trans_eq (R.r_symm_r _)
  intro v hv hn
  have pos := H.temporal_e hlo
    (qE_pos H hy (H.tv_e (hlo.trans e.ge))) v hv hn
  rwa [← tx_sp v, dot_tx, zero_mul, zero_add] at pos

variable [PathTheory]

private lemma finite :
    (sphere (radius S R) 1).FinitePast (g S R) rim stop := by
  intro y hy
  have eq : rad (sp y) < radius S R := sub_neg.mp hy
  obtain ⟨r,lo,hi⟩ := exists_between (max_lt s.range.1 eq)
  obtain ⟨rl,ry⟩ := max_lt_iff.mp lo
  have sub : shell rim r ⊆ shell rim stop :=
    fun _ hz => ⟨hz.1,hz.2.trans (hi.trans s.range.2).le⟩
  have sweep : Sweep (g S R) rim r :=
    ⟨s.chamber.steady, rim_pos, rl, fun _ hz => s.setup.regular _ (sub hz),
      fun _ hz => s.pre hz.1 (hz.2.trans_lt hi)⟩
  have cross := crossing (rim_pos.trans rl) s.setup.regular
    (fun _ hz e => s.pre hz.1 (e.trans_lt hi))
  obtain ⟨D,_,b⟩ := sweep.duration
  refine ⟨y 0 - D, fun x hc => sub_le_iff_le_add.mpr (b (hc.restrict ?_))⟩
  intro z _ h
  refine ⟨h.left_mem.1, ?_⟩
  by_contra! hg
  exact hg.not_ge ((cross.eq h (sub_nonneg.mpr hg.le) (sub_nonpos.mpr ry.le)).symm ▸ ry.le)

omit [PathTheory] in
private lemma vertical {x : V 3} (hx : rad x ∈ Ioc (radius S R) 0.17) :
    (ofSlice (g S R)).time (tx 0 x) (tx 1 0) := by
  have hl := s.range.1.trans hx.1
  have h := band ⟨hl.le, hx.2.trans (by norm_num [stop])⟩
  have hp := rim_pos.trans hl
  refine (s.chamber.fits h (rad_pos_iff.mp hp)).vertical (s.post (S.e.height (R.r (rad x))) ?_)
  obtain ⟨_,H⟩ := s.valid
  have e := H.sound_e.radius_height (R.r_pos.mpr hp)
  constructor
  · rw [← H.radius_e_anti.le_iff_ge, H.radius_zero, e]
    exact (R.strictMono_r.monotone hx.2).trans s.fix.le
  · rw [← H.radius_e_anti.lt_iff_gt,e]
    exact (R.r_symm_r _).symm.trans_lt (R.strictMono_r hx.1)

omit [PathTheory] in
private lemma outward (θ : V 3) (hθ : rad θ = 1) (r : ℝ) (hr : r ∈ Icc rim stop) :
    ∃ u, (ofSlice (g S R)).time (tx 0 (r • θ)) (tx u θ) := by
  have hp := rim_pos.trans_le hr.1
  have e : rad (r • θ) = r := by rw [rad_smul,hθ,mul_one,abs_of_pos hp]
  obtain ⟨hd,hl⟩ := s.height (band hr)
  exact Polar.Fits.outward hp hθ
    (s.chamber.fits (by rw [e]; exact band hr) (rad_pos_iff.mp (by rwa [e])))
    (mul_pos_of_neg_of_neg (show (-1:ℝ) < 0 by norm_num) hd) hl

lemma dawn [CSSAPI] [EdgeFacts] [ClearanceAPI] : Dawn S R := by
  have edge' : (sphere (radius S R) 1).Edge (g S R) rim stop :=
    ⟨s.wheel.css.valid,
      ⟨fun _ _ => s.range, fun _ _ => by rw [sphere_facing]; exact zero_lt_one⟩, s.finite⟩
  have e := edge'.eq_edge
  refine ⟨s.bounds, e.symm, ?_, ?_⟩
  · intro j
    change StrictEdge (g S R) _ _ _
    exact ⟨⟨e ▸ edge', e ▸ sphere_reg _ _ _⟩,
      e ▸ (s.wheel.round abs_one (by rarith [s.rate])).2 _⟩
  intro x hx
  suffices Clearance (g S R) (sphere (radius S R) 1).gap x by rwa [e] at this
  have hr : rad x ∈ Ioc (radius S R) stop :=
    ⟨s.bounds.2.trans_eq hx.symm, hx.le.trans (by norm_num [stop])⟩
  have lo := s.range.1.le.trans hr.1.le
  refine Clearance.of_edge s.setup edge' (s.wheel.periodic zero_lt_one)
    ⟨⟨lo,hr.2⟩, ?_⟩ ?_
  · intro t
    change (Cone.ofSlice (g S R _)).time _
    rw [fixed_time s.chamber.steady]
    exact s.vertical ⟨hr.1,hx.le⟩
  exact fun _ hq hg => band_arrival s.chamber.steady s.setup s.range.1.le hr
    (fun _ hz => s.vertical ⟨hz.1,hz.2.trans hx.le⟩)
    (fun _ hθ _ hz => s.outward _ hθ _ ⟨lo.trans hz.1,hz.2⟩)
    ⟨sub_pos.mp hg,hq.2⟩

end Split

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact
