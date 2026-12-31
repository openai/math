module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGFacePhysics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryFGTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Geodesic defining gauge, local and compact

* `Shoot`: Eikonal Hamilton flow with depth parametrization.
* `Collar.Frame`: local collars from fixed chart.
* `Collar.Drift`: uniqueness by transport.
* Compact-strip collars with smooth upgrade (ADn2).

Provider of ShootAPI; for FGAPI see also `Expansion`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Shoot
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology _root_.Matrix
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {g : Shoot} {k r : ℕ∞ω} {z : ℝ} {q : cyl}

theorem good (g : Shoot) : g.problem.Good := odeC_good _

namespace Regular

variable {y : V 4} (h : g.Regular k y)
include h

lemma of_le (le : r ≤ k) : g.Regular r y :=
  ⟨h.metric.of_le le, h.cd.of_le le, h.cd_s.of_le le⟩

lemma eventually (hk : k ≠ ∞) : ∀ᶠ t in 𝓝 y, g.Regular k t := by
  filter_upwards [h.metric.eventually hk, h.cd.eventually hk, h.cd_s.eventually hk]
    with _ a b c using ⟨a, b, c⟩

lemma cd_grad (le : r + 1 ≤ k) : ContDiffAt ℝ r g.grad y :=
  contDiffAt_pi.2 fun i => h.cd.pd i le

lemma cd_H (le : r + 1 ≤ k) (p : V 4) :
    ContDiffAt ℝ r (Function.uncurry g.H) (y, p) := by
  have lo : r ≤ k := le_self_add.trans le
  have xf : ContDiffAt ℝ r Prod.fst (y, p) := contDiffAt_fst
  have inv := (h.metric.inv_contDiffAt.of_le lo).comp _ xf
  have ps : ContDiffAt ℝ r Prod.snd (y, p) := contDiffAt_snd
  have v := inv.matrix_mulVec ps
  have d := ((h.cd_grad le).comp _ xf).dotProduct v
  have o := (h.cd.of_le lo).comp _ xf
  have e := (o.mul (ps.dotProduct v)).div_const 2
  have a := (((h.cd_s.of_le lo).comp _ xf).add d).add e
  exact a

lemma cd_field (le : r + 2 ≤ k) (p : V 4) (w : ℝ) :
    ContDiffAt ℝ r g.field (y, p, w) := by
  let s := (y, p, w)
  have H := h.cd_H (r := r+1) (by rw [add_assoc]; exact le) p
  have Hx : ContDiffAt ℝ (r+1) (Function.uncurry fun b : State => fun u =>
      g.H u b.2.1) (s, y) :=
    H.comp (f := fun b : State × V 4 => (b.2, b.1.2.1)) (s, y) (contDiffAt_snd.prodMk contDiffAt_fst.snd.fst)
  have Hp : ContDiffAt ℝ (r+1) (Function.uncurry fun b : State =>
      g.H b.1) (s, p) :=
    H.comp (f := fun b : State × V 4 => (b.1.1, b.2)) (s, p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have cv : ContDiffAt ℝ r (fun b : State =>
      (fun i => pd i (g.H b.1) b.2.1)) s :=
    contDiffAt_pi.2 fun _ =>
      (Hp.fderiv contDiffAt_snd.fst le_rfl).clm_apply contDiffAt_const
  have cx : ContDiffAt ℝ r (fun b : State =>
      (fun i => pd i (fun u => g.H u b.2.1) b.1)) s :=
    contDiffAt_pi.2 fun _ =>
      (Hx.fderiv contDiffAt_fst le_rfl).clm_apply contDiffAt_const
  exact contDiffAt_snd.snd.neg.exp.smul
    (cv.prodMk (cx.neg.prodMk (contDiffAt_snd.fst.dotProduct cv)))

end Regular

private lemma shift (J : Mat 4 3) (M B : Mat 3 3) (u : Mat 1 3) (hb : B.det ≠ 0) :
    (J * B) *ᵥ ((pull M B)⁻¹ *ᵥ (u * B) 0) = J *ᵥ (M⁻¹ *ᵥ u 0) := by
  have row : (u * B) 0 = Bᵀ *ᵥ u 0 := by funext j; exact dotProduct_comm _ _
  have ht : IsUnit Bᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hb
  rw [row, pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ ht, Matrix.mul_one]
  rw [← Matrix.mul_assoc B, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb), Matrix.one_mul]

lemma jac_row {m : ℕ} (f : V m → ℝ) (y : V m) (i : Fin m) :
    jac (flat m) line f y 0 i = pd i f y := by
  simpa [mderiv_flat] using! jac_mulVec_line (M := flat m) (p := f) (x := y)
    (Pi.single i 1) 0

lemma cd_initial
    (hf : CdAt cyl (flat 4) (r+1) g.f q) (hu : CdAt cyl line (r+1) g.u q)
    (hr : g.Regular (r+1) (g.f q)) (hd : (g.induced q).det ≠ 0) :
    CmAt cyl r g.initial q ∧ ∀ᶠ q' in 𝓝 q, (g.induced q').det ≠ 0 := by
  let e := cyl.chart q
  have hq : q ∈ e.source := cyl.mem _
  let F := g.f ∘ e.symm
  let U := g.u ∘ e.symm
  let J := jac (flat 3) (flat 4) F
  let M := fun x => pull (g.h (F x)) (J x)
  let v := fun x => J x *ᵥ ((M x)⁻¹ *ᵥ jac (flat 3) line U x 0)
  let I := fun x => (F x,
    g.h (F x) *ᵥ v x - g.s (F x) • g.grad (F x), U x)
  have low : 1 ≤ r+1 := le_add_self
  have near : ∀ᶠ q' in 𝓝 q, g.initial q' = I (e q') ∧
      ((g.induced q').det ≠ 0 ↔ (M (e q')).det ≠ 0) := by
    filter_upwards [(hf.of_le low).eventually reg_cyl reg_flat (by decide),
      (hu.of_le low).eventually reg_cyl reg_line (by decide),
      e.open_source.mem_nhds hq] with y fy uy ey
    let B := jac (flat 3) cyl e.symm (e y)
    have ce := (reg_cyl (k := 1)).isChart q
    have hb : B.det ≠ 0 := det_ne_zero_of_left_inverse (ce.jac_right_inv ey)
    have je : J (e y) = jac cyl (flat 4) g.f y * B := by
      unfold J F
      rw [jac_comp _ (by rwa [e.left_inv ey]) (ce.symm_cdAt (e.map_source ey)),
        e.left_inv ey]
    have me : M (e y) = pull (g.induced y) B := by
      unfold M; rw [je, pull_mul]
      simp only [F, Function.comp_apply, e.left_inv ey]
      rfl
    have ue : jac (flat 3) line U (e y) = jac cyl line g.u y * B := by
      unfold U
      rw [jac_comp _ (by rwa [e.left_inv ey]) (ce.symm_cdAt (e.map_source ey)),
        e.left_inv ey]
    refine ⟨?_, by rw [me, det_pull, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hb)]⟩
    unfold I v
    rw [je, me, ue, shift _ _ _ _ hb]
    simp only [initial, F, U, Function.comp_apply, e.left_inv ey]
  have hm := near.self_of_nhds.2.mp hd
  have ce : IsChart cyl (r+1) e := reg_cyl.isChart q
  have Fc : ContDiffAt ℝ (r+1) F (e q) := (cdAt_iff_contDiffAt (flat 3) (flat 4)).1
    (CdAt.comp _ (by rwa [e.left_inv hq]) (ce.symm_cdAt (e.map_source hq)))
  have Uc : ContDiffAt ℝ (r+1) U (e q) := (cdAt_iff_contDiffAt (flat 3) line).1
    (CdAt.comp _ (by rwa [e.left_inv hq]) (ce.symm_cdAt (e.map_source hq)))
  have Jc : ContDiffAt ℝ r J (e q) := by
    simpa [J, jacmat_eq_jac] using Fc.jacmat (r := r) le_rfl
  have gu : ContDiffAt ℝ r (fun x => jac (flat 3) line U x 0) (e q) :=
    contDiffAt_pi.2 fun i => by simp only [jac_row]; exact Uc.pd i le_rfl
  have rr : g.Regular (r+1) (F (e q)) := by simpa [F, e.left_inv hq] using hr
  have lo : r ≤ r+1 := le_self_add
  have mc := ((rr.metric.contDiffAt).comp _ Fc).of_le lo
  have Mc : ContDiffAt ℝ r M (e q) :=
    (Jc.matrix_transpose.matrix_mul mc).matrix_mul Jc
  have vc : ContDiffAt ℝ r v (e q) :=
    Jc.matrix_mulVec ((Mc.matrix_inv hm).matrix_mulVec gu)
  have Ic : CmAt (flat 3) r I (e q) :=
    (cmAt_iff_contDiffAt (flat 3)).2 ((Fc.of_le lo).prodMk
      (((mc.matrix_mulVec vc).sub (((rr.cd_s.comp _ Fc).of_le lo).smul
        ((rr.cd_grad le_rfl).comp _ (Fc.of_le lo)))).prodMk (Uc.of_le lo)))
  constructor
  · exact (Ic.comp q ((ce.cdAt hq).of_le lo)).congr_of_eventuallyEq
      (near.mono fun _ h => h.1)
  · filter_upwards [near, (e.continuousAt hq).eventually
      (Mc.matrix_det.continuousAt.eventually_ne hm)] with _ a b using a.2.mpr b

lemma path_zero (g : Shoot) (q) : g.path (0, q) = g.initial q := g.problem.flow_self ..

lemma x_zero (g : Shoot) (q) : g.x (0, q) = g.f q := by rw [x, path_zero]; rfl

lemma ode_good' (g : Shoot) :
    let v := fun p : ℝ × State => g.field p.2
    (ode {p | ContDiffAt ℝ 1 v p} v).Good := g.good

lemma cd_path
    (lo : 1 ≤ r) (hi : r ≠ ω)
    (hf : CdAt cyl (flat 4) (r+1) g.f q) (hu : CdAt cyl line (r+1) g.u q)
    (hd : (g.induced q).det ≠ 0)
    (hl : g.problem.Lives 0 (g.initial q) z)
    (hr : ∀ t ∈ uIcc 0 z, g.Regular (r+2) (g.x (t, q))) :
    CmAt FGStrip r g.path (z, q) := by
  have hr0 := hr 0 left_mem_uIcc
  rw [x_zero] at hr0
  have ci := (cd_initial hf hu (hr0.of_le (by gcongr; decide)) hd).1
  have v : CmAt FGStrip r (fun p => ((0 : ℝ), g.initial p.2, p.1)) (z, q) :=
    cmAt_const.prodMk ((ci.comp (z, q) (cdAt_snd (reg_cyl _))).prodMk
      (cdAt_fst (reg_line _)).cmAt)
  refine v.postcomp (g.ode_good'.contDiffAt_flowMap (x := g.initial q) hl lo hi ?_)
  intro t ht
  have cd : ContDiffAt ℝ r g.field (g.path (t, q)) :=
    (hr t ht).cd_field le_rfl (g.path (t, q)).2.1 _
  exact cd.comp (f := Prod.snd) (t, g.path (t, q)) contDiffAt_snd

structure Course (g : Shoot) (P : V 4 → Prop) (z : ℝ) (q : cyl) : Prop where
  cf : CdAt cyl (flat 4) 6 g.f q
  cu : CdAt cyl line 6 g.u q
  face : g.Ω ∘ g.f =ᶠ[𝓝 q] 0
  det : (g.induced q).det ≠ 0
  lives : g.problem.Lives 0 (g.initial q) z
  regular : ∀ t ∈ uIcc 0 z, g.Regular 6 (g.x (t, q))
  along : ∀ t ∈ uIcc 0 z, ∀ᶠ y in 𝓝 (g.x (t, q)), P y

namespace Course
variable {P : V 4 → Prop} (h : g.Course P z q)
include h

lemma reg_zero : g.Regular 6 (g.f q) := x_zero g q ▸ h.regular 0 left_mem_uIcc

lemma eventually : ∀ᶠ p in 𝓝 ((z, q) : FGStrip), g.Course P p.1 p.2 := by
  obtain ⟨ci, de⟩ := cd_initial (r := 5) h.cf h.cu h.reg_zero h.det
  have tn : Tendsto (fun p : FGStrip => ((0 : ℝ), g.initial p.2, p.1)) (𝓝 (z, q))
      (𝓝 (0, g.initial q, z)) :=
    tendsto_const_nhds.prodMk_nhds
      ((ci.continuousAt.tendsto.comp (continuousAt_snd (p := (z, q)))).prodMk_nhds (continuousAt_fst (p := (z, q))))
  have snd : Tendsto Prod.snd (𝓝 ((z, q) : FGStrip)) (𝓝 q) := continuousAt_snd
  let S : Set (ℝ × State) := {p | g.Regular 6 p.2.1 ∧ ∀ᶠ y in 𝓝 p.2.1, P y}
  have tube : ∀ t ∈ uIcc 0 z, S ∈ 𝓝 (t, g.path (t, q)) := fun t ht =>
    (continuousAt_snd (p := (t, g.path (t, q)))).fst.tendsto.eventually
      (((h.regular t ht).eventually (by decide)).and (h.along t ht).eventually_nhds)
  filter_upwards [snd.eventually (h.cf.eventually reg_cyl reg_flat (by decide)),
    snd.eventually (h.cu.eventually reg_cyl reg_line (by decide)),
    snd.eventually h.face.eventually_nhds, snd.eventually de,
    tn (g.good.isOpen_flowSet.mem_nhds (show (_, _, _) ∈ g.problem.flowSet from h.lives)),
    tn.eventually (g.good.eventually_segment h.lives tube)]
    with p f u face det lives seg
  exact ⟨f, u, face, det, lives, fun t ht => (seg t ht).1, fun t ht => (seg t ht).2⟩

lemma reg : g.Regular 6 (g.x (z, q)) := h.regular _ right_mem_uIcc

lemma cd : CmAt FGStrip 4 g.path (z, q) :=
  cd_path (by decide) (by decide) (h.cf.of_le (by decide)) (h.cu.of_le (by decide))
    h.det h.lives h.regular

lemma deriv_path :
    HasDerivAt (fun t => g.path (t, q)) (g.field (g.path (z, q))) z :=
  g.ode_good'.hasDerivAt (x := g.initial q) h.lives

lemma segment {t} (ht : t ∈ uIcc 0 z) : g.Course P t q :=
  { h with
    lives := g.good.uIcc_life h.lives ht
    regular := fun _ hs => h.regular _ (uIcc_subset_uIcc_left ht hs)
    along := fun _ hs => h.along _ (uIcc_subset_uIcc_left ht hs) }

end Course

variable {s : ℝ → State} {t : ℝ} {v : State} in
lemma deriv_x (h : HasDerivAt s v t) : HasDerivAt (fun y => (s y).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := s t)).comp_hasDerivAt (f := s) t h

variable {s : ℝ → State} {t : ℝ} {v : State} in
lemma deriv_p (h : HasDerivAt s v t) : HasDerivAt (fun y => (s y).2.1) v.2.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := (s t).2)).comp_hasDerivAt (f := Prod.snd ∘ s) t
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := s t)).comp_hasDerivAt (f := s) t h)

variable {s : ℝ → State} {t : ℝ} {v : State} in
lemma deriv_w (h : HasDerivAt s v t) : HasDerivAt (fun y => (s y).2.2) v.2.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := (s t).2)).comp_hasDerivAt (f := Prod.snd ∘ s) t
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := s t)).comp_hasDerivAt (f := s) t h)

lemma deriv_dot {f g : ℝ → V 4} {f' g' : V 4} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => f x ⬝ᵥ g x) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).mul (hasDerivAt_pi.1 hg i)

def rx (g : Shoot) (r : State) : V 4 := fun i => pd i (fun y => g.H y r.2.1) r.1
def rp (g : Shoot) (r : State) : V 4 := fun i => pd i (g.H r.1) r.2.1
def energy (g : Shoot) (r : State) : ℝ := g.H r.1 r.2.1

namespace Regular

lemma fd_split {F : V 4 × V 4 → ℝ} {x p} (h : DifferentiableAt ℝ F (x, p)) (v w) :
    fderiv ℝ F (x, p) (v, w) = fderiv ℝ (fun x => F (x, p)) x v +
      fderiv ℝ (fun p => F (x, p)) p w := by
  have X := (h.hasFDerivAt.comp x (f := fun x => (x, p))
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))).fderiv
  have P := (h.hasFDerivAt.comp p (f := fun p => (x, p))
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv
  simp only [Function.comp_def] at X P
  rw [X, P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  simp

lemma energy_d {s : ℝ → State} {v : State} {t : ℝ} (h : g.Regular 6 (s t).1)
    (hs : HasDerivAt s v t) :
    HasDerivAt (g.energy ∘ s)
      (v.1 ⬝ᵥ g.rx (s t) + v.2.1 ⬝ᵥ g.rp (s t)) t := by
  have dh := (h.cd_H (r := 1) (by decide) (s t).2.1).differentiableAt (by decide)
  have hd := dh.hasFDerivAt.comp_hasDerivAt t
    (f := fun t => ((s t).1, (s t).2.1)) ((deriv_x hs).prodMk (deriv_p hs))
  rw [fd_split dh, fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd] at hd
  exact hd

lemma rp_eq {x p w} (h : g.Regular 6 x) :
    g.rp (x, p, w) = (g.h x)⁻¹ *ᵥ (g.grad x + g.Ω x • p) := by
  funext i
  let e : V 4 := Pi.single i 1
  let m := (g.h x)⁻¹
  let q := fun t : ℝ => p + t • e
  have q0 : q 0 = p := by simp [q]
  have dq : HasDerivAt q e 0 := by
    simpa [q] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p)
  let curve : ℝ → State := fun t => (x, q t, w)
  have d : HasDerivAt curve (0, e, 0) 0 :=
    (hasDerivAt_const ..).prodMk (dq.prodMk (hasDerivAt_const ..))
  have en := Regular.energy_d (s := curve) h d
  have mm : IsSymm m := h.metric.isSymm.inv
  have dm : HasDerivAt (fun t => m *ᵥ q t) (m *ᵥ e) 0 :=
    ((matCL _ _ m).hasFDerivAt).comp_hasDerivAt (f := q) _ dq
  have dn := ((deriv_dot (hasDerivAt_const 0 (g.grad x)) dm).const_add (g.s x)).add
    (((deriv_dot dq dm).const_mul (g.Ω x)).div_const 2)
  have eq := en.unique dn
  change 0 ⬝ᵥ _ + Pi.single i 1 ⬝ᵥ g.rp (x, q 0, w) =
    0 ⬝ᵥ _ + bil m (g.grad x) e +
      g.Ω x * (bil m e (q 0) + bil m (q 0) e) / 2 at eq
  rw [q0, zero_dotProduct, zero_dotProduct, zero_add, zero_add, single_dotProduct,
    one_mul, bil_comm mm _ e, bil_comm mm p e] at eq
  rw [eq, ← bil_single_left, bil_add_right, bil_smul_right]
  unfold e m
  ring

lemma omega_d {x : ℝ → V 4} {x' t} (h : g.Regular 6 (x t)) (hx : HasDerivAt x x' t) :
    HasDerivAt (g.Ω ∘ x) (x' ⬝ᵥ g.grad (x t)) t := by
  have d := (h.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hx
  rw [fderiv_apply_eq_sum_pd] at d
  exact d

end Regular

namespace Course
variable {P : V 4 → Prop} (h : g.Course P z q)
include h

lemma tangent (v : V 3) : (jac cyl (flat 4) g.f q *ᵥ v) ⬝ᵥ g.grad (g.f q) = 0 := by
  obtain ⟨c, rfl, hc⟩ := exists_hasVelAt 0 q v
  have d := h.reg_zero.omega_d (x := g.f ∘ c)
    (hasVelAt_flat_iff.1 ((h.cf.hasJacAt (by decide)).comp_hasVelAt 0 hc))
  exact d.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
    (h.face.comp_tendsto hc.continuousAt))

lemma initial_contact (v : V 3) :
    (jac cyl (flat 4) g.f q *ᵥ v) ⬝ᵥ (g.initial q).2.1 =
    (jac cyl line g.u q *ᵥ v) 0 := by
  unfold initial
  dsimp
  rw [dotProduct_sub, dotProduct_smul, h.tangent, smul_zero, sub_zero]
  change bil _ _ _ = _
  rw [← bil_pull]
  change v ⬝ᵥ ((g.induced q) *ᵥ _) = _
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det), one_mulVec]
  exact dotProduct_comm _ _

lemma initial_h (hv : g.Valid (g.f q)) : g.energy (g.initial q) = 0 := by
  have hz : g.Ω (g.f q) = 0 := h.face.self_of_nhds
  unfold energy H initial
  dsimp
  rw [hz, zero_mul, zero_div, add_zero, bil_sub_right, bil_smul_right, hv, hz]
  unfold bil
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.reg_zero.metric.det_ne),
    one_mulVec, dotProduct_comm, h.tangent]
  ring

end Course

lemma field_eq (g : Shoot) (r : State) :
    g.field r =
      (Real.exp (-r.2.2) • g.rp r, -(Real.exp (-r.2.2) • g.rx r),
        Real.exp (-r.2.2) * (r.2.1 ⬝ᵥ g.rp r)) := by rw [← smul_neg]; rfl

lemma field_contact (g : Shoot) (r : State) :
    (g.field r).2.2 = r.2.1 ⬝ᵥ (g.field r).1 := by rw [field_eq]; dsimp; rw [dotProduct_smul]; rfl

private lemma const_on {f : ℝ → ℝ} (h : ∀ t ∈ uIcc 0 z, HasDerivAt f 0 t) :
    f z = f 0 := by
  simpa [sub_eq_zero] using
    (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun t ht => (h t ht).differentiableAt)
      (fun t ht => by rw [(h t ht).deriv, norm_zero])
      left_mem_uIcc right_mem_uIcc

private lemma pace {f : ℝ → ℝ} (hz : f 0 = 0)
    (hc : ∀ t ∈ uIcc 0 z, ContinuousAt f t)
    (hd : ∀ t ∈ uIcc 0 z, (z < 0 ∨ 0 ≤ f t) → HasDerivAt f 1 t) :
    f z = z := by
  have step (t) (ht : t ∈ uIcc 0 z) (h : ∀ s ∈ uIcc 0 t, z < 0 ∨ 0 ≤ f s) :
      f t = t := by
    have eq := const_on (f := fun s => f s - s) (z := t)
      (fun s hs => by simpa using!
        (hd s (uIcc_subset_uIcc_left ht hs) (h s hs)).sub (hasDerivAt_id' s))
    simpa [hz, sub_eq_zero] using eq
  refine step z right_mem_uIcc ?_
  rcases lt_or_ge z 0 with hn|hn
  · exact fun _ _ => .inl hn
  intro t ht
  right
  refine Evolution.bootstrap isPreconnected_uIcc left_mem_uIcc (fun t => 0 ≤ f t)
    hz.ge ?_ ?_ t ht
  · intro s hs h
    have e := step s hs (fun u hu => .inr (h u hu))
    rcases ((uIcc_of_le hn ▸ hs : s ∈ Icc 0 z)).1.eq_or_lt with rfl|pos
    · have d := hasDerivAt_iff_tendsto_slope.1 (hd 0 hs (.inr hz.ge))
      have ev := eventually_nhdsWithin_iff.1 (d.eventually (le_mem_nhds zero_lt_one))
      rw [eventually_nhdsWithin_iff]
      filter_upwards [ev] with y hy hyz
      rw [uIcc_of_le hn] at hyz
      rcases hyz.1.eq_or_lt with rfl|p
      · exact hz.ge
      have sl : 0 ≤ slope f 0 y := hy p.ne'
      simpa [slope_def_field, hz, le_div_iff₀ p] using sl
    · exact ((hc s hs).continuousWithinAt.tendsto).eventually
        (le_mem_nhds (e.symm ▸ pos))
  · intro s hs h
    exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
      (hc s hs).continuousWithinAt (h.mono fun t ht => ht t right_mem_uIcc)

namespace Course
variable {P : V 4 → Prop} (h : g.Course P z q)
include h

lemma energy_eq (hv : g.Valid (g.f q)) : g.energy (g.path (z, q)) = 0 := by
  rw [const_on (f := fun t => g.energy (g.path (t, q))) (z := z) ?_, path_zero,
    h.initial_h hv]
  intro t ht
  have d := (h.segment ht).reg.energy_d (s := fun t => g.path (t, q)) (h.segment ht).deriv_path
  rw [field_eq] at d
  dsimp at d
  rw [neg_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm, add_neg_cancel] at d
  exact d

end Course

def depth (g : Shoot) (r : State) : ℝ := Real.exp r.2.2 * g.Ω r.1
def dDepth (g : Shoot) (r : State) (v : State) : ℝ :=
  Real.exp r.2.2 * (v.2.2 * g.Ω r.1 + v.1 ⬝ᵥ g.grad r.1)

namespace Regular

lemma depth_deriv {s : ℝ → State} {v : State} {t : ℝ} (h : g.Regular 6 (s t).1)
    (d : HasDerivAt s v t) :
    HasDerivAt (g.depth ∘ s) (g.dDepth (s t) v) t := by
  unfold dDepth
  rw [mul_add, ← mul_assoc]
  exact (deriv_w d).exp.mul (h.omega_d (x := fun t => (s t).1) (deriv_x d))

lemma dDepth_eq {r v : State} (h : g.Regular 6 r.1) (hc : v.2.2 = v.1 ⬝ᵥ r.2.1) :
    g.dDepth r v = Real.exp r.2.2 ^ 2 * bil (g.h r.1) (g.field r).1 v.1 := by
  obtain ⟨x, p, w⟩ := r
  rw [dDepth, hc, bil_comm h.metric.isSymm, field_eq]
  dsimp at h ⊢
  rw [bil_smul_right, h.rp_eq, bil, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.metric.det_ne), one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, Real.exp_neg]
  field_simp
  ring

lemma dDepth_field {r : State} (h : g.Regular 6 r.1) (he : g.energy r = 0)
    (hv : g.Valid r.1) : g.dDepth r (g.field r) = 1 := by
  obtain ⟨x, p, w⟩ := r
  change g.Regular 6 x at h
  change g.Valid x at hv
  rw [dDepth, field_eq, h.rp_eq]
  dsimp
  rw [smul_dotProduct, dotProduct_comm ((g.h x)⁻¹ *ᵥ _) (g.grad x), smul_eq_mul]
  let m := (g.h x)⁻¹
  let q := g.grad x
  let o := g.Ω x
  change g.s x + bil m q p + o * bil m p p / 2 = 0 at he
  change Real.exp w * (Real.exp (-w) * bil m p (q + o • p) * o +
    Real.exp (-w) * bil m q (q + o • p)) = 1
  rw [bil_add_right, bil_add_right, bil_smul_right, bil_smul_right,
    bil_comm h.metric.isSymm.inv p q, hv,
    mul_assoc _ _ o, ← mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change 1 * ((bil m q p + o * bil m p p) * o +
    (1 + 2 * o * g.s x + o * bil m q p)) = 1
  linear_combination 2*o*he

end Regular

namespace Course
variable {P : V 4 → Prop} (h : g.Course P z q)
include h

lemma valid_zero (side : ∀ y, P y → 0 ≤ g.Ω y → g.Valid y) : g.Valid (g.f q) := by
  have hp := (h.along 0 left_mem_uIcc).self_of_nhds
  rw [x_zero] at hp
  exact side _ hp h.face.self_of_nhds.ge

lemma unit
    (side : ∀ y, P y → (z < 0 ∨ 0 ≤ g.Ω y) → g.Valid y) :
    g.depth (g.path (z, q)) = z ∧ g.dDepth (g.path (z, q)) (g.field (g.path (z, q))) = 1 := by
  have eq (t) (ht : t ∈ uIcc 0 z) (hs : z < 0 ∨ 0 ≤ g.depth (g.path (t, q))) :
      g.dDepth (g.path (t, q)) (g.field (g.path (t, q))) = 1 := by
    refine (h.segment ht).reg.dDepth_field (r := g.path (t, q))
      ((h.segment ht).energy_eq (h.valid_zero (fun y hy ho => side y hy (.inr ho))))
      (side _ (h.along t ht).self_of_nhds (hs.imp_right ?_))
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp
  have d (t) (ht : t ∈ uIcc 0 z) :=
    (h.segment ht).reg.depth_deriv (s := fun t => g.path (t, q)) (h.segment ht).deriv_path
  have f : g.depth (g.path (z, q)) = z := by
    refine pace (f := fun t => g.depth (g.path (t, q))) ?_
      (fun t ht => (d t ht).continuousAt) (fun t ht hs => ?_)
    · rw [path_zero, depth, show g.Ω (g.initial q).1 = 0 from h.face.self_of_nhds, mul_zero]
    · have dd := d t ht
      erw [eq t ht hs] at dd
      exact dd
  exact ⟨f, eq z right_mem_uIcc (by rw [f]; exact lt_or_ge z 0)⟩

end Course

private lemma mixed {a b : ℝ} {s : ℝ → ℝ → State}
    (hs : ContDiffAt ℝ 2 (fun v : V 2 => s (v 0) (v 1)) ![a, b]) :
    ∃ d : State,
      HasDerivAt (fun t => deriv (s t) b) d a ∧
      HasDerivAt (fun u => deriv (fun t => s t u) a) d b := by
  let f (v : V 2) := s (v 0) (v 1)
  have dt (x y : ℝ) : HasDerivAt (fun t => ![t, y]) (Pi.single 0 1) x := by
    refine hasDerivAt_pi.2 ?_
    intro i
    fin_cases i
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const ..
  have du (x y : ℝ) : HasDerivAt (fun t => ![x, t]) (Pi.single 1 1) y := by
    refine hasDerivAt_pi.2 ?_
    intro i
    fin_cases i
    · exact hasDerivAt_const ..
    · exact hasDerivAt_id' _
  have ds (i) : DifferentiableAt ℝ (pd i f) ![a, b] :=
    (hs.pd (m := 1) i le_rfl).differentiableAt (by decide)
  have near : ∀ᶠ v in 𝓝 ![a, b], DifferentiableAt ℝ f v :=
    (hs.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  refine ⟨pd 0 (pd 1 f) ![a, b], ?_, ?_⟩
  · refine ((ds 1).hasFDerivAt.comp_hasDerivAt (f := fun t => ![t, b]) a
      (dt a b)).congr_of_eventuallyEq ?_
    filter_upwards [(dt a b).continuousAt.eventually near] with t h
    exact (h.hasFDerivAt.comp_hasDerivAt (f := fun u => ![t, u]) b (du t b)).deriv
  · rw [pd_comm (f := f) hs]
    refine ((ds 0).hasFDerivAt.comp_hasDerivAt (f := fun u => ![a, u]) b
      (du a b)).congr_of_eventuallyEq ?_
    filter_upwards [(du a b).continuousAt.eventually near] with u h
    exact (h.hasFDerivAt.comp_hasDerivAt (f := fun t => ![t, u]) a (dt a u)).deriv

def contact (i r : State) : ℝ := r.2.2 - i.2.1 ⬝ᵥ r.1

/-- The Hamilton flow Lie transports the contact condition on a fixed energy shell.
Cross differentiation in the ray label and time is supplied by `mixed`. -/
private lemma dcontact {i r : ℝ → State} {d : State} {t : ℝ}
    (it : HasDerivAt i (g.field (i t)) t) (rt : HasDerivAt r d t)
    {j : ℝ → State} (j0 : j 0 = i t) (dj : HasDerivAt j (r t) 0)
    (de : g.energy ∘ j =ᶠ[𝓝 0] 0)
    (df : HasDerivAt (g.field ∘ j) d 0)
    (hr : g.Regular 6 (i t).1) :
    HasDerivAt (fun t => contact (i t) (r t)) 0 t := by
  have en := (Regular.energy_d (by rwa [j0]) dj).unique
    ((hasDerivAt_const ..).congr_of_eventuallyEq de)
  have eq := (deriv_w df).unique
    ((deriv_dot (deriv_p dj) (deriv_x df)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => g.field_contact (j u)))
  rw [j0] at en
  simp only [Function.comp_apply, j0] at eq
  have dc := (deriv_w rt).sub (deriv_dot (deriv_p it) (deriv_x rt))
  have zero : d.2.2 - ((g.field (i t)).2.1 ⬝ᵥ (r t).1 + (i t).2.1 ⬝ᵥ d.1) = 0 := by
    rw [eq, add_sub_add_right_eq_sub, dotProduct_comm _ (r t).1, field_eq]
    dsimp
    rw [dotProduct_smul, dotProduct_neg, dotProduct_smul, sub_neg_eq_add, ← smul_add,
      add_comm, en, smul_zero]
  rw [zero] at dc
  exact dc

namespace Course

variable {P : V 4 → Prop} {c : ℝ → cyl} (h : g.Course P z (c 0))
    (hc : CdAt line cyl 2 c 0)
include h hc

lemma label :
    DifferentiableAt ℝ (fun u => g.path (z, c u)) 0 :=
  ((cmAt_iff_contDiffAt line).1 ((h.cd.of_le (by decide)).comp
    (M := line) (N := FGStrip) (k := 2) (p := fun x => (z, c x)) 0
    ((show CdAt line line 2 (fun _ => z) 0 from cdAt_const).prodMk hc))).differentiableAt (by decide)

lemma near_label : ∀ᶠ u in 𝓝 0, g.Course P z (c u) :=
  (tendsto_const_nhds.prodMk_nhds hc.continuousAt.tendsto).eventually h.eventually

lemma transported_step (side : ∀ y, P y → 0 ≤ g.Ω y → g.Valid y) :
    HasDerivAt (fun t => contact (g.path (t, c 0)) (deriv (fun u => g.path (t, c u)) 0)) 0 z := by
  have coord (i : Fin 2) : CdAt (flat 2) line 2 (fun x => x i) ![z, 0] :=
    (cdAt_iff_contDiffAt (flat 2) line).2 (by fun_prop)
  have j : CdAt (flat 2) FGStrip 2 (fun v => (v 0, c (v 1))) ![z, 0] :=
    (coord 0).prodMk (CdAt.comp _ hc (coord 1))
  obtain ⟨d, ht, hu⟩ := mixed (a := z) (b := 0) (s := fun t u => g.path (t, c u)) <|
    (cmAt_iff_contDiffAt (flat 2)).1 ((h.cd.of_le (by decide)).comp
      (M := flat 2) (N := FGStrip) (k := 2) (p := fun v : V 2 => (v 0, c (v 1))) ![z, 0] j)
  refine dcontact h.deriv_path ht (j := fun u => g.path (z, c u)) rfl
    (h.label hc).hasDerivAt ?_ (hu.congr_of_eventuallyEq ?_) h.reg
  · filter_upwards [h.near_label hc] with u hu
    exact hu.energy_eq (hu.valid_zero side)
  · filter_upwards [h.near_label hc] with u hu
    exact hu.deriv_path.deriv.symm

lemma transported (side : ∀ y, P y → 0 ≤ g.Ω y → g.Valid y) :
    contact (g.path (z, c 0)) (deriv (fun u => g.path (z, c u)) 0) = 0 := by
  refine (const_on (fun t ht => (h.segment ht).transported_step hc side)).trans ?_
  have d := ((h.segment left_mem_uIcc).label hc).hasDerivAt
  have v := hc.hasVelAt (by decide)
  have dx := hasVelAt_flat_iff.1 ((h.cf.hasJacAt (by decide)).comp_hasVelAt _ v)
  have dw := hasVelAt_line_iff.1 ((h.cu.hasJacAt (by decide)).comp_hasVelAt _ v)
  have x' := (deriv_x d).unique (dx.congr_of_eventuallyEq
    (Eventually.of_forall (fun u => congrArg Prod.fst (g.path_zero (c u)))))
  have w' := (deriv_w d).unique (dw.congr_of_eventuallyEq
    (Eventually.of_forall (fun u => congrArg (fun r => r.2.2) (g.path_zero (c u)))))
  rw [contact, x', w', path_zero, dotProduct_comm, h.initial_contact, sub_self]

lemma dDepth_label (side : ∀ y, P y → (z < 0 ∨ 0 ≤ g.Ω y) → g.Valid y) :
    g.dDepth (g.path (z, c 0)) (deriv (fun u => g.path (z, c u)) 0) = 0 :=
  (h.reg.depth_deriv (s := fun u => g.path (z, c u)) (h.label hc).hasDerivAt).unique
    ((hasDerivAt_const 0 z).congr_of_eventuallyEq
      ((h.near_label hc).mono fun _ hn => (hn.unit side).1))

end Course

lemma v_time : vprod 1 3 (1, 0) = Pi.single (0 : Fin 4) 1 := by
  rw [vprod_eq_append]
  funext i; fin_cases i <;> rfl

lemma v_space (i : Fin 3) :
    vprod 1 3 (0, Pi.single i 1) = Pi.single i.succ 1 := by
  rw [vprod_eq_append]
  funext j; fin_cases i <;> fin_cases j <;> rfl

namespace Course
variable {P : V 4 → Prop} (h : g.Course P z q)
include h

lemma jac_t :
    jac FGStrip (flat 4) g.x (z, q) *ᵥ Pi.single (0 : Fin 4) 1 =
      (g.field (g.path (z, q))).1 := by
  have cx : CdAt FGStrip (flat 4) 4 g.x (z, q) := h.cd.fst.cdAt (flat 4)
  have v : HasVelAt FGStrip (fun t => (t, q)) (vprod 1 3 (1, 0)) z :=
    ((hasVelAt_line_iff (v := 1)).mpr (hasDerivAt_id' z)).prodMk hasVelAt_const
  rw [v_time] at v
  exact (hasVelAt_flat_iff.mp ((cx.hasJacAt (by decide)).comp_hasVelAt
    (M := FGStrip) (f := fun t => (t, q)) z v)).unique (deriv_x h.deriv_path)

lemma gauss (side : ∀ y, P y → (z < 0 ∨ 0 ≤ g.Ω y) → g.Valid y) (i : Fin 4) :
    g.a (z, q)^2 * FGStrip.pullback (flat 4) g.x g.h (z, q) 0 i =
      if i = 0 then 1 else 0 := by
  have proj (m : Mat 4 4) : m 0 i = bil m (Pi.single 0 1) (Pi.single i 1) := by
    rw [bil_single_left]; simp
  rw [proj (FGStrip.pullback (flat 4) g.x g.h (z, q)), Mfd.bil_pullback, h.jac_t]
  clear proj
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [ite_eq_left rfl, h.jac_t]
    exact (h.reg.dDepth_eq (r := g.path (z, q)) (v := g.field (g.path (z, q)))
      ((g.field_contact _).trans (dotProduct_comm _ _))).symm.trans (h.unit side).2
  rw [ite_eq_right i.succ_ne_zero]
  obtain ⟨c, rfl, v, hc⟩ := exists_curve_hasVelAt (k := 2) 0 q (Pi.single i 1) (reg_cyl q)
  have cv : HasVelAt FGStrip (fun u => (z, c u)) (vprod 1 3 (0, Pi.single i 1)) 0 :=
    hasVelAt_const.prodMk v
  rw [v_space] at cv
  have cx : CdAt FGStrip (flat 4) 4 g.x (z, c 0) := h.cd.fst.cdAt (flat 4)
  have dx := hasVelAt_flat_iff.mp ((cx.hasJacAt (by decide)).comp_hasVelAt 0 cv)
  rw [dx.unique (deriv_x (h.label hc).hasDerivAt)]
  have tr := sub_eq_zero.mp (h.transported hc (fun y hp h0 => side y hp (.inr h0)))
  exact (h.reg.dDepth_eq (r := g.path (z, c 0)) (tr.trans (dotProduct_comm _ _))).symm.trans
    (h.dDepth_label hc side)

end Course

theorem provider : ShootAPI where
  shoot g z q hf hu face det lives reg along :=
    let h : g.Course (fun y => (z < 0 ∨ 0 ≤ g.Ω y) → g.Valid y) z q :=
      ⟨hf, hu, face, det, lives, reg, along⟩
    ⟨(h.unit (fun _ => id)).1, h.gauss (fun _ => id)⟩

end Shoot
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.Shoot.provider

/-! ## Collar construction -/

namespace Collar

open Set Filter Topology Matrix
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M : Mfd 4} {W : Wall M} {U : Set M} {D : Set cyl}
  {f : cyl → M} {k r : ℕ∞ω} {q : cyl} {c : Collar M}

lemma regStrip : Reg FGStrip k := reg_line.prod reg_cyl

lemma mat (c : Collar M) (W : Wall M) (p : FGStrip) :
    (c.h W).mat p = c.a p ^ 2 • FGStrip.pullback M c.e W.h.mat p := rfl

lemma gamma_eq
    (hc : CdAt FGStrip M 1 c.e (0, q)) :
    c.gamma W q 0 = c.a (0, q)^2 • W.h.first cyl c.edge q := by
  ext i j
  simp only [gamma, mat, submatrix_apply, Matrix.smul_apply, Lor.first]
  congr 1
  have proj {n} (m : Mat n n) (i j) : m i j = bil m (Pi.single i 1) (Pi.single j 1) := by
    rw [bil_single_left]; simp
  rw [proj (FGStrip.pullback M c.e _ _), proj (cyl.pullback M c.edge _ _), Mfd.bil_pullback, Mfd.bil_pullback,
    ← Shoot.v_space, ← Shoot.v_space,
    ← jac_partial_right hc, ← jac_partial_right hc]
  rfl

lemma det_of_gauss (G : Mat 4 4) (gauss : ∀ i, G 0 i = if i = 0 then 1 else 0) :
    G.det = (G.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero]
  simp [gauss]

lemma det_center (gauss : ∀ i, (c.h W).mat (0, q) 0 i = if i = 0 then 1 else 0)
    (gamma : c.gamma W q 0 = cylMetric q) :
    (jac FGStrip M c.e (0, q)).det ≠ 0 := by
  have ne : ((c.h W).mat (0, q)).det ≠ 0 := by
    rw [det_of_gauss _ gauss]
    change (c.gamma W q 0).det ≠ 0
    rw [gamma]; exact (isMetricAt_cylMetric 0 q).det_ne
  rw [mat, det_smul, Mfd.pullback, det_pull] at ne
  intro eq
  simp [eq] at ne

/-- Fixed setup to construct collar candidates: a wall, a chart and a parametrization. -/
structure Frame (M : Mfd 4) where
  W : Wall M
  p : M
  f : cyl → M

namespace Frame
open BoundaryLaw

section
variable (A : Frame M)

abbrev E := M.chart A.p

def g : Shoot :=
  let h := M.inChart A.W.h.mat A.E
  let o := A.W.Ω ∘ A.E.symm
  { h := h
    Ω := o
    s := Division.quot o (fun y => (Q h o y - 1)/2)
    f := A.E ∘ A.f
    u := fun q => -Real.log (A.W.scale A.f q) }

/-- Gate kept open through the boundary, paying for smooth dependence and
the Gauss property. -/
structure Gate (r : ℕ∞ω) (U : Set M) (y : V 4) : Prop where
  target : y ∈ A.E.target
  cd : CdAt (flat 4) M (r+1) A.E.symm y
  maps : 0 ≤ A.g.Ω y → A.E.symm y ∈ U
  regular : A.g.Regular (r+3) y
  valid : A.g.Valid y

def collar (S : Set FGStrip) : Collar M :=
  ⟨S, A.E.symm ∘ A.g.x, A.g.a⟩

end

variable {A : Frame M}

section Gate

lemma gate [CurvatureAPI] [ConformalAPI]
    (w : A.W.Local (r+8) U) {y} (hy : y ∈ A.E.target) (hx : A.E.symm y ∈ U) :
    ∀ᶠ t in 𝓝 y, A.Gate r U t := by
  let g := A.g
  let n := fun t => (Q g.h g.Ω t - 1)/2
  have tg := A.E.open_target.mem_nhds hy
  have con := (A.E.continuousAt_symm hy)
  have map : ∀ᶠ t in 𝓝 y, 0 ≤ g.Ω t → A.E.symm t ∈ U :=
    (con.eventually (w.eventually hx)).mono fun _ h => h.mpr
  have zero : ∀ᶠ t in 𝓝 y, g.Ω t = 0 → n t = 0 := by
    filter_upwards [map, tg] with t mt ht o
    have id := w.chart_identities (mt o.ge) (A.E.map_target ht)
    rw [A.E.right_inv ht] at id
    change Identities g.h g.Ω t at id
    simp [n, id.normal_sq, o]
  obtain ⟨O, uo, reg⟩ := w.regularNear
  have lo : r+3 ≤ r+8 := by gcongr; decide
  filter_upwards [tg, map, zero.eventually_nhds,
    con.eventually (reg.isOpen.mem_nhds (uo hx)),
    con.eventually (w.cdNear.eventually hx)]
    with t ht mt ze ot co
  have mc := (reg.isMetricAt ot).chart (A.E.map_target ht)
  have ec := cdAt_chart_symm (reg.reg.cdAt (reg.isOpen.mem_nhds ot)) (A.E.map_target ht)
  rw [A.E.right_inv ht] at mc ec
  have oc : ContDiffAt ℝ (r+8) g.Ω t :=
    (cdAt_iff_contDiffAt (flat 4) line).1 (co.comp (M := flat 4) (N := M) (f := A.E.symm) t (ec.of_le le_self_add))
  have fields : Fields (r+8) g.h g.Ω t := ⟨mc, oc⟩
  have o := ze.self_of_nhds
  have mul : g.Ω t * g.s t = n t := Division.smul_quot o
  have valid : g.Valid t := by
    unfold Shoot.Valid
    rw [mul_assoc, mul]
    unfold n
    rw [fields.Q_eq]
    change _ = 1 + 2 * ((bil (g.h t)⁻¹ (g.grad t) (g.grad t) - 1)/2)
    ring
  refine ⟨ht, ec.of_le (by gcongr; exact le_self_add), mt,
    ⟨mc.of_le lo, oc.of_le lo, ?_⟩, valid⟩
  have lo' : r+3+1 ≤ r+8 := by rw [add_assoc]; gcongr; decide
  have cn : ContDiffAt ℝ (r+3+1) n t :=
    ((fields.cd_Q (by rw [add_assoc, add_assoc]; gcongr; decide)).sub contDiffAt_const).div_const _
  by_cases z : g.Ω t = 0
  · refine Division.contDiffAt_quot (lo.trans w.high) (oc.of_le lo') cn ?_ ze
    intro dh
    change fderiv ℝ g.Ω t = 0 at dh
    have eq : g.grad t = 0 := by funext; simp [Shoot.grad, pd, dh]
    unfold Shoot.Valid at valid
    simp [z, eq, bil] at valid
  · exact Division.contDiffAt_quot_of_ne (oc.of_le lo) (cn.of_le le_self_add) z

end Gate

structure Seat (A : Frame M) (r : ℕ∞ω) (U : Set M) (D : Set cyl) (q : cyl) : Prop where
  lo : 6 ≤ r
  wall : A.W.Local (r+8) U
  param : A.W.IsParam (r+8) U D A.f
  mem : q ∈ D
  source : A.f q ∈ A.E.source

namespace Seat

variable (h : A.Seat r U D q)
include h

lemma hi : r ≤ ∞ := le_self_add.trans h.wall.high
lemma in_face : A.f q ∈ A.W.face U := h.param.maps h.mem

lemma eventually : ∀ᶠ y in 𝓝 q, A.Seat r U D y := by
  filter_upwards [h.param.isOpen.mem_nhds h.mem,
    (h.param.cdAt h.mem).continuousAt.eventually (A.E.open_source.mem_nhds h.source)]
    with y hy hs using ⟨h.lo, h.wall, h.param, hy, hs⟩

lemma edge {S} : (A.collar S).edge q = A.f q := by
  change A.E.symm (A.g.x (0, q)) = _
  rw [Shoot.x_zero]
  exact A.E.left_inv h.source

lemma coord : CdAt cyl (flat 4) (r+2) A.g.f q :=
  ((cdAt_chart ((h.wall.reg.cdAt h.in_face.1).of_le le_self_add) h.source).comp q
    (h.param.cdAt h.mem)).of_le (by gcongr; decide)

lemma cd_log : CdAt cyl line (r+2) A.g.u q := by
  have s := cdAt_scale (k := r+2)
    ((h.wall.isMetricAt h.in_face.1).tensorAt.of_le (by gcongr; decide))
    ((h.param.cdAt h.mem).of_le (by rw [add_assoc]; gcongr; decide))
    (h.param.first_time_neg h.mem)
  have l : ContDiffAt ℝ (r+2) (fun x : ℝ => -Real.log x) (A.W.scale A.f q) :=
    (contDiffAt_id.log (h.param.scale_pos h.mem).ne').neg
  exact (s.cmAt.postcomp l).cdAt line

lemma det : (A.g.induced q).det ≠ 0 := by
  have ag : A.E.symm ∘ A.g.f =ᶠ[𝓝 q] A.f :=
    h.eventually.mono fun _ h' => A.E.left_inv h'.source
  have ec : CdAt (flat 4) M 1 A.E.symm (A.g.f q) :=
    (M.isChart _).symm_cdAt (A.E.map_source h.source)
  change (cyl.pullback (flat 4) A.g.f
    ((flat 4).pullback M A.E.symm A.W.h.mat) q).det ≠ 0
  rw [← Mfd.pullback_comp ec (h.coord.of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans le_add_self)),
    (Mfd.pullback_congr ag _).self_of_nhds]
  change (A.W.h.first cyl A.f q).det ≠ 0
  rw [h.param.first_eq h.mem, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (h.param.scale_pos h.mem).ne'))
    (isMetricAt_cylMetric 0 q).det_ne

lemma start [CurvatureAPI] [ConformalAPI] :
    A.g.Course (A.Gate r U) 0 q := by
  have ga := gate h.wall (A.E.map_source h.source)
    (by rw [A.E.left_inv h.source]; exact h.in_face.1)
  have re : A.g.Regular 6 (A.g.f q) :=
    ga.self_of_nhds.regular.of_le (h.lo.trans le_self_add)
  refine ⟨h.coord.of_le (h.lo.trans le_self_add), h.cd_log.of_le (h.lo.trans le_self_add),
    ?_, h.det, ?_, ?_, ?_⟩
  · filter_upwards [h.eventually] with y hy
    change A.W.Ω (A.E.symm (A.E (A.f y))) = 0
    rw [A.E.left_inv hy.source]
    exact hy.in_face.2
  · have cf : ContDiffAt ℝ 1 A.g.field (A.g.initial q) :=
      re.cd_field (by decide) (A.g.initial q).2.1 (A.g.initial q).2.2
    exact A.g.good.lives_refl (cf.comp (f := Prod.snd) ((0 : ℝ), _) contDiffAt_snd)
  · intro t ht
    simp at ht
    subst t
    rwa [Shoot.x_zero]
  · intro t ht
    simp at ht
    subst t
    rw [Shoot.x_zero]
    exact ga

lemma upgrade {V : Set M} (w : A.W.Local ∞ V) (hv : A.f q ∈ V) :
    ∃ D', A.Seat ∞ V D' q := by
  have ev : ∀ᶠ y in 𝓝 q, A.Seat r U D y ∧ A.f y ∈ A.W.face V := by
    filter_upwards [h.eventually,
      (h.param.cdAt h.mem).continuousAt.eventually (w.eventually_face hv)]
      with y hy vv using ⟨hy, vv.mpr hy.in_face.2⟩
  obtain ⟨O, s, o, m⟩ := mem_nhds_iff.mp ev
  refine ⟨O, by decide, w, w.isParam_of_continuousOn o
    (h.param.cd.continuousOn.mono (fun y hy => (s hy).1.mem))
    (fun y hy => (s hy).2) (fun y hy => h.param.mark y (s hy).1.mem), m, h.source⟩

end Seat

structure Ride (A : Frame M) (r : ℕ∞ω) (U : Set M) (D : Set cyl) (p : FGStrip) : Prop where
  seat : A.Seat r U D p.2
  course : A.g.Course (A.Gate r U) p.1 p.2

namespace Ride
variable {p : FGStrip} (h : A.Ride r U D p) {S : Set FGStrip}
include h

lemma eventually : ∀ᶠ t in 𝓝 p, A.Ride r U D t := by
  filter_upwards [continuousAt_snd.eventually h.seat.eventually, h.course.eventually]
    with t s c using ⟨s, c⟩

lemma at_gate : A.Gate r U (A.g.x p) :=
  (h.course.along _ right_mem_uIcc).self_of_nhds

lemma path : CmAt FGStrip (r+1) A.g.path p := by
  have lo : r+1 ≠ ω := ne_of_lt <|
    lt_of_le_of_lt (add_le_add_left h.seat.hi 1) (by decide)
  have co := h.seat.coord
  have cu := h.seat.cd_log
  rw [show r+2 = r+1+1 from (add_assoc r 1 1).symm] at co cu
  refine Shoot.cd_path le_add_self lo co cu h.course.det h.course.lives ?_
  intro t ht
  rw [add_assoc]
  exact (h.course.along t ht).self_of_nhds.regular

lemma x : CdAt FGStrip (flat 4) (r+1) A.g.x p :=
  h.path.fst.cdAt (flat 4)

lemma cd : CdAt FGStrip M (r+1) (A.collar S).e p := h.at_gate.cd.comp p h.x

lemma cd_a : CdAt FGStrip line r (A.collar S).a p :=
  ((h.path.snd.snd.of_le le_self_add).postcomp (Real.contDiff_exp.contDiffAt)).cdAt line

lemma depth :
    (A.collar S).a p * A.W.Ω ((A.collar S).e p) = p.1 :=
  (h.course.unit (fun _ hy _ => hy.valid)).1

lemma maps (gz : 0 ≤ (p.1 : ℝ)) : (A.collar S).e p ∈ U := by
  rw [← h.depth (S := S)] at gz
  exact h.at_gate.maps ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp gz)

lemma gauss (i : Fin 4) :
    ((A.collar S).h A.W).mat p 0 i = if i = 0 then 1 else 0 := by
  rw [mat]
  have eq := Mfd.pullback_comp (h.at_gate.cd.of_le le_add_self)
    (h.x.of_le le_add_self) A.W.h.mat
  change FGStrip.pullback M (A.collar S).e A.W.h.mat p = _ at eq
  rw [eq]
  exact h.course.gauss (fun _ hy _ => hy.valid) i

omit h in
lemma gamma_zero (h : A.Ride r U D (0, q)) :
    (A.collar S).gamma A.W q 0 = cylMetric q := by
  have ee : (A.collar S).edge =ᶠ[𝓝 q] A.f :=
    h.seat.eventually.mono fun _ h' => h'.edge
  have aq : (A.collar S).a (0, q) = (A.W.scale A.f q)⁻¹ := by
    change Real.exp (A.g.path (0, q)).2.2 = _
    rw [Shoot.path_zero]
    exact (Real.exp_neg _).trans (congrArg Inv.inv
      (Real.exp_log (h.seat.param.scale_pos h.seat.mem)))
  have eq : A.W.h.first cyl (A.collar S).edge q = A.W.h.first cyl A.f q :=
    (Mfd.pullback_congr ee A.W.h.mat).self_of_nhds
  rw [gamma_eq (h.cd.of_le le_add_self), eq, h.seat.param.first_eq h.seat.mem,
    aq, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (h.seat.param.scale_pos h.seat.mem).ne')]

lemma upgrade [CurvatureAPI] [ConformalAPI]
    {V : Set M} (w : A.W.Local ∞ V)
    (ht : ∀ t ∈ uIcc (0 : ℝ) p.1, (A.collar S).e (t, p.2) ∈ V) :
    ∃ D', A.Ride ∞ V D' p := by
  have zero : (A.collar S).edge p.2 ∈ V := ht _ left_mem_uIcc
  rw [h.seat.edge] at zero
  obtain ⟨D', s⟩ := h.seat.upgrade w zero
  refine ⟨D', s, { h.course with along := ?_ }⟩
  exact fun t hz => gate w ((h.course.along t hz).self_of_nhds.target) (ht t hz)

end Ride

lemma smooth [CurvatureAPI] [ConformalAPI] {S : Set FGStrip}
    (ride : ∀ p ∈ S, A.Ride r U D p) :
    (A.collar S).SmoothUpgrade A.W := by
  intro V w z q hz hs
  obtain ⟨_, h⟩ := (ride _ (hs z (right_mem_Icc.mpr hz)).1).upgrade (S := S) w
    (fun t ht => (hs t ((uIcc_of_le hz) ▸ ht)).2)
  exact h.eventually.mono fun _ h => ⟨h.cd, h.cd_a⟩

lemma exists_collar [CurvatureAPI] [ConformalAPI] (seat : A.Seat r U D q) :
    ∃ c : Collar M, c.Valid A.W r U ∧ InjOn c.e c.D ∧ c.SmoothUpgrade A.W ∧
      q ∈ c.base ∧ c.edge q = A.f q := by
  have h : A.Ride r U D (0, q) := ⟨seat, seat.start⟩
  let e := (A.collar ∅).e
  have det : (jac FGStrip M e (0, q)).det ≠ 0 :=
    det_center (h.gauss (S := ∅)) h.gamma_zero
  have ce := h.cd (S := ∅)
  obtain ⟨b, hb, eb, -⟩ := ce.local_inverse' le_add_self det
  obtain ⟨O, uo, reg⟩ := seat.wall.regularNear
  obtain ⟨S, ss, op, mem⟩ := mem_nhds_iff.mp
    (h.eventually.and ((ce.eventually_det_ne le_add_self det).and
      ((ce.continuousAt.eventually
        (reg.isOpen.mem_nhds (uo (h.maps le_rfl)))) |>.and
        (b.open_source.mem_nhds hb))))
  let c := A.collar S
  have ride : ∀ p ∈ S, A.Ride r U D p := fun _ p => (ss p).1
  have det' : ∀ p ∈ S, (jac FGStrip M c.e p).det ≠ 0 := fun _ p => (ss p).2.1
  have cd : CdOn FGStrip M (r+1) c.e S :=
    fun p hp => ((ride p hp).cd (S := S)).cdWithinAt
  have ca : CdOn FGStrip line r c.a S :=
    fun p hp => ((ride p hp).cd_a (S := S)).cdWithinAt
  have pos : ∀ p ∈ S, 0 < c.a p := fun _ _ => Real.exp_pos _
  have pr := (reg.of_le le_self_add).pullback regStrip op
    (f := c.e) (fun _ p => (ss p).2.2.1) cd det'
  have inj : InjOn c.e S := by
    change InjOn (A.collar ∅).e _
    rw [eb]
    exact b.injOn.mono (fun _ p => (ss p).2.2.2)
  refine ⟨c, ⟨seat.lo, seat.hi,
    rescale_regular pr (ca.pow 2) (fun p hp => pow_pos (pos p hp) _),
    cd, det', ca, pos,
    fun p hp => (ride p hp).depth, fun p hp => (ride p hp).maps,
    fun p hp => (ride p hp).gauss, ?_, fun y hy => (ride _ hy).gamma_zero⟩,
    inj, smooth ride, mem, seat.edge⟩
  have oo : IsOpen c.base := op.preimage (continuous_const.prodMk continuous_id)
  exact (((seat.param.of_le (by gcongr; decide)).mono oo
    (fun _ hy => (ride _ hy).seat.mem)).congr fun _ hy => (ride _ hy).seat.edge)

end Frame

lemma exists_collar [CurvatureAPI] [ConformalAPI]
    (w : W.Local k U) (lo : 6 ≤ r) (hi : r+8 ≤ k) {x} (hx : x ∈ W.face U) :
    ∃ c : Collar M, c.Valid W r U ∧ InjOn c.e c.D ∧ c.SmoothUpgrade W ∧
      W.mark x ∈ c.base ∧ c.edge (W.mark x) = x := by
  have w' := w.of_le ((by decide : (2 : ℕ∞ω) ≤ 8).trans le_add_self) hi
  obtain ⟨D, f, p, q, fx⟩ := w'.through hx
  have seat : (Frame.mk W x f).Seat r U D (W.mark x) :=
    ⟨lo, w', p, q, show f (W.mark x) ∈ _ by rw [fx]; exact M.mem _⟩
  obtain ⟨c, a, b, d, e, h⟩ := Frame.exists_collar seat
  exact ⟨c, a, b, d, e, h.trans fx⟩

/-! ## Uniqueness -/

namespace Drift

abbrev N : V 4 := Pi.single 0 1

def Side (through : Prop) (z : ℝ) : Prop := through ∨ 0 ≤ z

variable {b : Prop} {x : V 4}

lemma Side.open_at (h : Side b (x 0)) (hx : x 0 ≠ 0) :
    ∀ᶠ y in 𝓝 x, Side b (y 0) := by
  rcases h with h|h
  · exact .of_forall fun _ => .inl h
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (le_mem_nhds (h.lt_of_ne hx.symm))] with _ h using .inr h

private lemma finish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s t : ℝ} (h : ∀ z ∈ uIcc s t, HasDerivAt f 0 z) : f t = f s := by
  simpa [sub_eq_zero] using
    (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun z hz => (h z hz).differentiableAt)
      (fun z hz => by rw [(h z hz).deriv, norm_zero])
      left_mem_uIcc right_mem_uIcc

private lemma fill {E : Type} [NormedAddCommGroup E] {f : V 4 → E} (c : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, Side b (y 0) → y 0 ≠ 0 → f y = 0) (s : Side b (x 0)) : f x = 0 := by
  by_cases hx : x 0 ≠ 0
  · exact h.self_of_nhds s hx
  push Not at hx
  have t : Tendsto (fun t : ℝ => x + t • N) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi 0) ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := N))))
  refine tendsto_nhds_unique (c.tendsto.comp t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [t.eventually h, self_mem_nhdsWithin] with v hv hp
  have pv : 0 < (x + v • N) 0 := by simpa [N, hx] using (hp : 0 < v)
  exact (hv (.inr pv.le) pv.ne').symm

/-- A function constant in a transverse C¹ direction comes from its values on the face. -/
lemma transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : V 4 → V 4} {f : V 4 → E} {a : E}
    (hx : x 0 = 0) (cf : ContDiffAt ℝ 1 f x) (cx : ContDiffAt ℝ 1 X x) (pos : X x 0 ≠ 0)
    (face : ∀ᶠ y in 𝓝 x, y 0 = 0 → f y = a)
    (stationary : ∀ᶠ y in 𝓝 x, Side b (y 0) → y 0 ≠ 0 → fderiv ℝ f y (X y) = 0) :
    ∀ᶠ y in 𝓝 x, Side b (y 0) → f y = a := by
  let v := fun p : ℝ × V 4 => (X p.2 0)⁻¹ • X p.2
  have c0 := contDiffAt_pi.mp cx 0
  let P := odeC v
  have good : P.Good := odeC_good v
  have hx0 : P.Lives 0 x 0 := good.lives_refl
    (((c0.inv pos).smul cx).comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_snd)
  let A := {y | X y 0 ≠ 0 ∧ (y 0 = 0 → f y = a) ∧ DifferentiableAt ℝ f y ∧
    (Side b (y 0) → fderiv ℝ f y (X y) = 0)}
  have a0 : A ∈ 𝓝 x := by
    filter_upwards [c0.continuousAt.eventually_ne pos, face,
      cf.eventually (by decide), cx.eventually (by decide), stationary.eventually_nhds]
      with y p fac fcy xcy st
    exact ⟨p, fac, fcy.differentiableAt (by decide),
      fill (f := (fun t => fderiv ℝ f t (X t)))
        (((fcy.fderiv_right (m := 0) (by decide)).continuousAt).clm_apply xcy.continuousAt) st⟩
  have seg := good.eventually_segment hx0 (A := Prod.snd ⁻¹' A) (by
    intro t ht
    simp at ht
    subst t; rw [P.flow_self]
    exact continuousAt_snd a0)
  have ten : Tendsto (fun y : V 4 => (y 0, y, 0)) (𝓝 x) (𝓝 (0, x, (0 : ℝ))) :=
    (show Tendsto (fun y : V 4 => y 0) (𝓝 x) (𝓝 0) by
      simpa only [hx] using ((continuous_apply 0).tendsto x)).prodMk_nhds
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ten.eventually seg, ten (good.isOpen_flowSet.mem_nhds hx0)]
    with y mem hl sy
  let s := y 0
  let g := P.flow s y
  have gs : g s = y := P.flow_self ..
  change P.Lives s y 0 at hl
  have d (t) (ht : t ∈ uIcc s 0) : HasDerivAt g (v (t, g t)) t :=
    Evolution.Good.hasDerivAt (v := v) (D := {p | ContDiffAt ℝ 1 v p}) good (good.uIcc_life hl ht)
  have tm (t) (ht : t ∈ uIcc s 0) : g t 0 = t := by
    have m : g t 0 - t = g s 0 - s := finish (f := fun t => g t 0 - t) fun u hu => by
      have h := uIcc_subset_uIcc_left ht hu
      have vu : v (u, g u) 0 = 1 := inv_mul_cancel₀ (mem u h).1
      simpa only [vu, sub_self] using!
        (hasDerivAt_pi.mp (d u h) 0).sub (hasDerivAt_id' u)
    rw [gs] at m
    simpa [s, sub_eq_zero] using m
  have eq : f (g 0) = f (g s) := finish (f := f ∘ g) fun t ht => by
    have st : Side b (g t 0) := by
      rw [tm t ht]
      exact Or.imp_right (fun (h : 0 ≤ s) => ((uIcc_of_ge h) ▸ ht : t ∈ Icc (0 : ℝ) s).1) sy
    have dh := (mem t ht).2.2.1.hasFDerivAt.comp_hasDerivAt (f := g) t (d t ht)
    change HasDerivAt _ (fderiv ℝ f _ (_ • _)) _ at dh
    rw [map_smul, (mem t ht).2.2.2 st, smul_zero] at dh
    exact dh
  rw [gs] at eq
  exact eq.symm.trans ((mem _ right_mem_uIcc).2.1 (tm _ right_mem_uIcc))

open BoundaryLaw

variable {g h : V 4 → Mat 4 4} {F : V 4 → V 4} {r : V 4 → ℝ}

structure Unit (g : V 4 → Mat 4 4) (y : V 4) : Prop where
  metric : Coord.IsMetricAt 2 g y
  dual : ∀ v, bil (g y) N v = v 0

structure Step (g h : V 4 → Mat 4 4) (F : V 4 → V 4) (r : V 4 → ℝ) (y : V 4) : Prop where
  src : Unit g y
  dst : Unit h (F y)
  cf : ContDiffAt ℝ 2 F y
  cr : ContDiffAt ℝ 2 r y
  pos : 0 < r y
  depth : F y 0 = r y * y 0
  hom : (flat 4).pullback (flat 4) F h y = r y ^ 2 • g y

namespace Step

variable (s : Step g h F r x)
include s

lemma pair (v w) :
    bil (h (F x)) (fderiv ℝ F x v) (fderiv ℝ F x w) =
      r x ^ 2 * bil (g x) v w := by
  rw [← jacmat_mulVec, ← jacmat_mulVec, jacmat_eq_jac, ← Mfd.bil_pullback (flat 4) (flat 4) F h, s.hom]
  rw [bil, smul_mulVec, dotProduct_smul]; rfl

lemma det : (jacmat F x).det ≠ 0 := by
  have eq := congrArg Matrix.det s.hom
  rw [det_smul, Mfd.pullback, det_pull, ← jacmat_eq_jac] at eq
  intro e
  rw [e, zero_pow (by decide), zero_mul] at eq
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s.pos.ne')) s.src.metric.det_ne eq.symm

lemma vertical {Y} (hy : ∀ v, bil (g x) Y v = fderiv ℝ F x v 0) :
    fderiv ℝ F x Y = r x ^ 2 • N := by
  have eq v :
      bil (h (F x)) (fderiv ℝ F x Y) (fderiv ℝ F x v) =
        bil (h (F x)) (r x ^ 2 • N) (fderiv ℝ F x v) := by
    rw [bil_smul_left, s.pair, s.dst.dual, hy]
  funext i
  have e := eq ((jacmat F x)⁻¹ *ᵥ ((h (F x))⁻¹ *ᵥ Pi.single i 1))
  rw [← jacmat_mulVec F _ (_ *ᵥ _), mulVec_inv_mulVec₀ s.det,
    bil, bil, mulVec_inv_mulVec₀ s.dst.metric.det_ne] at e
  simpa using e

lemma fd (he : ∀ᶠ y in 𝓝 x, Step g h F r y) (v : V 4) :
    fderiv ℝ F x v 0 = fderiv ℝ r x v * x 0 + r x * v 0 := by
  have df := s.cf.differentiableAt (by decide)
  have dr := s.cr.differentiableAt (by decide)
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  have e : p ∘ F =ᶠ[𝓝 x] r * (p : V 4 → ℝ) := he.mono fun _ h => h.depth
  have d := (p.hasFDerivAt.comp x df.hasFDerivAt).unique
    ((dr.hasFDerivAt.mul p.hasFDerivAt).congr_of_eventuallyEq e)
  have := DFunLike.congr_fun d v
  rw [add_comm, mul_comm _ (x 0)]
  exact this

lemma drift (he : ∀ᶠ y in 𝓝 x, Step g h F r y) (hx : x 0 ≠ 0) :
    fderiv ℝ r x (((r x • N) + x 0 • Coord.gradUp g r x) + r x • N) = 0 := by
  let G := Coord.gradUp g r x
  let Y := (r x • N) + x 0 • G
  have bg v : bil (g x) G v = fderiv ℝ r x v := by
    rw [bil_comm s.src.metric.isSymm, bil]
    unfold G Coord.gradUp
    rw [mulVec_inv_mulVec₀ s.src.metric.det_ne, fderiv_apply_eq_sum_pd]
    rfl
  have vy : fderiv ℝ F x Y = r x ^ 2 • N := by
    refine s.vertical fun v => ?_
    unfold Y
    rw [bil_add_left, bil_smul_left, bil_smul_left, s.src.dual, bg, s.fd he]
    ring
  have g0 : G 0 = fderiv ℝ r x N := by
    rw [← s.src.dual G, bil_comm s.src.metric.isSymm, bg]
  have y0 : Y 0 = r x + x 0 * fderiv ℝ r x N := by simp [Y, g0, N]
  change fderiv ℝ r x (Y + r x • N) = 0
  rw [map_add, map_smul, smul_eq_mul]
  have eq := s.fd he Y
  rw [vy, Pi.smul_apply, smul_eq_mul, y0, show N 0 = 1 from rfl] at eq
  apply (mul_eq_zero.mp (show x 0 * _ = 0 from ?_)).resolve_left hx
  linear_combination -eq

end Step

private lemma open_step {P : V 4 → Prop}
    (h : ∀ᶠ y in 𝓝 x, Side b (y 0) → P y) :
    ∀ᶠ y in 𝓝 x, Side b (y 0) → y 0 ≠ 0 → ∀ᶠ z in 𝓝 y, P z :=
  h.eventually_nhds.mono fun _ hy s nz => (s.open_at nz).mp hy

lemma unique (hx : x 0 = 0) (steps : ∀ᶠ y in 𝓝 x, Side b (y 0) → Step g h F r y)
    (face : ∀ᶠ y in 𝓝 x, y 0 = 0 → F y = y ∧ r y = 1) :
    ∀ᶠ y in 𝓝 x, Side b (y 0) → F y = y ∧ r y = 1 := by
  have s := steps.self_of_nhds (.inr hx.ge)
  have cr := s.cr.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have one : ∀ᶠ y in 𝓝 x, Side b (y 0) → r y = 1 := by
    refine transport (X := fun y =>
      ((r y • N) + y 0 • Coord.gradUp g r y) + r y • N) hx cr ?_ ?_
      (face.mono fun _ h z => (h z).2) ?_
    · have c := cr.smul (contDiffAt_const (c := N))
      exact (c.add ((contDiffAt_pi.mp contDiffAt_id 0).smul
        ((show Fields 2 g r x from ⟨s.src.metric, s.cr⟩).cd_gradUp (by decide)))).add c
    · rw [hx, zero_smul, add_zero, (face.self_of_nhds hx).2]
      norm_num [N]
    · filter_upwards [open_step steps] with y hy s nz
      exact (hy s nz).self_of_nhds.drift (hy s nz) nz
  have zero : ∀ᶠ y in 𝓝 x, Side b (y 0) → (F-(id : V 4 → V 4)) y = 0 := by
    refine transport (X := fun _ => N) hx
      ((s.cf.of_le (by decide)).sub contDiffAt_id) contDiffAt_const (by simp [N])
      (face.mono fun _ h z => sub_eq_zero.mpr (h z).1) ?_
    filter_upwards [open_step steps, open_step one] with y hy ho side nz
    have o : r =ᶠ[𝓝 y] fun _ => 1 := ho side nz
    have os := o.self_of_nhds
    have t := (hy side nz).self_of_nhds
    have eq := t.vertical (Y := N) (fun v => by
      rw [t.src.dual, t.fd (hy side nz), o.fderiv_eq, os, fderiv_const_apply]
      simp)
    rw [fderiv_sub (t.cf.differentiableAt (by decide)) differentiableAt_id,
      fderiv_id, _root_.sub_apply, ContinuousLinearMap.id_apply, eq, os]
    simp
  filter_upwards [zero, one] with y z o sy using ⟨sub_eq_zero.mp (z sy), o sy⟩

end Drift

open Drift (N Side)

/-- Product chart. -/
abbrev box (q : cyl) := FGStrip.chart (0, q)

lemma packed (v : V 1) (w : V 3) : vprod 1 3 (v, w) = tx (v 0) w := by
  rw [vprod_eq_append]
  funext i
  fin_cases i <;> rfl

lemma box_apply (q : cyl) (p : FGStrip) :
    box q p = tx p.1 (cyl.chart q p.2) := packed _ _

lemma box_symm (q : cyl) (x : V 4) :
    (box q).symm x = (x 0, (cyl.chart q).symm (sp x)) := by
  have s : ((vprod 1 3).symm x).2 = sp x := by funext i; fin_cases i <;> rfl
  rw [← s]; rfl

lemma box_source (q : cyl) (p : FGStrip) :
    p ∈ (box q).source ↔ p.2 ∈ (cyl.chart q).source :=
  ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, trivial⟩⟩

lemma box_target (q : cyl) (x : V 4) :
    x ∈ (box q).target ↔ sp x ∈ (cyl.chart q).target := by
  have s : ((vprod 1 3).symm x).2 = sp x := by funext i; fin_cases i <;> rfl
  rw [← s]
  exact ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

lemma box_chart (q : cyl) (k : ℕ∞ω) : IsChart FGStrip k (box q) := regStrip.isChart _

lemma box_jac {x} (hx : x ∈ (box q).target) (v) :
    jac (flat 4) FGStrip (box q).symm x *ᵥ v =
      tx (v 0) (jac (flat 3) cyl (cyl.chart q).symm (sp x) *ᵥ sp v) := by
  have c : CdAt (flat 4) line 1 (fun x => x 0) x :=
    (cdAt_iff_contDiffAt (flat 4) line).2 (contDiffAt_pi.mp contDiffAt_id 0)
  have d := (cyl.isChart q).symm_cdAt ((box_target _ _).mp hx)
  rw [show ((box q).symm : V 4 → FGStrip) = (fun x => (x 0,
    ((cyl.chart q).symm ∘ sp) x)) from funext (box_symm q)]
  rw [jac_prodMk c (d.comp (M := flat 4) (N := flat 3) (f := sp) x (cd_sp x)),
    vstack_mulVec, packed, jac_mulVec_line, mderiv_flat,
    jac_comp (M := flat 4) (N := flat 3) (f := sp) x d (cd_sp x), ← mulVec_mulVec, jac_sp]
  congr 1
  change fderiv ℝ (fun x : V 4 => id x 0) x v = _
  rw [fderiv_apply (Φ := id) differentiableAt_id, fderiv_id]
  rfl

lemma box_normal {x} (hx : x ∈ (box q).target) :
    jac (flat 4) FGStrip (box q).symm x *ᵥ N = N := by
  have sp0 : sp N = 0 := by funext i; fin_cases i <;> rfl
  rw [box_jac hx, sp0, mulVec_zero, ← sp0, tx_sp]

def floor (q : cyl) : V 4 := box q (0, q)

section
variable (c q)
def room : Set (V 4) := (box q).target ∩ (box q).symm ⁻¹' c.D
def entry : V 4 → M := c.e ∘ (box q).symm
def tint : V 4 → ℝ := c.a ∘ (box q).symm
end

def table (c : Collar M) (W : Wall M) (q : cyl) : V 4 → Mat 4 4 :=
  FGStrip.inChart (c.h W).mat (box q)

lemma floor_inv (q : cyl) : (box q).symm (floor q) = (0, q) :=
  (box q).left_inv (FGStrip.mem _)

lemma floor_time (q) : floor q 0 = 0 := by rw [floor, box_apply]; rfl

lemma floor_mem (h : q ∈ c.base) : floor q ∈ c.room q :=
  ⟨(box q).map_source (FGStrip.mem _), show (box q).symm (floor q) ∈ c.D by rw [floor_inv]; exact h⟩

lemma at_floor : c.entry q (floor q) = c.edge q := by
  rw [entry, Function.comp_apply, floor_inv]; rfl

namespace Valid

variable (hc : c.Valid W r U) {p : FGStrip} {x : V 4}
include hc

lemma lo : 2 ≤ r := (by decide : (2 : ℕ∞ω) ≤ 6).trans hc.low

lemma openD : IsOpen c.D := hc.regular.isOpen

lemma cd_e (hp : p ∈ c.D) : CdAt FGStrip M (r+1) c.e p :=
  hc.cd.cdAt (hc.openD.mem_nhds hp)

lemma open_room (q) : IsOpen (c.room q) :=
  (box q).symm.isOpen_inter_preimage hc.openD

lemma cd_entry (hx : x ∈ c.room q) :
    CdAt (flat 4) M (r+1) (c.entry q) x :=
  (hc.cd_e hx.2).comp
      (M := flat 4) (N := FGStrip) (f := (box q).symm) x ((box_chart ..).symm_cdAt hx.1)

lemma cd_tint (hx : x ∈ c.room q) :
    ContDiffAt ℝ r (c.tint q) x :=
  (cdAt_iff_contDiffAt (flat 4) line).1
    ((hc.cd_a.cdAt (hc.openD.mem_nhds hx.2)).comp
      (M := flat 4) (N := FGStrip) (f := (box q).symm) x ((box_chart ..).symm_cdAt hx.1))

lemma det_entry (hx : x ∈ c.room q) :
    (jac (flat 4) M (c.entry q) x).det ≠ 0 := by
  rw [entry, jac_comp (M := flat 4) (N := FGStrip) (f := (box q).symm) x ((hc.cd_e hx.2).of_le le_add_self)
    ((box_chart ..).symm_cdAt hx.1), det_mul]
  exact mul_ne_zero (hc.det _ hx.2) ((box_chart q 1).det_jac_symm_ne hx.1)

lemma depth_entry (hx : x ∈ c.room q) :
    c.tint q x * W.Ω (c.entry q x) = x 0 :=
  (hc.depth _ hx.2).trans (by rw [box_symm])

lemma pos_entry (hx : x ∈ c.room q) : 0 < c.tint q x := hc.pos _ hx.2

lemma maps_entry (hx : x ∈ c.room q) (hz : 0 ≤ x 0) : c.entry q x ∈ U :=
  hc.maps _ hx.2 (by rw [box_symm]; exact hz)

lemma metric_table (hx : x ∈ c.room q) : Coord.IsMetricAt r (c.table W q) x :=
  by
    have a := (hc.regular.isMetricAt hx.2).inChart (box_chart ..) ((box q).map_target hx.1)
    rw [(box q).right_inv hx.1] at a
    exact a

lemma dual (hp : p ∈ c.D) (v) : bil ((c.h W).mat p) N v = v 0 := by
  rw [bil_single_left]
  change ∑ i, (c.h W).mat p 0 i * v i = v 0
  simp [hc.gauss _ hp]

lemma dual_table (hx : x ∈ c.room q) (v) : bil (c.table W q x) N v = v 0 := by
  rw [table, Mfd.inChart, Mfd.bil_pullback, box_normal hx.1, hc.dual hx.2, box_jac hx.1]
  rfl

lemma unit (hx : x ∈ c.room q) : Drift.Unit (c.table W q) x :=
  ⟨(hc.metric_table hx).of_le hc.lo, hc.dual_table hx⟩

lemma table_eq (hx : x ∈ c.room q) :
    c.table W q x = c.tint q x ^ 2 • pull (W.h.mat (c.entry q x)) (jac (flat 4) M (c.entry q) x) := by
  rw [table, Mfd.inChart, Mfd.pullback, mat, smul_pull, Mfd.pullback, entry,
    jac_comp (M := flat 4) (N := FGStrip) (f := (box q).symm) x
      ((hc.cd_e hx.2).of_le le_add_self) ((box_chart ..).symm_cdAt hx.1), pull_mul]
  rfl

lemma scale_eq (hq : q ∈ c.base) :
    c.a (0, q) * W.scale c.edge q = 1 := by
  have ga := hc.gamma_zero _ hq
  rw [gamma_eq ((hc.cd_e hq).of_le le_add_self), hc.param.first_eq hq,
    smul_smul, ← mul_pow] at ga
  have t := congrArg (fun m => m 0 0) ga
  simp [cylMetric_zero_zero] at t
  exact t.resolve_right (by
    linarith [mul_pos (hc.pos _ hq) (hc.param.scale_pos hq)])
end Valid

section Compare
variable {M' : Mfd 4} {X : Wall M'} {T : Set M'} {d : Collar M'}
variable {u : M → M'} {s : M → ℝ}

private lemma step
    (hc : c.Valid W r U) (hd : d.Valid X r T)
    {F : V 4 → V 4} {x : V 4}
    (hx : x ∈ c.room q) (hy : F x ∈ d.room q)
    (cu : CdAt M M' 2 u (c.entry q x)) (cs : CdAt M line 2 s (c.entry q x))
    (conf : W.Conformal X u (c.entry q x) (s (c.entry q x)))
    (cf : CdAt (flat 4) (flat 4) 2 F x)
    (eq : d.entry q ∘ F =ᶠ[𝓝 x] u ∘ c.entry q) :
    Drift.Step (c.table W q) (d.table X q) F
      (fun x => d.tint q (F x) * s (c.entry q x) / c.tint q x) x := by
  obtain ⟨pos, dep, bil⟩ := conf
  have ce := (hc.cd_entry hx).of_le (hc.lo.trans le_self_add)
  have fc := (cdAt_iff_contDiffAt (flat 4) (flat 4)).1 cf
  have nz := (hc.pos_entry hx).ne'
  refine ⟨hc.unit hx, hd.unit hy, fc,
    ((((hd.cd_tint hy).of_le hd.lo).comp _ fc).mul
      ((cdAt_iff_contDiffAt (flat 4) line).1 (cs.comp (M := flat 4) (N := M) (f := c.entry q) x ce))).div
      ((hc.cd_tint hx).of_le hc.lo) nz,
    div_pos (mul_pos (hd.pos_entry hy) pos) (hc.pos_entry hx), ?_, ?_⟩
  · have de : d.entry q (F x) = _ := eq.self_of_nhds
    rw [← hc.depth_entry hx, ← hd.depth_entry hy, de, Function.comp_apply, dep]
    field_simp
  · have e : pull (X.h.mat (u (c.entry q x))) (jac M M' u (c.entry q x)) =
        s (c.entry q x)^2 • W.h.mat (c.entry q x) :=
      congrArg Cone.g bil
    have je := jac_congr (M := flat 4) (N := M') eq
    rw [jac_comp (M := flat 4) (N := flat 4) (f := F) x
      ((hd.cd_entry hy).of_le le_add_self) (cf.of_le (by decide)),
      jac_comp (M := flat 4) (N := M) (f := c.entry q) x (cu.of_le (by decide)) (ce.of_le (by decide))] at je
    rw [Mfd.pullback, hd.table_eq hy, hc.table_eq hx,
      show d.entry q (F x) = u (c.entry q x) from eq.self_of_nhds,
      smul_pull, ← pull_mul, je, pull_mul, e, smul_pull, smul_smul, smul_smul]
    congr 1
    field_simp

lemma Valid.ratio_face
    (hc : c.Valid W r U) (hd : d.Valid X r T) (p : q ∈ c.base) (t : q ∈ d.base)
    (cu : CdAt M M' 1 u (c.edge q))
    (conf : W.Conformal X u (c.edge q) (s (c.edge q)))
    (eq : u ∘ c.edge =ᶠ[𝓝 q] d.edge) :
    d.a (0, q) * s (c.edge q) = c.a (0, q) := by
  have mat : M.pullback M' u X.h.mat (c.edge q) = s (c.edge q)^2 • W.h.mat (c.edge q) :=
    congrArg Cone.g conf.2.2
  have pull : X.h.first cyl d.edge q = s (c.edge q)^2 • W.h.first cyl c.edge q := by
    rw [Lor.first, (Mfd.pullback_congr eq.symm X.h.mat).self_of_nhds,
      Mfd.pullback_comp cu ((hc.param.cdAt p).of_le le_add_self),
      Mfd.pullback, mat, smul_pull]
    rfl
  have scale : X.scale d.edge q = s (c.edge q) * W.scale c.edge q := by
    rw [Wall.scale, pull, Matrix.smul_apply, smul_eq_mul, ← mul_neg, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq conf.1.le]
    rfl
  apply mul_right_cancel₀ (hc.param.scale_pos p).ne'
  rw [mul_assoc, ← scale, hd.scale_eq t, hc.scale_eq p]

/-- Collar comparison, including an option to compare through (if conformality
is also known through along this collar). -/
lemma Valid.compare
    (hc : c.Valid W r U) (hd : d.Valid X r T)
    (w : W.Local k U) (v : X.Local k T)
    (i : W.Imm X k U T u)
    (p : q ∈ c.base) (t : q ∈ d.base) (eq : u (c.edge q) = d.edge q)
    (cs : CdNear M line 2 s U)
    (b : Prop) (conf : ∀ y, (b ∨ y ∈ U) → W.Conformal X u y (s y)) :
    ∀ᶠ p in 𝓝 ((0, q) : FGStrip), Side b p.1 →
      u (c.e p) = d.e p ∧ d.a p * s (c.e p) = c.a p := by
  have lo : 2 ≤ r+1 := hc.lo.trans le_self_add
  have edge : u ∘ c.edge =ᶠ[𝓝 q] d.edge := by
    have w2 := w.of_le le_rfl w.low
    have v2 := v.of_le le_rfl v.low
    have param := (i.of_le w.low).isParam w2.toBasic v2.toBasic (hc.param.of_le lo)
    exact param.unique v2.toBasic (hd.param.of_le lo) p t eq
  let z := floor q
  let l := u ∘ c.entry q
  have inU : c.entry q z ∈ U := by rw [at_floor]; exact (hc.param.maps p).1
  have p0 := floor_mem p
  have t0 := floor_mem t
  have en := hc.cd_entry p0
  have un := i.cdNear.of_le (w.low.trans le_self_add)
  have cl : CdAt (flat 4) M' 2 l z :=
    (un.cdAt inU).comp (M := flat 4) (N := M) (f := c.entry q) z (en.of_le lo)
  obtain ⟨e, em, ee, ei⟩ :=
    (hd.cd_entry t0).local_inverse' le_add_self (hd.det_entry t0)
  have ez : l z = e z := by unfold l; rw [← ee, Function.comp_apply, at_floor, at_floor, eq]
  let F := e.symm ∘ l
  have cf : CdAt (flat 4) (flat 4) 2 F z :=
    CdAt.comp (M := flat 4) (N := M') (P := flat 4) (f := l) (g := e.symm) z (by rw [ez, ← ee]; exact ei.of_le lo) cl
  have fz : F z = z := by rw [show F = e.symm ∘ l from rfl, Function.comp_apply,
    ez, e.left_inv em]
  have ef : d.entry q ∘ F =ᶠ[𝓝 z] l := by
    rw [ee]
    have mez : l z ∈ e.target := ez.symm ▸ e.map_source em
    exact (cl.continuousAt.eventually (e.open_target.mem_nhds mez)).mono fun _ hx =>
      e.right_inv hx
  have near := (hc.open_room q).mem_nhds p0
  let R := fun x => d.tint q (F x) * s (c.entry q x) / c.tint q x
  have steps : ∀ᶠ x in 𝓝 z, Side b (x 0) → Drift.Step (c.table W q) (d.table X q) F R x := by
    have ten : Tendsto F (𝓝 z) (𝓝 z) := by
      simpa only [fz] using cf.continuousAt.tendsto
    filter_upwards [near, ten ((hd.open_room q).mem_nhds t0),
      cf.eventually reg_flat reg_flat (by decide), ef.eventuallyEq_nhds,
      en.continuousAt.eventually (un.eventually inU),
      en.continuousAt.eventually (cs.eventually inU)]
      with x hx hy f eq u' s' side
    exact step hc hd hx hy u' s' (conf _ (Or.imp_right (hc.maps_entry hx) side)) f eq
  have face : ∀ᶠ x in 𝓝 z, x 0 = 0 → F x = x ∧ R x = 1 := by
    let foot (x) := ((box q).symm x).2
    have ten : Tendsto foot (𝓝 z) (𝓝 q) :=
      (continuousAt_snd (p := ((0, q) : FGStrip))).tendsto.comp ((box q).tendsto_symm (FGStrip.mem _))
    filter_upwards [ten.eventually edge.eventuallyEq_nhds,
      ten (hc.param.isOpen.mem_nhds p), ten (hd.param.isOpen.mem_nhds t),
      near, e.open_source.mem_nhds em] with x h pc td hx xm zero
    have fx : (box q).symm x = (0, foot x) :=
      Prod.ext (by rw [box_symm]; exact zero) rfl
    have inU' := (hc.param.maps pc).1
    have f : F x = x := by
      have ex : l x = e x := by
        rw [← ee]
        change u (c.e ((box q).symm x)) = d.e ((box q).symm x)
        rw [fx]; exact h.self_of_nhds
      exact (congrArg e.symm ex).trans (e.left_inv xm)
    refine ⟨f, (div_eq_one_iff_eq (hc.pos_entry hx).ne').mpr ?_⟩
    rw [f]
    simp only [tint, entry, Function.comp_apply, fx]
    exact hc.ratio_face hd pc td (i.cdAt_one inU') (conf _ (.inr inU')) h
  have match' : ∀ᶠ x in 𝓝 z, Side b (x 0) →
      u (c.entry q x) = d.entry q x ∧
      d.tint q x * s (c.entry q x) = c.tint q x := by
    filter_upwards [Drift.unique (floor_time q) steps face, ef, near]
      with x dx ex hx side
    obtain ⟨f, r⟩ := dx side
    change d.entry q (F x) = _ at ex
    unfold R at r
    rw [f] at ex r
    exact ⟨ex.symm, (div_eq_one_iff_eq (hc.pos_entry hx).ne').mp r⟩
  filter_upwards [((box q).continuousAt (FGStrip.mem _)).eventually match',
    (box q).open_source.mem_nhds (FGStrip.mem _)] with y hy ym sy
  specialize hy (by rw [box_apply]; exact sy)
  simpa only [entry, tint, Function.comp_apply, (box q).left_inv ym] using hy

lemma Valid.under_map
    (hc : c.Valid W r U) (hd : d.Valid X r T)
    (w : W.Local k U) (v : X.Local k T) (i : W.Imm X k U T u)
    (p : q ∈ c.base) (t : q ∈ d.base) (eq : u (c.edge q) = d.edge q) :
    ∀ᶠ p in 𝓝 ((0, q) : FGStrip), (0 : ℝ) ≤ p.1 → u (c.e p) = d.e p := by
  obtain ⟨s, cs, conf⟩ := i.conformal w.toBasic v.toBasic
  filter_upwards [hc.compare hd w v i p t eq (cs.of_le w.low) False
    (fun y h => conf y (h.resolve_left id))] with y hy hz using (hy (.inr hz)).1

end Compare

lemma Valid.through {d : Collar M}
    (hc : c.Valid W r U) (hd : d.Valid W r U)
    (w : W.Local k U) (p : q ∈ c.base) (t : q ∈ d.base) (eq : c.edge q = d.edge q) :
    ∀ᶠ p in 𝓝 ((0, q) : FGStrip), c.e p = d.e p ∧ c.a p = d.a p := by
  have conf y : W.Conformal W id y 1 := by
    refine ⟨zero_lt_one, (one_mul _).symm, ?_⟩
    rw [id_eq, jac_id, Cone.pull_one, one_pow, Cone.scale_one]
  filter_upwards [hc.compare hd w w w.emb_id.toImm p t eq (s := fun _ => 1)
    (cdNear_of_cd (fun _ => cdAt_const)) True (fun y _ => conf y)] with y hy
  obtain ⟨e, a⟩ := hy (.inl trivial)
  exact ⟨e, by rw [← a, mul_one]⟩

/-! ## Compact collars -/

lemma compact [Nonempty M] [CurvatureAPI] [ConformalAPI]
    (w : W.Good k U) (lo : 6 ≤ r) (hi : r+8 ≤ k)
    {K} (Kc : IsCompact K) (Ks : K ⊆ W.dom U) :
    ∃ c : Collar M, c.Valid W r U ∧ InjOn c.e c.D ∧ c.SmoothUpgrade W ∧ K ⊆ c.base := by
  let I := {c : Collar M // c.Valid W r U ∧ c.SmoothUpgrade W}
  let F : Set FGStrip := Prod.mk 0 '' K
  have Kf : IsCompact F := Kc.image (continuous_const.prodMk continuous_id)
  have cover : F ⊆ ⋃ i : I, i.val.D := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Ks hq
    obtain ⟨c, hc, -, cs, m, -⟩ := exists_collar w.toLocal lo hi hx
    exact mem_iUnion.mpr ⟨⟨c, hc, cs⟩, m⟩
  let charts := fun i : I => fun p => (i.val.e p, i.val.a p)
  obtain ⟨g, glue⟩ := glue_germs_cover (f := charts) (fun i : I => i.property.1.openD) cover
    (by
      rintro _ ⟨q, _, rfl⟩ i j p t
      have x := i.property.1.param
      have y := j.property.1.param
      exact (i.property.1.through j.property.1 w.toLocal p t
        (w.injOn (x.maps p) (y.maps t) ((x.mark _ p).trans (y.mark _ t).symm))).mono
          fun _ h => Prod.ext h.1 h.2)
  let e := fun p => (g p).1
  let a := fun p => (g p).2
  obtain ⟨O, uo, reg⟩ := w.regularNear
  let matchAt (i : I) (p : FGStrip) :=
    p ∈ i.val.D ∧ e =ᶠ[𝓝 p] i.val.e ∧ a =ᶠ[𝓝 p] i.val.a
  let S : Set FGStrip := {p | e p ∈ O ∧ ∃ i, ∀ t ∈ uIcc (0 : ℝ) p.1, matchAt i (t, p.2)}
  have cover' : F ⊆ interior S := by
    rintro _ ⟨q, hq, rfl⟩
    have hp : (0, q) ∈ F := ⟨q, hq, rfl⟩
    obtain ⟨i, m⟩ := mem_iUnion.mp (cover hp)
    have hc := i.property.1
    have eq := glue _ hp i m
    have near : ∀ᶠ p in 𝓝 ((0, q) : FGStrip), matchAt i p := by
      filter_upwards [hc.openD.mem_nhds m, eq.eventuallyEq_nhds]
        with p m eq using ⟨m, eq.fun_comp Prod.fst, eq.fun_comp Prod.snd⟩
    have span : ∀ᶠ p in 𝓝 ((0, q) : FGStrip),
        ∀ t ∈ uIcc (0 : ℝ) p.1, matchAt i (t, p.2) := by
      refine Evolution.eventually_uIcc tendsto_const_nhds continuousAt_fst ?_
      intro t ht
      change t ∈ uIcc 0 0 at ht
      simp at ht
      subst t
      rw [← nhds_prod_eq]
      exact (continuousAt_snd.prodMk_nhds continuousAt_fst.snd).eventually near
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [near, span, (hc.cd_e m).continuousAt
      (reg.isOpen.mem_nhds (uo (hc.param.maps m).1))]
      with p ma sp ho using ⟨ma.2.1.self_of_nhds.symm ▸ ho, i, sp⟩
  have match' {p} (hp : p ∈ interior S) : ∃ i, matchAt i p := by
    obtain ⟨i, h⟩ := (interior_subset hp).2
    exact ⟨i, h _ right_mem_uIcc⟩
  have cd {p} (hp : p ∈ interior S) : CdAt FGStrip M (r+1) e p := by
    obtain ⟨i, m, eq, -⟩ := match' hp
    exact (i.property.1.cd_e m).congr_of_eventuallyEq eq
  have det {p} (hp : p ∈ interior S) : (jac FGStrip M e p).det ≠ 0 := by
    obtain ⟨i, m, eq, -⟩ := match' hp
    rw [jac_congr eq]
    exact i.property.1.det _ m
  have inj : InjOn e F := by
    have inv : LeftInvOn (fun x => (0, W.mark x)) e F := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨i, m, eq, -⟩ := match' (cover' ⟨q, hq, rfl⟩)
      exact Prod.ext rfl ((congrArg W.mark eq.self_of_nhds).trans (i.property.1.param.mark _ m))
    exact inv.injOn
  obtain ⟨V, vo, fv, iv⟩ := exists_open_injOn (A := interior S) Kf inj
    (fun _ hp => (cd (cover' hp)).continuousAt.continuousWithinAt)
    (fun _ hp => by
      obtain ⟨b, hb, eq, -⟩ := (cd (cover' hp)).local_inverse' le_add_self (det (cover' hp))
      exact ⟨b.source, mem_nhdsWithin_of_mem_nhds (b.open_source.mem_nhds hb), by rw [eq]; exact b.injOn⟩)
  let c : Collar M := ⟨V ∩ interior S, e, a⟩
  have op : IsOpen c.D := vo.inter isOpen_interior
  have ce : CdOn FGStrip M (r+1) e c.D := fun _ hp => (cd hp.2).cdWithinAt
  have ca : CdOn FGStrip line r a c.D := by
    intro p hp
    obtain ⟨i, m, -, eq⟩ := match' hp.2
    exact (((i.property.1.cd_a.cdAt (i.property.1.openD.mem_nhds m)).congr_of_eventuallyEq
      eq)).cdWithinAt
  have pos : ∀ p ∈ c.D, 0 < a p := by
    intro p hp
    obtain ⟨i, m, -, eq⟩ := match' hp.2
    rw [eq.self_of_nhds]
    exact i.property.1.pos _ m
  have mat' {p i} (h : matchAt i p) : (c.h W).mat p = (i.val.h W).mat p := by
    rw [mat, mat, (Mfd.pullback_congr (show c.e =ᶠ[𝓝 p] _ from h.2.1)
      (M := FGStrip) (N := M) W.h.mat).self_of_nhds, show c.a p = _ from h.2.2.self_of_nhds]
  have pr := (reg.of_le (le_self_add.trans hi)).pullback regStrip op
    (f := e) (fun _ hp => (interior_subset hp.2).1) ce (fun _ hp => det hp.2)
  refine ⟨c, ⟨lo, (le_self_add.trans hi).trans w.high,
      rescale_regular pr (ca.pow _) (fun p hp => pow_pos (pos p hp) _),
      ce, fun _ hp => det hp.2, ca, pos, ?_, ?_, ?_, ?_, ?_⟩, iv, ?_,
    fun q hq => ⟨fv ⟨q, hq, rfl⟩, cover' ⟨q, hq, rfl⟩⟩⟩
  · intro p hp
    obtain ⟨i, m, ee, ae⟩ := match' hp.2
    change a p * W.Ω (e p) = _
    rw [ee.self_of_nhds, ae.self_of_nhds]
    exact i.property.1.depth _ m
  · intro p hp z
    obtain ⟨i, m, ee, -⟩ := match' hp.2
    change e p ∈ U
    rw [ee.self_of_nhds]; exact i.property.1.maps _ m z
  · intro p hp
    obtain ⟨i, h⟩ := match' hp.2
    rw [mat' h]
    exact i.property.1.gauss _ h.1
  · apply IsParam.of_local (op.preimage (continuous_const.prodMk continuous_id))
    intro q hq
    obtain ⟨i, m, ee, -⟩ := match' hq.2
    exact ⟨_, _, i.property.1.param, m, ee.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)⟩
  · intro q hq
    obtain ⟨i, h⟩ := match' hq.2
    rw [gamma, mat' h]; exact i.property.1.gamma_zero _ h.1
  · intro S' w' z q hz span
    have endz := right_mem_Icc.mpr hz
    obtain ⟨i, m⟩ := (interior_subset (span z endz).1.2).2
    have sm := i.property.2 _ w' z q hz fun t ht => by
      have y := m t ((uIcc_of_le hz).symm ▸ ht)
      exact ⟨y.1, y.2.1.self_of_nhds ▸ ((span t ht).2 : e (t, q) ∈ S')⟩
    obtain ⟨-, ee, ae⟩ := m z right_mem_uIcc
    filter_upwards [sm, ee.eventuallyEq_nhds, ae.eventuallyEq_nhds]
      with _ h e' a' using ⟨h.1.congr_of_eventuallyEq e', h.2.congr_of_eventuallyEq a'⟩

end Collar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
