module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.Coordinates
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.VF.Flow
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelBasic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton

namespace OAI.MathematicalPhysics.NewtonianGravity

@[expose] public section

noncomputable section

namespace Two.Osc
open Set Filter Triple Geographic Symp NC
open scoped Topology Real FastNormed FastBox FastCoord FastExterior

/-- Chain direction, tuned for elaboration over large products. -/
@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt.oscPost {E F G : Type} [FastBox E]
    [FastBox F] [FastBox G]
    [Coord E] [Coord F] [Coord G] {x : E} {f : E → F} {g : F → G}
    (hf : NCAt f x) (hg : NCAt g (f x)) : NCAt (fun y => g (f y)) x := hg.comp hf

/-- Pairing, restated over FastBox instances to speed elaboration on large products. -/
lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.HasDerivAt.oscPair {E F : Type} [FastBox E]
    [FastBox F]
    {f : ℝ → E} {g : ℝ → F} {x : ℝ} {u : E} {v : F}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => (f t, g t)) (u, v) x := hf.prodMk hg

/-- Special case of the chain rule, with a named endpoint. -/
lemma deriv_post {E F : Type} [FastBox E] [FastBox F]
    {f : ℝ → E} {t : ℝ} {v : E} {g : E → F}
    (hf : HasDerivAt f v t) {x} (hg : DifferentiableAt ℝ g x) (he : f t = x) :
    HasDerivAt (g ∘ f) (fderiv ℝ g x v) t := by
  subst x
  exact hg.hasFDerivAt.comp_hasDerivAt t hf

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt.oscDiff {E F : Type} [FastBox E]
    [FastBox F] [Coord E] [Coord F]
    {f : E → F} {x : E} (hf : NCAt f x) : DifferentiableAt ℝ f x :=
  hf.analyticAt.differentiableAt

lemma diff_uncurry {E F G : Type} [FastBox E] [FastBox F] [FastBox G]
    {f : E → F → G} {p : E} {x : F}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, x)) : DifferentiableAt ℝ (f p) x :=
  hf.comp (f := fun x => (p, x)) x ((differentiableAt_const p).prodMk differentiableAt_id)

private lemma continuousAt_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {x : E} {g h : E → ℝ}
    (hg : AnalyticAt ℝ g x)
    (he : ∀ᶠ y in 𝓝 x, h y = fderiv ℝ g y v) :
    ContinuousAt h x :=
  (hg.fderiv.continuousAt.clm_apply continuousAt_const).congr_of_eventuallyEq he

section

-- Product operations, again tuned for large products.
variable {E F G : Type}
  [FastBox E] [FastBox F] [FastBox G]
  [Coord E] [Coord F] [Coord G]
  {x : E} {r : E → F × G}

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt.oscFst (hr : NCAt r x) :
    NCAt (fun z => (r z).1) x := hr.fst

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt.oscSnd (hr : NCAt r x) :
    NCAt (fun z => (r z).2) x := hr.snd

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt.oscPair {f : E → F} {g : E → G}
    (hf : NCAt f x) (hg : NCAt g x) : NCAt (fun z => (f z, g z)) x := hf.pair hg

end

namespace Outer

variable {d : ℕ}

lemma nc_flow {p : Param d} {t : ℝ} {z : Pair d}
    (ht : t ∈ (vf p).times z) :
    (∀ᶠ u in 𝓝 (p, t, z), u.2.1 ∈ (vf u.1).times u.2.2) ∧
    NCAt (fun u => (vf u.1).flow u.2.1 u.2.2) (p, t, z) := by
  have hm (r) (hr : r ∈ uIcc 0 t) :=
    (vf p).flow_mem ((vf p).uIcc_subset_times ht hr)
  exact VF.ncAt_flow_param vf ht (fun r hr => isOpen_dom.mem_nhds (hm r hr))
    (fun r hr => nc_vec (hm r hr))

end Outer

/-! ## Regularity on valid domain -/

namespace Core
variable {s : Split} {u : Core}

lemma nc_σ : NCAt σ u := NCAt.id.oscFst
lemma nc_m : NCAt m u := NCAt.id.oscSnd.oscFst.oscFst
lemma nc_p : NCAt p u := NCAt.id.oscSnd.oscFst.oscSnd.oscFst
lemma nc_L : NCAt L u := NCAt.id.oscSnd.oscFst.oscSnd.oscSnd.oscFst
lemma nc_z : NCAt z u := NCAt.id.oscSnd.oscFst.oscSnd.oscSnd.oscSnd.oscFst
lemma nc_b : NCAt b u := NCAt.id.oscSnd.oscFst.oscSnd.oscSnd.oscSnd.oscSnd
lemma nc_c : NCAt c u := NCAt.id.oscSnd.oscSnd.oscFst
lemma nc_d : NCAt d u := NCAt.id.oscSnd.oscSnd.oscSnd

private lemma nc_two : NCAt (fun _ => (2 : ℝ)) u := by nc

namespace Valid

variable (hu : u.Valid s)
include hu

lemma k_pos : 0 < u.k s := s.k_pos hu.mass

lemma κ_pos : 0 < u.κ s := s.kappa_pos hu.mass

lemma factor_pos : 0 < u.factor s :=
  div_pos (add_pos hu.a_pos (div_pos hu.k_pos hu.L_pos)) (mul_pos zero_lt_two hu.L_pos)

lemma nc_k : NCAt (k s) u := (s.ncAt_k hu.mass).comp nc_m

lemma nc_κ : NCAt (κ s) u := (s.ncAt_kappa hu.mass).comp nc_m

lemma nc_rays : NCAt (fun u => rays u.z) u := hu.lat.nc_rays.comp nc_z

lemma nc_ν : NCAt ν u := hu.nc_rays.oscFst.oscFst
lemma nc_lam : NCAt lam u := hu.nc_rays.oscFst.oscSnd
lemma nc_g : NCAt g u := hu.nc_rays.oscSnd.oscFst
lemma nc_l : NCAt l u := hu.nc_rays.oscSnd.oscSnd

lemma nc_D : NCAt (D s) u :=
  ((nc_p.pow 2).div_const nc_two).add
    (((hu.nc_k.pow 2).neg.div (nc_two.mul (nc_L.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hu.L_pos.ne'))).add nc_b)

lemma nc_centrifugal : NCAt centrifugal u :=
  hu.nc_lam.norm_sq.div_const nc_two

lemma nc_A : NCAt (A s) u :=
  ((((nc_p.pow 2).div_const nc_two).add nc_b).sub (hu.nc_κ.mul nc_σ)).add
    ((nc_σ.pow 2).mul hu.nc_centrifugal)

lemma nc_a : NCAt (a s) u :=
  (nc_two.mul hu.nc_A).sqrt (mul_pos zero_lt_two hu.pos).ne'

lemma nc_delta : NCAt delta u :=
  Kepler.ncAt_oscDelta nc_L hu.nc_l hu.momentum

lemma nc_q : NCAt (q s) u :=
  (hu.nc_a.inv hu.a_pos.ne').smul ((((nc_L.mul nc_c).add hu.nc_delta).smul hu.nc_g).add
    (nc_d.smul hu.nc_l))

lemma nc_rho : NCAt (rho s) u :=
  (nc_L.add (hu.nc_delta.mul nc_c)).div hu.nc_a hu.a_pos.ne'

lemma nc_tau : NCAt (tau s) u :=
  (hu.nc_delta.mul nc_d).div (hu.nc_a.pow 2) (pow_ne_zero _ hu.a_pos.ne')

lemma nc_vel : NCAt vel u :=
  (nc_p.smul hu.nc_ν).add (nc_σ.smul hu.nc_lam)

lemma nc_outer_arg :
    NCAt (fun u => ((u.κ s, u.σ, u.ν), u.tau s, (0 : V 3), u.vel)) u :=
  (hu.nc_κ.oscPair (nc_σ.oscPair hu.nc_ν)).oscPair (hu.nc_tau.oscPair (.oscPair .zero hu.nc_vel))

lemma nc_corr : NCAt (corr s) u :=
  hu.nc_outer_arg.oscPost (Outer.nc_flow hu.time).2

lemma nc_scaled : NCAt (Core.scaled s) u :=
  hu.nc_ν.add (nc_σ.smul hu.nc_corr.oscFst)

lemma nc_dom_arg : NCAt (fun u => (u.m, u.σ, u.scaled s, u.q s)) u :=
  nc_m.oscPair (nc_σ.oscPair (hu.nc_scaled.oscPair hu.nc_q))

lemma nc_tide : NCAt (tide s) u :=
  (hu.nc_dom_arg.oscPost (s.ncAt_outerRem hu.mass hu.scaled hu.dom)).neg

lemma nc_factor : NCAt (factor s) u :=
  (hu.nc_a.add (hu.nc_k.div nc_L hu.L_pos.ne')).div
    (nc_two.mul nc_L) (mul_ne_zero two_ne_zero hu.L_pos.ne')

lemma nc_F : NCAt (F s) u :=
  hu.nc_centrifugal.add (nc_σ.mul ((hu.nc_factor.mul hu.nc_rho).mul hu.nc_tide))

lemma nc_K : NCAt (K s) u :=
  (hu.nc_D.sub (hu.nc_κ.mul nc_σ)).add ((nc_σ.pow 2).mul hu.nc_F)

lemma nc_outer (hne : u.σ ≠ 0) : NCAt (outer s) u :=
  (((nc_σ.inv hne).smul hu.nc_ν).oscPair .zero).add hu.nc_corr

lemma continuousAt_sep (t : Split) : ContinuousAt (fun v => v.sep s t) u := by
  have hc := (s.ncAt_changeQ t hu.mass 3).comp nc_m
  exact (hc.clm_apply (hu.nc_scaled.oscPair (nc_σ.smul hu.nc_q))).oscSnd.continuousAt.norm

lemma eventually : ∀ᶠ v in 𝓝 u, Valid s v := by
  filter_upwards [nc_z.continuousAt (isOpen_lat.mem_nhds hu.lat),
    hu.nc_l.continuousAt.norm.eventually_lt nc_L.continuousAt hu.momentum,
    hu.nc_A.continuousAt.eventually (lt_mem_nhds hu.pos),
    hu.nc_outer_arg.continuousAt.eventually (Outer.nc_flow hu.time).1,
    hu.nc_scaled.continuousAt.eventually_ne hu.scaled,
    hu.nc_dom_arg.continuousAt.eventually
      ((s.isOpen_outerDom_joint 3).mem_nhds ⟨hu.mass, hu.dom⟩)]
    with v hl hm hp ht hs hd
  exact ⟨hd.1, hl, hm, hp, ht, hs, hd.2⟩

lemma diff_K : DifferentiableAt ℝ (K s) u :=
  hu.nc_K.analyticAt.differentiableAt

lemma hasDerivAt_s :
    HasDerivAt (fun σ => K s (σ, u.2)) (fderiv ℝ (K s) u (1, 0)) u.σ :=
  deriv_post (HasDerivAt.oscPair (hasDerivAt_id' _) (hasDerivAt_const _ _)) hu.diff_K rfl

lemma hasDerivAt_L :
    HasDerivAt (fun L => K s (u.atL L)) (fderiv ℝ (K s) u (0, (0, 0, 1, 0), 0)) u.L := by
  have h : HasDerivAt u.atL (0, (0, 0, 1, 0), 0) u.L :=
    HasDerivAt.oscPair (hasDerivAt_const _ u.σ)
      (HasDerivAt.oscPair (HasDerivAt.oscPair (hasDerivAt_const _ u.m)
        (HasDerivAt.oscPair (hasDerivAt_const _ u.p)
        (HasDerivAt.oscPair (hasDerivAt_id' _) (hasDerivAt_const _ (u.z, u.b)))))
        (hasDerivAt_const _ _))
  exact deriv_post h hu.diff_K rfl

lemma continuousAt_ds : ContinuousAt (ds s) u :=
  continuousAt_partial (1, 0) hu.nc_K.analyticAt
    (hu.eventually.mono fun _ hv => hv.hasDerivAt_s.deriv)

lemma continuousAt_dL : ContinuousAt (dL s) u :=
  continuousAt_partial (0, (0, 0, 1, 0), 0) hu.nc_K.analyticAt
    (hu.eventually.mono fun _ hv => hv.hasDerivAt_L.deriv)

end Valid

lemma Nice.eventually (hu : u.Nice s) : ∀ᶠ v in 𝓝 u, Nice s v := by
  have ha := hu.toValid
  have hc := (nc_σ (u := u)).continuousAt
  have he : ∀ᶠ v in 𝓝 u, ∀ t, t ≠ s → v.σ < v.sep s t :=
    eventually_all.mpr fun t => eventually_all.mpr fun h =>
      hc.eventually_lt (ha.continuousAt_sep t) (hu.other t h)
  filter_upwards [ha.eventually,
    hc.eventually_lt ha.nc_scaled.continuousAt.norm hu.far, he,
    ha.continuousAt_ds.eventually (gt_mem_nhds hu.ds_neg),
    ha.continuousAt_dL.eventually (lt_mem_nhds hu.dL_pos)]
  exact fun _ => Nice.mk

/-! ## At σ = 0 -/

lemma K_zero (hσ : u.σ = 0) : u.K s = u.D s := by
  rw [K, hσ, mul_zero, sub_zero, sq, zero_mul, zero_mul, add_zero]

lemma F_zero (hσ : u.σ = 0) : u.F s = u.centrifugal := by
  rw [F, hσ, zero_mul, add_zero]

lemma A_zero (hσ : u.σ = 0) : u.A s = u.p ^ 2 / 2 + u.b := by
  rw [A, hσ, mul_zero, sub_zero, sq (0 : ℝ), zero_mul, zero_mul, add_zero]

lemma scaled_zero (hσ : u.σ = 0) : u.scaled s = u.ν := by
  rw [scaled, hσ, zero_smul, add_zero]

lemma vel_zero (hσ : u.σ = 0) : u.vel = u.p • u.ν := by
  rw [vel, hσ, zero_smul, add_zero]

lemma ν_ne (u : Core) : u.ν ≠ 0 :=
  norm_ne_zero_iff.mp ((show ‖u.ν‖ = 1 from (rays_valid u.z).1.1) ▸ one_ne_zero)

lemma corr_zero (hσ : u.σ = 0) :
    u.corr s = (u.tau s • u.vel, u.vel) := by
  rw [corr, outerVF, hσ]
  exact (Outer.flow_at_zero _ (ν_ne u) _ _).2

lemma Valid.dL_zero (hu : u.Valid s) (hσ : u.σ = 0) : u.dL s = (pole s).freq u.m u.L := by
  have he : (fun L => K s (u.atL L)) =
      (fun L => u.p ^ 2 / 2 + ((pole s).e u.m L + u.b)) :=
    funext fun L => (u.atL L).K_zero hσ
  rw [dL, he]
  exact ((((pole s).hasDerivAt_e hu.L_pos.ne').add_const _).const_add _).deriv

private lemma deriv_zero (D k : ℝ) (F : ℝ → ℝ) (h : DifferentiableAt ℝ F 0) :
    deriv (fun σ => D - k * σ + σ ^ 2 * F σ) 0 = -k := by
  have hd : HasDerivAt (fun σ => σ ^ 2) (0 : ℝ) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  refine HasDerivAt.deriv ?_
  refine (((hasDerivAt_const (0 : ℝ) D).sub ((hasDerivAt_id' _).const_mul k)).add
    (hd.mul h.hasDerivAt)).congr_deriv ?_
  simp

lemma Valid.ds_zero (hu : u.Valid s) (hσ : u.σ = 0) : u.ds s = -u.κ s := by
  have h := deriv_post (HasDerivAt.oscPair (hasDerivAt_id' u.σ) (hasDerivAt_const _ u.2))
    hu.nc_F.analyticAt.differentiableAt rfl
  rw [ds, hσ]
  exact deriv_zero (u.D s) (u.κ s) (fun σ => F s (σ, u.2)) (hσ ▸ h.differentiableAt)

lemma nice_zero (hσ : u.σ = 0) (hm : u.m.Pos) (hz : LatitudeOK u.z)
    (hL : ‖u.l‖ < u.L) (hp : 0 < u.p ^ 2 / 2 + u.b) :
    u.Nice s := by
  have hn := ν_ne u
  have hs : u.scaled s ≠ 0 := by rwa [scaled_zero hσ]
  have hu : u.Valid s := by
    refine ⟨hm, hz, hL, ?_, ?_, hs, ?_⟩
    · rwa [A_zero hσ]
    · rw [outerVF, hσ]
      exact (Outer.flow_at_zero _ hn _ _).1
    · rw [hσ]
      exact (s.mem_outerDom_zero hm).mpr hs
  refine ⟨hu, ?_, fun t ht => ?_, ?_, ?_⟩
  · rwa [hσ, norm_pos_iff]
  · rw [sep, hσ, zero_smul, norm_pos_iff]
    exact s.changeQ_snd_ne_zero hm ht hs
  · rw [hu.ds_zero hσ, neg_lt_zero]
    exact hu.κ_pos
  · rw [hu.dL_zero hσ]
    exact (pole s).freq_pos hu.k_pos hu.L_pos

end Core

/-! ## Passing to raw and Peel variables -/

lemma nc_trig {θ : ℝ} : NCAt trig θ := NCAt.id.cos.oscPair NCAt.id.sin

lemma nc_raw {u : ℝ × X} : NCAt (Function.uncurry raw) u := by
  have hi := NCAt.id (x := u)
  exact (hi.oscFst.oscPair hi.oscSnd.oscFst.oscSnd).oscPair hi.oscSnd.oscSnd

lemma nc_shape {x : X} : NCAt shape x := by
  have hi := NCAt.id (x := x)
  have he := hi.oscSnd
  have hw := he.oscFst
  exact hi.oscFst.oscFst.oscPair (hi.oscFst.oscSnd.oscPair (hw.oscFst.oscSnd.oscPair
    (hw.oscSnd.oscPair he.oscSnd.oscSnd)))

lemma nc_pose {x : X} : NCAt pose x :=
  nc_shape.oscPair (nc_trig.comp NCAt.id.oscSnd.oscFst.oscFst.oscFst)

namespace Raw

variable {s : Split} {m : M} {y : Raw}

lemma nc_r : NCAt r y := NCAt.id.oscFst.oscFst
lemma nc_p : NCAt p y := NCAt.id.oscFst.oscSnd
lemma nc_θ : NCAt θ y := NCAt.id.oscSnd.oscFst.oscFst.oscFst
lemma nc_L : NCAt L y := NCAt.id.oscSnd.oscFst.oscFst.oscSnd
lemma nc_z : NCAt z y := NCAt.id.oscSnd.oscFst.oscSnd
lemma nc_t : NCAt t y := NCAt.id.oscSnd.oscSnd.oscFst
lemma nc_b : NCAt b y := NCAt.id.oscSnd.oscSnd.oscSnd

namespace Good

variable (hy : Good s m y)
include hy

lemma valid : (y.toCore m).Valid s := hy.nice.toValid

lemma σ_pos : 0 < (y.toCore m).σ := inv_pos.mpr hy.pos

lemma mass : m.Pos := hy.valid.mass

lemma nc_toCore : NCAt (Function.uncurry toCore) (m, y) := by
  have hi := NCAt.id (x := (m, y))
  have hk := hi.oscSnd
  have ht : NCAt (Function.uncurry toPoint) (m, y) :=
    (hi.oscFst.oscPair hk.oscFst.oscSnd).oscPair hk.oscSnd
  exact ((nc_r.comp hk).inv hy.pos.ne').oscPair (nc_pose.comp ht)

lemma nc_K : NCAt (Function.uncurry (K s)) (m, y) :=
  hy.nc_toCore.oscPost hy.valid.nc_K

lemma nc_clock : NCAt (Function.uncurry (clock s)) (m, y) :=
  (nc_t.comp NCAt.id.oscSnd).add (hy.nc_toCore.oscPost hy.valid.nc_tau)

lemma nc_outer : NCAt (Function.uncurry (outer s)) (m, y) :=
  hy.nc_toCore.oscPost (hy.valid.nc_outer hy.σ_pos.ne')

lemma diff_toCore : DifferentiableAt ℝ (toCore m) y := diff_uncurry hy.nc_toCore.oscDiff

lemma diff_K : DifferentiableAt ℝ (K s m) y := diff_uncurry hy.nc_K.oscDiff

end Good

/-! ## Direction signs -/

lemma ext_symp : IsSymp (Peel.extForm Osc.form) :=
  ((isSymp_canon ℝ).prodForm isSymp_form).prodForm (isSymp_canon ℝ)

lemma symp : IsSymp form :=
  (isSymp_canon ℝ).prodForm ext_symp

lemma form_θ (w : Raw) : form w (0, ((0, 1), 0), 0) = w.θ := by
  rw [form, prodForm_apply_inr, Peel.extForm, prodForm_apply_inl, Peel.stateForm,
    prodForm_apply_inl, canon_real_apply, zero_mul, mul_one, sub_zero]

lemma form_p (w : Raw) : form w ((1, 0), 0) = -w.p := by
  rw [form, prodForm_apply_inl, canon_real_apply, mul_zero, one_mul, zero_sub]

lemma form_field : form (y.field s m) = fderiv ℝ (K s m) y :=
  symp.apply_ham_const _ _

lemma Good.θ_pos (hy : Good s m y) : 0 < (y.field s m).θ := by
  let c : ℝ → Raw := fun L => (y.1, ((y.θ, L), y.z), y.2.2)
  have hd : HasDerivAt c (0, ((0, 1), 0), 0) y.L :=
    HasDerivAt.oscPair (hasDerivAt_const _ _) (HasDerivAt.oscPair
      (HasDerivAt.oscPair (HasDerivAt.oscPair (hasDerivAt_const _ _) (hasDerivAt_id' _))
      (hasDerivAt_const _ _)) (hasDerivAt_const _ _))
  rw [← form_θ, form_field, ← (deriv_post hd hy.diff_K rfl).deriv]
  exact hy.nice.dL_pos

lemma Good.p_neg (hy : Good s m y) : (y.field s m).p < 0 := by
  let c : ℝ → Raw := fun r => ((r, y.p), y.2)
  have hd : HasDerivAt c ((1, 0), 0) y.r :=
    HasDerivAt.oscPair (HasDerivAt.oscPair (hasDerivAt_id' _) (hasDerivAt_const _ _))
      (hasDerivAt_const _ _)
  let u := y.toCore m
  have hs : HasDerivAt (fun σ => Core.K s (σ, u.2)) (u.ds s) (y.r)⁻¹ :=
    hy.valid.hasDerivAt_s.differentiableAt.hasDerivAt
  have hc : HasDerivAt (K s m ∘ c) (u.ds s * -(y.r ^ 2)⁻¹) y.r :=
    hs.comp y.r (hasDerivAt_inv hy.pos.ne')
  rw [← neg_pos, ← form_p, form_field, (deriv_post hd hy.diff_K rfl).unique hc]
  exact mul_pos_of_neg_of_neg hy.nice.ds_neg
    (neg_lt_zero.mpr (inv_pos.mpr (pow_pos hy.pos _)))

end Raw

/-! ## A regraphing principle

Both gauges we need (peeling and waves) regraph a regular energy constraint,
taking a scalar variable as time. Here is an intrinsic criterion: show the
pullback identity, including the time cross terms giving the proposed dynamics.
It guarantees the gauge evolution really tracks the original dynamics.
The proof uses the fact that the original field is tangent to the graph, by
the dimension and energy constraint, then pairs with transverse directions.
-/

section

variable {E F : Type} [FastBox E] [FastBox F]

/-- Local gauge test. `E` is the space transverse to the time direction in the
gauge, `F` is the ambient phase space with energy constraint `K = 0`. Gauge
time is the first variable, read by `τ` on tangents. Gauge dynamics is specified
by the vector `v` (at the given point). -/
structure Gauge (Ω : Bil E) (ω : Bil F) (K : F → ℝ) (τ : F → ℝ)
    (f : ℝ × E → F) (x : ℝ × E) (v : E) : Prop where
  diff : DifferentiableAt ℝ f x
  constraint : ∀ᶠ y in 𝓝 x, K (f y) = 0
  read (u) : τ (fderiv ℝ f x u) = u.1
  pull (u w) :
    ω (fderiv ℝ f x u) (fderiv ℝ f x (0, w)) = Ω u.2 w - u.1 * Ω v w

namespace Gauge

variable {Ω : Bil E} {ω : Bil F} {K τ : F → ℝ} {f : ℝ × E → F} {x : ℝ × E} {v : E}

variable (h : Gauge Ω ω K τ f x v)
include h

lemma preserves : Preserves Ω ω (fderiv ℝ (fun y => f (x.1, y)) x.2) := by
  rw [fderiv_slice_right h.diff]
  intro u w
  change ω (fderiv ℝ f x (0, u)) (fderiv ℝ f x (0, w)) = _
  rw [h.pull, zero_mul, sub_zero]

private lemma τ_zero : τ 0 = 0 := by
  simpa only [map_zero, Prod.fst_zero] using h.read 0

private lemma injective (hΩ : IsSymp Ω) : Function.Injective (fderiv ℝ f x) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have hs : u.1 = 0 := by rw [← h.read u, hu, h.τ_zero]
  refine Prod.ext hs (hΩ.eq_zero fun z => ?_)
  have hp := h.pull u z
  rw [hu, map_zero, hs, zero_mul, sub_zero] at hp
  exact hp.symm

private lemma tangent (hk : DifferentiableAt ℝ K (f x)) (u) :
    fderiv ℝ K (f x) (fderiv ℝ f x u) = 0 := by
  have he : K ∘ f =ᶠ[𝓝 x] fun _ => 0 := h.constraint
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hk h.diff,
    he.fderiv_eq, fderiv_const_apply]
  rfl

open Module

private lemma range_eq (hΩ : IsSymp Ω) (hd : finrank ℝ F = finrank ℝ (ℝ × E) + 1)
    (hk : DifferentiableAt ℝ K (f x)) (hn : fderiv ℝ K (f x) ≠ 0) :
    (fderiv ℝ f x).toLinearMap.range = (fderiv ℝ K (f x)).toLinearMap.ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u, rfl⟩
    exact h.tangent hk u
  · rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ f x).toLinearMap) (h.injective hΩ)]
    apply Nat.le_of_lt_succ
    apply lt_of_lt_of_eq _ hd
    apply Submodule.finrank_lt
    rw [Ne, LinearMap.ker_eq_top]
    exact fun he => hn (ContinuousLinearMap.ext fun z => DFunLike.congr_fun he z)

/-- Tangent of gauge dynamics in terms of the ambient field. -/
lemma lift (hΩ : IsSymp Ω) (hω : IsSymp ω)
    (hd : finrank ℝ F = finrank ℝ (ℝ × E) + 1)
    (hk : DifferentiableAt ℝ K (f x))
    {X : F} (hX : ω X = fderiv ℝ K (f x)) (ht : τ X ≠ 0) :
    fderiv ℝ f x (1, v) = (τ X)⁻¹ • X := by
  have hn : fderiv ℝ K (f x) ≠ 0 := by
    intro he
    have hz : X = 0 := hω.eq_zero fun z => DFunLike.congr_fun (hX.trans he) z
    exact ht (hz ▸ h.τ_zero)
  have hm : X ∈ (fderiv ℝ f x).toLinearMap.range := by
    rw [h.range_eq hΩ hd hk hn]
    change fderiv ℝ K (f x) X = 0
    rw [← hX, hω.skew.self]
  obtain ⟨u, hu⟩ := hm
  change fderiv ℝ f x u = X at hu
  have hs : u.1 = τ X := by rw [← h.read u, hu]
  have he : u = τ X • (1, v) := by
    refine Prod.ext (hs.trans (mul_one _).symm) (hΩ.ext_right fun w => ?_)
    have hp := h.pull u w
    rw [hu, hX, h.tangent hk, hs] at hp
    rw [Prod.smul_snd, map_smul]
    exact sub_eq_zero.mp hp.symm
  rw [he, map_smul] at hu
  exact (inv_smul_eq_iff₀ ht).mpr hu.symm |>.symm

end Gauge
end

theorem Gauge.raw_lift {s : Split} {m : M} {τ : Raw → ℝ}
    {f : ℝ × Peel.Ext Z → Raw} {x v}
    (h : Gauge (Peel.extForm form) Raw.form (Raw.K s m) τ f x v)
    (hg : Raw.Good s m (f x))
    (ht : τ ((f x).field s m) ≠ 0) :
    fderiv ℝ f x (1, v) = (τ ((f x).field s m))⁻¹ • (f x).field s m := by
  refine h.lift Raw.ext_symp Raw.symp ?_ hg.diff_K Raw.form_field ht
  unfold Raw Pair
  conv_rhs => rw [Module.finrank_prod]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  exact (add_assoc ..).trans (add_comm ..)

/-! ## Scalar implicit function helpers for exteriors -/

section

variable {E : Type} [FastBox E] [Coord E]

/-- Implicit branch through y at x. The unknown stands first in f. -/
structure Solves (f : ℝ × E → ℝ) (g : E → ℝ) (x : E) (y : ℝ) : Prop where
  center : g x = y
  nc : NCAt g x
  eqn : ∀ᶠ u in 𝓝 x, f (g u, u) = 0
  unique : ∀ᶠ z in 𝓝 (y, x), f z = 0 → g z.2 = z.1

lemma solves_near {f : ℝ × E → ℝ} {ref : E → ℝ} {x : E} {y : ℝ}
    (hf : NCAt f (y, x)) (hr : Tendsto ref (𝓝 x) (𝓝 y))
    (he : f (y, x) = 0) (hd : deriv (fun s => f (s, x)) y ≠ 0) :
    Solves f (fun u => rootNear (fun s => f (s, u)) (ref u)) x y := by
  have h : NCAt (fun p : E × ℝ => f (p.2, p.1)) (x, y) :=
    ((NCAt.id (x := (x, y))).oscSnd.oscPair NCAt.id.oscFst).oscPost hf
  obtain ⟨hc, hn, hs, hu⟩ := h.implicit_near he (fderiv_isInvertible_real hd) hr
  refine ⟨hc, hn, hs, ?_⟩
  exact (((continuous_snd.prodMk continuous_fst).tendsto (y, x)).eventually hu).mono
    fun _ hz => hz.mp

lemma Solves.eventually {f : ℝ × E → ℝ} {g : E → ℝ} {x : E} {y : ℝ}
    (h : Solves f g x y) : ∀ᶠ u in 𝓝 x, Solves f g u (g u) := by
  have hu := h.unique
  rw [← h.center] at hu
  filter_upwards [h.nc.eventually, h.eqn.eventually_nhds,
    (h.nc.continuousAt.prodMk continuousAt_id).eventually hu.eventually_nhds]
  exact fun _ => Solves.mk rfl

end

end Two.Osc

end

end

end OAI.MathematicalPhysics.NewtonianGravity
