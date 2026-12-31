module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Adapter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ZoomAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Gas flow proofs

The driver specified in the gas flow API is obtained by projecting
the paced ray motion. The long-time estimates come from chamber
damping; independently the short-time estimates use the generic
tame ODE calculus.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion

set_option autoImplicit false

section
open scoped VacuumCollapse.Extensions.Matrix
open Driver Cyl Timer Ultra Real Set Filter Function Render
open Bichar hiding domain
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

def weight (z : Pt) := 2 * ell z.1 + 4 * ell z.2

def costJ (z y : Pt) := exp (weight y - weight z)

def d : Driver where
  w := Timer.w
  band := 1 / 32
  pace := pace
  flow := φ
  J g t z := costJ z (ψ g t z)

variable {g : Fabric} {z : Pt} {r : ℝ}

theorem weight_scaleP (hz : Dom z) (hr : 0 < r) :
    weight (scaleP r z) = weight z + 4 * log r := by
  rw [weight, weight, scaleP, ell_scale hz.p hr]
  ring

theorem weight_scale (hz : Dom z) (hr : 0 < r) :
    weight (scale r z) = weight z + 2 * log r := by
  rw [weight, weight, scale_apply, ell_scale hz.x hr]
  ring

theorem J_def (g : Fabric) (t : ℝ) (z : Pt) :
    d.J g t z = exp (weight (ψ g t z) - weight z) := rfl

theorem cd_weight {k : ℕ∞ω} (hz : Dom z) : ContDiffAt ℝ k weight z :=
  (contDiffAt_const.mul ((contDiffAt_ell hz.x).comp z contDiffAt_fst)).add
    (contDiffAt_const.mul ((contDiffAt_ell hz.p).comp z contDiffAt_snd))

theorem vf_x (g : Fabric) (z : Pt) : (vf g z).1 = (d.field g z).1 := by
  rw [vf, Prod.smul_fst, jump, mul_smul]; rfl

theorem Basic.vf_p (h : Basic g) (hz : Dom z) :
    (vf g z).2 = pace g z • Gas.push (met g z.1) (Gas.jet (met g) z.1) z.2 := by
  have hm := h.regular hz.x
  rw [vf, Prod.smul_snd, jump, mul_smul,
    Gas.push_jet (hm.cd.differentiableAt (by decide)) hm.sliced_near hz.p]

theorem project_p (r : ℝ) (z : Pt) : (project r z).2 = r • dir z.2 := by
  simp [project, scaleP, dir, div_eq_mul_inv, mul_smul]

namespace Strong
variable (h : Strong g)
include h

theorem deriv_zero (hz : Dom z) : HasDerivAt (fun s => ψ g s z) (vf g z) 0 := by
  simpa [ψ_zero] using h.ψ_deriv hz 0

theorem deriv_flow_zero (hz : Dom z) :
    HasDerivAt (fun s => φ g s z) (d.field g z) 0 := by
  suffices hp : HasDerivAt (fun s => (φ g s z).2) (d.field g z).2 0 by
    exact (show HasDerivAt (fun s => (ψ g s z).1) (d.field g z).1 0 from by
      rw [← vf_x]; exact deriv_fst (h.deriv_zero hz)).prodMk hp
  have hp := deriv_snd (h.deriv_zero hz)
  have hd := (differentiableAt_dir (h.ψ_dom hz 0).p).hasFDerivAt.comp_hasDerivAt 0 hp
  rw [ψ_zero, h.vf_p hz, map_smul, Gas.fderiv_dir_push _ _ hz.p, Gas.turn_dir _ _ hz.p] at hd
  have hd' := hd.const_smul (rad z.2)
  rw [smul_comm, smul_inv_smul₀ hz.rp.ne'] at hd'
  simp only [φ, project_p]
  exact hd'

theorem deriv_flow (hz : Dom z) (t : ℝ) :
    HasDerivAt (fun s => φ g s z) (d.field g (φ g t z)) t := by
  have a := h.deriv_flow_zero (h.φ_dom hz t)
  rw [← sub_self t] at a
  simpa only [← h.φ_add hz, sub_add_cancel] using a.comp_sub_const t t

theorem J_scaleP (hz : Dom z) (hr : 0 < r) (t : ℝ) :
    d.J g t (scaleP r z) = d.J g t z := by
  rw [J_def, h.ψ_scaleP hz hr, weight_scaleP (h.ψ_dom hz t) hr, weight_scaleP hz hr,
    add_sub_add_right_eq_sub, J_def]

theorem J_scale (hz : Dom z) (j : ℤ) (t : ℝ) :
    d.J g t (scale (dya j) z) = d.J (recenter j g) t z := by
  rw [J_def, h.ψ_scale hz, weight_scale ((h.shift j).ψ_dom hz t) (dpos j),
    weight_scale hz (dpos j), add_sub_add_right_eq_sub, J_def]

theorem J_add (hz : Dom z) (t s : ℝ) :
    d.J g (t + s) z = d.J g t (φ g s z) * d.J g s z := by
  rw [φ, project, h.J_scaleP (h.ψ_dom hz s) (div_pos hz.rp (h.ψ_dom hz s).rp)]
  rw [J_def, J_def, J_def, h.ψ_add hz, ← exp_add, sub_add_sub_cancel]

theorem deriv_weight (hz : Dom z) :
    HasDerivAt (fun t => weight (ψ g t z)) (pace g z * rate g z) 0 := by
  have hp := h.ψ_dom hz 0
  have dx := ((differentiableAt_rad hp.x).hasFDerivAt.comp_hasDerivAt 0
    (deriv_fst (h.deriv_zero hz))).log (by exact hp.rx.ne')
  have dp := ((differentiableAt_rad hp.p).hasFDerivAt.comp_hasDerivAt 0
    (deriv_snd (h.deriv_zero hz))).log (by exact hp.rp.ne')
  simp only [Function.comp_apply, ψ_zero] at dp dx
  rw [h.vf_p hz, map_smul, Gas.fderiv_rad_push _ _ hz.p] at dp

  rw [vf, Prod.smul_fst, jump, map_smul, fderiv_rad hz.x] at dx
  refine ((dx.const_mul 2).add (dp.const_mul 4)).congr_deriv ?_
  symm
  rw [rate, Gas.rate, smul_eq_mul, smul_eq_mul]
  field_simp [hz.rx.ne', hz.rp.ne']

theorem deriv_J_zero (hz : Dom z) :
    HasDerivAt (fun t => d.J g t z) (pace g z * rate g z) 0 := by
  simp only [J_def]
  simpa only [ψ_zero, sub_self, exp_zero, one_mul] using
    ((h.deriv_weight hz).sub_const (weight z)).exp

theorem deriv_J (hz : Dom z) (t : ℝ) :
    HasDerivAt (fun s => d.J g s z)
      (pace g (φ g t z) * rate g (φ g t z) * d.J g t z) t := by
  have a := h.deriv_J_zero (h.φ_dom hz t)
  rw [← sub_self t] at a
  simpa only [← h.J_add hz, sub_add_cancel] using (a.comp_sub_const t t).mul_const (d.J g t z)

theorem ready : d.Ready g where
  base := h.base
  cd := h.cd
  pace_pos _ hz := h.pace_pos (dom hz)
  cd_pace cd _ hz := h.cd_pace (dom hz) (WithTop.coe_le_coe.mpr le_top) (cd _ hz.1)
  w_nonneg_deriv _ hz := by
    rw [← vf_x]
    exact (h.forward (dom hz)).dw
  w_unit_deriv _ hz hu := by
    rw [← vf_x]
    change fderiv ℝ Timer.w _ _ = _
    rw [form_band hz.1 hu]
    exact h.unit (dom hz)
  flow_mem _ hz t := (h.φ_dom (dom hz) t).mem
  flow_rad _ hz := h.φ_rad (dom hz)
  J_pos _ _ _ := exp_pos _
  flow_zero _ hz := φ_zero _ (dom hz)
  J_zero _ _ := by rw [J_def, ψ_zero, sub_self, exp_zero]
  flow_add _ hz := h.φ_add (dom hz)
  J_add _ hz := h.J_add (dom hz)
  flow_deriv _ hz := h.deriv_flow (dom hz)
  J_deriv _ hz := h.deriv_J (dom hz)
  cd_flow cd _ hz := h.cd_φ (WithTop.coe_le_coe.mpr le_top) cd (dom hz)
  cd_J cd z hz t := by
    have ca := h.cd_ψ (WithTop.coe_le_coe.mpr le_top) cd (dom hz) t
    exact (((cd_weight (h.ψ_dom (dom hz) t)).comp (t, z) ca).sub
      ((cd_weight (dom hz)).comp (t, z) contDiffAt_snd)).exp
  pace_scaleP _ _ _ hr := pace_scaleP hr _ _
  flow_scaleP _ hz _ hr := h.φ_scaleP (dom hz) hr
  J_scaleP _ hz _ hr := h.J_scaleP (dom hz) hr

end Strong

theorem radial_def (g : Fabric) (t : ℝ) (z : Pt) :
    d.radialChange g t z = ell (ψ g t z).1 - ell z.1 := rfl

variable {gi : Hy Fabric}

theorem control [TransferAPI] (m : Modeled Base gi) : ∃ C > 0, Ev (d.Control gi C) := by
  obtain ⟨A, hA, e⟩ := ev_limit m
  obtain ⟨δ, hδ, L, hL⟩ := outward
  let C := max (6 * A) L
  have c6 : 6 * A ≤ C := le_max_left _ _
  have c : A ≤ C := by linarith only [hA, c6]
  refine ⟨C, hA.trans_le c, ?_⟩
  filter_upwards [e] with i hi
  obtain ⟨h, l⟩ := hi
  constructor
  · intro z hz
    obtain ⟨a, b⟩ := (l.bounds (dom hz)).1
    exact ⟨(inv_le_comm₀ (hA.trans_le c) (h.pace_pos (dom hz))).mpr (b.trans c), a.trans c⟩
  · intro z hz t
    exact (h.radial l (dom hz) t).1.trans (mul_le_mul_of_nonneg_right c (abs_nonneg t))
  · intro z hz t ht
    have a := hL _ _ (h.paced (dom hz)) t
    rw [ψ_zero, lat, ← mul_div_assoc] at a
    exact (a ((neg_nonpos.mpr (by positivity)).trans (div_nonneg ht (dom hz).rx.le))).trans
      (le_max_right _ _)
  · intro z hz t
    refine le_trans ?_ (mul_le_mul_of_nonneg_right c6 (abs_nonneg t))
    obtain ⟨a, b⟩ := h.radial l (dom hz) t
    rw [J_def, log_exp, weight, weight, abs_le]
    constructor <;> linarith only [abs_le.mp a, abs_le.mp b]

theorem slow [TransferAPI] [ChangeAPI] {k : ℕ} (m : Modeled (Gentle k) gi) :
    ∃ C > 0, Ev (d.Slow gi k C) := by
  obtain ⟨b, hb, A, hA, e⟩ := long_of_gentle m
  refine ⟨4 * A, by positivity, ?_⟩
  have bound (t : ℝ) : b * |t| ≤ |t| / (k + 5 : ℝ) := by
    simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right hb.2.le (abs_nonneg t)
  filter_upwards [e] with i hi
  constructor
  · intro z hz t
    exact (hi.deriv hz t).trans (exp_le_exp.mpr (add_le_add (by linarith only [hA]) (bound t)))
  · intro z hz t
    have a := abs_le.mp (charge_le.mp (hi _ hz t)).1
    unfold Δ q at a
    rw [J_def, log_exp, weight, weight, radial_def, mul_div_assoc, abs_le]
    constructor <;> linarith only [a, bound t]

/-! ## Tame estimates

We work after recentering into bounded annuli. At points converging
into the domain, we have both convergence of values and the tame jet
condition `ZoomAt` for the coefficients. The ODE calculus then gives
`ZoomAt` for the local motion viewed at bounded times.
-/

open Ultra.Budget

structure Local (k : ℕ) (B : Hy ℝ) (gi : Hy Fabric) (g : Fabric) : Prop where
  b : Ev (1 ≤ B)
  data : ∃ C : ℝ, Ev (TameData gi k B C)
  ev : Ev (Strong gi)
  fixed : Strong g
  tends : TendsCOn 2 uf (@gi) g X

variable {k : ℕ} {B : Hy ℝ}

theorem bound {c : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) c) : c ≲ 1 := by
  obtain ⟨C, hC, h⟩ := h.bounded
  exact ⟨C, hC, h.mono fun h => by simpa using h.le⟩

theorem limit {c : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) c) : c ≲[base] 1 :=
  bound_base.mpr (bound h)

namespace Local

variable (l : Local k B gi g) {x : V 4} {xi : Hy (V 4)} {zi : Hy Pt}
include l

theorem jet_met {j : Hy ℕ} (hj : Ev (j ≤ k)) (hx : x ∈ X) (n : Near (𝓝 x) xi) :
    JetAt base (j + 1) (max 1 B ^ (j - 1)) (met gi) xi := by
  obtain ⟨C, h⟩ := l.data
  have m := n.open isOpen_X hx
  have u : JetAt base (j + 1) (max 1 B ^ (j - 1)) (fun y => gi (rad xi • y)) (dir xi) := by
    constructor
    · filter_upwards [hj, h, m] with i hj h m
      have hc : ContDiffAt ℝ ↑(j + 1) gi (rad xi • dir xi) := by
        rw [rad_smul_dir]
        exact (h.1 _ m).of_le (by exact_mod_cast Nat.add_le_add_right hj 1)
      exact hc.comp (dir xi) (contDiffAt_id.const_smul _)
    · refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
        ((Budget.Bound.const C).mul_left .rfl)
      filter_upwards [l.b, hj, h, m] with i b hj h m
      rw [max_eq_right b]
      exact h.2 (j + 1) (Nat.add_le_add_right hj _) _ m
  have nr := (n.map_nhds continuous_rad.continuousAt).inv (rad_pos_iff.mpr hx).ne'
  have v : JetAt base (j + 1) 1 (fun y => (rad xi)⁻¹ • y) xi := by
    simpa only [mul_one] using
      (JetAt.id (k := j + 1) (limit n.norm)).const_smul (limit nr)

  have pc := ((PowClosed.const (b := base) k).of_le hj).add (.const 1)
  refine JetAt.map EAlg.mat ((v.comp_left u pc).congr (g := gi) ?_)
  filter_upwards [m] with i m
  filter_upwards with y
  rw [smul_inv_smul₀ (rad_pos_iff.mpr m).ne']

theorem zoom_met (hx : x ∈ X) (n : Near (𝓝 x) xi) :
    ZoomAt base k B (met gi) xi :=
  ⟨fun hj => (l.jet_met hj hx n).of_le (.of_forall (Nat.le_succ _))⟩

theorem zoom_dmet (hx : x ∈ X) (n : Near (𝓝 x) xi) :
    ZoomAt base k B (fderiv ℝ (met gi)) xi :=
  ⟨fun hj => (l.jet_met hj hx n).fderiv⟩

end Local

abbrev Data := Pt × Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)

def readG (g : Fabric) (z : Pt) : Data := (z, met g z.1, fderiv ℝ (met g) z.1)

def tangent (x : Data) := rad x.1.1 • tang x.2.1 x.1.2

def pac (x : Data) := (Timer.form x.1.1 (tangent x))⁻¹

def forceP (x : Data) := Gas.push x.2.1
  (fun i => rad x.1.1 • x.2.2 (Pi.single i 1)) x.1.2

def drive (x : Data) := pac x • (tangent x, forceP x)

theorem Basic.drive_read (h : Basic g) (hz : Dom z) :
    vf g z = drive (readG g z) :=
  Prod.ext (vf_x _ _) (h.vf_p hz)

theorem Basic.cd_drive (h : Basic g) (hz : Dom z) (k : ℕ) :
    ContDiffAt ℝ k pac (readG g z) ∧ ContDiffAt ℝ k drive (readG g z) := by
  let x := readG g z
  have cx : ContDiffAt ℝ k (fun w : Data => w.1.1) x := contDiffAt_fst.fst
  have cr := (contDiffAt_rad hz.x).comp x cx
  have cp : ContDiffAt ℝ k (fun w : Data => w.1.2) x := contDiffAt_fst.snd
  have cg : ContDiffAt ℝ k (fun w : Data => w.2.1) x := contDiffAt_snd.fst
  have ct : ContDiffAt ℝ k tangent x :=
    cr.smul ((cd_tang (h.sliced hz) hz.p).comp x (f := fun w : Data => (w.2.1, w.1.2))
      (cg.prodMk cp))
  have pc : ContDiffAt ℝ k pac x := by
    refine ((((cd_form hz.x).of_le (WithTop.coe_le_coe.mpr le_top)).comp x cx).clm_apply ct).inv ?_
    exact (inv_pos.mp (h.pace_pos hz)).ne'
  have cf : ContDiffAt ℝ k forceP x :=
    Gas.cd_push cg (contDiffAt_pi.mpr (fun _ =>
      cr.smul (contDiffAt_snd.snd.clm_apply contDiffAt_const))) cp (h.sliced hz) hz.p
  exact ⟨pc, pc.smul (ct.prodMk cf)⟩

namespace Local
open Ultra.Extensions
variable (l : Local k B gi g) {zi : Hy Pt} {ti : Hy ℝ} {t : ℝ}
include l

theorem zoom_vf (hz : Dom z) (n : Near (𝓝 z) zi) :
    ZoomAt base k B (pace gi) zi ∧ ZoomAt base k B (vf gi) zi := by
  have id : ZoomAt base k B (fun z => z) zi := .of_near contDiffAt_id n
  have zr : ZoomAt base k B (readG gi) zi :=
    id.prodMk (id.fst.comp_left ((l.zoom_met hz.x n.fst).prodMk
      (l.zoom_dmet hz.x n.fst)) (.const k))
  have c := tendsCAt_met (l.tends _ hz.x)
  have nr : Near (𝓝 (readG g z)) (readG gi zi) := by
    have a := c.tendsto_apply n.fst.tendsto
    have b := (c.fderiv_right (m := 1) le_rfl).tendsto_apply n.fst.tendsto
    exact n.prodMk (.prodMk a b)
  obtain ⟨cp, cd⟩ := l.fixed.cd_drive hz k
  refine ⟨zr.post cp nr, (zr.post cd nr).congr ?_⟩
  filter_upwards [l.ev, n.ev hz.eventually] with i hi hz
  exact hz.eventually.mono (fun _ hy => hi.drive_read hy)

theorem near_motion (hz : Dom z) (n : Near (𝓝 z) zi) (nt : Near (𝓝 t) ti) :
    Near (𝓝 (ψ g t z)) (ψ gi ti zi) := by
  have e := (l.fixed.tends_ψ (l.ev.mono Strong.toBasic) l.tends hz t).tendsto_apply
    (nt.prodMk n).tendsto
  exact e

theorem zoom_motion_zero (hz : Dom z) (n : Near (𝓝 z) zi) (nt : Near (𝓝 t) ti) :
    ZoomAt base 0 B (uncurry (ψ gi)) (ti, zi) := by
  refine ZoomAt.of_jet ⟨?_, ?_⟩
  · filter_upwards [l.ev, n.ev hz.eventually] with i hi hz
    exact (hi.cd1_ψ hz ti).of_le (by simp)
  · simp only [jnorm_zero]
    exact limit (l.near_motion hz n nt).norm

theorem zoom_along (hz : Dom z) (n : Near (𝓝 z) zi) (nt : Near (𝓝 t) ti)
    (ui : Hy ℝ) (hu : Ev (ui ∈ uIcc 0 ti)) :
    ZoomAt base k B (fun y : ℝ × Pt => vf gi y.2) (ui, ψ gi ui zi) := by
  obtain ⟨C, hC, h⟩ := nt.bounded
  obtain ⟨u, -, nu⟩ := (isCompact_Icc (a := -C) (b := C)).exists_near (x := ui) <| by
    filter_upwards [h, hu] with i h hu
    exact uIcc_subset_Icc ⟨by linarith, hC.le⟩ (abs_le.mp h.le) hu
  have np := l.near_motion hz n nu
  exact (ZoomAt.of_near contDiffAt_snd (nu.prodMk np)).comp_left
    (l.zoom_vf (l.fixed.ψ_dom hz u) np).2 (.const k)

theorem zoom_motion (hz : Dom z) (n : Near (𝓝 z) zi) (nt : Near (𝓝 t) ti) :
    ZoomAt base k B (uncurry (ψ gi)) (ti, zi) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact l.zoom_motion_zero hz n nt
  have a : Ev (1 ≤ k) := Ev.of_forall hk
  have leg : Move.Leg base (Prod.snd ⁻¹' domain) (fun y => vf gi y.2) 0 zi ti :=
    .of_base (l.ev.mono fun h => h.good)
      ((l.ev.and (n.ev hz.eventually)).mono fun h => h.1.lives h.2 ti)
      (bound (nt.sub (.const 0)))
      (fun u hu => (l.zoom_along hz n nt u hu).jet_one a)
  have hf : ZoomAt base k B (fun y => (motion gi).flowMap y - zi) (0, zi, ti) := by
    exact leg.zoom a (.const k) (l.zoom_along hz n nt)
  have hf' : ZoomAt base k B (motion gi).flowMap (0, zi, ti) := by
    simpa only [sub_add_cancel] using hf.add (.const (limit n.norm))
  have hin : ZoomAt base k B (fun y : ℝ × Pt => ((0 : ℝ), y.2, y.1)) (ti, zi) :=
    .of_near (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst)) (nt.prodMk n)
  have r := hin.comp_left (g := (motion gi).flowMap) hf' (.const k)
  exact r

theorem zoom_flow (hz : Dom z) (n : Near (𝓝 z) zi) (nt : Near (𝓝 t) ti) :
    ZoomAt base k B (uncurry (φ gi)) (ti, zi) := by
  have r : ContDiffAt ℝ k (fun w : ℝ × Pt => rad w.2.2) (t, z) :=
    (contDiffAt_rad hz.p).comp (t, z) (f := fun w : ℝ × Pt => w.2.2) contDiffAt_snd.snd
  have nr := (nt.prodMk n).map_nhds r.continuousAt
  have h := ((ZoomAt.of_near r (nt.prodMk n)).prodMk (l.zoom_motion hz n nt)).post
    (cd_project (rad z.2) (l.fixed.ψ_dom hz t)) (nr.prodMk (l.near_motion hz n nt))
  exact h

theorem zoom_J (hz : Dom z) (n : Near (𝓝 z) zi) (nt : Near (𝓝 t) ti) (a : ℝ) :
    ZoomAt base k B (fun y : ℝ × Pt => d.J gi y.1 y.2 ^ a) (ti, zi) := by
  have c₀ : ContDiffAt ℝ k (fun w : Pt × Pt => weight w.2 - weight w.1) (z, ψ g t z) :=
    ((cd_weight (l.fixed.ψ_dom hz t)).comp (z, ψ g t z) contDiffAt_snd).sub
      ((cd_weight hz).comp (z, ψ g t z) contDiffAt_fst)
  have c : ContDiffAt ℝ k (fun w : Pt × Pt => costJ w.1 w.2 ^ a) (z, ψ g t z) := by
    simp only [costJ, ← exp_mul]
    exact (c₀.mul contDiffAt_const).exp
  have h := ((ZoomAt.of_near contDiffAt_snd (nt.prodMk n)).prodMk
    (l.zoom_motion hz n nt)).post c (n.prodMk (l.near_motion hz n nt))
  exact h

end Local

def Spot (g : Fabric) (B a C : ℝ) (i : ℕ) (z : Pt) (t : ℝ) : Prop :=
  jnorm i (d.paceScaled g (rad z.1)) (atUnit z) ≤ C * B ^ (i - 1) ∧
  jnorm i (d.flowScaled g (rad z.1)) (t, atUnit z) ≤ C * B ^ (i - 1) ∧
  jnorm i (d.JScaled g a (rad z.1)) (t, atUnit z) ≤ C * B ^ (i - 1)

variable {B₀ a C t : ℝ} {i : ℕ}

theorem unit_cancel (hz : Dom z) : scale (rad z.1) (atUnit z) = z :=
  scale_cancel hz.rx.ne' z

theorem unit_dom (hz : Dom z) : Dom (atUnit z) :=
  hz.scale (inv_pos.mpr hz.rx)

theorem unit_cont (hz : Dom z) : ContinuousAt atUnit z :=
  (cont_scale.continuousAt.comp
    ((continuous_rad.comp continuous_fst).continuousAt.inv₀ hz.rx.ne')).clm_apply continuousAt_id

theorem Strong.spot_scale (h : Strong g) (hz : Dom z) (j : ℤ)
    (hs : Spot (recenter j g) B₀ a C i z t) :
    Spot g B₀ a C i (scale (dya j) z) t := by
  let r := rad z.1
  have er : rad (scale (dya j) z).1 = dya j * r := rad_scale (dpos j) z.1
  have eu : atUnit (scale (dya j) z) = atUnit z := by
    rw [atUnit, er, ← scale_mul, mul_inv_rev, inv_mul_cancel_right₀ (dpos j).ne']; rfl
  have ep : d.paceScaled g (dya j * r) =ᶠ[𝓝 (atUnit z)] d.paceScaled (recenter j g) r := by
    filter_upwards [(unit_dom hz).eventually] with y hy
    rw [paceScaled, scale_mul]
    exact pace_scale _ _ (hy.scale hz.rx)
  have m : ∀ᶠ y in 𝓝 (t, atUnit z), Dom (scale r y.2) :=
    (continuousAt_snd.eventually (unit_dom hz).eventually).mono fun _ hy => hy.scale hz.rx
  have ej : d.JScaled g a (dya j * r) =ᶠ[𝓝 (t, atUnit z)] d.JScaled (recenter j g) a r := by
    filter_upwards [m] with y hy
    rw [JScaled, scale_mul, h.J_scale hy]; rfl
  have ef : d.flowScaled g (dya j * r) =ᶠ[𝓝 (t, atUnit z)] d.flowScaled (recenter j g) r := by
    filter_upwards [m] with y hy
    rw [flowScaled, scale_mul, show d.flow = φ from rfl, h.φ_scale hy, ← scale_mul,
      mul_inv_rev, inv_mul_cancel_right₀ (dpos j).ne']; rfl
  rw [Spot, er, eu, jnorm_congr ep, jnorm_congr ej, jnorm_congr ef]
  exact hs

theorem c_nat {x y : Hy ℝ} (h : x ≲[base] y) (hy : Ev (0 ≤ y)) :
    ∃ c : ℕ, Ev (x ≤ c * y) := by
  obtain ⟨r, -, e⟩ := bound_base.mp h
  obtain ⟨c, hc⟩ := exists_nat_gt r
  refine ⟨c, ?_⟩
  filter_upwards [hy, e] with i hy e
  rw [abs_of_nonneg hy] at e
  exact (le_abs_self _).trans (e.trans (mul_le_mul_of_nonneg_right hc.le hy))

theorem Local.spot (l : Local k B gi g) {zi : Hy Pt} {ti : Hy ℝ} (hz : Dom z)
    (n : Near (𝓝 z) zi) (nt : Near (𝓝 t) ti)
    (a : ℝ) {j : Hy ℕ} (hj : Ev (j ≤ k)) :
    ∃ c : ℕ, Ev (Spot gi B a c j zi ti) := by
  have nu := n.map_nhds (unit_cont hz)
  have nr := n.fst.map_nhds continuous_rad.continuousAt
  have l1 := limit (nr.map_nhds cont_scale.continuousAt).norm
  have l2 := limit ((nr.inv hz.rx.ne').map_nhds cont_scale.continuousAt).norm
  have eq : Ev (zi = scale (rad zi.1) (atUnit zi)) :=
    (n.ev hz.eventually).mono fun h => (unit_cancel h).symm
  have eq' : Ev ((ti, zi) = (ti, scale (rad zi.1) (atUnit zi))) :=
    eq.mono fun h => Prod.ext rfl h
  have zp : ZoomAt base k B (d.paceScaled gi (rad zi.1)) (atUnit zi) := by
    have h := ((ZoomAt.of_near contDiffAt_id nu).clm_comp l1).comp_left
      ((l.zoom_vf hz n).1.congr_point eq) (.const k)
    exact h
  have ztu : ZoomAt base k B (fun y : ℝ × Pt => (y.1, scale (rad zi.1) y.2)) (ti, atUnit zi) :=
    (ZoomAt.of_near contDiffAt_fst (nt.prodMk nu)).prodMk
      ((ZoomAt.of_near contDiffAt_snd (nt.prodMk nu)).clm_comp l1)
  have zf : ZoomAt base k B (d.flowScaled gi (rad zi.1)) (ti, atUnit zi) := by
    have h := (ztu.comp_left ((l.zoom_flow hz n nt).congr_point eq') (.const k)).clm_comp l2
    exact h
  have zj : ZoomAt base k B (d.JScaled gi a (rad zi.1)) (ti, atUnit zi) := by
    have h := ztu.comp_left ((l.zoom_J hz n nt a).congr_point eq') (.const k)
    exact h
  obtain ⟨c, hc⟩ := c_nat
    ((zp.jet' l.b hj).bound.max ((zf.jet' l.b hj).bound.max (zj.jet' l.b hj).bound))
    (l.b.mono fun hb => by positivity)
  refine ⟨c, ?_⟩
  simpa only [Spot, max_le_iff] using hc

theorem data_shift {k : ℕ} (hd : TameData g k B₀ C) (j : ℤ) :
    TameData (recenter j g) k B₀ C := by
  constructor
  · exact fun _ hx => (hd.1 _ (smul_ne_zero (dpos j).ne' hx)).comp _
      (contDiffAt_id.const_smul _)
  · intro i hi x hx
    rw [cnorm_recenter]
    exact hd.2 i hi _ (smul_ne_zero (dpos j).ne' hx)

theorem Spot.mono {D : ℝ} (h : Spot g B₀ a C i z t)
    (hb : 1 ≤ B₀) (hc : C ≤ D) : Spot g B₀ a D i z t :=
  have q := mul_le_mul_of_nonneg_right hc (show 0 ≤ B₀ ^ (i - 1) by positivity)
  ⟨h.1.trans q, h.2.1.trans q, h.2.2.trans q⟩

theorem tame [TransferAPI] (m : Modeled Base gi) (hb : Ev (1 ≤ B))
    (hd : Ev (TameData gi k B C)) (T a : ℝ) :
    ∃ C' > 0, Ev (d.Tame gi k B T a C') := by
  suffices ∃ c : ℕ, Ev (∀ x : Pt × ℝ × ℕ,
      x.1 ∈ shell ∧ |x.2.1| ≤ |T| ∧ x.2.2 ≤ k →
      Spot gi B a c x.2.2 x.1 x.2.1) by
    obtain ⟨c, hc⟩ := this
    refine ⟨c + 1, by positivity, ?_⟩
    filter_upwards [hc, hb] with j h hb
    have q i (hi : i ≤ k) z (hz : z ∈ shell) t (ht : |t| ≤ |T|) :=
      (h (z, t, i) ⟨hz, ht, hi⟩).mono hb (lt_add_one _).le
    exact ⟨fun i hi z hz => (q i hi z hz 0 (by simp)).1,
      fun i hi z hz t ht => (q i hi z hz t (ht.trans (le_abs_self _))).2.1,
      fun i hi z hz t ht => (q i hi z hz t (ht.trans (le_abs_self _))).2.2⟩
  apply uniformize
  · exact hb.mono fun hb _ _ _ hc h k => (h k).mono hb (by exact_mod_cast hc)

  intro x
  by_cases e : Ev (x.1 ∈ shell ∧ |x.2.1| ≤ |T| ∧ x.2.2 ≤ k)
  swap; · exact ⟨0, ev_imp.mpr fun h => (e h).elim⟩
  obtain ⟨t, nt⟩ := exists_near_of_norm_le (x := x.2.1) e.right.left
  obtain ⟨j, y, z, hz, n, he⟩ := center e.left
  obtain ⟨g, hbase, ht⟩ := m j
  have hi := ev_strong m
  have l : Local k B (recenter j gi) g :=
    ⟨hb, ⟨C, hd.mono fun d => data_shift d j⟩, hi.mono (fun h => h.shift j),
      strong_of_model m j hbase ht, ht⟩
  obtain ⟨c, hc⟩ := l.spot (shell_dom hz) n nt a e.right.right
  refine ⟨c, ?_⟩
  filter_upwards [he, hi, hc] with i he hi hc _
  rw [he.1]
  exact hi.spot_scale (shell_dom he.2) j hc

public theorem makeGasAPI [ChangeAPI] [TransferAPI] : GasAPI := by
  have s : d.Sound :=
    ⟨show 0 < (1 : ℝ) / 32 by norm_num, fun _ => cd_w,
      fun _ {_} hp => w_scale hp _, fun _ hx => (w_sign hx).1, fun _ hx => (w_sign hx).2,
      fun m => (ev_strong m).mono fun h => h.ready, control, slow, tame⟩
  exact ⟨Classical.epsilon_spec (p := Driver.Sound) ⟨d, s⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Damping.Motion.makeGasAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion
