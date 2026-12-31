module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarExterior
import Mathlib.LinearAlgebra.Matrix.DotProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Bounded
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.HJ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Sky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.TwinCauchy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

/-!
# Middle piece ray arguments

Results on the way to the middle piece:

* `straighten`: from perturbed spacetime (close, vacuum through a small
  post margin) to one in straightened coordinates: as in the reference,
  unit cylinder is null.
* `gate`: from such a spacetime to a perturbed far piece matching it at
  the gate. Uses the stability property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

/-! # Straightening the horizon -/

/-! ## Stability of ODE jets -/

section
namespace Twin

variable {E F K ι ι' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {ε : ℋ ℝ} {k : ℕ} {f g : ℋ (E → F)} {x y : ℋ E}

theorem with_cv (h : Twin k ε f g x y) {g₀ : E → F} {y₀ : E}
    (h' : CvJet k g y g₀ y₀) :
    CvJet k f x g₀ y₀ :=
  ⟨.of_ev h.reg, h'.reg, fun w hw => (h.jet w (by exact_mod_cast hw)).left (h'.cv w hw)⟩

theorem chain [Fintype ι] [Axes F ι'] [Fintype ι']
    {p q : ℋ (F → K)} (h : Twin k ε f g x y) (h' : Twin k ε p q (f x) (g y)) :
    Twin k ε (fun z => p (f z)) (fun z => q (g z)) x y :=
  h'.comp h

end Twin
end

section
namespace Mid

open Set Filter Topology Function SmoothStep
open Cyl (rad)

section ode

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [ProperSpace E] {ε : ℋ ℝ} {k : ℕ}

/-- Include a dummy real parameter; adding the normalized error field with
that parameter as coefficient interpolates between equations. -/
theorem twin_flow {v : ℋ (ℝ → E → E)} {w : ℝ → E → E} {s t : ℋ ℝ} {s₀ t₀ : ℝ}
    {x : ℋ E} {x₀ : E} (he : Tiny ε) (hs : Cv s s₀) (ht : Cv t t₀) (hx : Cv x x₀)
    (hw : Ode.Flows w s₀ t₀ x₀)
    (hv : ∀ r ∈ uIcc s₀ t₀, ∀ z : ℋ (ℝ × E), Cv z (r, Ode.flow w s₀ r x₀) →
      CAt (k+1 : ℕ) (uncurry w) (r, Ode.flow w s₀ r x₀) ∧
      Twin (k+1) ε (uncurry v) (uncurry w) z z) :
    Twin k ε (fun q => Ode.flow v q.1 q.2.1 q.2.2)
      (fun q => Ode.flow w q.1 q.2.1 q.2.2) (s, t, x) (s, t, x) := by
  let D : ℋ (ℝ × E → E) := fun z => ε⁻¹ • (uncurry v z - uncurry w z)
  have hd (r) (hr : r ∈ uIcc s₀ t₀) (z : ℋ (ℝ × E))
      (hz : Cv z (r, Ode.flow w s₀ r x₀)) : OB (k+1 : ℕ) D z 1 := by
    apply ((Gauge.Sym.const .refl).smul (hv r hr z hz).2.error).mono
    apply Cv.dom (a := (1 : ℝ))
    exact cv_const.congr_ev (he.pos.mono fun h => (inv_mul_cancel₀ h.ne').symm)
  let V : ℋ (ℝ → ℝ → E → E) := fun a r z => w r z + a • D (r, z)
  let F : ℋ (ℝ × ℝ × ℝ × E → E) :=
    fun q => Ode.flow (V q.1) q.2.1 q.2.2.1 q.2.2.2
  have tiny (a : ℋ ℝ) (ha : Cv a 0) : Close a a 0 :=
    .of_error cv_const ha (by simp only [sub_zero]; exact .refl)
  -- The flow has uniform joint jet bounds (incl. the interpolation
  -- parameter). To see flow itself has a standard limit at each time,
  -- freeze the parameter and apply ODE convergence to this family.
  have ob (a s t : ℋ ℝ) (x : ℋ E) (ha : Cv a 0) (hs : Cv s s₀) (ht : Cv t t₀)
      (hx : Cv x x₀) : OB (k+1 : ℕ) F (a, s, t, x) 1 := by
    have hk : 1 ≤ (k+1 : ℕ) := by omega
    have sol {u : ℋ ℝ} {b} (hu : Cv u b) (hb : b ∈ uIcc s₀ t₀) :=
      Ode.cvJet_flow_of_family (v := V a) (k := (k+1 : ℕ)) (by exact_mod_cast hk)
        (hw.mono hb) hs hu hx (by
          intro r _ r₀ hr₀ hr z hz
          have hm : r₀ ∈ uIcc s₀ t₀ := uIcc_subset_uIcc_left hb hr₀
          have hc := cv_pair hr hz
          obtain ⟨reg, tw⟩ := hv _ hm _ hc
          have tw' := tw.symm.ob.refl.add
            ((Twin.const (tiny _ ha)).smul (hd _ hm _ hc).refl)
          simp only [zero_smul, add_zero] at tw'
          exact tw'.with_cv (.fixed reg hc))
    refine Ode.ob_flow (by exact_mod_cast hk) (sol ht right_mem_uIcc).1
      (Cv.dom (ht.sub hs)) hx.dom ?_
    intro r hr
    obtain ⟨b, hb, hc⟩ := exists_cv_uIcc hs ht hr
    have hp := cv_pair hc (sol hc hb).2.val
    have i := Twin.id (k := k+1) (ε := 1) (.refl (cv_pair ha hp))
    exact ((i.snd.chain (hv b hb _ hp).2.symm.ob.refl).add
      (i.fst.smul (i.snd.chain (hd b hb _ hp).refl))).ob
  -- Thus Twin estimate by O(ε) change of argument in F.
  have i := Twin.id (k := k) (ε := ε) (.refl (cv_pair hs (cv_pair ht hx)))
  have j := (Twin.const (tiny _ he.cv)).prod i
  have z := Twin.move (k := k) (f := F) (cv_pair cv_const (cv_pair hs (cv_pair ht hx)))
    j.val (fun _ h => ob _ _ _ _ h.fst_nhds h.snd_nhds.fst_nhds
      h.snd_nhds.snd_nhds.fst_nhds h.snd_nhds.snd_nhds.snd_nhds)
  refine (j.chain z).congr ?_ ?_
  · evt [he.pos] with he
    have h : V ε = v := by
      funext u y
      simp only [V, D, smul_smul, mul_inv_cancel₀ he.ne', one_smul,
        uncurry_apply_pair, add_sub_cancel]
    exact Eventually.of_forall (fun q => by simp [F, h])
  · evt []
    have h : V 0 = w := by ext; simp [V]
    exact Eventually.of_forall (fun q => by simp [F, h])

end ode

/-! ## Generator flows -/

open Ray

/-- All times in the window are admitted; the unit cylinder is a future
null hypersurface. -/
structure Belt (β : Ten) (b : ℝ) : Prop where
  pos : 0 < b
  metric {p : X 4} : p 0 ∈ times b → TemporalAt 800 β p
  null {p : X 4} : p 0 ∈ times b → rad p = 1 → RefBox.cylinderAt (β p) p

structure Paired (β : Ten) (b : ℝ) (ε : ℋ ℝ) (g : ℋ Ten) : Prop extends Belt β b where
  tiny : Tiny ε
  actual : Ev (∀ p, p 0 ∈ times b → TemporalAt 800 g p)
  close {p : ℋ (X 4)} {p₀} : Cv p p₀ → p₀ 0 ∈ times b → Twin 800 ε g β p p

variable {β : Ten} {b : ℝ} {ε : ℋ ℝ} {g : ℋ Ten}

lemma between {s t : ℝ} (hs : s ∈ times b) (ht : t ∈ times b) : uIcc s t ⊆ times b :=
  ordConnected_Ioo.uIcc_subset hs ht

lemma event_time {s : ℝ} {z : Phase 3} (hs : s ∈ times b) : event s z 0 ∈ times b := hs

lemma Paired.near (h : Paired β b ε g) {p : ℋ (X 4)} {p₀} (hp : Cv p p₀) (ht : p₀ 0 ∈ times b) :
    Ev (TemporalAt 2 g p) := by
  evt [hp.ev (times_nhds ht), h.actual] with ht ha
  exact (ha _ ht).of_le (by decide)

lemma Paired.rhs (h : Paired β b ε g) {q : ℋ (ℝ × Phase 3)} {t z}
    (ht : t ∈ times b) (hz : Good β 0 t z) (hq : Cv q (t, z)) :
    CAt 799 (uncurry (rhs β 0)) (t, z) ∧
    Twin 799 ε (uncurry (rhs g 0)) (uncurry (rhs β 0)) q q := by
  have reg := (h.metric (event_time (z := z) ht)).smooth
  refine ⟨rhs_reg hz.metric.temporal hz.rad reg contDiffAt_const, ?_⟩
  have ce := cv_cons hq.fst_nhds hq.snd_nhds.fst_nhds
  have t' := h.close ce (event_time ht)
  have i := Twin.id (k := 799) (ε := ε) (.refl hq)
  have e := i.fst.cons i.snd.fst
  -- Arguments to rhsJet: metric, 0, spatial momentum, derivative of metric, 0.
  have x := (e.chain t'.down).prod (Twin.fixed_const (0 : ℝ) |>.prod (i.snd.snd.prod
    ((e.chain t'.deriv).prod (Twin.fixed_const (0 : X 4 →L[ℝ] ℝ)))))
  have sm := rhsJet_reg hz.metric.temporal hz.rad (fderiv ℝ β (event t z)) 0
  have tw := x.smooth _ (cv_pair (ce.post reg.continuousAt)
    (cv_pair cv_const (cv_pair hq.snd_nhds.snd_nhds
      (cv_pair (ce.post (reg.continuousAt_fderiv (by decide))) cv_const))))
    (sm.of_le (by exact_mod_cast le_top))
  refine tw.congr ?_ ?_
  · evt [h.near ce (event_time ht), hq.ev hz.eventually] with ha hb
    have hgood : Good g 0 q.1 q.2 := good_null.mpr ⟨ha, hb.snd_ne⟩
    exact hgood.eventually.mono fun q h => by simpa using! h.rhs_eq
  · evt [hq.ev hz.eventually] with hb
    exact hb.eventually.mono fun q h => by simpa using! h.rhs_eq

def fly (g : Ten) (q : ℝ × ℝ × Phase 3) := flow g 0 q.1 q.2.1 q.2.2

lemma Paired.fly (h : Paired β b ε g) {s t : ℋ ℝ} {z : ℋ (Phase 3)} {s₀ t₀ z₀}
    (hs : s₀ ∈ times b) (ht : t₀ ∈ times b) (f : Flows β 0 s₀ t₀ z₀)
    (cs : Cv s s₀) (ct : Cv t t₀) (cz : Cv z z₀) :
    Twin 798 ε (fly g) (fly β) (s, t, z) (s, t, z) ∧ Ev (Flows g 0 s t z) := by
  refine ⟨twin_flow h.tiny cs ct cz f.ode (fun r hr _ =>
    h.rhs (between hs ht hr) (f.mono hr).good), ?_⟩
  refine (flowCv_near (k := 799) f cs ct cz ?_).seq
  intro r hr
  filter_upwards [times_nhds (event_time (between hs ht hr))] with p hp
  intro x cx
  exact ⟨(h.near cx hp).and (.of_forall fun _ => contDiffAt_const),
    (h.close cx hp).with_cv (.fixed (h.metric hp).smooth cx), .fixed contDiffAt_const cx⟩

lemma grad_rad {p : X 4} (hp : 0 < rad p) :
    gradCov rad p = X.cons 0 (ang (X.tail p)) := by
  apply dotProduct_eq
  intro v
  rw [grad_dot]
  conv_rhs => rw [← X.cons_tail v, X.dot_cons, zero_mul, zero_add]
  have h := ((reg_len hp).diff le_rfl).hasFDerivAt.comp p (X.tailL 3).hasFDerivAt
  exact (congrArg (· v) h.fderiv).trans (fderiv_len_ang (len_pos.mp hp) _)

lemma null_cov {m : Mat 4} {ξ : X 4} (ht : Temporal m)
    (h : Lightlike m dtCov (m.inv.mv ξ)) :
    m.inv.bil ξ ξ = 0 ∧ cov m 0 (X.tail ξ) = ξ := by
  obtain ⟨hv, hf⟩ := h
  rw [ht.isMetric.bil_inv_mv] at hv
  rw [dtCov_dot] at hf
  exact ⟨hv, cov_tail ht (by rw [hv, neg_zero]) hf.le⟩

/-- Phase point normal to cylinder, used also off cylinder without
geometric significance. -/
def push (p : X 4) : Phase 3 := (X.tail p, X.tail p)

lemma event_push (p : X 4) : event (p 0) (push p) = p := by simp [event, push]

lemma Belt.momentum (h : Belt β b) {p : X 4} (ht : p 0 ∈ times b) (hr : rad p = 1) :
    Ray.momentum β 0 (p 0) (push p) = gradCov rad p := by
  have hg := (null_cov (ξ := gradCov rad p) (h.metric ht).temporal (h.null ht hr)).2
  have he : X.tail (gradCov rad p) = (push p).2 := by
    rw [grad_rad (hr.symm ▸ zero_lt_one), X.tail_cons, ang_of_mem hr]; rfl
  rw [he] at hg
  rw [Ray.momentum, event_push]
  exact hg

lemma Belt.normal (h : Belt β b) {p : X 4} (ht : p 0 ∈ times b) (hr : rad p = 1)
    {s : ℝ} (hs : s ∈ times b) (hf : Flows β 0 (p 0) s (push p)) :
    rad (event s (flow β 0 (p 0) s (push p))) = 1 := by
  let f := fun q => rad q - 1
  have gd {q} (hq : rad q = 1) : diff f q = gradCov rad q := by
    ext i
    simp only [diff, f, pd_sub _ ((reg_rad (hq.symm ▸ zero_lt_one)).diff le_rfl)
      (differentiableAt_const 1), pd_const, sub_zero]
    rfl
  refine sub_eq_zero.mp (hf.normal (f := f)
    (fun _ _ => (cont_rad.sub continuous_const).continuousAt)
    ?_ (by rw [event_push]; exact sub_eq_zero.mpr hr) zero_lt_one
    (by rw [event_push, one_smul, gd hr]; exact h.momentum ht hr)).1
  intro u _ x hx
  have hx : rad x = 1 := sub_eq_zero.mp hx
  have hp : 0 < rad x := hx.symm ▸ zero_lt_one
  refine ⟨(reg_rad hp).sub contDiffAt_const, ?_, .of_forall fun y ht' hy => ?_⟩
  · rw [gd hx, grad_rad hp, ang_of_mem hx]
    intro e
    exact ne_zero_of_mem_shell hx (by simpa using congrArg X.tail e)
  · have ty := between ht hs ht'
    have hy : rad y = 1 := sub_eq_zero.mp hy
    rw [gd hy]
    exact (null_cov (h.metric ty).temporal (h.null ty hy)).1

def Returns (β : Ten) (p : X 4) := Flows β 0 (p 0) 0 (push p)

lemma Belt.returns (h : Belt β b) {p : X 4} (ht : p 0 ∈ times b) (hr : rad p = 1) :
    Returns β p := by
  have hi := between ht (times_zero h.pos)
  refine (continue_compact (isCompact_shellT 3 isCompact_uIcc)
    (fun _ hq => (h.metric (hi hq.2)).of_le (by decide))
    (z := push p) (ne_zero_of_mem_shell hr) (by rw [event_push]; exact ⟨hr, left_mem_uIcc⟩)
    ?_).flows
  intro u hu hf
  have near : ∀ᶠ v in 𝓝[uIcc (p 0) 0] u, Flows β 0 (p 0) v (push p) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_flows.mem_nhds hf.flows)
  filter_upwards [self_mem_nhdsWithin, near] with v hv hf
  exact ⟨h.normal ht hr (hi hv) hf, hv⟩

/-! ## Contact identities -/

lemma theta_slice (m : Ten) (t : ℝ) (p w : X 4) (z v : Phase 3) :
    theta m 0 t z (fderiv ℝ (fun _ => t) p w, v) = taut z v := by simp [theta]

lemma tp_jac {φ : X 4 → X 4} {p ξ η : X 4}
    (h : ∀ v, ξ ⬝ᵥ fderiv ℝ φ p v = η ⬝ᵥ v) :
    (jac φ p).tp.mv ξ = η := by
  apply dotProduct_eq
  intro v
  rw [dotProduct_comm, Mat.dot_tp_mv, jac_mv, h]

lemma light_momentum {m : Ten} {t : ℝ} {z : Phase 3} (h : Good m 0 t z) :
    Lightlike (m (event t z)) dtCov ((m (event t z)).inv.mv (Ray.momentum m 0 t z)) :=
  lightlike_vel h.metric.temporal h.snd_ne

/-! ## Round trip

At a point on (or near) the cylinder, start with spatial momentum equal
to the radial covector on the cylinder. Flow to time zero using reference
metric, then back to original time using actual metric. This defines a
chart near identity, whose pullback actual metric automatically has
the required null cylinder property.
-/

def back (β : Ten) (p : X 4) := flow β 0 (p 0) 0 (push p)
def forth (β m : Ten) (p : X 4) := flow m 0 0 (p 0) (back β p)
def land (β m : Ten) (p : X 4) := event (p 0) (forth β m p)
def Lands (β m : Ten) (p : X 4) := Flows m 0 0 (p 0) (back β p)

variable {m : Ten} {p : X 4}

lemma push_reg : ContDiff ℝ ⊤ push := X.contDiff_tail.prodMk X.contDiff_tail

lemma roundtrip (h : Belt β b) (ht : p 0 ∈ times b) (hr : rad p = 1)
    (hf : Lands β m p) {φ : X 4 → X 4}
    (he : φ =ᶠ[𝓝 p] land β m) (hj : Timely (jac φ p)) :
    RefBox.cylinderAt (pullMetric φ m p) p := by
  have ds : DifferentiableAt ℝ (fun q : X 4 => q 0) p := differentiableAt_apply ..
  have dz := (push_reg.differentiable (by simp)).differentiableAt (x := p)
  have hback := flow_theta ds (differentiableAt_const 0) dz (h.returns ht hr)
  have hout := flow_theta (differentiableAt_const 0) ds hback.1 hf
  let ξ := Ray.momentum m 0 (p 0) (forth β m p)
  have cov : (jac φ p).tp.mv ξ = gradCov rad p := by
    apply tp_jac
    intro w
    rw [he.fderiv_eq]
    have r := (momentum_event m ds hout.1 w).trans (hout.2 w)
    have s := (hback.2 w).trans (momentum_event β ds dz w).symm
    rw [theta_slice] at r s
    rw [← h.momentum ht hr]
    simpa only [Ray.momentum, event_push, fderiv_fun_id, ContinuousLinearMap.id_apply]
      using! r.trans s
  have hue := Flows.good hf
  change Lightlike _ _ ((pullMetric φ m p).inv.mv (gradCov rad p))
  rw [← cov, pullMetric, he.self_of_nhds]
  exact (hj.lightcov hue.metric.temporal).mpr (light_momentum hue)

lemma Returns.land (hp : Returns β p) : land β β p = p := by
  simpa only [Mid.land, forth, back, Flows.flow_symm hp] using event_push p

lemma Returns.around (hp : Returns β p) : ∀ᶠ q in 𝓝 p, Returns β q := by
  have hc := (continuous_apply 0).prodMk (continuous_const (y := (0 : ℝ)) |>.prodMk push_reg.continuous)
  exact hc.continuousAt.eventually (Flows.eventually hp)

lemma Belt.back_reg (h : Belt β b) (ht : p 0 ∈ times b) (hp : Returns β p) :
    CAt 799 (back β) p := by
  have t : CAt 799 (fun p : X 4 => (p 0, (0 : ℝ), push p)) p :=
    (contDiff_apply ..).contDiffAt.prodMk
      (contDiffAt_const.prodMk (push_reg.of_le le_top).contDiffAt)
  have u := Flows.reg_of (k := 799) hp
    (fun _ hu => (h.metric (event_time (between ht (times_zero h.pos) hu))).smooth)
    (fun _ _ => contDiffAt_const)
  exact u.comp p t

lemma Paired.round (h : Paired β b ε g) {q : ℋ (X 4)}
    (ht : p 0 ∈ times b) (hp : Returns β p) (hq : Cv q p) :
    Twin 798 ε (land β g) id q q ∧ Ev (Lands β g q) := by
  have reg := h.toBelt.back_reg ht hp
  obtain ⟨fly, hf⟩ := h.fly (times_zero h.pos) ht (Flows.symm hp)
    cv_const (cv_time hq) (hq.post reg.continuousAt)
  have bk := Twin.fixed (k := 798) (ε := ε) (back β) (.refl hq) hq reg
  have t := (Twin.id (k := 798) (ε := ε) (.refl hq)).apply 0
  have fw : Twin 798 ε (forth β g) (forth β β) q q :=
    ((Twin.fixed_const (0 : ℝ)).prod (t.prod bk)).chain fly
  have both : Twin 798 ε (land β g) (land β β) q q := t.cons fw.fst
  refine ⟨both.congr_right ?_, hf⟩
  evt [hq.ev hp.around] with hp
  exact hp.around.mono fun _ hx => hx.land.symm

/-! ## Cutoff -/

def weight (c : ℝ) (p : X 4) := 1 - step (c^2/2) (c^2) ((rad p - 1)^2)

def straightenBy (c : ℝ) (β m : Ten) (p : X 4) :=
  p + weight c p • (land β m p - p)

variable {c : ℝ}

lemma straightenBy_time : straightenBy c β m p 0 = p 0 := by
  simp [straightenBy, land, event]

lemma straightenBy_zero (h : p 0 = 0) : straightenBy c β m p = p := by
  simp [straightenBy, land, forth, back, h, show event 0 (push p) = p from h ▸ event_push p]

lemma straightenBy_off (hc : 0 < c) (hp : c < |rad p - 1|) :
    straightenBy c β m =ᶠ[𝓝 p] id := by
  have ev := (cont_rad.sub continuous_const).abs.continuousAt.eventually (lt_mem_nhds hp)
  filter_upwards [ev] with q hq
  have hs : c^2 ≤ (rad q - 1)^2 := sq_le_sq.mpr ((abs_of_pos hc).trans_le hq.le)
  simp only [straightenBy, weight, step_one (half_lt_self (by positivity)) hs,
    sub_self, zero_smul, add_zero, id_eq]

lemma straightenBy_on (hc : 0 < c) (hp : rad p = 1) :
    straightenBy c β m =ᶠ[𝓝 p] land β m := by
  have hs : (rad p - 1)^2 < c^2/2 := by rw [hp, sub_self, sq, zero_mul]; positivity
  have ev := ((cont_rad.sub continuous_const).pow 2).continuousAt.eventually (gt_mem_nhds hs)
  filter_upwards [ev] with q hq
  change (rad q - 1)^2 < _ at hq
  rw [straightenBy, weight, step_zero (half_lt_self (by positivity)) hq.le,
    sub_zero, one_smul, add_sub_cancel]

variable {I : Set ℝ}

lemma Belt.collar (h : Belt β b) (hi : IsCompact I) (his : I ⊆ times b) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ p, p 0 ∈ I → |rad p - 1| ≤ c → Returns β p := by
  obtain ⟨c, hc, hc'⟩ := Spillover.right (r := 0)
    (p := fun c => c < 1 ∧ ∀ p, p 0 ∈ I → |rad p - 1| ≤ c → Returns β p)
    (fun c hc _ => (hc.ev (gt_mem_nhds zero_lt_one)).and (Ev.forall_iff.mpr fun p =>
      Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr fun hr => by
        have cvr : Cv (rad p) 1 :=
          squeeze_zero_norm' hr hc |> tendsto_sub_nhds_zero_iff.mp
        obtain ⟨p₀, hp, ht, hr⟩ := cv_point_of_rad hi ht cvr
        exact hp.ev (h.returns (his ht) hr).around))
  obtain ⟨hc', hx⟩ := Ev.const_iff.mp hc'
  exact ⟨c, ⟨hc, hc'⟩, hx⟩

lemma Paired.selected (h : Paired β b ε g) (his : I ⊆ times b)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hr : ∀ p, p 0 ∈ I → |rad p - 1| ≤ c → Returns β p)
    {q : ℋ (X 4)} (ht : p 0 ∈ I) (hq : Cv q p) :
    Twin 798 ε (straightenBy c β g) id q q := by
  have i := Twin.id (k := 798) (ε := ε) (.refl hq)
  by_cases hp : c < |rad p - 1|
  · refine i.congr_left ?_
    have cu : Cv |rad q - 1| |rad p - 1| := ((cv_rad hq).sub_const 1).abs
    exact (cu.ev (lt_mem_nhds hp)).mono fun h => straightenBy_off hc.1 h
  have tw := (h.round (his ht) (hr p ht (not_lt.mp hp)) hq).1
  have pos : 0 < rad p := by
    linarith only [(abs_le.mp (not_lt.mp hp)).1, hc.2]
  have reg : CAt 799 (weight c) p :=
    contDiffAt_const.sub (reg_step (((reg_rad pos).sub contDiffAt_const).pow 2))
  have w := Twin.fixed (ε := ε) (k := 798) _ (.refl hq) hq reg
  simpa only [id, sub_self, smul_zero, add_zero] using! i.add (w.smul (tw.sub i))

/-! ## Transfer Sky -/

variable {δ : ℋ ℝ} {d : ℋ Data} {φ : ℋ (X 4 → X 4)}

structure NearId (I : Set ℝ) (δ : ℋ ℝ) (φ : ℋ (X 4 → X 4)) : Prop where
  close {q : ℋ (X 4)} {p} : p 0 ∈ I → Cv q p → Twin 798 (δ^3) φ id q q
  tail {q : ℋ (X 4)} : Follows (rad q) atTop → Ev (φ =ᶠ[𝓝 q] id)
  time : Ev (∀ p, φ p 0 = p 0)
  zero : Ev (∀ p, p 0 = 0 → φ p = p)

lemma rad_shift {p q : ℋ (X 4)} (hδ : Tiny δ) (h : ordinary.Dom (p-q) (δ^3)) :
    Ev (|rad p - rad q| ≤ δ^2) := by
  obtain ⟨c, hc⟩ := h
  have hd : Cv (2*c*δ) 0 := by simpa using hδ.cv.const_mul (2*c)
  evt [hd.ev (gt_mem_nhds zero_lt_one), hc, hδ.pos] with hd hc hδ
  refine (abs_len_sub_len_le ..).trans ?_
  rw [← X.tail_sub]
  refine (X.len_tail_le _).trans ((len_le_double (p-q)).trans
    ((mul_le_mul_of_nonneg_left hc zero_le_two).trans ?_))
  rw [abs_of_pos (pow_pos hδ _), show 2 * (c * δ ^ 3) = 2*c*δ * δ^2 by ring]
  exact mul_le_of_le_one_left (sq_nonneg _) hd.le

lemma NearId.chart (h : NearId I δ φ) (hi : IsCompact I) (hδ : Tiny δ) :
    Ev (∀ p, p 0 ∈ I → CAt 798 φ p ∧ Timely (jac φ p) ∧ |rad (φ p) - rad p| ≤ δ^2) := by
  refine Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun ht => ?_
  have hc : Cv (jac id p) (Mat.one 4) := by simp only [jac_id]; exact cv_const
  have hj : Ev (CAt 798 φ p) ∧ Cv (jac φ p) (Mat.one 4) ∧ Ev (|rad (φ p) - rad p| ≤ δ^2) := by
    rcases limit_or_top (D := rad p) (.all (len_nonneg _)) with ⟨_, hr⟩ | hr
    · obtain ⟨p₀, hp, h₀, _⟩ := cv_point_of_rad hi ht hr
      have t := h.close h₀ hp
      exact ⟨t.reg, (t.jacobian (k := 797)).val.left hc, rad_shift hδ t.val.error⟩
    · have e := h.tail hr
      refine ⟨e.mono (fun h => contDiffAt_id.congr_of_eventuallyEq h), hc.congr_ev ?_, ?_⟩
      · evt [e]
        exact (jac_congr e).symm
      · evt [e]
        rw [e.self_of_nhds]
        simpa using sq_nonneg δ
  have hd := hj.2.1.post Mat.continuous_det.continuousAt
  evt [hj.1, hd.ev (eventually_ne_nhds (by simp : (Mat.one 4).det ≠ 0)),
    hj.2.2, h.time] with reg hd hr ht
  exact ⟨reg, timely_of_time ht (reg.diff (by decide)) hd, hr⟩

/-- Transfer to new coordinates:
* zoom estimate uses compact closeness and eventual identity on the tail;
* vacuum region uses that the shift is smaller than the vacuum margin. -/
lemma Paired.pull (h : Paired β b (δ^3) g) (hp : NearId I δ φ)
    (hg : Sky β δ d 800 b g) (hδ : Tiny δ)
    {b' : ℝ} (hb : 0 < b') (hi : IsCompact I) (his : I ⊆ times b)
    (hi' : times b' ⊆ I) :
    Sky β δ d 700 b' (pullMetric φ g) := by
  have ch := hp.chart hi hδ
  refine ⟨?_, ?_, ?_, ?_⟩
  · evt [hg.metric, hp.time, ch] with metric f ch
    intro p ht
    have ht' : φ p 0 ∈ times b := by rw [f]; exact his (hi' ht)
    obtain ⟨reg, j, _⟩ := ch _ (hi' ht)
    exact pull_temporal ((metric _ ht').of_le (by decide)) (reg.lower (by decide)) j
  · intro D p p₀ hw hc ht
    cases hw with
    | compact cd pos =>
      rename_i a
      have ht : zoom a p₀ 0 ∈ times b' := ht
      have cq := cv_zoom cd hc
      have pr := hp.close (hi' ht) cq
      have hc' := pr.val.left cq
      have eq := h.close hc' (his (hi' ht))
      have eq' := Twin.fixed (k := 700) β pr.val cq
        ((h.metric (his (hi' ht))).smooth.lower (by decide))
      have eq'' := ((eq.lower (by decide)).trans eq').pull_metric (pr.lower (by decide))
      rw [pullMetric_id] at eq''
      exact (twin_scale cd pos (.refl hc) eq'').mono (dom_err cd pos)
    | tail hd hr =>
      have c := hg.close (.tail hd hr) hc (his (hi' ht))
      refine (c.lower (by decide)).congr_left ?_
      evt [hp.tail (unzoom_tail hd hc hr)] with e
      refine scaled_congr ?_
      filter_upwards [eventually_eventually_nhds.mpr e] with x he
      simpa only [pullMetric_id] using pullMetric_congr (g := g) he rfl
  · evt [hp.zero, ch, hg.metric, hg.initial] with z ch metric ini
    intro x hx
    have ht : X.cons 0 x 0 ∈ I := hi' (times_zero hb)
    obtain ⟨reg, j, _⟩ := ch _ ht
    refine Eq.trans (slice_keep (.of_forall fun _ => z _ rfl)
      ((metric _ (his ht)).of_le (by decide)) (reg.lower (by decide)) j) (ini _ hx)
  · obtain ⟨v, hv, vac⟩ := hg.vac
    refine ⟨v/2, half_pos hv, ?_⟩
    evt [ch, vac, hg.metric, hp.time, hδ.pos, hδ.lt (half_pos hv)] with ch vac metric f hδ hδ'
    intro p ht ht0 hr
    obtain ⟨reg, j, rad'⟩ := ch _ (hi' ht)
    have ht' : φ p 0 ∈ times b := by rw [f]; exact his (hi' ht)
    have he := vac _ ht' (by rwa [f]) (by
      have hd := mul_lt_mul_of_pos_right hδ' hδ
      linarith only [(abs_le.mp rad').1, hr, hd])
    rw [ric_pull ((metric _ ht').of_le (by decide)).metricAt
      (reg.lower (by decide)) j.det, he, Mat.zero_pull]

/-- Replace the wave solution, making the cylinder null. -/
public theorem straighten {B : RefBox} (hb : B.Valid) (hδ : Tiny δ) (hβ : Base B β)
    (hg : Sky β δ d 800 (B.a / 2) g) :
    ∃ g' : ℋ Ten, Sky β δ d 700 (B.a / 4) g' ∧ Ev (Straight (B.a / 4) g') := by
  let b := B.a / 2
  have hb0 := hb.small.1
  have sub : times b ⊆ B.time := times_span.trans (span_times (half_lt_self hb0))
  have h : Paired β b (δ^3) g := {
    pos := half_pos hb0
    metric := fun ht => (hβ.metric _ (sub ht)).of_le (by decide)
    null := fun ht => hβ.edge hb (sub ht)
    tiny := hδ.pow (by decide)
    actual := hg.metric
    close := hg.local_close }
  let I := span (B.a / 4)
  have hi : IsCompact I := isCompact_Icc
  have his : I ⊆ times b := span_times (by unfold b; linarith only [hb0])
  obtain ⟨c, hc, r⟩ := h.toBelt.collar hi his
  let φ : ℋ (X 4 → X 4) := straightenBy c β g
  have hp : NearId I δ φ := by
    refine ⟨h.selected his hc r, ?_, .all (fun _ => straightenBy_time),
      .all (fun _ => straightenBy_zero)⟩
    intro q hq
    evt [hq.ev (eventually_gt_atTop (1+c))] with hq
    exact straightenBy_off hc.1 (lt_abs.mpr (Or.inl (by linarith only [hq])))
  refine ⟨_, h.pull hp hg hδ (by positivity) hi his times_span, Ev.forall_iff.mpr fun p =>
    Ev.imp_iff.mpr fun ht => Ev.imp_iff.mpr fun hr => ?_⟩
  have cr : Cv (rad p) 1 := cv_const.congr_ev (hr.mono (·.symm))
  obtain ⟨p₀, cp, ht₀, hr₀⟩ := cv_point_of_rad hi (ht.mono fun ht => times_span ht) cr
  have hf := (h.round (his ht₀) (h.toBelt.returns (his ht₀) hr₀) cp).2
  evt [hf, hp.chart hi hδ, ht, hr] with hf ch ht hr
  exact roundtrip h.toBelt (his (times_span ht)) hr hf (straightenBy_on hc.1 hr)
    (ch p (times_span ht)).2.1

end Mid
end

/-!
# Gate optics

Goal: apply far stability, giving it metric germs at the gate in
double-null (DN) gauge; the initial-slice data of that metric must
still match ours.

* Label geometry: to set up the DN chart it suffices to have the two
  optical functions and a transported spatial label; prescribed values
  at the gate. Their equations and initial values already imply the
  chart is a diffeomorphism germ.
* Realization by ray fans.
* Quantitative comparison: after zoom, PDE determines transverse jets
  of these labels at the gate. See `twin_labels` and `Corridor`.
-/

namespace Mid

open Set Filter Topology
open Cyl (rad)

open Ray Opt Function

namespace Gate

/-! ## Plane-preserving charts -/

variable {p : X 4} {x : X 3} {g : Ten}
  {φ ψ : X 4 → X 4} {t : ℝ} {v : X 4}

lemma plane_diff (t : ℝ) (x z : X 3) :
    fderiv ℝ (X.cons t) x z = X.cons 0 z := by
  simpa using X.fderiv_cons (differentiableAt_const t) differentiableAt_id (x := x) z

lemma timely
    (he : φ ∘ X.cons t =ᶠ[𝓝 x] X.cons t) (hd : DifferentiableAt ℝ φ (X.cons t x))
    (hv : 0 < v 0) (ht : 0 < fderiv ℝ φ (X.cons t x) v 0) :
    Timely (jac φ (X.cons t x)) := by
  let L := fderiv ℝ φ (X.cons t x)
  have flat (w : X 4) (hw : w 0 = 0) : L w = w := by
    have e := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x hd (reg_plane.diff le_rfl)] at e
    have ev := congrArg (· (X.tail w)) e
    rw [ContinuousLinearMap.comp_apply, plane_diff, ← hw, X.cons_tail] at ev
    exact ev
  let c := L v 0 / v 0
  have hc : 0 < c := div_pos ht hv
  have time (w : X 4) : L w 0 = c * w 0 := by
    have h0 : (w - (w 0 / v 0) • v) 0 = 0 := by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv.ne', sub_self]
    have := (congrArg (· 0) (flat _ h0)).trans h0
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [sub_eq_zero.mp this]
    unfold c
    ring
  refine ⟨Mat.det_ne_of_ker ?_, c, hc, fun w => by rw [jac_mv]; exact time w⟩
  intro w hw
  rw [jac_mv] at hw
  have : w 0 = 0 := (mul_eq_zero.mp ((time w).symm.trans (congrArg (· 0) hw))).resolve_left hc.ne'
  exact (flat w this).symm.trans hw

lemma opp_timely {k : ℕ∞} (hk : 1 ≤ k) (o : Opp k φ ψ p)
    (h : Timely (jac φ p)) : Timely (jac ψ (φ p)) := by
  obtain ⟨c, hc, he⟩ := h.time
  refine ⟨o.symm.det hk, c⁻¹, inv_pos.mpr hc, fun w => ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ hc.ne']
  have e := jac_left_inv (o.symm.back.diff hk) (o.back.diff hk) o.right
  rw [o.eq] at e
  rw [← he, ← Mat.mm_mv, e, Mat.one_mv]

lemma near_inverse (h : CAt 620 φ p) (hd : (jac φ p).det ≠ 0) (hx : φ p = p) :
    Opp 620 φ (nearFixInv φ) p := by
  obtain ⟨g, l, r⟩ := h.nearFixInv (by decide) (jac_det_ne_iff.mp hd) hx
  exact ⟨h, g, l, r⟩

lemma time_d (p v : X 4) : fderiv ℝ (fun q : X 4 => q 0) p v = v 0 := by
  exact congrArg (· v) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).fderiv

/-! ## Optical labels -/

def raised (g : Ten) (f : X 4 → ℝ) (p : X 4) : X 4 :=
  (g p).inv.mv (gradCov f p)

structure Optical (g : Ten) (f : X 4 → ℝ) (p : X 4) : Prop where
  reg : CAt 620 f p
  pos : 0 < f p
  null : Lightlike (g p) dtCov (raised g f p)

/-- Fields intended to be (radius, y, n) in a double-null chart. -/
structure Label where
  r : X 4 → ℝ
  y : X 4 → ℝ
  n : X 4 → X 3

def Label.chart (a : Label) (p : X 4) :=
  X.cons (- (a.r p * a.y p)) (a.n p)

/-- Pointwise eikonal and transport equations, with positive optical
functions and future-raised differentials. -/
structure Label.Ok (a : Label) (g : Ten) (p : X 4) : Prop where
  temp : Temporal (g p)
  r : Optical g a.r p
  y : Optical g a.y p
  reg : CAt 620 a.n p
  radius : len (a.n p) = a.r p
  const : fderiv ℝ a.n p (raised g a.r p) = 0

/-- Equations near a gate point and boundary values on the gate. -/
structure Label.Correct (a : Label) (g : Ten) (t : ℝ) (x : X 3) : Prop where
  ok : ∀ᶠ p in 𝓝 (X.cons t x), a.Ok g p
  plane : a.chart ∘ X.cons t =ᶠ[𝓝 x] X.cons t

lemma rad_eq (p : X 4) : -rad p = ret p := rfl

variable {a : Label} {s : X 4 → ℝ}

lemma Optical.dec (h : Optical g s p) (ht : Temporal (g p)) (hv : Timelike (g p) dtCov v) :
    fderiv ℝ s p v < 0 := by
  have := ht.bil_neg hv h.null.future h.null.ne
  rwa [raised, ht.isMetric.bil_inv_mv_right, dotProduct_comm, grad_dot] at this

lemma Label.Ok.chart (h : a.Ok g p) : CAt 620 a.chart p :=
  reg_cons (h.r.reg.mul h.y.reg).neg h.reg

lemma Label.Ok.incr (h : a.Ok g p) (hv : Timelike (g p) dtCov v) :
    0 < fderiv ℝ a.chart p v 0 := by
  have hr := h.r.reg.diff (by decide)
  have hy := h.y.reg.diff (by decide)
  have d := (hr.hasFDerivAt.mul hy.hasFDerivAt).neg
  change HasFDerivAt (fun q => -(a.r q * a.y q)) _ p at d
  unfold Label.chart
  rw [X.fderiv_cons d.differentiableAt (h.reg.diff (by decide)), d.fderiv]
  simp only [X.cons_zero, neg_apply, add_apply,
    smul_apply, smul_eq_mul, neg_pos]
  exact add_neg (mul_neg_of_pos_of_neg h.r.pos (h.y.dec h.temp hv))
    (mul_neg_of_pos_of_neg h.y.pos (h.r.dec h.temp hv))

def Label.inv (a : Label) := nearFixInv a.chart

namespace Label.Correct

lemma fix (h : a.Correct g t x) : a.chart (X.cons t x) = X.cons t x :=
  h.plane.self_of_nhds

lemma timely (h : a.Correct g t x) : Timely (jac a.chart (X.cons t x)) := by
  have ok := h.ok.self_of_nhds
  have v := ok.temp.timelike_dual
  exact Gate.timely h.plane (ok.chart.diff (by decide)) (v.2.trans_eq (dtCov_dot _)) (ok.incr v)

lemma opp (h : a.Correct g t x) : Opp 620 a.chart a.inv (X.cons t x) :=
  near_inverse h.ok.self_of_nhds.chart h.timely.det h.fix

lemma back (h : a.Correct g t x) : Opp 620 a.inv a.chart (X.cons t x) :=
  h.fix ▸ h.opp.symm

lemma inv_fix (h : a.Correct g t x) : a.inv (X.cons t x) = X.cons t x := by
  simpa only [h.fix] using h.opp.eq

end Label.Correct

/-! ## Double-null form -/

lemma grad_dr (p : X 4) : gradCov rad p = -du p := by
  apply dotProduct_eq
  intro v
  rw [grad_dot, neg_dotProduct, ← fderiv_ret]
  change _ = -(fderiv ℝ (fun q => -rad q) p v)
  rw [fderiv_fun_neg, neg_apply, neg_neg]

/-- Sufficient conditions for DN form. Here the last condition
is the label transport equation. -/
lemma form {m : Mat 4} (hp : ret p < 0) (hm : IsLorentz m)
    (hn : m.bil (N p m) (N p m) = 0)
    (hk : m.bil (N p m) (m.inv.mv (gradCov rad p)) ≤ 0)
    (he : X.tail (m.inv.mv (gradCov rad p)) = 0) : Form p m := by
  let v := m.inv.mv (gradCov rad p)
  let b := v 0 / (-ret p)
  have hv : b • L p = v := by
    rw [L, ← X.cons_smul, smul_zero, div_mul_cancel₀ _ (neg_pos.mpr hp).ne', ← he]
    exact X.cons_tail _
  have hb : 0 ≤ b := by
    change m.bil (N p m) v ≤ 0 at hk
    rw [N, hm.isMetric.bil_inv_mv_left, ← hv, dotProduct_smul, dy_L hp,
      smul_eq_mul, mul_neg_one] at hk
    exact neg_nonpos.mp hk
  have bf : b * f p m = 1 := by
    rw [f, mul_neg, ← smul_eq_mul, ← Mat.bil_smul_left, hv]
    unfold v
    rw [hm.isMetric.bil_inv_mv_left, grad_dr, neg_dotProduct, du_U hp, neg_neg]
  have hf := pos_of_mul_pos_right (bf.symm ▸ zero_lt_one) hb
  refine ⟨hp, hm, hf, ?_, ?_⟩
  · rwa [N, hm.isMetric.bil_inv_mv_left] at hn
  · have : f p m • v = L p := by rw [← hv, smul_smul, mul_comm, bf, one_smul]
    rw [← this, Mat.mv_smul, Mat.mv_inv_mv hm.det, grad_dr, smul_neg, neg_smul]

lemma revealed (h : a.Ok g p) {q : X 4} (e : a.chart p = q) :
    a.r p = rad q ∧ a.y p = uncY q ∧ a.n p = X.tail q := by
  subst q
  simp only [Label.chart, rad, uncY, ret, X.cons_zero, X.tail_cons, h.radius]
  exact ⟨trivial, by rw [neg_div_neg_eq, mul_div_cancel_left₀ _ h.r.pos.ne'], trivial⟩

lemma push {r : X 4 → ℝ} (hd : DifferentiableAt ℝ φ p) (hj : (jac φ p).det ≠ 0)
    (hs : DifferentiableAt ℝ s (φ p)) (he : s ∘ φ =ᶠ[𝓝 p] r) :
    (jac φ p).mv (raised (pullMetric φ g) r p) = raised g s (φ p) := by
  have e : (jac φ p).tp.mv (gradCov s (φ p)) = gradCov r p := tp_jac fun v => by
    rw [grad_dot, grad_dot, ← he.fderiv_eq, fderiv_comp p hs hd]
    rfl
  rw [raised, ← e]
  exact Mat.mv_inv_pull_mv _ hj _

lemma chart_form (hd : DifferentiableAt ℝ φ p) (hj : (jac φ p).det ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, a.Ok g (φ q) ∧ a.chart (φ q) = q) :
    Form p (pullMetric φ g p) ∧ 0 < uncY p := by
  have ok := h.self_of_nhds.1
  have e := h.mono (fun q h => revealed h.1 h.2)
  obtain ⟨er, ey, en⟩ := eventually_and.mp e |>.imp_right eventually_and.mp
  let m := pullMetric φ g p
  let J := jac φ p
  let v := m.inv.mv (gradCov rad p)
  have hr : J.mv v = raised g a.r (φ p) :=
    push hd hj (ok.r.reg.diff (by decide)) er
  have hy : J.mv (N p m) = raised g a.y (φ p) :=
    push (r := uncY) hd hj (ok.y.reg.diff (by decide)) ey
  have hp : ret p < 0 := neg_lt_zero.mpr (ok.r.pos.trans_eq er.self_of_nhds)
  have bil (v w) : m.bil v w = (g (φ p)).bil (J.mv v) (J.mv w) := Mat.pull_bil ..
  refine ⟨form (m := m) hp (ok.temp.lorentz.pull hj) ?_ ?_ ?_,
    ok.y.pos.trans_eq ey.self_of_nhds⟩
  · rw [bil, hy]
    exact ok.y.null.1
  · change m.bil (N p m) v ≤ 0
    rw [bil, hr, hy]
    exact ok.temp.bil_nonpos ok.y.null.future ok.r.null.future
  · change a.n ∘ φ =ᶠ[𝓝 p] X.tailL 3 at en
    have e := en.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (ok.reg.diff (by decide)) hd, (X.tailL 3).fderiv] at e
    change X.tailL 3 v = 0
    rw [← e, ContinuousLinearMap.comp_apply, ← jac_mv φ]
    exact (congrArg _ hr).trans ok.const

def conf (g : Ten) (p : X 4) := uncY p ^ 2 • g p

lemma phys_conf (g : Ten) (hp : ret p < 0) (hy : 0 < uncY p) :
    phys (conf g) =ᶠ[𝓝 p] g := by
  filter_upwards [(differentiableAt_uncY hp).continuousAt.eventually_ne hy.ne'] with q hq
  rw [phys, conf, smul_smul, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_smul]

lemma conf_phys (g : Ten) (hp : ret p < 0) (hy : 0 < uncY p) :
    conf (phys g) =ᶠ[𝓝 p] g := by
  filter_upwards [(differentiableAt_uncY hp).continuousAt.eventually_ne hy.ne'] with q hq
  rw [conf, phys, smul_smul, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_smul]

lemma dn (hm : MetricAt 600 g p) (hv : ric g p = 0)
    (hf : Form p (g p)) (hy : 0 < uncY p) :
    DNAt 600 (conf g) p := by
  have ht := TemporalAt.of_metricAt hm (hf.temporal hy)
  have h : CAt 600 (fun q => uncY q ^ 2) p := (contDiffAt_uncY hf.ret_neg).pow 2
  have h2 := pow_pos hy 2
  exact ⟨(ht.smul h h2).metricAt, hf.smul h2,
    fun _ => (ric_congr (phys_conf g hf.ret_neg hy)).trans hv, fun e => False.elim (hy.ne' e)⟩

def Clear (g : Ten) (p : X 4) :=
  ∀ᶠ q in 𝓝 p, TemporalAt 650 g q ∧ ric g q = 0

def Label.out (a : Label) (g : Ten) := conf (pullMetric a.inv g)

/-- Pass to double-null gauge; local result without error bounds. -/
lemma Label.Correct.endgame (h : a.Correct g t x)
    (hc : Clear g (X.cons t x)) :
    (∀ᶠ p in 𝓝 (X.cons t x), DNAt 600 (a.out g) p) ∧
    (slice (phys (a.out g)) t).eval x = (slice g t).eval x := by
  have c := h.back.reg.continuousAt.tendsto
  rw [h.inv_fix] at c
  have forms : ∀ᶠ p in 𝓝 (X.cons t x), DNAt 600 (a.out g) p ∧ 0 < uncY p := by
    filter_upwards [h.back.around (by decide), (c.eventually h.ok).eventually_nhds,
      c.eventually hc] with p o ok clear
    have j := o.det (by decide)
    obtain ⟨hf, hy⟩ := chart_form (o.reg.diff (by decide)) j (ok.and o.left)
    have m := clear.1.metricAt
    refine ⟨dn ((m.lower (by decide)).pull (o.reg.lower (by decide)) j) ?_ hf hy, hy⟩
    rw [ric_pull (m.lower (by decide)) (o.reg.lower (by decide)) j, clear.2, Mat.zero_pull]
  refine ⟨forms.mono fun _ => And.left, ?_⟩
  obtain ⟨dn', hy⟩ := forms.self_of_nhds
  have ht := opp_timely (by decide) h.opp h.timely
  rw [h.fix] at ht
  exact (slice_congr (phys_conf _ dn'.form.ret_neg hy)).trans (slice_keep (by
    filter_upwards [h.plane, reg_plane (k := 1) |>.continuousAt |>.eventually h.opp.left]
      with z hp e
    rw [comp_apply, ← hp]
    exact e.trans hp.symm)
    (hc.self_of_nhds.1.of_le (by decide)) (h.back.reg.lower (by decide)) ht)

/-! ## Shooting rays from a level function -/

lemma reg_time {k : ℕ∞} : CAt k (fun q : X 4 => q 0) p :=
  (contDiff_apply ℝ ℝ 0).contDiffAt

lemma reg_tail {k : ℕ∞} : CAt k X.tail p :=
  (X.tailL 3).contDiff.contDiffAt

/-- Inputs for shooting null rays. On time `t`, the initial spatial
momentum is `db`. `shoot (s,x)` gives the spacetime point at time s
of the ray starting at (t,x). `n` gives the initial x via germ inversion;
`val = b ∘ n` solves the optical equation. -/
structure Fan where
  g : Ten
  t : ℝ
  b : X 3 → ℝ

structure Seed (b : X 3 → ℝ) (x : X 3) : Prop where
  reg : CAt 621 b x
  pos : 0 < b x

namespace Fan
variable (u : Fan)

def init (x : X 3) : Phase 3 := (x, gradCov u.b x)

def shoot (p : X 4) := event (p 0) (flow u.g 0 u.t (p 0) (u.init p.tail))

def undo := nearFixInv u.shoot
def n (p : X 4) := X.tail (u.undo p)
def val (p : X 4) := u.b (u.n p)

lemma plane (x : X 3) : u.shoot (X.cons u.t x) = X.cons u.t x := by
  simp [shoot, flow_self, event, init]

structure Hit (p : X 4) : Prop where
  o : Opp 620 u.undo u.shoot p
  seed : Seed u.b (u.n p)
  flows : Flows u.g 0 u.t (u.undo p 0) (u.init (u.n p))

variable {u}

lemma reg_init (hs : Seed u.b x) : CAt 620 u.init x := by
  have : CAt 620 (gradCov u.b) x :=
    contDiffAt_pi.mpr fun i => hs.reg.pd i (by decide)
  exact contDiffAt_id.prodMk this

lemma launch (hm : TemporalAt 650 u.g (X.cons u.t x))
    (hs : Seed u.b x) (hn : gradCov u.b x ≠ 0) :
    (∀ᶠ q in 𝓝 (X.cons u.t x), u.Hit q) ∧
    u.n ∘ X.cons u.t =ᶠ[𝓝 x] id := by
  let p := X.cons u.t x
  let z := fun q : X 4 => (u.t, q 0, u.init q.tail)
  have ex : p.tail = x := X.tail_cons ..
  have h : Good u.g 0 u.t (u.init p.tail) :=
    good_null.mpr (by rw [ex]; exact ⟨hm.of_le (by decide), hn⟩)
  have hz : CAt 620 z p :=
    contDiffAt_const.prodMk (reg_time.prodMk ((reg_init (ex.symm ▸ hs)).chain reg_tail))
  have hf := h.flows.reg_of (k := 620) (by
    intro v hv
    rw [uIcc_self, mem_singleton_iff] at hv
    rw [hv, flow_self, ex]
    exact hm.metricAt.reg.lower (by decide)) (fun _ _ => contDiffAt_const)
  have hp := CAt.chain (f := z) hf hz
  have hr : CAt 620 u.shoot p := reg_cons reg_time hp.fst
  have hd := hr.diff (by decide)
  have ht : Timely (jac u.shoot p) := by
    let v := X.cons (d := 3) 1 0
    apply timely (φ := u.shoot) (t := u.t) (Eventually.of_forall u.plane) hd
      (show 0 < v 0 from zero_lt_one)
    rw [← jac_mv, jac_time (φ := u.shoot) (fun _ => rfl) hd]
    exact zero_lt_one
  have o : Opp 620 u.shoot u.undo p := near_inverse hr ht.det (u.plane x)
  have i : Opp 620 u.undo u.shoot p := (show u.shoot p = p from u.plane x) ▸ o.symm
  have e : u.undo p = p := by simpa only [p, u.plane] using o.eq
  constructor
  · have c := i.reg.continuousAt.tendsto
    rw [e] at c
    have n : Tendsto u.n (𝓝 p) (𝓝 x) := by
      simpa +unfoldPartialApp only [ex, Fan.n, comp_def] using
        (reg_tail (k := 1)).continuousAt.tendsto.comp c
    filter_upwards [i.around (by decide),
      n.eventually (hs.reg.eventually (by decide)),
      n.eventually (hs.reg.continuousAt.eventually (lt_mem_nhds hs.pos)),
      (hz.continuousAt.tendsto.comp c).eventually h.flows.eventually]
      with q o r s f using ⟨o, ⟨r, s⟩, f⟩
  · filter_upwards [reg_plane (k := 1) |>.continuousAt |>.eventually o.left] with y hy
    rw [comp_apply, u.plane, id_eq] at hy
    rw [comp_apply, n, hy, X.tail_cons, id_eq]

namespace Hit

lemma reg (h : u.Hit p) : CAt 620 u.n p := reg_tail.chain h.o.reg

def endpoint (u : Fan) (p : X 4) :=
  flow u.g 0 u.t (u.undo p 0) (u.init (u.n p))

lemma event_eq (h : u.Hit p) : event (u.undo p 0) (endpoint u p) = p := h.o.eq

/-- Contact invariance gives the whole differential of `val`. -/
lemma momentum (h : u.Hit p) :
    gradCov u.val p = Ray.momentum u.g 0 (u.undo p 0) (endpoint u p) := by
  have dn := h.reg.diff (by decide)
  have db := h.seed.reg.diff (by decide)
  let z q := u.init (u.n q)
  have dz : DifferentiableAt ℝ z p := ((reg_init h.seed).chain h.reg).diff (by decide)
  let x q := event (u.undo q 0) (endpoint u q)
  have e : x =ᶠ[𝓝 p] id := h.o.left
  have dx : DifferentiableAt ℝ x p := differentiableAt_id.congr_of_eventuallyEq e
  symm
  apply dotProduct_eq
  intro v
  have he := contact_slice dx dz h.flows
    (.of_forall fun q => (X.tail_cons _ (endpoint u q).1).symm) v
  rw [e.fderiv_eq, fderiv_id] at he
  refine he.trans ?_
  change gradCov u.b _ ⬝ᵥ fderiv ℝ u.n p v = gradCov (u.b ∘ u.n) p ⬝ᵥ v
  rw [grad_dot, grad_dot, fderiv_comp p db dn]
  rfl

lemma good (h : u.Hit p) :
    Good u.g 0 (u.undo p 0) (endpoint u p) := h.flows.good

lemma optical (h : u.Hit p) : Optical u.g u.val p := by
  refine ⟨(h.seed.reg.lower (by decide)).chain h.reg, h.seed.pos, ?_⟩
  rw [raised, h.momentum]
  simpa only [h.event_eq] using light_momentum h.good

/-- Differentiate the initial point label along the same ray as it
passes through `p`. -/
lemma const (h : u.Hit p) :
    fderiv ℝ u.n p (raised u.g u.val p) = 0 := by
  let t := u.undo p 0
  let z := u.init (u.n p)
  let c (s : ℝ) := event s (flow u.g 0 u.t s z)
  let v := event 1 (rhs u.g 0 t (endpoint u p))
  have dc : HasDerivAt c v t :=
    (X.consEquiv 3).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk h.flows.hasDerivAt.fst)
  have e : c t = p := h.event_eq
  have ev : u.n ∘ c =ᶠ[𝓝 t] (fun _ => u.n p) := by
    have cp : Tendsto (fun s => X.cons s (u.n p)) (𝓝 t) (𝓝 (u.undo p)) := by
      have := (reg_cons (k := 1) (a := t) contDiffAt_id
        (contDiffAt_const (c := u.n p))).continuousAt.tendsto
      simpa only [id_eq, n, t, X.cons_tail] using this
    filter_upwards [cp.eventually h.o.right] with s hs
    rw [comp_apply, shoot, X.tail_cons, X.cons_zero, id_eq] at hs
    rw [comp_apply, n, show u.undo (c s) = _ from hs, X.tail_cons]
  have dn := (h.reg.diff (by decide)).hasFDerivAt
  rw [← e] at dn
  have de := (dn.comp_hasDerivAt t dc).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq ev)
  let τ := tick u.g 0 t (endpoint u p)
  have vel : velocity u.g 0 t (endpoint u p) = raised u.g u.val p := by
    rw [raised, h.momentum]
    change (u.g (event (u.undo p 0) (endpoint u p))).inv.mv (Ray.momentum _ _ _ _) = _
    rw [h.event_eq]
  have v' : v = τ • raised u.g u.val p := vel ▸ h.good.base
  rw [e, v', map_smul] at de
  exact (smul_eq_zero.mp de).resolve_left h.good.tick_pos.ne'

end Hit
end Fan

def gap (t : ℝ) (x : X 3) := -t / len x

lemma len_ne (hx : 0 < len x) : gradCov len x ≠ 0 := by
  have h := len_pos.mp hx
  have e : gradCov len x = ang x :=
    dotProduct_eq _ _ fun v => (grad_dot ..).trans (fderiv_len_ang h v)
  rw [e, ← len_pos, len_ang h]
  exact zero_lt_one

lemma gap_seed (ht : t < 0) (hx : 0 < len x) : Seed (gap t) x :=
  ⟨contDiffAt_const.div (reg_len hx) hx.ne', div_pos (neg_pos.mpr ht) hx⟩

lemma gap_ne (ht : t < 0) (hx : 0 < len x) : gradCov (gap t) x ≠ 0 := by
  intro h
  have hg := gap_seed ht hx
  have d := (hg.reg.diff (by decide)).hasFDerivAt.mul
    ((reg_len hx).diff le_rfl).hasFDerivAt
  have e : gap t * len =ᶠ[𝓝 x] fun _ => -t := by
    filter_upwards [(reg_len (k := 1) hx).continuousAt.eventually_ne hx.ne']
      with z hz using div_mul_cancel₀ _ hz
  apply len_ne hx
  refine dotProduct_eq _ _ fun v => ?_
  have := congrArg (· v) (d.fderiv.symm.trans e.fderiv_eq)
  rw [fderiv_fun_const, add_apply, smul_apply, smul_apply, ← grad_dot (gap t), h, zero_dotProduct,
    smul_zero, add_zero, smul_eq_mul] at this
  rw [grad_dot, zero_dotProduct]
  exact (mul_eq_zero.mp this).resolve_left hg.pos.ne'

/-- Labels by shooting, initialized separately for r and y. -/
def build (g : Ten) (t : ℝ) : Label :=
  let u : Fan := ⟨g, t, len⟩
  let v : Fan := ⟨g, t, gap t⟩
  ⟨u.val, v.val, u.n⟩

lemma correct (ht : t < 0) (hx : 0 < len x) (h : Clear g (X.cons t x)) :
    (build g t).Correct g t x := by
  let u : Fan := ⟨g, t, len⟩
  let v : Fan := ⟨g, t, gap t⟩
  have m := h.self_of_nhds.1
  obtain ⟨hu, hu'⟩ := Fan.launch (u := u) m ⟨reg_len hx, hx⟩ (len_ne hx)
  obtain ⟨hv, hv'⟩ := Fan.launch (u := v) m (gap_seed ht hx) (gap_ne ht hx)
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, h] with p u v h
    exact ⟨h.1.temporal, u.optical, v.optical, u.reg, rfl, u.const⟩
  · filter_upwards [hu', hv',
      (reg_len (k := 1) hx).continuousAt.eventually_ne hx.ne'] with z ru yv hz
    rw [comp_apply, id_eq] at ru yv
    change X.cons (-(len (u.n _) * gap t (v.n _))) (u.n _) = _
    rw [ru, yv, gap, mul_div_cancel₀ _ hz, neg_neg]

/-! ## Reference optical labels -/

def std : Label := ⟨rad, uncY, X.tail⟩

lemma std_ok (hf : Form p (g p)) (hy : 0 < uncY p) : std.Ok g p := by
  have e : raised g std.r p = (f p (g p))⁻¹ • L p := by
    change raised g rad p = _
    rw [raised, grad_dr, Mat.mv_neg, hf.raise_du, neg_smul, neg_neg]
  have hp : 0 < rad p := neg_lt_zero.mp hf.ret_neg
  have like := fun {w} => (hf.oriented.lightlike_iff (v := w) (hf.dt_isTime hy)).mp
  refine ⟨hf.temporal hy, ⟨reg_rad hp, hp, ?_⟩,
    ⟨contDiffAt_uncY hf.ret_neg, hy, like hf.lightlike_N⟩, reg_tail, rfl, ?_⟩
  · rw [e]; exact like (hf.lightlike_L.smul (inv_pos.mpr hf.f_pos))
  · change fderiv ℝ (X.tailL 3) p _ = 0
    rw [(X.tailL 3).fderiv, e, map_smul]
    change _ • X.tail (L p) = 0
    rw [L, X.tail_cons, smul_zero]

lemma std_chart (hp : ret p < 0) : std.chart =ᶠ[𝓝 p] id := by
  filter_upwards [ev_ret_neg hp] with q hq
  change X.cons (-(rad q * uncY q)) q.tail = q
  rw [← neg_mul, rad_eq, ret_mul hq, X.cons_tail]

lemma std_correct (h : ∀ᶠ p in 𝓝 (X.cons t x), std.Ok g p) : std.Correct g t x :=
  ⟨h, (std_chart (neg_lt_zero.mpr h.self_of_nhds.r.pos)).comp_tendsto
    (reg_plane (k := 1)).continuousAt⟩

/-! ## Scale covariance -/

variable {D c : ℝ}

lemma Optical.push_zoom (h : Optical g s (zoom D p)) (hd : 0 < D) (c : ℝ) :
    (jac (zoom D) p).mv (raised (scaled D g) (c • (s ∘ zoom D)) p) =
      D^2 • c • raised g s (zoom D p) := by
  have d := h.reg.diff (by decide)
  have e : gradCov (c • (s ∘ zoom D)) p = c • gradCov (s ∘ zoom D) p :=
    dotProduct_eq _ _ fun v => by
      rw [grad_dot, fderiv_const_smul (d.comp p diff_zoom), smul_dotProduct, grad_dot]
      rfl
  rw [raised, scaled, Pi.smul_apply, Mat.inv_smul, inv_inv, Mat.smul_mv, e,
    Mat.mv_smul _ c, Mat.mv_smul, Mat.mv_smul]
  exact congrArg (fun v => D^2 • c • v)
    (push diff_zoom (zoom_timely hd).det d .rfl)

lemma Optical.scale (h : Optical g s (zoom D p)) (hd : 0 < D) (hc : 0 < c)
    (ht : Temporal (g (zoom D p))) :
    Optical (scaled D g) (c • (s ∘ zoom D)) p := by
  refine ⟨(h.reg.chain reg_zoom).const_smul c, mul_pos hc h.pos, ?_⟩
  have h2 := pow_pos hd 2
  refine (lightlike_smul (inv_pos.mpr h2)).mpr (((zoom_timely hd).lightlike ht).mpr ?_)
  rw [h.push_zoom hd]
  exact (h.null.smul hc).smul h2

def Label.scale (a : Label) (D : ℝ) : Label :=
  ⟨D⁻¹ • (a.r ∘ zoom D), D • (a.y ∘ zoom D), D⁻¹ • (a.n ∘ zoom D)⟩

lemma Label.Ok.scale (h : a.Ok g (zoom D p)) (hd : 0 < D) :
    (a.scale D).Ok (scaled D g) p := by
  have hi := inv_pos.mpr hd
  refine ⟨by rw [scaled_eq]; exact shrink_temporal hd h.temp,
    h.r.scale hd hi h.temp, h.y.scale hd hd h.temp,
    (h.reg.chain reg_zoom).const_smul D⁻¹, ?_, ?_⟩
  · change len (D⁻¹ • a.n (zoom D p)) = _
    rw [len_smul, abs_of_pos hi, h.radius]; rfl
  · have d := h.reg.diff (by decide)
    simp only [Label.scale]
    rw [fderiv_const_smul (d.comp p diff_zoom), fderiv_comp p d diff_zoom, smul_apply,
      ContinuousLinearMap.comp_apply, ← jac_mv (zoom D), h.r.push_zoom hd,
      map_smul, map_smul, h.const, smul_zero, smul_zero, smul_zero]

lemma scale_std (hd : 0 < D) : std.scale D = std := by
  unfold std Label.scale
  simp only [Label.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext p <;> rw [Pi.smul_apply, comp_apply]
  · rw [zoom_rad _ _ hd, smul_eq_mul, inv_mul_cancel_left₀ hd.ne']
  · rw [uncY_zoom hd, smul_eq_mul, mul_div_cancel₀ _ hd.ne']
  · rw [zoom_tail, inv_smul_smul₀ hd.ne']

def conjugate (D : ℝ) (φ : X 4 → X 4) := zoom D⁻¹ ∘ φ ∘ zoom D

lemma chart_scale (hd : 0 < D) :
    (a.scale D).chart = conjugate D a.chart := by
  funext p
  simp only [conjugate, Label.chart, Label.scale, comp_apply, zoom_cons, Pi.smul_apply,
    smul_eq_mul]
  congr 2
  field_simp

lemma Label.Correct.scale (h : a.Correct g t (D • x)) (hd : 0 < D) :
    (a.scale D).Correct (scaled D g) t x := by
  have c : ContinuousAt (fun z => D • z) x := by fun_prop
  have cz := (diff_zoom (d := D) (q := X.cons t x)).continuousAt.tendsto
  rw [zoom_cons] at cz
  refine ⟨(cz.eventually h.ok).mono (fun _ ho => ho.scale hd), ?_⟩
  filter_upwards [c.eventually h.plane] with z hz
  rw [comp_apply, ← zoom_cons] at hz
  rw [chart_scale hd, comp_apply, conjugate, comp_apply, comp_apply, hz, inv_zoom _ _ hd]

lemma scale_inv (hd : 0 < D) (h : a.Correct g t (D • x)) :
    Opp 620 (conjugate D a.inv) (a.scale D).chart (X.cons t x) ∧
    conjugate D a.inv (X.cons t x) = X.cons t x := by
  rw [chart_scale hd]
  have o : Opp 620 (zoom D) (zoom D⁻¹) (X.cons t x) :=
    ⟨reg_zoom, reg_zoom, Eventually.of_forall (fun _ => inv_zoom _ _ hd),
      Eventually.of_forall (fun _ => zoom_inv _ _ hd)⟩
  have o'' : Opp 620 a.inv a.chart (zoom D (X.cons t x)) := by rw [zoom_cons]; exact h.back
  have fix : a.inv (zoom D (X.cons t x)) = zoom D (X.cons t x) := by rw [zoom_cons]; exact h.inv_fix
  have o' : Opp 620 (zoom D⁻¹) (zoom D) ((a.inv ∘ zoom D) (X.cons t x)) := by
    rw [comp_apply, fix]; exact o.symm
  refine ⟨o'.comp (o''.comp o), ?_⟩
  rw [conjugate, comp_apply, comp_apply, fix, inv_zoom _ _ hd]

lemma scale_pull (h : DifferentiableAt ℝ φ (zoom D p))
    (h' : DifferentiableAt ℝ ψ p) (e : φ ∘ zoom D = zoom D ∘ ψ) :
    scaled D (pullMetric φ g) p = pullMetric ψ (scaled D g) p := by
  rw [scaled, Pi.smul_apply, ← pullMetric_comp g h diff_zoom, e, pullMetric_comp g diff_zoom h']
  exact (Mat.smul_pull ..).symm

lemma conf_scale (g : Ten) (hd : 0 < D) (p : X 4) :
    pullMetric (zoom D) (conf g) p = conf (scaled D g) p := by
  rw [pullMetric, conf, Mat.smul_pull, uncY_zoom hd, div_pow, div_eq_mul_inv, mul_smul]
  rfl

lemma scale_out (hd : 0 < D) (h : a.Correct g t (D • x)) :
    pullMetric (zoom D) (a.out g) =ᶠ[𝓝 (X.cons t x)]
      conf (pullMetric (conjugate D a.inv) (scaled D g)) := by
  have c := (diff_zoom (d := D) (q := X.cons t x)).continuousAt.tendsto
  rw [zoom_cons] at c
  filter_upwards [c.eventually (h.back.around (by decide)),
    (scale_inv hd h).1.around (by decide)] with p o o'
  rw [Label.out, conf_scale _ hd, conf,
    scale_pull (o.reg.diff (by decide)) (o'.reg.diff (by decide)) (by
      funext q; exact (zoom_inv _ _ hd).symm)]
  rfl

/-! ## Normal derivatives of optical labels

We need comparison after length zooms. By scale covariance it suffices
to work directly on a fixed scale. Apply `Twin.cauchy` to the label fields,
all three together, using the metric as the given coefficient.
-/

abbrev Triple := ℝ × ℝ × X 3

def Label.val (a : Label) (p : X 4) : Triple := (a.r p, a.y p, a.n p)

abbrev Arg := Mat 4 × Triple × (Fin 3 → Triple)

def slopeR (z : Arg) : X 3 := fun i => (z.2.2 i).1
def slopeY (z : Arg) : X 3 := fun i => (z.2.2 i).2.1

def rate (z : Arg) : Triple :=
  let v := vel z.1 0 (slopeR z)
  (- ham z.1 0 (slopeR z), - ham z.1 0 (slopeY z),
    (v 0)⁻¹ • - ∑ i : Fin 3, v i.succ • (z.2.2 i).2.2)

lemma Label.Ok.smooth (h : a.Ok g p) : CAt 620 a.val p :=
  h.r.reg.prodMk (h.y.reg.prodMk h.reg)

lemma Optical.normal (h : Optical g s p) (ht : Temporal (g p)) :
    let k := X.tail (gradCov s p)
    pd 0 s p = -ham (g p) 0 k ∧ vel (g p) 0 k = raised g s p := by
  have e := (null_cov ht h.null).2
  exact ⟨congrArg (· 0) e.symm, congrArg (g p).inv.mv e⟩

lemma Label.Ok.eqn (h : a.Ok g p) :
    pd 0 a.val p = rate (g p, a.val p, fun i => pd i.succ a.val p) := by
  have dn := h.reg.diff (by decide)
  have dy := h.y.reg.diff (by decide)
  have triple (i) : pd i a.val p = (pd i a.r p, pd i a.y p, pd i a.n p) := by
    rw [← pd_prod _ dy dn, ← pd_prod _ (h.r.reg.diff (by decide)) (dy.prodMk dn)]
    rfl
  simp only [triple, rate]
  refine Prod.ext (h.r.normal h.temp).1 (Prod.ext (h.y.normal h.temp).1 ?_)
  let v := raised g a.r p
  have v0 : 0 < v 0 := h.r.null.2.trans_eq (dtCov_dot _)
  let k : X 3 := fun i => pd i.succ a.r p
  have he : vel (g p) 0 k = v := (h.r.normal h.temp).2
  have e := h.const
  rw [fderiv_eq_sum, Fin.sum_univ_succ] at e
  have e' : v 0 • pd 0 a.n p = -(∑ i : Fin 3, v i.succ • pd i.succ a.n p) :=
    eq_neg_of_add_eq_zero_left e
  change pd 0 a.n p = (vel (g p) 0 k 0)⁻¹ • -∑ i : Fin 3, vel (g p) 0 k i.succ • pd i.succ a.n p
  rw [he, ← e', inv_smul_smul₀ v0.ne']

lemma reg_rate {z : Arg} (ht : Temporal z.1) (hr : slopeR z ≠ 0) (hy : slopeY z ≠ 0) :
    CAt ⊤ rate z := by
  have eval (i) : CAt ⊤ (fun q : Arg => q.2.2 i) z := by unfold CAt; fun_prop
  have cr : CAt ⊤ slopeR z := contDiffAt_pi.mpr fun i => (eval i).fst
  have cy : CAt ⊤ slopeY z := contDiffAt_pi.mpr fun i => (eval i).snd.fst
  have rr := (radicand_zero_pos ht).mpr hr
  have ry := (radicand_zero_pos ht).mpr hy
  let V := fun z : Arg => vel z.1 0 (slopeR z)
  have c : CAt ⊤ (fun q : Arg => (q.1, (0 : ℝ), slopeR q)) z :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk cr)
  have c' : CAt ⊤ (fun q : Arg => (q.1, (0 : ℝ), slopeY q)) z :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk cy)
  have cv : CAt ⊤ V z := by
    have h := (vel_reg ht rr).comp z c
    exact h
  have cv' := contDiffAt_pi.mp cv
  have iv := (cv' 0).inv (vel_pos ht rr).ne'
  have sum : CAt ⊤ (fun q => ∑ i : Fin 3, V q i.succ • (q.2.2 i).2.2) z :=
    ContDiffAt.sum (fun i _ => (cv' _).smul (eval i).snd.snd)
  have chr := (ham_reg ht rr).comp z c
  have chy := (ham_reg ht ry).comp z c'
  exact chr.neg.prodMk (chy.neg.prodMk (iv.smul sum.neg))

def start (t : ℝ) (x : X 3) : Triple := (len x, gap t x, x)

def startLift (t : ℝ) (x : X 3) := (start t x, fun i => pd i (start t) x)

lemma start_reg (ht : t < 0) (hx : 0 < len x) : CAt 621 (start t) x :=
  (reg_len hx).prodMk ((gap_seed ht hx).reg.prodMk contDiffAt_id)

/-- Regularity of the PDE RHS at initial tuples. -/
lemma start_base (ht : t < 0) (hx : 0 < len x) {m : Mat 4} (hm : Temporal m) :
    CAt ⊤ rate (m, startLift t x) := by
  have d₁ := (reg_len hx).diff le_rfl
  have d₂ := (gap_seed ht hx).reg.diff (by decide)
  have e (i) : pd i (start t) x = (pd i len x, pd i (gap t) x, pd i id x) := by
    rw [← pd_prod i d₂ differentiableAt_id, ← pd_prod i d₁ (d₂.prodMk differentiableAt_id)]
    rfl
  apply reg_rate hm
  · unfold slopeR; simp only [startLift, e]; exact len_ne hx
  · unfold slopeY; simp only [startLift, e]; exact gap_ne ht hx

namespace Label.Correct

lemma germ (h : a.Correct g t x) : Wave.slice a.val t =ᶠ[𝓝 x] start t := by
  filter_upwards [h.plane, (reg_plane (k := 1)).continuousAt.eventually h.ok] with z he ok
  obtain ⟨r, y, n⟩ := revealed ok he
  rw [rad, X.tail_cons] at r
  rw [uncY, ret, X.tail_cons, X.cons_zero, div_neg, ← neg_div] at y
  rw [X.tail_cons] at n
  exact Prod.ext r (Prod.ext y n)

lemma lift (h : a.Correct g t x) : startLift t x =
    (a.val (X.cons t x), fun i : Fin 3 => pd i.succ a.val (X.cons t x)) := by
  refine Prod.ext h.germ.symm.self_of_nhds (funext fun i => ?_)
  exact (pd_congr i h.germ.symm).trans
    (Wave.pd_slice i (h.ok.self_of_nhds.smooth.diff (by decide)))

lemma spatial (h : a.Correct g t x) (w : List (Fin 3)) (hw : w.length ≤ 620) :
    pds w (start t) x = pds (w.map Fin.succ) a.val (X.cons t x) :=
  (pds_congr w h.germ.symm).trans
    (Wave.pds_slice w (h.ok.self_of_nhds.smooth.lower (by exact_mod_cast hw)))

end Label.Correct

section
open scoped EO
variable {xs : ℋ (X 3)} {ε : ℋ ℝ} {u : ℋ Label} {G H : ℋ Ten}

/-- Metric differs by O(ε) on jets at the sequence of gate
points; thus so do optical labels. `H` is the reference metric here.
PDE comparison based at the limit tuple for the reference. -/
lemma twin_labels (ht : t < 0) (hx : 0 < len x) (hc : Cv xs x)
    (hu : Ev (u.Correct G t xs)) (hs : Ev (std.Correct H t xs))
    (h : Twin 620 ε G H (X.cons t xs) (X.cons t xs))
    (hb : Stable (H (X.cons t xs))) :
    Twin 620 ε u.val std.val (X.cons t xs) (X.cons t xs) := by
  have all (j : Fin 4) : j = 0 ∨ ∃ i : Fin 3, i.succ = j :=
    Fin.cases (.inl rfl) (fun i => .inr ⟨i, rfl⟩) j
  have c := start_reg ht hx
  refine Twin.cauchy 0 Fin.succ rate Fin.succ_ne_zero all h
    (hu.mono fun h => h.ok.self_of_nhds.smooth)
    (hs.mono fun h => h.ok.self_of_nhds.smooth)
    (hu.mono fun h => h.ok.mono fun _ h => h.eqn)
    (hs.mono fun h => h.ok.mono fun _ h => h.eqn) ?_ ?_
  · intro a ha
    obtain ⟨m, hm, htm⟩ := hb
    have cs : ContinuousAt (startLift t) x :=
      c.continuousAt.prodMk (continuousAt_pi.mpr fun i =>
        (c.pd (l := 1) i (by decide)).continuousAt)
    have e : a = (m, startLift t x) :=
      tendsto_nhds_unique ha ((cv_pair hm (hc.post cs)).congr_ev
        (hs.mono fun h => Prod.ext rfl h.lift))
    exact e.symm ▸ (start_base ht hx htm).lower le_top
  · intro w hw h0
    obtain ⟨v, rfl⟩ := Tangential.range_spatial 0 Fin.succ all w h0
    rw [List.length_map] at hw
    exact (Close.refl (hc.post (c.pds (l := 0) v (by enat_omega)).continuousAt)).congr
      (hu.mono fun h => h.spatial v hw) (hs.mono fun h => h.spatial v hw)

lemma ret_gate (t : ℝ) (hx : 0 < len x) : ret (X.cons t x) < 0 :=
  neg_lt_zero.mpr (by rwa [X.tail_cons])

lemma twin_dn (ht : t < 0) (hx : 0 < len x) (hc : Cv xs x)
    (hu : Ev (u.Correct G t xs)) (hs : Ev (std.Correct H t xs))
    (h : Twin 620 ε G H (X.cons t xs) (X.cons t xs))
    (hb : Stable (H (X.cons t xs))) {i : ℋ (X 4 → X 4)}
    (hi : Ev (Opp 620 i u.chart (X.cons t xs) ∧ i (X.cons t xs) = X.cons t xs)) :
    Twin 600 ε (conf (pullMetric i G)) (conf H) (X.cons t xs) (X.cons t xs) := by
  let q : ℋ (X 4) := X.cons t xs
  have cq : Cv q (X.cons t x) := cv_cons cv_const hc
  have e : Ev (q = i q) := hi.mono fun h => h.2.symm
  have tl := twin_labels ht hx hc hu hs h hb
  have tc : Twin 620 ε u.chart id q q := by
    have tt : Twin 620 ε u.chart std.chart q q :=
      ((tl.fst.mul tl.snd.fst).neg).cons tl.snd.snd
    refine tt.congr_right ?_
    exact (cq.ev (ev_ret_neg (ret_gate t hx))).mono fun h => (std_chart h).symm
  have ti : Twin 620 ε i id q q :=
    twin_opp (hi.mono fun h => h.1)
      (Ev.all ⟨contDiffAt_id, contDiffAt_id, .rfl, .rfl⟩)
      (tc.congr_pt e (Ev.all rfl)) (.refl cq) ((Close.refl cq).congr e (Ev.all rfl))
      (p := ContinuousLinearMap.id ℝ _) (by simp only [fderiv_id]; exact cv_const)
      ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have tp : Twin 600 ε (pullMetric i G) H q q := by
    have tp : Twin 600 ε (pullMetric i G) (pullMetric id H) q q :=
      Twin.pull_metric ((h.congr_pt e (Ev.all rfl)).lower (by decide)) (ti.lower (by decide))
    simpa only [pullMetric_id] using tp
  exact (Twin.fixed (fun p => uncY p ^ 2) (.refl cq) cq
    ((contDiffAt_uncY (ret_gate t hx)).pow 2)).smul tp

end

/-! ## Through the gate

Both metrics here are physical and in the same (`-Y`, n) coordinate
system, the second already in double-null form. Use only germs near
the gate with sufficient post margin.
-/

variable {e : Exterior} {Y : ℝ} {d ε : ℋ ℝ} {G M : ℋ Ten}

/-- Physical metric G and DN reference in common coordinates;
M is another representation of the middle metric that we want
to glue to. Test closeness at gate points in length zooms. -/
structure Corridor (e : Exterior) (Y : ℝ) (d ε : ℋ ℝ) (G M : ℋ Ten) : Prop where
  ready : e.Ready
  gate : Y ∈ Ioo (0 : ℝ) e.width
  margin : Ev (0 < d ∧ d < e.width)
  tiny : Tiny ε
  through : Ev (∀ z, 1 - d ≤ len z → Clear G (X.cons (-Y) z) ∧
    (slice G (-Y)).eval z = (slice M 1).eval z)
  close {s : ℋ ℝ} {z : ℋ (X 3)} {z₀ : X 3} :
    Wide s (len z₀) → Cv z z₀ → Ev (1 - d ≤ len (s • z)) →
    Twin 620 (err ε s) (scaled s G) (scaled s (phys e.h)) (X.cons (-Y) z) (X.cons (-Y) z) ∧
    Stable (scaled s (phys e.h) (X.cons (-Y) z))

def send (Y : ℝ) (g : Ten) := (build g (-Y)).out g

lemma std_gate (he : e.Ready) (hy : Y ∈ Ioo (0 : ℝ) e.width)
    (hx : 1 - e.width < len x) :
    std.Correct (phys e.h) (-Y) x := by
  apply std_correct
  have r : ret (X.cons (-Y) x) < -1 + e.width := by rw [ret, X.tail_cons]; linarith
  have t : -X.cons (-Y) x 0 ∈ Ioo (0 : ℝ) e.width := by rwa [X.cons_zero, neg_neg]
  filter_upwards [continuous_ret.continuousAt.eventually (gt_mem_nhds r),
    (reg_time (k := 1)).continuousAt.neg.eventually (isOpen_Ioo.mem_nhds t)] with q hr ht
  change ret q < _ at hr
  change -q 0 ∈ Ioo (0 : ℝ) e.width at ht
  have hq : ret q < 0 := by linarith only [hr, he.width_lt]
  have hyq : 0 < uncY q := div_pos_of_neg_of_neg (neg_pos.mp ht.1) hq
  have mem : q ∈ base e.shape := by
    refine .inl (.inr ⟨hr.le, ?_⟩)
    change -ret q * uncY q ∈ _
    rw [neg_mul, ret_mul hq]
    exact Ioo_subset_Icc_self ht
  exact std_ok ((he.dn _ mem).form.phys hyq) hyq

lemma ref_conf (g : Ten) (hd : 0 < D) (hx : 0 < len x) (ht : t < 0) :
    pullMetric (zoom D) g =ᶠ[𝓝 (X.cons t x)]
      conf (scaled D (phys g)) := by
  have hp := ret_gate t hx
  have hy : 0 < uncY (X.cons t x) := div_pos_of_neg_of_neg ht hp
  rw [← phys_zoom hd]
  exact (conf_phys _ hp hy).symm

namespace Corridor

lemma neg (h : Corridor e Y d ε G M) : -Y < 0 := neg_lt_zero.mpr h.gate.1

lemma all (h : Corridor e Y d ε G M) : Ev (∀ z, 1 - d ≤ len z →
    (build G (-Y)).Correct G (-Y) z ∧ std.Correct (phys e.h) (-Y) z ∧
    (∀ᶠ p in 𝓝 (X.cons (-Y) z), DNAt 600 (send Y G) p) ∧
    (slice (phys (send Y G)) (-Y)).eval z = (slice M 1).eval z) := by
  evt [h.through, h.margin] with ht m
  intro z hz
  obtain ⟨clear, eq⟩ := ht z hz
  have zw : 1 - e.width < len z := (sub_lt_sub_left m.2 _).trans_le hz
  have zp : 0 < len z := by linarith only [h.ready.width_lt, zw]
  have c := correct h.neg zp clear
  obtain ⟨dn, eq'⟩ := c.endgame clear
  exact ⟨c, std_gate h.ready h.gate zw, dn, eq'.trans eq⟩

/-- In zoomed coordinates the resulting conformal metric matches
the reference to high accuracy: apply the unit-scale statement to
the scaled labels, with the conjugated inverse chart. -/
lemma test (h : Corridor e Y d ε G M)
    {s : ℋ ℝ} {z : ℋ (X 3)} (hx : 0 < len x) (hw : Wide s (len x)) (hc : Cv z x)
    (hz : Ev (1 - d ≤ len (s • z))) :
    Twin 600 (err ε s) (pullMetric (zoom s) (send Y G)) (pullMetric (zoom s) e.h)
      (X.cons (-Y) z) (X.cons (-Y) z) := by
  let u : ℋ Label := build G (-Y)
  have hu : Ev (u.Correct G (-Y) (s • z)) := by
    evt [h.all, hz] with ha hb
    exact (ha _ hb).1
  have h₁ : Ev ((u.scale s).Correct (scaled s G) (-Y) z) := by
    evt [hu, hw.pos] with c hp
    exact c.scale hp
  have h₂ : Ev (std.Correct (scaled s (phys e.h)) (-Y) z) := by
    evt [h.all, hz, hw.pos] with ha hb hp
    simpa only [scale_std hp] using ((ha _ hb).2.1.scale hp)
  obtain ⟨twin, stable⟩ := h.close hw hc hz
  refine (twin_dn h.neg hx hc h₁ h₂ twin stable (i := conjugate s u.inv) ?_).congr ?_ ?_
  · evt [hw.pos, hu] with hp c
    exact scale_inv hp c
  · evt [hw.pos, hu] with hp c
    exact scale_out hp c
  evt [hw.pos, (cv_len hc).ev (lt_mem_nhds hx)] with hp hx
  exact ref_conf _ hp hx h.neg

lemma pull_sub (D : ℝ) (g h : Ten) :
    pullMetric (zoom D) (g - h) =
      fun p => pullMetric (zoom D) g p - pullMetric (zoom D) h p :=
  funext fun _ => Mat.sub_pull ..

lemma mem {m : ℝ} (hp : p ∈ Exterior.gate Y m) :
    X.cons (-Y) p.tail = p ∧ 1 - m ≤ len p.tail :=
  ⟨by rw [← hp.1, X.cons_tail], by have := hp.2; rw [ret] at this; linarith⟩

lemma gate_close (h : Corridor e Y d ε G M) :
    e.GateClose Y d ε (send Y G) := by
  refine ⟨h.gate.1, h.gate.2, h.margin, h.tiny.pos, h.tiny.cv, ?_, ?_⟩
  · evt [h.all] with ha
    intro p hp
    rw [← (mem hp).1]
    exact (ha _ (mem hp).2).2.2.1
  intro s p hp
  have hx : Ev (len p.tail ∈ Icc (1/2) 2) :=
    hp.mono fun h => by simpa only [ret, neg_neg] using h.2.1
  obtain ⟨r, _, hr⟩ := exists_cv_mem isCompact_Icc hx
  obtain ⟨z, hc⟩ := limit_space hr.dom
  have zp := lt_of_lt_of_le (show (0 : ℝ) < 1/2 by norm_num)
    (cv_le cv_const (cv_len hc) (hx.mono fun h => h.1))
  have w : Wide s (len z) := .of_lower zp (show 0 < 1/2 by norm_num) (hp.mono fun h => h.1)
  have m : Ev (1 - d ≤ len (s • p.tail)) := by
    evt [hp] with h
    simpa only [zoom_tail] using (mem h.2.2).2
  simp_rw [pull_sub]
  refine ob_pt (h.test zp w hc m).error ?_
  evt [hp] with h
  rw [← h.2.2.1, zoom_zero, X.cons_tail]

lemma go (h : Corridor e Y d ε G M) : Ev (GoesFar (d/2) M) := by
  have he := h.ready.evolve h.gate_close
  evt [h.all, h.margin, he] with ha m e
  obtain ⟨F, hg, ho, hf⟩ := e
  refine ⟨F, ho, ?_⟩
  intro z hz
  change 1 - d/2 < len z at hz
  rw [hg, ← (ha z (by linarith only [m.1, hz])).2.2.2]
  exact hf z hz.le

end Corridor

/-! ## Passing to a common gate chart -/

open RefBox (bypass)

def into (Y c : ℝ) (p : X 4) := X.cons (1 + c⁻¹ * (p 0 + Y)) p.tail

lemma into_gate (Y c : ℝ) (x : X 3) :
    into Y c (X.cons (-Y) x) = X.cons 1 x := by simp [into]

lemma into_reg {k : ℕ∞} : CAt k (into Y c) p :=
  reg_cons (contDiffAt_const.add (contDiffAt_const.mul (reg_time.add contDiffAt_const)))
    reg_tail

lemma into_diff : DifferentiableAt ℝ (into Y c) p := into_reg.diff le_rfl

lemma bypass_diff : DifferentiableAt ℝ (bypass Y c) p := by
  have h : CAt 1 (bypass Y c) p :=
    reg_cons (contDiffAt_const.add (contDiffAt_const.mul (reg_time.sub contDiffAt_const)))
      reg_tail
  exact h.diff le_rfl

lemma into_left (Y : ℝ) (hc : 0 < c) : bypass Y c ∘ into Y c = id := by
  funext q
  rw [comp_apply, into, RefBox.bypass, X.cons_zero, X.tail_cons, add_sub_cancel_left,
    mul_inv_cancel_left₀ hc.ne', add_comm _ Y, neg_add_cancel_left, X.cons_tail, id_eq]

lemma into_timely (hc : 0 < c) : Timely (jac (into Y c) p) := by
  refine ⟨jac_left_det bypass_diff into_diff (EventuallyEq.of_eq (into_left Y hc)),
    c⁻¹, inv_pos.mpr hc, fun v => ?_⟩
  have d := ((((reg_time (p := p)).diff le_rfl).hasFDerivAt.add_const Y).const_mul c⁻¹).const_add 1
  unfold into
  rw [jac_mv, X.fderiv_cons d.differentiableAt (reg_tail.diff le_rfl), X.cons_zero,
    d.fderiv, smul_apply, smul_eq_mul, time_d]

def pass (Y c : ℝ) (g : Ten) := pullMetric (into Y c) g

lemma pass_scaled (Y c D : ℝ) (g : Ten) :
    scaled D (pass Y c g) = pass Y c (scaled D g) := by
  funext p
  apply scale_pull into_diff into_diff
  funext q
  rw [comp_apply, into, zoom_zero, zoom_tail, comp_apply, into, zoom_cons]

lemma pass_gate (hc : 0 < c) (Y : ℝ) (h : ∀ᶠ p in 𝓝 (X.cons 1 x),
      TemporalAt 650 g p ∧ ric g p = 0) :
    Clear (pass Y c g) (X.cons (-Y) x) ∧
    (slice (pass Y c g) (-Y)).eval x = (slice g 1).eval x := by
  refine ⟨?_, slice_keep (Eventually.of_forall (into_gate Y c))
    (h.self_of_nhds.1.of_le (by decide)) into_reg (into_timely hc)⟩
  rw [← into_gate Y c x] at h
  unfold Clear pass
  filter_upwards [into_diff.continuousAt.eventually h] with p hp
  refine ⟨pull_temporal hp.1 into_reg (into_timely hc), ?_⟩
  rw [ric_pull (hp.1.metricAt.lower (by decide)) into_reg (into_timely hc).det, hp.2,
    Mat.zero_pull]

lemma pass_ref (hc : 0 < c) {f : Ten}
    (he : g =ᶠ[𝓝 (X.cons 1 x)] pullMetric (bypass Y c) f) :
    pass Y c g =ᶠ[𝓝 (X.cons (-Y) x)] f := by
  rw [← into_gate Y c x] at he
  filter_upwards [into_diff.continuousAt.eventually he] with p hp
  unfold pass
  rw [pullMetric_congr (.refl _ _) hp, ← pullMetric_comp f bypass_diff into_diff, into_left _ hc,
    pullMetric_id]

lemma pass_test {z : ℋ (X 3)} (hc : 0 < c) (hz : Cv z x)
    (ht : Twin 700 ε G M (X.cons 1 z) (X.cons 1 z)) (hb : Stable (M (X.cons 1 z))) :
    Twin 620 ε (pass Y c G) (pass Y c M) (X.cons (-Y) z) (X.cons (-Y) z) ∧
    Stable (pass Y c M (X.cons (-Y) z)) := by
  have cp := cv_cons (show Cv (-Y) (-Y) from cv_const) hz
  have he : Ev (X.cons 1 z = into Y c (X.cons (-Y) z)) := Ev.all (into_gate ..).symm
  refine ⟨Twin.pull_metric ((ht.congr_pt he he).lower (by decide))
    (Twin.fixed _ (.refl cp) cp into_reg), ?_⟩
  have hf := hb.congr (he.mono fun e => congrArg M e)
  obtain ⟨m, cm, tm⟩ := hf
  have cj := cp.post (jac_reg (k := 1) (into_reg (Y := Y) (c := c))).continuousAt
  unfold pass pullMetric
  have cu := (cv_pair cm cj).post Mat.smooth_pull.continuous.continuousAt
  exact ⟨_, cu, (into_timely hc).temporal tm⟩

end Gate

open Gate

variable {B : RefBox} {β : Ten} {δ : ℋ ℝ} {d : ℋ Data} {g : ℋ Ten}
  {e : Exterior} {Y : ℝ}

/-! ## Assembly -/

/-- Using far stability of the reference, produce the perturbed far piece.
Although designed to follow `straighten`, this step doesn't need the null
cylinder property. -/
public theorem gate (hb : B.Valid) (hδ : Tiny δ) (hβ : Base B β)
    (hg : Sky β δ d 700 (B.a / 4) g)
    (he : e.Ready) (hy : Y ∈ Ioo (0 : ℝ) e.width) (hen : B.Enters Y e.h) :
    Ev (GoesFar (δ ^ 2) g) := by
  obtain ⟨c, hc, henter⟩ := hen
  let w : ℋ ℝ := 2 * δ ^ 2
  have hw : Tiny w := by
    have h2 := hδ.pow (n := 2) (by decide)
    exact ⟨by simpa only [mul_zero] using h2.cv.const_mul 2,
      h2.pos.mono fun h => mul_pos (by norm_num) h⟩
  have one := times_one (show 0 < B.a/4 from div_pos hb.small.1 (by norm_num))
  have one' := times_one hb.small.1
  suffices H : Corridor e Y w (δ ^ 3) (pass Y c g) g by
    simpa only [w, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using H.go
  refine ⟨he, hy, hw.pos.and (hw.lt he.width_pos), hδ.pow (by decide), ?_, ?_⟩
  · obtain ⟨b, hb, hv⟩ := hg.vac
    evt [hg.metric, hv, hδ.pos, hδ.lt (half_pos hb)] with hm hv hp hsmall
    have hw : w < b * δ := by
      dsimp only [w]
      rw [sq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith only [hsmall]) hp
    intro z hz
    apply pass_gate hc
    let p := X.cons 1 z
    have time : p 0 ∈ times (B.a / 4) := one
    have cp := (reg_time (p := p) (k := 1)).continuousAt
    have radp : 1 - b * δ < rad p :=
      (sub_lt_sub_left hw _).trans_le (by simpa only [p, rad, X.tail_cons])
    filter_upwards [cp.eventually (isOpen_Ioo.mem_nhds time),
      cp.eventually (lt_mem_nhds (show 0 < p 0 from zero_lt_one)),
      cont_rad.continuousAt.eventually (lt_mem_nhds radp)] with q tq pq rq
    exact ⟨(hm q tq).of_le (by decide), hv q tq pq.le rq⟩
  · intro s z z₀ wide cv hz
    have cp := cv_cons (show Cv 1 1 from cv_const) cv
    have wide' : Wide s (rad (X.cons 1 z₀)) := by simpa only [rad, X.tail_cons]
    obtain ⟨twin, stable⟩ := pass_test (Y := Y) hc cv (hg.close wide' cp one)
      (hβ.bound wide' cp one').2
    have agree : Ev (pass Y c (scaled s β) =ᶠ[𝓝 (X.cons (-Y) z)] scaled s (phys e.h)) := by
      evt [hz, hw.lt (half_pos hb.small.1)] with hz hw
      rw [← pass_scaled]
      apply scaled_congr
      rw [zoom_cons]
      have hr : 1 - B.a/2 < len (s • z) := (sub_lt_sub_left hw _).trans_le hz
      apply pass_ref hc
      exact (hβ.agree _ one' (by simpa only [rad, X.tail_cons])).trans
        (henter _ (by linarith only [hb.small.1, hr]))
    simp_rw [pass_scaled]
    exact ⟨twin.congr_right (agree.mono fun h => h.symm),
      stable.congr (agree.mono fun h => h.self_of_nhds)⟩

end Mid

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
