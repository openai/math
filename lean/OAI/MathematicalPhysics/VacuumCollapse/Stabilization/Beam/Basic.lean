module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Grade
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Basic beam estimates
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
  Stabilization.Branching.Rig.Probe.Gaussian.BJ
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced
open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ### Auxiliary lemmas -/

section
variable {E F : Type} [TopologicalSpace E] {P : E → Prop}
  {z : Hy E}

lemma kept_zero [TopologicalSpace F] [T1Space F] [Zero F] {f : E → F}
    (hz : Kept z P) (hc : ∀ x, P x → ContinuousAt f x) (he : Ev (f z = 0)) :
    Kept z (fun x => P x ∧ f x = 0) := by
  have g : Kept (z, f z) (fun p => P p.1 ∧ f p.1 = p.2) :=
    hz.map (f := fun x => (x, f x)) (fun _ h => continuousAt_id.prodMk (hc _ h))
      (fun _ h => ⟨h, rfl⟩)
  exact (g.restrict (isClosed_singleton.preimage continuous_snd) he).map (f := Prod.fst)
    (fun _ _ => continuousAt_fst) (fun _ h => ⟨h.1.1, h.1.2.trans h.2⟩)

lemma kept_lower {f : E → ℝ} (hz : Kept z P)
    (hc : ∀ x, P x → ContinuousAt f x) (hn : ∀ x, P x → f x ≠ 0) :
    f z ≐[mac] 1 := by
  have inv : (f z)⁻¹ ≲[mac] 1 := hz.cost fun _ h => (hc _ h).inv₀ (hn _ h)
  ugrow [hz.cost hc, inv, show Ev (f z ≠ 0) from hz.mem.mono (hn _)]

end

def unit (ξ : V 4) : V 4 := ‖ξ‖⁻¹ • ξ

lemma unit_kept {ξ : Hy (V 4)} (hn : Ev (ξ ≠ 0)) : Kept (unit ξ) (· ≠ 0) := by
  have e : Ev (unit ξ ∈ Metric.sphere 0 1) :=
    hn.mono fun h => by
      simp [unit, norm_smul, norm_ne_zero_iff.mpr h]
  refine (Kept.of_compact (isCompact_sphere ..) e).mono ?_
  rintro _ h rfl
  simp at h

variable {t : Hy ℝ}

lemma exp_mac (ht : t ≲[mac] 1) : Real.exp t ≐[mac] 1 := by
  have k : Kept t (fun _ => True) := .of_bound (by ugrow [ht])
  have h : Real.exp t ≲[mac] 1 := k.cost fun _ _ => Real.continuous_exp.continuousAt
  have g : (Real.exp t)⁻¹ ≲[mac] 1 := k.cost fun _ _ =>
    Real.continuous_exp.continuousAt.inv₀ (Real.exp_ne_zero _)
  ugrow [h, g, show Ev (0 < Real.exp t) from .of_forall (Real.exp_pos _)]

lemma jet_ode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Budget} {A : Hy ℝ} {f g : Hy (ℝ → F)}
    (hv : ‖f t‖ ≲[B] A)
    (hd : Ev (∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s))
    (step : ∀ k : ℕ, JetAt B k A f t → JetAt B k A g t) :
    AllJetAt B A f t := by
  intro k
  induction k with
  | zero =>
    exact .of_order_zero (hd.mono fun e => contDiffAt_zero.mpr
      ⟨_, e, fun _ h => (HasDerivAt.continuousAt h).continuousWithinAt⟩) hv
  | succ k ih =>
    exact ((step k ih).map (ContinuousLinearMap.smulRightL ℝ ℝ F
      (.id ℝ ℝ))).of_hasFDerivAt hv hd

/-!
## Lanes and arcs

Geometry and estimates available already from the chamber input.
-/

section

lemma scaleE_cd : ContDiff ℝ ∞ scaleE :=
  contDiff_const.mul (contDiff_apply ℝ ℝ 0)

lemma grad_scaleE (x : V 4) : grad scaleE x = tx 2 0 := by
  let L : V 4 →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.proj 0
  change grad (L : V 4 → ℝ) x = tx 2 0
  funext i
  rw [grad, pd, L.fderiv]
  cases i using Fin.cases <;> simp [L]

lemma Lane.isOpen (l : Lane) : IsOpen l.interval := isOpen_Ioo

lemma Lane.isOpen_tube (l : Lane) (hc : ∀ t ∈ l.interval, ContinuousAt l.z t) (r : ℝ) :
    IsOpen (l.tube r) := by
  refine isOpen_iff_mem_nhds.mpr fun x ⟨h, h'⟩ => ?_
  have cont : ContinuousAt (fun x : V 4 => x 0) x := (continuous_apply _).continuousAt
  exact inter_mem (cont (l.isOpen.mem_nhds h))
    ((continuousAt_id.dist ((hc _ h).comp (f := fun x : V 4 => x 0) cont)) (gt_mem_nhds h'))

lemma Lane.slice {l : Lane} {r : ℝ} {x y z : V 4} (hx : x ∈ l.tube r) (hy : y ∈ l.tube r)
    (ht : x 0 = y 0) (hz : z ∈ segment ℝ x y) :
    z ∈ l.tube r ∧ z 0 = y 0 := by
  have e : z 0 = y 0 := by
    rcases hz with ⟨a,c,_,_,he,rfl⟩
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ht, ← add_smul, he, one_smul]
  have dx := hx.2
  rw [ht] at dx
  refine ⟨?_, e⟩
  change _ ∈ l.interval ∧ _
  rw [e]
  exact ⟨hy.1, (convex_ball ..).segment_subset dx hy.2 hz⟩

variable [Zoom] [Depth] {b : Hy BackgroundE} {l : Hy Lane} {x : Hy (V 4)}

namespace Timing

variable [Early] [Slow]

lemma times (h : Timing l) :
    Ev (l.lo < l.gate₁ ∧ l.gate₁ < l.gate₂ ∧ l.gate₂ < l.pass ∧ l.pass < l.event ∧
      l.event < T ∧ T < 2 * T ∧ 2 * T < l.hi) := by
  have le : Ev (l.event < T) := by ugrow [h.event, T_tick]
  filter_upwards [h.order, h.final_eq, le, T_tick.1] with i h eq le pos
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, le, by linarith only [pos], by rw [eq]; linarith only [pos]⟩

lemma event_mem (h : Timing l) : Ev (l.event ∈ l.interval) :=
  h.times.mono fun ⟨a, b, c, d, e, f, g⟩ => ⟨a.trans (b.trans (c.trans d)), e.trans (f.trans g)⟩

lemma time_bound (h : Timing l) (ht : Ev (t ∈ l.interval)) : t ≲[subp] 1 := by
  have hint : Ev (|t| ≤ |l.lo| + |l.hi|) := ht.mono fun htm =>
    (abs_le_max_abs_abs htm.1.le htm.2.le).trans (max_le
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  ugrow [h.lo, h.final_eq, T_tick, mac_subp, hint]

end Timing

lemma Timing.decay_bound [Early] (h : Timing l) (ht : Ev (t ∈ l.interval)) :
    decay t ≲[subp] 1 := by
  have le : Ev (0 < decay t ∧ decay t ≤ decay l.lo) := ht.mono fun m =>
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg m.1.le) (by norm_num))⟩
  have b : decay l.lo ≐[mac] 1 := exp_mac (by ugrow [h.lo])
  ugrow [le, b, mac_subp]

lemma decay_tail [Early] [Slow] (ht : Ev (T ≤ t)) (n : ℕ) :
    decay t ≲[subp] r ^ n := by
  have e := exp_tail (x := t / 2) (by ugrow [ht, T_tick]) (by ugrow [ht, T_tick]) n
  have h : Ev (0 ≤ decay t ∧ decay t < r ^ n) :=
    e.mono fun h => ⟨(Real.exp_pos _).le, by rwa [decay, neg_div, ← Real.rpow_natCast]⟩
  ugrow [h]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}

lemma OnTube.cd {B : Hy ℝ} (h : OnTube l B f) (n : ℕ) :
    Ev (∀ x ∈ l.tube r, ContDiffAt ℝ n f x) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h hx n).cd

lemma Decays.slow [Early] (h : Decays l f) (hl : Timing l) : OnTube l 1 f :=
  fun _ hx => (h hx).mono (hl.decay_bound (hx.mono And.left))

lemma Decays.tail [Early] [Slow] (h : Decays l f) (hx : Ev (x ∈ l.tube r)) (ht : Ev (T ≤ x 0)) :
    NullJet f x :=
  fun n => (h hx).mono (decay_tail ht n)

end

namespace Base

variable (h : Base b l)
include h

lemma isOpen : Ev (IsOpen (l.tube r)) :=
  h.ray.mono fun hr => l.isOpen_tube (fun _ ht => (hr _ ht).pos.continuousAt) r

lemma kept_jet (hx : Ev (x ∈ l.tube r)) :
    Kept (b.jet x) (fun z => Good z.2.1) := by
  obtain ⟨K, sk, evK⟩ := h.compact
  refine ⟨Prod.fst '' K, sk.map (Prod.fst '' ·), ?_⟩
  filter_upwards [hx, evK] with i hx hK
  refine ⟨hK.1.compact.image continuous_fst, ⟨_, hK.2 _ hx, rfl⟩, ?_⟩
  rintro _ ⟨⟨z,e⟩, he, rfl⟩
  exact (hK.1.damped he).sliced

lemma kept_u (hx : Ev (x ∈ l.tube r)) : Kept (b.u x) Good :=
  (h.kept_jet hx).map (f := fun z => z.2.1) (fun _ _ => continuousAt_id.snd.fst) (fun _ hz => hz)

lemma jet : OnTube l 1 b.jet :=
  fun _ hx => (h.p hx).prodMk ((h.u hx).prodMk (.pi fun i => (h.u hx).pd i))

lemma u₂ : OnTube l 1 (j2 b.u) :=
  fun _ hx => (h.jet hx).snd.prodMk (.pi fun i => .pi fun j => ((h.u hx).pd j).pd i)

variable [Early]

lemma center : Ev (∀ t ∈ l.interval, l.z t ∈ l.tube r) := by
  filter_upwards [h.ray, r_pos] with i hr hrp t ht
  change _ ∈ l.interval ∧ _
  rw [(hr t ht).time, dist_self]
  exact ⟨ht, Real.rpow_pos_of_pos hrp _⟩

lemma mem (ht : Ev (t ∈ l.interval)) : Ev (l.z t ∈ l.tube r) :=
  (h.center.and ht).mono fun ⟨m, ht⟩ => m _ ht

lemma arc : Ev (∀ t ∈ l.interval, Arc (-1) 0 (b.jet ∘ l.z) (j1 b.energies ∘ l.z) l.ξ t) := by
  filter_upwards [h.ray, h.center, h.point, h.u.cd 1, h.p.cd 1, h.energies] with
    i hr hc hp hu hs he t ht
  have m := hc t ht
  have ray := hr t ht
  apply arc_of_jet _ (hs _ m).continuousAt _ ray.null _ ray.pos
  · rw [zero_smul, add_zero]; exact ray.cov
  · simpa using hu _ m
  · exact he _ m
  · rw [(hp _ m).params_eq]
    change grad scaleE _ = _
    rw [grad_scaleE, mul_neg_one, neg_neg]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma coeff {f : Param × Jet1 (Ten ℝ) → F}
    (hf : ∀ z : Param × Jet1 (Ten ℝ), Good z.2.1 → ContDiffAt ℝ ∞ f z) :
    OnTube l 1 (fun x => f (b.jet x)) :=
  fun _ hx => (h.jet hx).comp_left (((h.kept_jet hx).jet hf).mono_budget mac_subp)

lemma state {f : Ten ℝ → F} (hf : ∀ z : Ten ℝ, Good z → ContDiffAt ℝ ∞ f z) :
    OnTube l 1 (fun x => f (b.u x)) :=
  fun _ hx => (h.u hx).comp_left (((h.kept_u hx).jet hf).mono_budget mac_subp)

lemma a : OnTube l 1 b.a :=
  h.state (fun _ => psym_cd contDiffAt_id)

open scoped SmoothBranching.FastInstances.Normed in
lemma L : OnTube l 1 b.L := by
  intro x hx
  have hb := h.coeff (fun _ => linB_cd contDiffAt_id) hx
  have da (q) := h.coeff (f := fun z => fderiv ℝ form.a (z.1, z.2.1) q) (fun z hz =>
    (((form_a_cd (x := (z.1, z.2.1)) contDiffAt_id hz).fderiv_right le_rfl).comp z
      (contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst)).clm_apply contDiffAt_const) hx
  have dr (q) := h.coeff (f := fun z => fderiv ℝ form.rhs z q) (fun _ hz =>
    ((form_rhs_cd contDiffAt_id hz).fderiv_right le_rfl).clm_apply contDiffAt_const) hx
  exact (h.a hx).prodMk (hb.prodMk (.pi fun i => .pi fun _ =>
    ((AllJetAt.sum fun i _ => .sum fun j _ =>
      ((((da _).apply i).apply j).smul (((h.u₂ hx).snd.apply i).apply j)).mono
        (by ugrow [])).apply i).sub ((dr _).apply i)))

lemma kept_joint (ht : Ev (t ∈ l.interval)) :
    Kept (b.jet (l.z t), unit (l.ξ t)) (fun z => RayNull z.1.2.1 z.2) := by
  have n : Ev (RayNull (b.u (l.z t)) (l.ξ t)) :=
    (h.ray.and ht).mono fun e => (e.1 _ e.2).null
  refine (kept_zero (f := fun z : (Param × Jet1 (Ten ℝ)) × V 4 => quadChar (body z.1.2.1) z.2)
    ((h.kept_jet (h.mem ht)).prodMk
      (unit_kept (n.mono RayNull.ne))) ?_ ?_).mono fun _ e => ⟨e.1.1, e.1.2, e.2⟩
  · exact fun _ hx => (quadChar_cd (body_cd (n := 0) contDiffAt_fst.snd.fst)
      contDiffAt_snd hx.1.det_ne).continuousAt
  · exact n.mono fun e => (e.smul (inv_ne_zero (norm_ne_zero_iff.mpr e.ne))).null

lemma kept_unit (ht : Ev (t ∈ l.interval)) :
    Kept (b.u (l.z t), unit (l.ξ t)) (fun z => RayNull z.1 z.2) :=
  (h.kept_joint ht).map (f := fun z => (z.1.2.1,z.2))
    (fun _ _ => continuousAt_fst.snd.fst.prodMk continuousAt_snd) (fun _ => id)

lemma q (ht : Ev (t ∈ l.interval)) : b.q l t ≐[subp] 1 := by
  have e := kept_lower (f := fun z : Ten ℝ × V 4 => (psym z.1 *ᵥ z.2) 0) (h.kept_unit ht)
    (fun z h => (contDiffAt_pi.mp ((psym_cd (n := 0) (x := z)
      contDiffAt_fst h.good).matrix_mulVec contDiffAt_snd) 0).continuousAt)
    (fun _ h => RayNull.time h)
  simp only [unit, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at e
  change (psym (b.u (l.z t)) *ᵥ l.ξ t) 0 ≐[subp] 1
  ugrow [h.freq ht, e, mac_subp]

lemma sp_freq (ht : Ev (t ∈ l.interval)) : ‖sp (l.ξ t)‖ ≐[subp] 1 := by
  have e := kept_lower (f := fun z : Ten ℝ × V 4 => ‖sp z.2‖) (h.kept_unit ht)
    (fun _ _ => continuousAt_snd.sp.norm) (fun _ h => norm_ne_zero_iff.mpr h.sp_ne)
  simp only [unit, sp_smul, norm_smul, norm_inv, norm_norm] at e
  ugrow [h.freq ht, e, mac_subp]

variable {φ : Hy (V 4 → ℂ)} {Δ : Hy (V 4 → Mat 4 4)}

lemma velocity (hp : Phase b l φ) : OnTube l 1 (b.velocity φ) := by
  intro x hx
  have g : AllJetAt subp 1 (fun x => (j1 φ x).2) x :=
    .pi fun i => (hp.slow hx).pd i
  unfold BackgroundE.velocity
  bjet [h.a hx, g]

lemma divergence (hp : Phase b l φ) : OnTube l 1 (b.divergence φ) :=
  fun _ hx => .sum fun i _ => ((h.velocity hp hx).pd i).apply i

variable [Slow]

lemma space_mac (hx : Ev (x ∈ l.tube r)) : ‖sp x‖ ≲[mac] 1 := by
  have hz := h.space (hx.mono And.left)
  have le : Ev (‖sp x‖ ≤ 1 + ‖sp (l.z (x 0))‖) := by
    filter_upwards [hx, r_pos, r_lt] with i m pos lt
    have close := m.2.le.trans (Real.rpow_le_one pos.le lt.le (by norm_num))
    rw [dist_eq_norm] at close
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add_left ((norm_sp_le _).trans close) _)
  ugrow [hz, le]

lemma tube_bound (hx : Ev (x ∈ l.tube r)) : ‖x‖ ≲[subp] 1 := by
  have ht := h.time_bound (hx.mono And.left)
  have he : Ev (‖x‖ ≤ |x 0| + ‖sp x‖) := .of_forall (by
    intro
    calc
      ‖x‖ = max ‖x 0‖ ‖sp x‖ := by rw [← norm_tx, tx_sp]
      _ ≤ _ := max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _)))
  ugrow [he, ht, h.space_mac hx, mac_subp]

lemma lane_jet (ht : Ev (t ∈ l.interval)) :
    AllJetAt subp 1 (fun s => (l.z s, l.ξ s)) t := by
  let c : Hy ℝ := ‖l.ξ t‖
  have hc : c ≐[subp] 1 := h.freq ht
  have hn : Ev (c ≠ 0) := by ugrow [hc]
  let v := fun p : (Param × Jet1 (Ten ℝ)) × V 4 => rayVel (body p.1.2.1) p.2
  let k := fun p : (Param × Jet1 (Ten ℝ)) × V 4 => rayDK p.1 p.2
  let p : Hy (ℝ → (Param × Jet1 (Ten ℝ)) × V 4) :=
    fun s => (b.jet (l.z s), c⁻¹ • l.ξ s)
  apply jet_ode (g := fun s => (v (p s), c • k (p s)))
  · simp only [Prod.norm_def]
    exact (h.tube_bound (h.mem ht)).max hc.1
  · filter_upwards [hn, h.ray, ht] with i hn hr m
    filter_upwards [l.isOpen.mem_nhds m] with s hs
    dsimp only [v, p, k]
    rw [rayVel_smul _ (inv_ne_zero hn), rayDK_smul _ (inv_ne_zero hn), smul_inv_smul₀ hn]
    exact (hr s hs).pos.prodMk (hr s hs).cov
  · have kept : Kept (p t) (fun z => RayNull z.1.2.1 z.2) := h.kept_joint ht

    intro n j
    have jp : JetAt subp n 1 p t :=
      (j.fst.comp_left (h.jet (h.mem ht) n) (.const _)).prodMk
        ((j.snd.const_smul (B := 1) (by ugrow [hc])).mono (by ugrow []))
    have jv := kept.jet (f := v) (fun _ a =>
      rayVel_cd (body_cd contDiffAt_fst.snd.fst) contDiffAt_snd a.good.det_ne a.q) n
    have jk := kept.jet (f := k) (fun _ a =>
      rayDK_cd contDiffAt_fst contDiffAt_snd a.good a.q) n
    exact (jp.comp_left (jv.mono_budget mac_subp) (.const _)).prodMk
      (((jp.comp_left (jk.mono_budget mac_subp) (.const _)).const_smul hc.1).mono
        (by ugrow []))

lemma z (ht : Ev (t ∈ l.interval)) : AllJetAt subp 1 l.z t :=
  (h.lane_jet ht).fst

lemma ξ (ht : Ev (t ∈ l.interval)) : AllJetAt subp 1 l.ξ t :=
  (h.lane_jet ht).snd

lemma q_jet (ht : Ev (t ∈ l.interval)) : AllJetAt subp 1 (b.q l) t := by
  unfold BackgroundE.q
  bjet [(h.z ht).comp_left (h.a (h.mem ht)), h.ξ ht]

lemma Y_jet (hd : OnTube l 1 Δ) (ht : Ev (t ∈ l.interval)) :
    AllJetAt subp 1 (b.Y l Δ) t := by
  unfold BackgroundE.Y bil
  bjet [(h.z ht).comp_left (hd (h.mem ht)), h.ξ ht, h.q_jet ht, h.q ht]

lemma divRate_jet (hp : Phase b l φ) (ht : Ev (t ∈ l.interval)) :
    AllJetAt subp 1 (b.divRate l φ) t := by
  unfold BackgroundE.divRate
  have e : Ev (‖(2:ℂ) * b.q l t‖ = 2 * |b.q l t|) := .of_forall (by intro; simp)
  bjet [(h.z ht).comp_left (h.divergence hp (h.mem ht)), h.q_jet ht, h.q ht, e]

lemma scalar_jet (hp : Phase b l φ) (hd : OnTube l 1 Δ) (ht : Ev (t ∈ l.interval)) :
    AllJetAt subp 1 (b.scalar l φ Δ) t := by
  unfold BackgroundE.scalar
  bjet [h.divRate_jet hp ht, h.Y_jet hd ht]

lemma cont_scalar (hp : Phase b l φ) (hd : OnTube l 1 Δ) :
    Ev (∀ t ∈ l.interval, ContinuousAt (b.scalar l φ Δ) t) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (h.scalar_jet hp hd ht 0).cd.mono ContDiffAt.continuousAt

end Base

/-! ### Variation across slices -/

lemma Base.segment_mem [Early] (h : Base b l) : Ev (∀ x ∈ l.tube r, ∀ y ∈ segment ℝ (l.z (x 0)) x,
    y ∈ l.tube r ∧ y 0 = x 0) := by
  filter_upwards [h.ray, h.center] with i hr hc x hx y using
    Lane.slice (hc _ hx.1) hx (hr _ hx.1).time

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (V 4 → F)}

lemma OnTube.horizontal [Early] (hf : OnTube l 1 f) (h : Base b l) (hx : Ev (x ∈ l.tube r)) :
    ‖f x - f (l.z (x 0))‖ ≲[subp] r ^ (0.36 : ℝ) := by
  obtain ⟨C, hc, pos, evC⟩ := subp.uniform (· ∈ l.tube r) (fun y => ‖fderiv ℝ f y‖) (fun _ => 1)
    (fun _ hy => (hf hy).fderiv.val)
  simp only [abs_one, mul_one, abs_norm] at evC
  refine ⟨C, hc, pos, ?_⟩
  filter_upwards [pos, evC, hx, h.segment_mem, hf.cd 1] with i pos evC hx seg cd
  rw [abs_norm]
  refine ((convex_segment ..).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hy => (cd _ (seg _ hx _ hy).1).differentiableAt (by simp))
    (fun _ hy => evC _ (seg _ hx _ hy).1) (left_mem_segment ..)
    (right_mem_segment ..)).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  rw [← dist_eq_norm]
  exact hx.2.le.trans (le_abs_self _)

lemma OnTube.away [Early] [Slow] (hf : OnTube l 1 f) (h : Base b l) (hx : Ev (x ∈ l.tube r))
    (h0 : ‖f (l.z (x 0))‖ ≐[subp] 1) : ‖f x‖ ≐[subp] 1 := by
  have hint : Ev (‖f (l.z (x 0))‖ ≤ ‖f x - f (l.z (x 0))‖ + ‖f x‖) :=
    .of_forall (by intro; rw [norm_sub_rev]; exact norm_le_norm_sub_add ..)
  tempoR [hint, hf.horizontal h hx, h0, (hf hx).val]

end

namespace Phase

variable {φ : Hy (V 4 → ℂ)} (p : Phase b l φ)
include p

lemma real_grad : Ev (∀ t ∈ l.interval, Gaussian.realPart (j1 φ (l.z t)).2 = l.ξ t) := by
  filter_upwards [p.ray] with i hr t ht
  funext j
  change (pd j φ _).re = _
  rw [(hr t ht).2, Complex.ofReal_re]

lemma space [Early] [Slow] (h : Base b l) (hx : Ev (x ∈ l.tube r)) :
    ‖sp (Gaussian.realPart (j1 φ x).2)‖ ≐[subp] 1 := by
  have hf : OnTube l 1 (fun y => sp (Gaussian.realPart (j1 φ y).2)) := fun y hy =>
    .pi fun i => ((p.slow hy).pd i.succ).map Complex.reCLM
  apply hf.away h hx
  have e : Ev (‖sp (Gaussian.realPart (j1 φ (l.z (x 0))).2)‖ = ‖sp (l.ξ (x 0))‖) := by
    filter_upwards [p.real_grad, hx] with i hr hx using by rw [hr _ hx.1]
  ugrow [e, h.sp_freq (hx.mono And.left)]

lemma velocity :
    Ev (∀ t ∈ l.interval, ∀ j,
      b.velocity φ (l.z t) j = (b.a (l.z t) *ᵥ l.ξ t) j) := by
  filter_upwards [p.ray] with i hr t ht j
  have e : (j1 φ (l.z t)).2 = fun j => ((l.ξ t j : ℝ) : ℂ) := funext (hr t ht).2
  simp only [BackgroundE.velocity, e, cx, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]

lemma velocity_time : Ev (∀ t ∈ l.interval, b.velocity φ (l.z t) 0 = b.q l t) :=
  p.velocity.mono fun e t ht => e t ht 0

end Phase

end

/-!
## Differentiating the carrier

The jet of a modulated amplitude, its derivative convention under demodulation,
and the plane wave approximation for the rescaled jet.
-/

section

open scoped SmoothBranching.FastInstances.Normed

open Complex (I)

def carrier (r : ℝ) (φ : V 4 → ℂ) (x : V 4) : ℂ :=
  Complex.exp (I * φ x / r)

/-- Real scalings on the derivative levels. -/
def scaledJet {E : Type*} [SMul ℝ E] (r : ℝ) (z : Jet2 E) : Jet2 E :=
  ((z.1.1, r • z.1.2), r ^ 2 • z.2)

/-- Jet of a pure oscillation with unit carrier value at the point. -/
def plane {E : Type*} [SMul ℂ E] (ζ : Ix → ℂ) (a : E) : Jet2 E :=
  ((a, fun i => (I * ζ i) • a), fun i j => (-(ζ i * ζ j)) • a)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def diffJet (r : ℝ) (φ : V 4 → ℂ) (A : V 4 → E) (x : V 4) : Jet2 E :=
  carrier r (-φ) x • j2 (fun y => carrier r φ y • A y) x

section
variable (r : ℝ) (φ : V 4 → ℂ) (x : V 4)

theorem carrier_ne : carrier r φ x ≠ 0 := Complex.exp_ne_zero _

theorem carrier_neg : carrier r (-φ) x = (carrier r φ x)⁻¹ := by
  rw [carrier, Pi.neg_apply, mul_neg, neg_div, Complex.exp_neg, carrier]

theorem carrier_cancel : carrier r (-φ) x * carrier r φ x = 1 := by
  rw [carrier_neg, inv_mul_cancel₀ (carrier_ne _ _ _)]

theorem carrier_add (ψ : V 4 → ℂ) :
    carrier r (φ + ψ) x = carrier r φ x * carrier r ψ x := by
  rw [carrier, Pi.add_apply, mul_add, add_div, Complex.exp_add, carrier, carrier]

theorem norm_carrier : ‖carrier r φ x‖ = Real.exp (-(φ x).im / r) := by
  rw [carrier, Complex.norm_exp, Complex.div_ofReal_re, Complex.I_mul_re]

variable {φ x} {n : ℕ∞ω}

theorem carrier_cd (h : ContDiffAt ℝ n φ x) : ContDiffAt ℝ n (carrier r φ) x :=
  ((contDiffAt_const.mul h).div_const _).cexp

theorem pd_carrier (h : DifferentiableAt ℝ φ x) (i) :
    pd i (carrier r φ) x = carrier r φ x * (I / r * pd i φ x) := by
  rw [show carrier r φ = fun y => Complex.exp (I / r * φ y) by
    funext y; rw [carrier, div_mul_eq_mul_div]]
  rw [pd, (h.hasFDerivAt.const_mul (I / r)).cexp.fderiv]
  rfl

theorem pd_csmul {g : V 4 → E} (hf : DifferentiableAt ℝ φ x)
    (hg : DifferentiableAt ℝ g x) (i) :
    pd i (fun y => φ y • g y) x = pd i φ x • g x + φ x • pd i g x :=
  pd_bilinear (i := i) (ContinuousLinearMap.lsmul ℝ ℂ) hf hg

variable {A : V 4 → E}

theorem pd_wave (h : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ A x) (i) :
    pd i (fun y => carrier r φ y • A y) x =
      carrier r φ x • ((I / r) • pd i φ x • A x + pd i A x) := by
  have d : DifferentiableAt ℝ (carrier r φ) x := by
    unfold carrier
    simp only [div_eq_mul_inv]
    exact ((h.const_mul I).mul_const _).cexp
  rw [pd_csmul d ha, pd_carrier _ h, mul_smul, mul_smul, ← smul_add]

omit [IsScalarTower ℝ ℂ E] in
theorem diffJet_zero : (diffJet r φ A x).1.1 = A x := by
  change carrier _ _ _ • carrier _ _ _ • _ = _
  rw [smul_smul, carrier_cancel, one_smul]

theorem diffJet_first (h : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ A x) (i) :
    (diffJet r φ A x).1.2 i = (I / r) • pd i φ x • A x + pd i A x := by
  change carrier _ _ _ • pd i (fun y => carrier r φ y • A y) x = _
  rw [pd_wave _ h ha, smul_smul, carrier_cancel, one_smul]

/-- Coefficient of i/r in the second derivative. -/
def nextHess (φ : V 4 → ℂ) (A : V 4 → E) (i j : Ix) (x : V 4) :=
  pd i (pd j φ) x • A x + pd i φ x • pd j A x + pd j φ x • pd i A x

lemma cancelI (hr : r ≠ 0) (y : E) : r • (I / r) • y = I • y := by
  rw [← IsScalarTower.algebraMap_smul ℂ r, smul_smul]
  rw [show algebraMap ℝ ℂ r = ↑r from rfl, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr)]

theorem diffJet_second (hr : r ≠ 0) (h : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) (i j) :
    r • (diffJet r φ A x).2 i j =
      I • nextHess φ A i j x + r • pd i (pd j A) x - r⁻¹ • pd i φ x • pd j φ x • A x := by
  have hp := h.differentiableAt (by decide)
  have hd := ha.differentiableAt (by decide)
  let F y := (I / r) • pd j φ y • A y + pd j A y
  have e : pd j (fun y => carrier r φ y • A y) =ᶠ[𝓝 x] fun y => carrier r φ y • F y := by
    filter_upwards [h.eventually (by decide), ha.eventually (by decide)] with y h ha using
      pd_wave _ (h.differentiableAt (by decide)) (ha.differentiableAt (by decide)) _
  have h' := (h.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have ha' := (ha.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have g := (differentiableAt_const (I / r)).fun_smul (h'.fun_smul hd)
  have f : DifferentiableAt ℝ F x := g.add ha'
  change r • carrier _ _ _ • pd i (pd j (fun y => carrier r φ y • A y)) x = _
  rw [e.pd_eq, pd_wave _ hp f, smul_smul, carrier_cancel, one_smul]
  unfold F
  rw [pd_fun_add g ha', pd_csmul (differentiableAt_const _) (h'.fun_smul hd),
    pd_csmul h' hd, pd_const, zero_smul, zero_add, nextHess]
  simp only [smul_add, cancelI _ hr]
  rw [smul_comm (pd i φ x) (I / r), smul_smul I (I / r),
    ← mul_div_assoc, Complex.I_mul_I, neg_div, one_div, ← Complex.ofReal_inv, neg_smul]
  rw [show ∀ y : E, (↑(r⁻¹) : ℂ) • y = r⁻¹ • y from IsScalarTower.algebraMap_smul ℂ r⁻¹]
  abel

theorem scaled_diffJet (hr : r ≠ 0) (h : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 A x) :
    scaledJet r (diffJet r φ A x) - plane (j1 φ x).2 (A x) =
      r • ((0, (j1 A x).2), fun i j =>
        I • nextHess φ A i j x + r • pd i (pd j A) x) := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · change (diffJet _ _ _ _).1.1 - A x = r • 0
    rw [diffJet_zero, sub_self, smul_zero]
  · change r • (diffJet _ _ _ _).1.2 i - (I * pd i φ x) • _ = r • pd i A x
    rw [diffJet_first _ (h.differentiableAt (by decide)) (ha.differentiableAt (by decide))]
    rw [smul_add, cancelI _ hr, mul_smul, add_sub_cancel_left]
  · change r ^ 2 • (diffJet r φ A x).2 i j - (-(pd i φ x * pd j φ x)) • A x =
      r • (I • nextHess φ A i j x + r • pd i (pd j A) x)
    rw [pow_two, mul_smul, diffJet_second _ hr h ha, smul_sub, smul_inv_smul₀ hr,
      neg_smul, mul_smul, sub_neg_eq_add, sub_add_cancel]

omit [IsScalarTower ℝ ℂ E] in
theorem j2_wave :
    j2 (fun y => carrier r φ y • A y) x = carrier r φ x • diffJet r φ A x := by
  rw [diffJet, carrier_neg, smul_inv_smul₀ (carrier_ne _ _ _)]

end

/-! ### All-jet estimates -/

variable {φ : Hy (V 4 → ℂ)} {x : Hy (V 4)} {a : Hy ℝ} {A : Hy (V 4 → E)} {β : Budget}

theorem cexp_jet (h : AllJetAt β 1 φ x) :
    AllJetAt β ‖Complex.exp (φ x)‖ (fun y => Complex.exp (φ y)) x := by
  have g : AllJetAt β 1 (fun y => Complex.exp (φ y - φ x)) x :=
    (h.sub (.const h.val)).comp_left ((AllJetAt.of_near Complex.contDiff_exp.contDiffAt
      tendsto_const_nhds).congr_point (.of_forall (sub_self _).symm))
  have k : AllJetAt β ‖Complex.exp (φ x)‖
      (fun y => Complex.exp (φ y - φ x) * Complex.exp (φ x)) x := by
    bjet [g]
  simpa only [← Complex.exp_add, sub_add_cancel] using k

theorem carrier_jet {r : Hy ℝ} (hr : r ≐[β] 1) (h : AllJetAt β 1 φ x) :
    AllJetAt β ‖carrier r φ x‖ (carrier r φ) x := by
  apply cexp_jet (φ := fun y => I * φ y / r)
  bjet [h, hr, show Ev (‖(r:ℂ)‖ = |r|) from .of_forall (by simp)]

theorem plane_jet {ζ : Hy (V 4 → Ix → ℂ)}
    (hz : AllJetAt β 1 ζ x) (ha : AllJetAt β a A x) :
    AllJetAt β a (fun y => plane (ζ y) (A y)) x := by
  unfold plane
  refine .prodMk (.prodMk ha (.pi fun i => ?_)) (.pi fun i => .pi fun j => ?_) <;> bjet [hz, ha]

theorem nextHess_jet (h : AllJetAt β 1 φ x) (ha : AllJetAt β a A x) (i j) :
    AllJetAt β a (nextHess φ A i j) x := by
  unfold nextHess
  bjet [h.pd i, h.pd j, (h.pd j).pd i, ha, ha.pd i, ha.pd j]

variable [Zoom] [Depth] [Early] [Slow]

theorem scaled_diffJet_error (h : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp (r * a)
      (fun y => scaledJet r (diffJet r φ A y) - plane (j1 φ y).2 (A y)) x := by
  have hc : AllJetAt subp a
      (fun y => ((0, (j1 A y).2), fun i j =>
        I • nextHess φ A i j y + r • pd i (pd j A) y) : Hy (V 4 → Jet2 E)) x := by
    refine .prodMk (.prodMk .zero (.pi fun i => ha.pd i)) (.pi fun i => .pi fun j => ?_)
    bjet [nextHess_jet h ha i j, (ha.pd j).pd i, r_lt, r_pos]
  refine (hc.const_smul (show r ≲[subp] r by ugrow [])).congr ?_
  filter_upwards [(h 2).cd, (ha 2).cd, r_pos] with n h ha hr
  norm_num at h ha
  filter_upwards [h.eventually (by decide), ha.eventually (by decide)] with y using
    scaled_diffJet _ hr.ne'

theorem scaled_diffJet_bound (h : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp a (fun y => scaledJet r (diffJet r φ A y)) x := by
  simpa only [sub_add_cancel] using
    ((scaled_diffJet_error h ha).mono (by tempoR [])).add
      (plane_jet (ζ := fun y => (j1 φ y).2) (.pi fun i => h.pd i) ha)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam
