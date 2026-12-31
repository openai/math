module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Suite
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill.Proof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereFinger
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Making an adjustable melody

Prepare the steady song as for `Sphere.MelodyAPI`, but:

* Use different optics at the poles of E: both neutral for
  the final ideal profile, and both with exact contact to high
  order near the end of the homotopy.
* Choose the fit tolerance for **playback capability** (`Bill`)
  rather than pin tuning.
* When steering, request exact E jets with message control
  (`Finger`), including during the end of the homotopy.
* Stretch that message-family neck alongside the zero-message one.
  Wind and toll jets at the trial radius are unchanged; speed
  osculation is preserved.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

/-! ## Optical readings through a neck rechart

The neck stretch is affine near 0.17. Radial speed scales by
the inverse stretch slope, but toll and angular velocity are
unchanged (`read_neck`).
-/

section
namespace Toll

open Set Filter SmoothBranching.Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Cyl SmoothBranching.Sphere

variable {g : Fabric} {w : V 3} (hw : rad w = 1)
include hw

lemma unit_ne : w ≠ 0 := rad_pos_iff.mp (hw ▸ zero_lt_one)

section
variable (R : Rechart) {r : ℝ} (hr : 0 < r)
include hr

lemma dot_space (v : V 3) :
    w ⬝ᵥ fderiv ℝ R.space (r • w) v = deriv R.r r * (w ⬝ᵥ v) := by
  rw [R.fderiv_space (smul_ne_zero hr.ne' (unit_ne hw)), rad_smul, abs_of_pos hr, hw, mul_one,
    dir_smul hr, dir_eq hw, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sub,
    dotProduct_smul, rad_eq_one.mp hw]
  simp

lemma angle_space (v : V 3) :
    fderiv ℝ angle (r • w) v =
      fderiv ℝ angle (R.r r • w) (fderiv ℝ R.space (r • w) v) := by
  have e : angle ∘ R.space = angle := by
    funext x
    simp only [Function.comp_apply, angle, rad_eq_zero, R.space_eq_zero, R.dir_space]
  have hw' : R.space (r • w) ≠ 0 := by
    rw [R.space_smul_unit hr.le hw]
    exact smul_ne_zero (R.r_pos.mpr hr).ne' (unit_ne hw)
  have d := fderiv_comp (r • w) (contDiffAt_angle hw').differentiableAt_one
    (R.cd_space.differentiable (by simp) _)
  rw [e, R.space_smul_unit hr.le hw] at d
  rw [d, ContinuousLinearMap.comp_apply]

lemma rechart :
    deriv R.r r * (read (ge (R.fabric g)) 0 r w).1 = (read (ge g) 0 (R.r r) w).1 ∧
    (read (ge (R.fabric g)) 0 r w).2.2 = (read (ge g) 0 (R.r r) w).2.2 := by
  let z := tx 0 (r • w)
  let J := jacmat R.onE z
  let B := ge g (R.onE z)
  have ezt : R.onE z = tx 0 (R.r r • w) := by
    dsimp only [z]
    rw [Rechart.onE, sp_tx, tx_zero, R.space_smul_unit hr.le hw]
  let t : V 4 := Pi.single 0 1
  have et : Jᵀ *ᵥ t = t := by
    funext i
    rw [← dotProduct_single_one (_ *ᵥ _), ← dotProduct_single_one t, transpose_mulVec_dot]
    rw [single_dotProduct, single_dotProduct, R.jac_onE_time]
  have ep : Jᵀ *ᵥ tx 0 w = tx 0 (deriv R.r r • w) := by
    funext i
    rw [← dotProduct_single_one (_ *ᵥ _), ← dotProduct_single_one (tx 0 (_ • w)),
      transpose_mulVec_dot, jacmat_mulVec, R.fderiv_onE, sp_tx, Bichar.dot_tx, tx_zero,
      sp_tx, dot_space hw _ hr, zero_mul, zero_add, dotProduct_comm (tx _ _), dot_tx_zero,
      dotProduct_smul, smul_eq_mul, dotProduct_comm w]
  dsimp only [read]
  rw [R.ge_fabric_apply, ← ezt]
  have hdet := R.det_onE z
  constructor
  · dsimp only [t] at et
    rw [← ham_smul _ _ (R.deriv_r_pos r).le, ham, ← ep, ← et]
    exact minSpeed_pull hdet B t _
  · have v := minVel_pull hdet B t (tx 0 w)
    rw [et, ep, jacmat_mulVec, R.fderiv_onE, sp_tx] at v
    have ev : fderiv ℝ R.space (r • w)
        (Bichar.vel (pull B J) (deriv R.r r • w)) = Bichar.vel B w := by
      simpa only [sp_tx] using! congrArg sp v
    rw [vel_smul _ _ (R.deriv_r_pos r)] at ev
    rw [angle_space hw R hr, ev]

end

lemma slope_ge (hb : Good g) (hc : IsCd 1 g) {r : ℝ} (hr : 0.15 ≤ r) :
    HasDerivAt (fun r => (read (ge g) 0 r w).1) (-(read (ge g) 0 r w).2.1) r := by
  refine slope ?_ ((hb.cone _ _).sliced (hb.temporal_e ?_)) (unit_ne hw)
  · exact (contDiffAt_back (by simp) (hc.contDiffAt (place_ne .e _))).differentiableAt_one
  · rw [sp_tx, rad_smul, hw, mul_one]
    exact radiusAt_half.trans (lt_of_lt_of_le (by norm_num) (hr.trans (le_abs_self _)))

/-- Neck stretching: speed scales inversely; toll and angle unchanged. -/
lemma read_neck (hb : Good g) (hc : IsCd 1 g) {s r : ℝ} (hs : s ∈ Ioo 0 1)
    (hr : r ∈ Icc 0.15 0.204) :
    read (ge ((Rechart.neck s).fabric g)) 0 r w =
    ((read (ge g) 0 ((Rechart.neck s).r r) w).1 / s,
      (read (ge g) 0 ((Rechart.neck s).r r) w).2) := by
  let R := Rechart.neck s
  have h0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have he := Rechart.neck_r_nhds hs hr
  have hp : 0.15 ≤ R.r r := by
    unfold R
    rw [he.self_of_nhds]
    nlinarith [hs.1, hs.2, hr.1]
  have hd : ∀ᶠ t in 𝓝 r, HasDerivAt R.r s t := by
    filter_upwards [he.eventually_nhds] with t ht
    exact (((((hasDerivAt_id' t).sub_const 0.17).const_mul s).const_add 0.17).congr_of_eventuallyEq
      ht) |>.congr_deriv (mul_one s)
  have H : (fun r => s * (read (ge (R.fabric g)) 0 r w).1) =ᶠ[𝓝 r]
      fun r => (read (ge g) 0 (R.r r) w).1 := by
    filter_upwards [hd, lt_mem_nhds h0] with t ht hpos
    exact ht.deriv ▸ (rechart hw R hpos).1
  have k := ((slope_ge hw hb hc hp).comp _ hd.self_of_nhds).congr_of_eventuallyEq H
  have u := ((slope_ge hw (R.good hb) (R.isCd hc) hr.1).const_mul s).unique k
  rw [mul_comm _ s] at u
  refine Prod.ext ?_ (Prod.ext (neg_inj.mp (mul_left_cancel₀ hs.1.ne' u)) ?_)
  · apply (eq_div_iff hs.1.ne').mpr
    rw [mul_comm]
    exact H.self_of_nhds
  · exact (rechart hw R h0).2

end Toll
end

/-! ## Reed assembly -/

section
namespace Reed
open SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Sphere SmoothBranching.World
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Sphere.Optics SmoothBranching.Sphere.Steer

variable {γ H δ δ' ε C : ℝ} {J n j N : ℕ}

/-! ### Shape of the ideal polar data -/

def design (model : ℝ → Neck) (W : Stage.Show δ' ε N) : Design :=
  blueprint (fun _ => model) (fun a => (W.stage a 0).coef)

def coeff (W : Stage.Show δ' ε N) (p : Par) : ℝ := (W.stage p.1 0).coef

def Tone (n : ℕ) (W : Stage.Show δ' ε N) (D : Design) : Prop :=
  ∀ p : Par, p.2.1 2 = 0 → ∀ b,
    let s := p.2.1 3
    ∀ᶠ x in 𝓝 (0 : V 2), Finger.target W D p b x =
      (0, s * rad x ^ (2*n) + 2*(1-s)*√(coeff W p),
        (-s * Toll.mark b * rad x ^ (Bill.m n)) • x)

lemma shape {l : Neck} {S : Stage} (hc : l.c = S.coef)
    {θ : V 3} (flat : l.F θ = 0) (s : ℝ) :
    Finger.ideal S s (target l s 0 θ) =
      (0, l.K s θ, -s • Toll.row (l.B θ)) := by
  have h : Finger.u S s = l.u s := by rw [Finger.u, Neck.u, hc]
  simp only [Finger.ideal, h, target, Neck.potential, ← hc, flat,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, map_neg, map_smul, neg_smul]
  apply Prod.ext
  · rw [div_eq_mul_inv]
    ring
  · refine Prod.ext ?_ rfl
    ring

lemma target_spec {model : ℝ → Neck} (P : Palette γ H δ false model)
    (mellow : ∀ c ∈ Curv, Mellow n (model c)) (W : Stage.Show δ' ε N) :
    Finger.Blueprint (N-2) (design model W) ∧ Tone n W (design model W) := by
  have range (a) : (W.stage a 0).coef ∈ Curv := (W.valid_zero a).curvature
  refine ⟨⟨fun a w θ ht => (P.book.cd_blueprint N W.coef_cd range a w θ ht).of_le ?_, ?_, ?_⟩, ?_⟩
  · exact_mod_cast Nat.sub_le N 2
  · intro a w θ ht
    simp only [design, blueprint, target, dotProduct_smul,
      (P.valid _ (range a)).tang _ ht, smul_zero]
  · intro a w θ _ hz
    simp only [design, blueprint, hz]
    exact target_zero ((P.c _).symm ▸ curv_pos (range a)) _ _
  · intro p hz b
    filter_upwards [Bill.cap_local b, (mellow _ (range p.1)).cap b] with x hx m
    simp only [Finger.target, design, blueprint, hz]
    rw [shape (P.c _) ((P.valid _ (range p.1)).flat rfl _ hx), Neck.K,
      m.1, m.2, P.c, smul_smul, ← mul_assoc]
    rfl

/-! ### Through the stretch -/

variable {W : Stage.Show δ' ε N} {D : Design} {p : Par}

lemma tuned_pitch (tone : Tone n W D) (hz : p.2.1 2 = 0) {u : Message j} {g : Fabric}
    (hl : p.2.2 ≠ 0) (h : ∀ b, Finger.Tuned p.2.2 (Finger.radius W p) b
      (Finger.target W D p b) ((p.2.2^2)⁻¹ • u b) g) :
    Pitch (Bill.m n) n (Finger.radius W p) (coeff W p) (p.2.1 3) (p.2.2^2) u (ge g) := by
  have hl' := pow_ne_zero 2 hl
  intro b
  refine EqJet.congr_right (h b) ?_
  filter_upwards [tone p hz b] with x hx
  simp only [Finger.shrink, Finger.plus, hx, Prod.smul_fst, Prod.smul_snd, Taylor.unpack_smul,
    mul_add, smul_add, smul_eq_mul, mul_inv_cancel_left₀ hl', smul_inv_smul₀ hl', mul_zero]
  rw [smul_smul]
  ring_nf

def slope (C : ℝ) (W : Stage.Show δ' ε N) (p : Par) :=
  ratio C (W.stage p.1 0) p.2.2

lemma coeff_mem (W : Stage.Show δ' ε N) (p : Par) : coeff W p ∈ Curv :=
  (W.valid_zero _).curvature

lemma stretch (hC : 1000 ≤ C) {g : Fabric} {u : Message j}
    (hb : Good g) (hc : IsCd 1 g) (hs : slope C W p ∈ Ioo 0 1)
    (hp : p.2.1 3 ∈ Icc 0 1)
    (h : Pitch (Bill.m n) n (Finger.radius W p) (coeff W p) (p.2.1 3) (p.2.2^2) u (ge g)) :
    Pitch (Bill.m n) n (trial C (coeff W p) (p.2.1 3)) (coeff W p) (p.2.1 3) (p.2.2^2) u
      (ge ((Rechart.neck (slope C W p)).fabric g)) := by
  have hr : trial C (coeff W p) (p.2.1 3) ∈ Icc 0.15 0.204 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
      (Ioo_subset_Icc_self (Bill.trial_mem hC (coeff_mem W p) hp))
  have e : (Rechart.neck (slope C W p)).r (trial C (coeff W p) (p.2.1 3)) =
      Finger.radius W p := by
    rw [Rechart.neck_r hs hr, slope, ratio, trial, coeff, Finger.radius, Meter.toR]
    simp only [meterE, Finger.u, show Secondary.blend p.2.1 = p.2.1 3 from rfl]
    have hC' : C ≠ 0 := by linarith
    field_simp
    ring
  intro b
  refine ((h b).post ((contDiffAt_fst.div_const (slope C W p)).prodMk contDiffAt_snd)).congr ?_ ?_
  · filter_upwards [Bill.cap_local b] with x hx
    simp only [Toll.readCap, Toll.read_neck hx hb hc hs hr, e]
  · filter_upwards with x
    rw [zero_div]

/-! ### Message family

This part extends the zero-message melody. Composition with the
parameter rescaling and the radial change preserves regularity
(on positive amplitudes). To see the stations are still exact:

* in the original coordinates continue gas regularity (an open
  condition among exact stations);
* in stretched coordinates continue the geometric hypotheses
  for radial recharting;
* apply recharting covariance in this neighborhood.
-/

def normalize (q : Par × Message j) : Par × Message j :=
  (q.1, (q.1.2.2^2)⁻¹ • q.2)

def send (C : ℝ) (W : Stage.Show δ' ε N) (F : Finger.Work j) (q : Par × Message j) : Seed :=
  (Rechart.neck (slope C W q.1)).seed (F.station (normalize q))

def song (W : Stage.Show δ' ε N) (F : Finger.Work j) (i : Instrument) (m : Melody) : Song j :=
  ⟨i.hall, m, send i.C W F, i.C, coeff W⟩

def Ready (l : ℕ) (W : Stage.Show δ' ε N) (D : Design) (F : Finger.Work j) (p : Par) : Prop :=
  ∀ᶠ q in 𝓝 (p, 0), Finger.Work.Good l W D F q.1 q.2

lemma normalize_zero (p : Par) : normalize (j := j) (p, 0) = (p, 0) :=
  congrArg (Prod.mk p) (smul_zero _)

variable {k l : ℕ} {i : Instrument} {m : Melody} {η : ℝ → ℝ} {F : Finger.Work j}
  (ok : F.Valid l W D η) (st : Workshop.Stretch i J (fun a => W.stage a 0) F.base m)

include ok in
lemma ready (a) : ∀ᶠ z in 𝓝 a ×ˢ 𝓝[>] 0, ∀ w ∈ box, Ready l W D F (z.1, w, z.2) := by
  refine isCompact_box.eventually_all fun w hw => ?_
  let L := (𝓝 a ×ˢ 𝓝[>] (0:ℝ)) ×ˢ 𝓝 w
  have t : Tendsto (fun q => (q.1.1, q.2, q.1.2)) L (𝓝 (a, w, (0:ℝ))) :=
    (tendsto_fst.comp tendsto_fst).prodMk_nhds
      (tendsto_snd.prodMk_nhds ((tendsto_snd.comp tendsto_fst).mono_right nhdsWithin_le_nhds))
  exact (t.prodMk_nhds tendsto_const_nhds).eventually (ok.good a w hw).eventually_nhds

section
include ok st

lemma send_zero (p) : send i.C W F (p, 0) = m.seed p := by
  rw [send, normalize_zero, ok.zero, st.seed]
  rfl

variable [Damping.TransferAPI] [UpgradeAPI] [Rechart.RegAPI]
  (tone : Tone n W D) (hk : k ≤ l) (hl : coreLevel ≤ l) (hC : 1000 ≤ i.C)
include tone hk hl hC

lemma plays
    (k3 : 3 ≤ k) (allow : ∀ d, Bill.Allows J n j (i.model d) i.C i.τ)
    (hp : p.2.2 ≠ 0) (ready : Ready l W D F p) (hz : p.2.1 2 = 0) (hv : p.2.1 3 ∈ Icc 0 1)
    (hs : slope i.C W p ∈ Ioo 0 1)
    (hr : GasReg (cut 0.206) 1 (F.base.station p))
    (pl : m.Plays i.hall k J p)
    (fit : ExactFit i.τ J (i.model (p.2.1 0) (coeff W p)) i.C (p.2.1 3) (p.2.2^2)
      (ge (m.g p))) :
    (song W F i m).Plays k J n p := by
  have cd : ContDiffAt ℝ l (normalize (j := j)) (p, 0) :=
    contDiffAt_fst.prodMk ((((contDiffAt_fst.snd.snd).pow 2).inv
      (pow_ne_zero _ hp)).smul contDiffAt_snd)
  have near := cd.continuousAt.tendsto
  rw [normalize_zero] at near
  have ev := near.eventually ready
  have hsl : ContDiffAt ℝ l (fun q : Par × Message j => slope i.C W q.1) (p, 0) :=
    ((st.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_fst).contDiffAt

  have pre : SeedAt 1 l (fun q => F.station (normalize q)) (p, 0) :=
    ev.self_of_nhds.smooth.comp (m := normalize) (q := (p, 0)) cd
  have post : SeedAt 1 l (send i.C W F) (p, 0) :=
    Rechart.seedAt_neck hs hsl pre

  -- Exact stations and exact pitch.
  have event : ∀ᶠ q in 𝓝 (p, 0),
      ExactSeed (cut 0.206) (send i.C W F q) ∧
      (q.1.2.1 2 = 0 → q.1.2.1 3 ∈ Icc 0.9 1 →
       Pitch (Bill.m n) n ((song W F i m).radius q.1) (coeff W q.1) (q.1.2.1 3) (q.1.2.2^2)
         q.2 (ge (send i.C W F q).1)) := by
    have hg := pl.tuned.gentle
    rw [← ok.zero, ← normalize_zero] at hr
    rw [← send_zero ok st] at hg
    filter_upwards [ev, pre.stable hl hr, post.fst.stable_gentle (by omega) hg,
      hsl.continuousAt.eventually (isOpen_Ioo.eventually_mem hs),
      continuous_fst.snd.snd.continuousAt.eventually (eventually_ne_nhds hp)]
      with q good reg gentle hs' hp'
    have gas := reg good.exact
    have bound : cut 0.205 ≤ cut 0.206 :=
      (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num)).le
    refine ⟨((Rechart.neck _).gasReg gas gentle.base bound).exactSeed, fun hz hf => ?_⟩
    refine stretch hC gas.good ?_ hs' (Icc_subset_Icc (by norm_num) le_rfl hf)
      (tuned_pitch tone hz hp' (good.tuned hf.1))
    simpa only [Nat.cast_one] using (good.smooth.of_le (by omega : 1 ≤ l)).fst.isCd

  -- Thus capability at the zero message.
  have c := coeff_mem W p
  have eqp := Equipped.of_cd k3 pl.tuned.gentle.base pl.smooth.fst.isCd
  refine ⟨pl, post.of_le hk, event.mono (fun _ => And.left), hv,
    Ioo_subset_Icc_self (Bill.trial_mem hC c hv), ?_, event.mono fun _ => And.right⟩
  refine allow _ _ c _ hv _ (sq_pos_of_ne_zero hp) _ fit (fun hv' => ?_)
    (steady_back .e pl.smooth.fst.css) eqp.e pl.shoulder
  have pitch := event.self_of_nhds.2 hz ⟨hv', hv.2⟩
  rw [send_zero ok st] at pitch
  exact pitch

lemma finish (k3 : 3 ≤ k) (allow : ∀ d, Bill.Allows J n j (i.model d) i.C i.τ)
    (hall : i.hall.Valid) (v : m.Valid i k J) :
    (song W F i m).Valid k J n := by
  have c : Continuous (coeff W) := W.coef_cd.continuous.comp continuous_fst
  refine ⟨hall, v.rate, v.pos, v.tiny, v.cost, c, ?_, send_zero ok st, fun a => ?_⟩
  · have pos (p) := Real.sqrt_pos.mpr (curv_pos (coeff_mem W p))
    exact continuous_const.sub (((continuous_const.sub
      ((continuous_apply 3).comp continuous_snd.fst)).div c.sqrt
        (fun p => (pos p).ne')).div_const _)
  · have nz : ∀ᶠ z in 𝓝 a ×ˢ 𝓝[>] (0:ℝ), 0 < z.2 := tendsto_snd self_mem_nhdsWithin
    filter_upwards [v.ample a, st.ample a, st.fit a, ready ok a, nz]
      with z pl stz fit rz hp d e hd he s hs
    have mem : (s, (0:ℝ)) ∈ Tuning.box := ⟨hs, by constructor <;> norm_num⟩
    have hd' : |d| ≤ 1/2 := hd.le.trans (by norm_num)
    have he' : |e| ≤ 1 := he.le.trans (by norm_num)
    have w := knobs_mem_box hd' he' mem
    exact plays ok st tone hk hl hC k3 allow hp.ne' (rz _ w) rfl hs (stz _ w).1 (stz _ w).2
      ((pl d e hd' he').plays _ mem) (fit d e hd' he' _ hs)

end

/-! ### Assembly -/

public theorem play
    [Workshop.API] [Horn.API] [Steer.API]
    [Damping.TransferAPI] [UpgradeAPI] [Rechart.RegAPI] : API where
  prepare k J n j big hk hp hj hJ := by
    obtain ⟨ρ, rule, γ, hg, plans⟩ := Workshop.API.prepare k J (by omega) hk
    obtain ⟨H, δ, model, P, mellow⟩ := exists_mellow hg hp

    -- Calibrate fit to our E geometry.
    obtain ⟨C, large, recipes⟩ := ((eventually_ge_atTop 1000).and (plans P.book)).exists
    obtain ⟨τ, allow, hall, l, hkl, hl, plans⟩ :=
      ((Bill.tolerance hp hj (show j ≤ J by omega) large P mellow).and recipes).exists

    -- Steer with message adjustments, finish at zero message.
    obtain ⟨N, prep, ε₀, ep, steer⟩ := (plans.and (Finger.steer j l)).exists
    have ev : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioc 0 ε₀ := Ioc_mem_nhdsGT ep
    obtain ⟨ε, size, δ', W, excellent, -, η, cont, pos, done⟩ := (ev.and prep).exists
    obtain ⟨blue, tone⟩ := target_spec P mellow W
    obtain ⟨F, ok⟩ := steer ε size W excellent blue cont pos
    obtain ⟨m, v, st⟩ := done F.base ok.base
    exact ⟨_, finish ok st tone hkl hl large (by omega) (fun _ => allow) hall v⟩

end Reed
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Reed.play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
