module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP.WP

/-!
# The leg: lateral phases and their normals

To retain a domain cut out by an angle-dependent retarded time,
tilt its defining function logarithmically:

`phase = retarded time + angular term + h * (log t − log a)`.

The total change in retarded time is small. But the phase has
outgoing derivative h/t; its gradient for a solution is strictly
timelike under the radial estimates. Thus we can provide the
needed outflow (for an edge at a level of `gate`, a clipped
phase). Another such tilt (`marker`), in the region of agreement
with the exterior, helps to propagate the collar.

This file constructs these phases and proves the estimates,
including also the conormal sector conditions for using the
interior vector-field argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open scoped RealLinear Ultra.Auction Ultra.JPrice

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### Logarithmic tilt of angular phases -/

variable [Request] [Design]

section

variable [Moment]

def lag (a T : ℝ) := h * (Real.log T - Real.log a)

def adjust (ψ : V 3 → ℝ) (a : ℝ) (q : V 4) := ψ (ang q) + lag a (t q)

def phase (ψ : V 3 → ℝ) (a : ℝ) (q : V 4) := ret q + adjust ψ a q

end

def radialVector (q : V 4) := tx 1 (ang q)

def Angular (ψ : V 3 → ℝ) := ∀ x, rad x = 1 → ContDiffAt ℝ ∞ ψ x

section

variable {ψ : V 3 → ℝ} {q : V 4}

section
omit [Request] [Design]

theorem cd_ang (hr : 0 < r q) : ContDiffAt ℝ ∞ ang q :=
  (contDiffAt_dir (rad_pos_iff.mp hr)).comp q contDiff_sp.contDiffAt

theorem rad_ang (hr : 0 < r q) : rad (ang q) = 1 := rad_dir (rad_pos_iff.mp hr)

theorem cd_t : ContDiff ℝ ∞ t := contDiff_apply ℝ ℝ 0

theorem cd_ret (hr : 0 < r q) : ContDiffAt ℝ ∞ ret q :=
  cd_t.contDiffAt.sub (cd_r hr)

theorem fderiv_eq (f : V 4 → ℝ) (q v : V 4) :
    fderiv ℝ f q v = grad f q ⬝ᵥ v :=
  (fderiv_apply_eq_sum_pd ..).trans (dotProduct_comm v _)

theorem grad_ret (hr : 0 < r q) : grad ret q = nullForm q := by
  have he (v : V 4) : fderiv ℝ ret q v = nullForm q ⬝ᵥ v := by
    let dt : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hd := (contDiffAt_rad (k := ∞) (rad_pos_iff.mp hr)).differentiableAt (by decide)
    change DifferentiableAt ℝ rad (spCLM 3 q) at hd
    change fderiv ℝ (fun p => dt p - (rad ∘ spCLM 3) p) q v = _
    rw [fderiv_fun_sub dt.differentiableAt (hd.comp q (spCLM 3).differentiableAt), dt.fderiv,
      fderiv_comp q hd (spCLM 3).differentiableAt, (spCLM 3).fderiv,
      sub_apply, ContinuousLinearMap.comp_apply,
      fderiv_rad (x := spCLM 3 q) (rad_pos_iff.mp hr), nullForm, tx_dot, one_mul, neg_dotProduct]
    rfl
  funext i
  exact (he _).trans (dotProduct_single_one ..)

end

variable [Moment] (a : ℝ)

theorem cd_adjust (hs : Angular ψ) (ht : 0 < t q) (hr : 0 < r q) :
    ContDiffAt ℝ ∞ (adjust ψ a) q :=
  ((hs _ (rad_ang hr)).comp q (cd_ang hr)).add
    (contDiffAt_const.mul ((cd_t.contDiffAt.log ht.ne').sub contDiffAt_const))

theorem cd_phase (hs : Angular ψ) (ht : 0 < t q) (hr : 0 < r q) :
    ContDiffAt ℝ ∞ (phase ψ a) q :=
  (cd_ret hr).add (cd_adjust a hs ht hr)

theorem grad_phase (hs : Angular ψ) (ht : 0 < t q) (hr : 0 < r q) :
    grad (phase ψ a) q = nullForm q + grad (adjust ψ a) q := by
  rw [← grad_ret hr]
  exact funext fun _ => pd_fun_add ((cd_ret hr).differentiableAt (by decide))
    ((cd_adjust a hs ht hr).differentiableAt (by decide))

theorem outgoing_adjust (hs : Angular ψ) (ht : 0 < t q) (hr : 0 < r q) :
    grad (adjust ψ a) q ⬝ᵥ radialVector q = h / t q := by
  let L := radialVector q
  let v (s : ℝ) := q + s • L
  have h0 : v 0 = q := by simp [v]
  have hv : HasDerivAt v L 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const L).const_add q
  have hv' : HasDerivAt (adjust ψ a ∘ v) (grad (adjust ψ a) q ⬝ᵥ L) 0 := by
    have hd : DifferentiableAt ℝ (adjust ψ a) (v 0) :=
      h0.symm ▸ (cd_adjust a hs ht hr).differentiableAt (by decide)
    simpa only [h0, fderiv_eq] using hd.hasFDerivAt.comp_hasDerivAt 0 hv
  have hw : HasDerivAt (fun s => ψ (ang q) + lag a (t q + s)) (h / t q) 0 := by
    have hd := ((hasDerivAt_id' (0 : ℝ)).const_add (t q)).log (by simpa using ht.ne')
    simpa only [add_zero, ← mul_div_assoc, mul_one] using!
      ((hd.sub_const (Real.log a)).const_mul h).const_add (ψ (ang q))
  apply hv'.unique
  apply hw.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (neg_neg_of_pos hr)] with s hs
  have ha : ang (v s) = ang q := by
    have he : sp (v s) = (r q + s) • ang q := by
      unfold v L
      rw [radialVector, sp_add, sp_smul, sp_tx, add_smul,
        ang, r, rad_smul_dir]
    rw [ang, he, add_comm, dir_smul (neg_lt_iff_pos_add.mp hs), dir, rad_ang hr, inv_one, one_smul]
  have he : t (v s) = t q + s := by
    change t q + s * t (radialVector q) = _
    rw [radialVector, LR.t_tx, mul_one]
  rw [Function.comp_apply, adjust, ha, he]

end

section
variable [Scene] [Sparse] {p : Hy (V 4)}

namespace Front

variable {ψ : V 3 → ℝ} {a : Hy ℝ}

private theorem adjust_jet {v : Hy (V 4 → V 4)}
    (hp : Front p) (hs : Angular ψ) (ha : Medium a)
    (he : Ev (v 0 = p)) (hv : AllJetAt .base (t p) v 0) :
    AllJetAt .base 1 (adjust ψ a ∘ v) 0 := by
  have hr := hp.rim
  have hc : Ev (t (v 0) = t p ∧ r (v 0) = r p ∧ Real.log (t (v 0)) = Real.log (t p)) :=
    he.mono fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩
  have ht : AllJetAt .base (t p) (t ∘ v) 0 := hv.apply 0
  have hl : AllJetAt .base 1 (fun z => h * Real.log (t (v z))) 0 := by
    ajprice [ht, hc, hp.time.log.1, loss, hp.pos]
  have hj : AllJetAt .base 1 (ang ∘ v) 0 := by
    unfold ang
    ajprice [hv, hc, hr.compare, hr.r_pos, hp.pos, hr.cap]
  have hr' : Ev (rad (ang (v 0)) = 1) :=
    (he.and hr.r_pos).mono fun h => by rw [h.1]; exact rad_ang h.2
  obtain ⟨x, hx⟩ := exists_near_of_norm_le
    (hr'.mono fun h => (norm_le_rad _).trans h.le)
  have hx' : rad x = 1 :=
    tendsto_nhds_unique ((continuous_rad.tendsto _).comp hx)
      (tendsto_const_nhds.congr' (hr'.mono Eq.symm))
  have hj' := hj.comp_left (.of_near (hs x hx') hx)
  unfold adjust lag
  simp only [Function.comp_def, mul_sub]
  ajprice [hj', hl, ha.log.1]

theorem phase_jet (hp : Front p) (hs : Angular ψ) (ha : Medium a) (n : ℕ) :
    LR.J n 1 (phase ψ a) p := by
  have hj := hp.adjust_jet hs ha (hp.good.ev.mono fun h => h.chart_zero)
    (fun k => (hp.good.j_id (k := k)).jet)
  unfold phase
  ajprice [hj, j_ret n hp.good hp.rim.compare, hp.bounded]

theorem adjust_bound (hp : Front p) (hs : Angular ψ) (ha : Medium a) :
    ‖grad (adjust ψ a) p‖ ≲ (t p)⁻¹ := by
  have hv : AllJetAt .base (t p) (patch p) 0 := by
    unfold patch affine
    ajprice [hp.norm]
  have hj := hp.adjust_jet hs ha (.of_forall (patch_zero p)) hv
  have h : AllJetAt .base 1 (grad (adjust ψ a ∘ patch p)) 0 :=
    AllJetAt.pi fun i => hj.pd i
  have he : Ev (‖grad (adjust ψ a ∘ patch p) 0‖ =
      t p * ‖grad (adjust ψ a) p‖) := by
    filter_upwards [hp.pos] with i hi
    rw [patch, grad_affine, affine, smul_zero, add_zero, norm_smul,
      Real.norm_of_nonneg hi.le]
  aprice [he, (h 0).val, hp.pos]

theorem phase_time (hp : Front p) (hs : Angular ψ) (ha : Medium a) :
    Ev (0 < pd 0 (phase ψ a) p) := by
  have he : Ev (‖grad (adjust ψ a) p‖ < 1) := by
    aprice [hp.adjust_bound hs ha, hp.time]
  filter_upwards [he, hp.pos, hp.rim.r_pos] with i h ht hr
  change 0 < grad (phase ψ a) p 0
  rw [grad_phase _ hs ht hr, Pi.add_apply, nullForm, tx_zero]
  rlinear [show |grad (adjust ψ a) p 0| < 1 from (norm_le_pi_norm _ _).trans_lt h]

theorem phase_radial (hp : Front p) (hs : Angular ψ) (ha : Medium a) :
    Ev (grad (phase ψ a) p ⬝ᵥ tx 0 (LR.n p) ≤ -0.5) := by
  have hj : LR.J 0 (t p)⁻¹
      (fun q => grad (adjust ψ a) p ⬝ᵥ tx 0 (LR.n q)) p := by
    ajprice [hp.adjust_bound hs ha, hp.good.j_n (k := 0)]
  have hs' : Ev (grad (adjust ψ a) p ⬝ᵥ tx 0 (LR.n p) ≤ 0.2 ∧
      0.8 ≤ (t p)⁻¹ * r p) := by
    aprice [hj.val hp.good, hp.wide, hp.time]
  filter_upwards [hp.pos, hp.rim.r_pos, hs'] with i ht hr hδ
  have he : nullForm p ⬝ᵥ tx 0 (LR.n p) = -((t p)⁻¹ * r p) := by
    rw [nullForm, tx_dot, LR.t_tx, mul_zero, zero_add, sp_tx, neg_dotProduct, LR.n,
      dotProduct_smul, ang, dir_dot]
    rfl
  rw [grad_phase _ hs ht hr, add_dotProduct, he]
  rlinear [hδ]

/-- The tilted phase gradient is strictly timelike, with a margin of
size h/t. This uses sharp longitudinal control from the sway estimate
and the exact outgoing derivative of the tilt. -/
theorem phase_guard (hp : Front p) (hs : Angular ψ) (ha : Medium a)
    {g : Hy Rep}
    (hi : CJ bh 0 (m * t p + (t p)⁻¹) (fun q => (g q)⁻¹ - eta 4) p)
    (hw : CJ bh 0 (m + (t p)⁻¹ ^ 2) (sway g) p) :
    Ev (bil (g p)⁻¹ (grad (phase ψ a) p) (grad (phase ψ a) p) ≤ -(h / t p) ∧
      bil (g p)⁻¹ (Pi.single 0 1) (grad (phase ψ a) p) ≤ -0.5) := by
  let G : Hy Rep := fun q => (g q)⁻¹
  let D : Hy Rep := fun q => G q - eta 4
  let δ : Hy (V 4) := grad (adjust ψ a) p
  let dt : V 4 := Pi.single 0 1
  let e : Hy (V 4 → ℝ) := fun q =>
    -(ang q ⬝ᵥ sway g q) + bil (D q) (nullForm q) δ + bil (D q) δ (nullForm q)
      + bil (G q) δ δ
  let f : Hy (V 4 → ℝ) := fun q =>
    bil (D q) dt (nullForm q) + bil (G q) dt δ
  have ht := hp.time.brief
  have hδ : ‖δ‖ ≲ (t p)⁻¹ := hp.adjust_bound hs ha
  change CJ _ _ _ D _ at hi
  have hg : CJ bh 0 1 G p := by
    simpa only [D, sub_add_cancel] using
      (show CJ bh 0 1 (fun q => D q + eta 4) p by ajprice [hi, ht])
  have he : CJ bh 0 (m + (t p)⁻¹ ^ 2) e p := by
    unfold e bil
    ajprice [hi, hw, hg, hp.form 0, hp.angle 0, hδ, ht]
  have hf : CJ bh 0 (m * t p + (t p)⁻¹) f p := by
    unfold f bil
    ajprice [hi, hg, hp.form 0, hδ, ht]
  have ehi : Ev (e p ≤ h / t p ∧ f p ≤ 0.5) := by
    aprice [he.val hp.good, hf.val hp.good, loss, ht]

  filter_upwards [ehi, hp.pos, hp.rim.r_pos] with i hi' ht hr
  let ν := nullForm p
  have split (v w : V 4) : bil (G p) v w = bil (D p) v w + bil (eta 4) v w :=
    (sub_add_cancel _ _).symm.trans (congrArg (· + _) (sub_bil _ _ _ _).symm)
  have out : bil (eta 4) ν δ = -(h / t p) := by
    rw [bil_comm (isSymm_eta _), bil]
    have hx : eta 4 *ᵥ ν = -radialVector p := by
      change Canvas.timeFlip (tx 1 _) = -tx 1 _
      rw [Canvas.timeFlip_tx, tx_neg]
    rw [hx, dotProduct_neg]
    exact congrArg Neg.neg (outgoing_adjust a hs ht hr)
  have longitudinal : bil (G p) ν ν = -(ang p ⬝ᵥ sway g p) := by
    let v := G p *ᵥ ν
    change tx 1 (-ang p) ⬝ᵥ v = -(ang p ⬝ᵥ (sp v - t v • ang p))
    rw [tx_dot, one_mul, neg_dotProduct, dotProduct_sub, dotProduct_smul, ← rad_sq,
      rad_ang hr, one_pow, smul_eq_mul, mul_one, neg_sub]
    rfl
  rw [grad_phase _ hs ht hr]
  change bil (G p) (ν + δ) (ν + δ) ≤ _ ∧ bil (G p) dt (ν + δ) ≤ _
  dsimp only [e, f] at hi'
  constructor
  · rw [bil_add_left, bil_add_right, bil_add_right, longitudinal,
      split ν δ, split δ ν, bil_comm (isSymm_eta _) δ, out]
    rlinear [hi'.1]
  · have hx : bil (eta 4) dt ν = -1 :=
      (bil_eta_single_zero _).trans (congrArg Neg.neg (tx_zero ..))
    rw [bil_add_right, split dt ν, hx]
    rlinear [hi'.2]

end Front

end

/-! ### The two phases

* Gate for truncating the propagation region (late edge).
* Marker through the early agreement collar.
-/

def clip (s : ℝ) : ℝ :=
  s + Real.smoothTransition (s - 3) * (4 - s) +
    Real.smoothTransition (-s - 3) * (-4 - s)

def edge (b : Band) (θ : V 3) := -b.hi θ - b.shift - 5 * b.gap

def gate [Moment] (b : Band) (a : ℝ) (q : V 4) :=
  if b.full then (-4 : ℝ) else clip (phase (edge b) a q)

def marker [Moment] (a : ℝ) := phase (fun _ => -2.5) a

section
omit [Request] [Design]

private theorem clip_spec (s : ℝ) :
    (s ≤ -4 → clip s = -4) ∧ (4 ≤ s → clip s = 4) ∧
      ((s ≤ -3 ∧ clip s ≤ -3) ∨ (3 ≤ s ∧ 3 ≤ clip s) ∨ clip s = s) := by
  unfold clip
  by_cases h : s ≤ -3
  · rw [Real.smoothTransition.zero_of_nonpos (by rlinear [h]), zero_mul, add_zero]
    rcases le_or_gt s (-4) with h' | h'
    · rw [Real.smoothTransition.one_of_one_le (by rlinear [h']), one_mul]
      rlinear [h']
    · have hm : Real.smoothTransition (-s - 3) * (-4 - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (by rlinear [h'])
      rlinear [h, h', hm]
  rw [Real.smoothTransition.zero_of_nonpos (show -s - 3 ≤ 0 by rlinear [h]), zero_mul, add_zero]
  rcases le_or_gt s 3 with h' | h'
  · rw [Real.smoothTransition.zero_of_nonpos (by rlinear [h']), zero_mul, add_zero]
    rlinear [h, h']
  rcases le_or_gt 4 s with h'' | h''
  · rw [Real.smoothTransition.one_of_one_le (by rlinear [h'']), one_mul]
    rlinear [h'']
  · have hm : 0 ≤ Real.smoothTransition (s - 3) * (4 - s) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by rlinear [h''])
    rlinear [h', h'', hm]

private theorem cd_clip : ContDiff ℝ ∞ clip :=
  (contDiff_id.add
    ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))).add
    ((Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))

private theorem edge_angular {b : Band} (hb : b.Ok) : Angular (edge b) :=
  fun x hr =>
    let hx : x ≠ 0 := rad_pos_iff.mp (hr.symm ▸ zero_lt_one)
    ((hb.cd x hx).neg.sub contDiffAt_const).sub contDiffAt_const

end

variable {b : Band}

section

variable [Moment] {a c : ℝ} {q : V 4}

theorem gate_le (hc : c ∈ Icc (-2 : ℝ) 2) :
    gate b a q ≤ c ↔ b.full = true ∨
      ret q ≤ b.hi (ang q) + b.shift + 5 * b.gap + c - lag a (t q) := by
  by_cases h : b.full = true
  · rw [gate, ite_eq_left h]
    rlinear [h, hc]
  · rw [gate, ite_eq_right h]
    rlinear (expand := [phase, adjust, edge]) [hc, h, clip_spec (phase (edge b) a q)]

theorem gate_zone (hb : b.Ok) (hl : |lag a (t q)| ≤ b.gap)
    (hg : gate b a q ≤ 2 * b.gap) :
    b.zone (8 * b.gap) (b.unshifted q) := by
  rw [gate_le (by rlinear [hb.pos, hb.small])] at hg
  rw [Band.zone, Band.test, Band.ret_unshifted, Band.sp_unshifted]
  rlinear [hl, hg]

theorem gate_here (hb : b.Ok) {R : ℝ} (hl : |lag a (t q)| ≤ b.gap)
    (hq : Here b R q) :
    gate b a q ≤ -b.gap := by
  rw [gate_le (by rlinear [hb.pos, hb.small])]
  rlinear [hl, hq.zone]

theorem gate_start (hb : b.Ok) (hq : t q = a) :
    gate b a q ≤ -b.gap ↔ b.zone (4 * b.gap) (b.unshifted q) := by
  rw [gate_le (by rlinear [hb.pos, hb.small]), Band.zone, Band.test,
    Band.ret_unshifted, Band.sp_unshifted, lag, hq, sub_self, mul_zero]
  rlinear

private theorem gate_small_eq (hg : |gate b a q| ≤ 2) :
    b.full ≠ true ∧ gate b a q = phase (edge b) a q := by
  rlinear (expand := [gate]) [hg, clip_spec (phase (edge b) a q)]

private theorem gate_edge (hb : b.Ok) (ht : 0 < t q) (hr : 0 < r q)
    (hg : |gate b a q| ≤ 2) :
    gate b a =ᶠ[𝓝 q] phase (edge b) a := by
  obtain ⟨hf, he⟩ := gate_small_eq hg
  have h : |phase (edge b) a q| < 3 := by rlinear [he, hg]
  filter_upwards [(cd_phase a (edge_angular hb) ht hr).continuousAt.abs.eventually
    (gt_mem_nhds h)] with z hz
  change |phase (edge b) a z| < 3 at hz
  rw [gate, ite_eq_right hf]
  rlinear [hz, clip_spec (phase (edge b) a z)]

theorem gate_before (hb : b.Ok) (ht : 4 < t q) (hl : |lag a (t q)| ≤ b.gap)
    (hu : ret q ≤ 4) :
    gate b a q = -4 := by
  by_cases h : b.full = true
  · exact ite_eq_left h
  rw [gate, ite_eq_right h]
  have hr : 0 < r q := by rlinear [ht, hu, ret_eq q]
  have ha : ang q ≠ 0 := rad_pos_iff.mp ((rad_ang hr).symm ▸ zero_lt_one)
  apply (clip_spec _).1
  rlinear (expand := [phase, adjust, edge, Band.shift]) [hu, hl, hb.before _ ha, hb.pos]

private theorem gate_cd_aux (hb : b.Ok) (ht : 0 < t q)
    {C : ℝ} (hc : ∀ x, |b.hi x| ≤ C)
    (hy : C + b.shift + 5 * b.gap + 4 < t q + lag a (t q)) :
    ContDiffAt ℝ ∞ (gate b a) q := by
  unfold gate
  split
  · exact contDiffAt_const
  rcases (show 0 ≤ r q from rad_nonneg _).eq_or_lt with hr | hr
  · have h : C + b.shift + 5 * b.gap + 4 < ret q + lag a (t q) := by
      rlinear [hy, ret_eq q, hr]
    have h' : ContinuousAt (fun z => ret z + lag a (t z)) q :=
      continuous_ret.continuousAt.add (continuousAt_const.mul
        ((continuous_t.continuousAt.log ht.ne').sub continuousAt_const))
    apply (contDiffAt_const (c := (4 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h'.eventually (lt_mem_nhds h)] with z hz
    change C + b.shift + 5 * b.gap + 4 < ret z + lag a (t z) at hz
    apply (clip_spec _).2.1
    rlinear (expand := [phase, adjust, edge]) [hz, hc (ang z)]
  · exact cd_clip.contDiffAt.comp q (cd_phase a (edge_angular hb) ht hr)

end

section
variable [Scene] [Sparse] {p : Hy (V 4)} {a : Hy ℝ}

theorem lag_small {T : Hy ℝ} (ha : Medium a) (ht : Medium T) : lag a T ≺ 1 := by
  unfold lag
  simp only [mul_sub]
  aprice [ha.log.1, ht.log.1]

theorem gate_cd (hb : b.Ok) (ha : Medium a) (ht : Medium (t p)) :
    Ev (ContDiffAt ℝ ∞ (gate b a) p) := by
  obtain ⟨C, hc⟩ := hb.bdd
  have he : Ev (0 < t p ∧ C + b.shift + 5 * b.gap + 4 < t p + lag a (t p)) := by
    aprice [lag_small ha ht, ht]
  exact he.mono fun h => gate_cd_aux hb h.1 hc h.2

private theorem gated (hb : b.Ok) (ha : Medium a) (ht : Medium (t p))
    (hg : Ev (|gate b a p| ≤ 2)) :
    Front p ∧ Ev (gate b a =ᶠ[𝓝 p] phase (edge b) a) := by
  have he : Ev (4 < t p ∧ |lag a (t p)| ≤ b.gap) := by
    aprice [ht, lag_small ha ht, hb.pos]
  obtain ⟨C, hc⟩ := hb.bdd
  have hu : Ev (1 ≤ ret p ∧ ret p ≤ C + b.shift + 6 * b.gap + 2) := by
    filter_upwards [hg, he] with i hi he'
    constructor
    · rlinear [hi, gate_before hb he'.1 he'.2]
    · rlinear (expand := [phase, adjust, edge]) [hi, he'.2, (gate_small_eq hi).2, hc (ang p)]
  have hp : Front p := ⟨course ht (hu.mono (·.1)), by aprice [hu]⟩
  exact ⟨hp, (hp.pos.and (hp.rim.r_pos.and hg)).mono fun h =>
    gate_edge hb h.1 h.2.1 h.2.2⟩

theorem gate_good (hb : b.Ok) (ha : Medium a) (ht : Medium (t p)) :
    Ev (ContDiffAt ℝ ∞ (gate b a) p ∧
      (gate b a p ∈ Icc 0 b.gap → 0 ≤ pd 0 (gate b a) p) ∧
      (ret p ≤ 4 → gate b a p = -4)) := by
  refine (gate_cd hb ha ht).and (Ev.and ?_ ?_)
  · rw [ev_imp]
    intro h
    obtain ⟨hp, he⟩ := gated hb ha ht (h.mono fun h => by rlinear [h, hb.small])
    filter_upwards [hp.phase_time (edge_angular hb) ha, he] with i hi he
    change 0 ≤ grad (gate b a) p 0
    rw [grad_congr he]
    exact hi.le
  · have h : Ev (4 < t p ∧ |lag a (t p)| ≤ b.gap) := by
      aprice [ht, lag_small ha ht, hb.pos]
    exact h.mono fun h => gate_before hb h.1 h.2

/-- Strict exit estimate on the gate. -/
theorem Speed.guard [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]
    {u : Use} {g : Hy Rep} {n : ℕ}
    (hs : Speed b u g n p) (hb : b.Ok) (ha : Medium a) (hg : Ev (|gate b a p| ≤ 2)) :
    Ev (WP.Forward (g p) (grad (gate b a) p) ∧
      bil (g p)⁻¹ (grad (gate b a) p) (grad (gate b a) p) ≤ -(h / t p) ∧
      bil (g p)⁻¹ (Pi.single 0 1) (grad (gate b a) p) ≤ -0.5) := by
  obtain ⟨hp, he⟩ := gated hb ha hs.course.time hg
  have hv := hp.phase_guard (edge_angular hb) ha (hs.inverse.of_le (Nat.zero_le n))
    ((hs.sharp hp.bounded).of_le (Nat.zero_le n))
  filter_upwards [he, hv, hp.pos] with i he hv ht
  rw [grad_congr he]
  exact ⟨⟨hv.1.trans_lt (neg_neg_of_pos (div_pos h_pos ht)), hv.2.trans_lt (by norm_num)⟩, hv⟩

theorem marker_good (ha : Medium a) (ht : Medium (t p)) :
    Ev (ContinuousAt (marker a) p ∧ (ret p ≤ 2 → marker a p < 0) ∧
      (3 ≤ ret p → 0 < marker a p)) := by
  have h : Ev (0 < t p ∧ |lag a (t p)| < 0.5) := by aprice [ht, lag_small ha ht]
  filter_upwards [h] with i hi
  constructor
  · exact continuous_ret.continuousAt.add (continuousAt_const.add (continuousAt_const.mul
      ((continuous_t.continuousAt.log hi.1.ne').sub continuousAt_const)))
  · rlinear (expand := [marker, phase, adjust]) [hi]

theorem marker_edge [Arenas] [ArenaAPI] [Canvas.API] [Canvas.EmptyAPI]
    (b : Band) (u : Use) (ha : Medium a) (ht : Medium (t p)) (hw : Ev (marker a p = 0)) :
    Ev (DifferentiableAt ℝ (marker a) p ∧
      WP.Forward (reference b u arena p) (grad (marker a) p)) := by
  have hu : Ev (2 < ret p ∧ ret p < 3) := by
    filter_upwards [marker_good ha ht, hw] with i hi he
    rlinear [hi.2, he]
  have hp : Front p := ⟨course ht (by aprice [hu]), by aprice [hu]⟩
  have hs : Angular (fun _ => -2.5) := fun _ _ => contDiffAt_const
  have hv := hp.phase_guard hs ha ((hp.ref_quiet b u).inv_dev.cj hp.good 0)
    (hp.ref_sway b u 0)
  filter_upwards [hp.pos, hp.rim.r_pos, hv] with i ht hr hv
  exact ⟨(cd_phase a hs ht hr).differentiableAt (by decide),
    hv.1.trans_lt (neg_neg_of_pos (div_pos h_pos ht)), hv.2.trans_lt (by norm_num)⟩

end

/-! ### The LR sector -/

def slab [Moment] (b : Band) (a S T c : ℝ) : LR.Slab :=
  ⟨S, T, fun q => c - gate b a q⟩

section

variable [Moment] {a S T c : ℝ} {p : V 4}

theorem slab_here :
    (slab b a S T c).here p ↔ LR.region S T p ∧ gate b a p ≤ c :=
  and_congr_right' sub_nonneg

private theorem slab_grad : grad (slab b a S T c).φ p = -grad (gate b a) p := by
  funext i
  change pd i (fun q => c - gate b a q) p = -pd i (gate b a) p
  simp only [sub_eq_add_neg, pd_const_add, pd_fun_neg]

theorem slab_outflow {G : Mat 4 4} (hg : WP.Forward G (grad (gate b a) p)) :
    LR.outflow G⁻¹ (grad (slab b a S T c).φ p) := by
  rw [slab_grad, LR.outflow, bil_neg_left, bil_neg_right, neg_neg, bil_neg_right]
  exact ⟨hg.1, neg_pos.mpr hg.2⟩

end

variable [Scene] [Sparse] {a S T c : Hy ℝ}

theorem slab_sector (hb : b.Ok) (ha : Medium a) (hs : Medium S) (ht : Medium T)
    (hc : Ev (0 ≤ c ∧ c ≤ 2)) :
    LR.Sector (slab b a S T c) := by
  have hm (p : Hy (V 4)) (hp : Ev (LR.region S T p)) : Medium (t p) :=
    hs.between ht (hp.mono (·.1))
  have hf (p : Hy (V 4)) (hp : Ev ((slab b a S T c).here p))
      (hw : Ev ((slab b a S T c).φ p ≤ 1)) :
      Front p ∧ Ev (gate b a =ᶠ[𝓝 p] phase (edge b) a) := by
    apply gated hb ha (hm _ (hp.mono (·.1)))
    filter_upwards [hc, hp, hw] with i hi hp hw
    change c - gate b a p ≤ 1 at hw
    rlinear [hi, (slab_here.mp hp).2, hw]
  constructor
  · refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    exact (gate_cd hb ha (hm p hp)).mono fun h =>
      contDiffAt_const.sub (h.of_le (by decide))
  · intro p hp hw i
    obtain ⟨hp, he⟩ := hf p hp hw
    have h : LR.J 1 1 (gate b a) p :=
      (hp.phase_jet (edge_angular hb) ha 1).congr hp.good he
    have h' : LR.J 1 1 (slab b a S T c).φ p := by
      change LR.J 1 1 (fun q => c - gate b a q) p
      ajprice [h, hc]
    aprice [(h'.Z (k := 0) hp.good i).val hp.good]
  · refine ⟨0.5, by norm_num, ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun hw => ?_⟩
    obtain ⟨hp, he⟩ := hf p hp hw
    have hq : Ev (1 ≤ LR.Q p) := by aprice [costs hp.good, hp.ray]
    filter_upwards [he, hp.phase_radial (edge_angular hb) ha, hq] with i he hr hq
    rw [slab_grad, neg_dotProduct, grad_congr he]
    exact (show (0.5 : ℝ) = 1 * 0.5 from (one_mul _).symm).le.trans
      (mul_le_mul hq (by rlinear [hr]) (by norm_num) (zero_le_one.trans hq))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
