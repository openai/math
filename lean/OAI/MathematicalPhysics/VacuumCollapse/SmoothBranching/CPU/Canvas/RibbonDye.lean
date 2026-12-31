module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas.RibbonCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Red coordinates at write marks

Plain kinematics. For the `fuse` from Canvas we need a few inputs:
smoothness, opticality at the event, alignment with the reading and
rank. This gives all write geometry at the mark except the jet
identity. We then explain how to obtain these inputs using calibrated
zoom coordinates (`Dye`): in particular the Hb reading actually does
use these red labels, just possibly with different norms. See V.F1,
Hb2,6 and write uses in Cn.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open Code Hb Stab _root_.Matrix _root_.Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology _root_.ContDiff

set_option genSizeOf false
set_option genInjectivity false

structure Sheen (G : Mat 4 4) (v : V 4 → ℝ) (y : V 4 → V 2) (x : V 4) : Prop where
  wav : Bichar.Wav G (grad v x)
  ortho (i : Fin 2) : bil G⁻¹ (grad (fun z => y z i) x) (grad v x) = 0

structure Wet (j : Job) (s : Sample) (g : Gate) (v : V 4 → ℝ) (y : V 4 → V 2) : Prop where
  cd_v : ContDiffAt ℝ j.d.J v (s.gate g)
  cd_y : ContDiffAt ℝ j.d.J y (s.gate g)
  v_zero : v (s.gate g) = 0
  y_zero : y (s.gate g) = 0
  rank (a : ℝ) (b : V 2) :
    ∃ w, fderiv ℝ v (s.gate g) w = a ∧ fderiv ℝ y (s.gate g) w = b
  germ : ∃ c : ℝ, s.v g =ᶠ[𝓝 (s.gate g)] fun z => c * v z
  sheen : Sheen (s.g (s.gate g)) v y (s.gate g)

/-- A write gate with calibrated labels. -/
structure Dipped (j : Job) (s : Sample) (tilt : TiltKey → ℝ) (g : Gate)
    (v : V 4 → ℝ) (y : V 4 → V 2) : Prop extends
    Registered j s tilt, Wet j s g v y where
  write : g ∈ j.c.writes

namespace Dipped

private lemma time_positive {G F : Mat 4 4} {b : ℝ} {k : V 4} (hg : Sliced G)
    (hf : Tetrad G F b) (hk : Bichar.Wav G k) : 0 < (Fᵀ *ᵥ k) 0 := by
  change 0 < F.col 0 ⬝ᵥ k
  rw [dotProduct_comm]
  refine hg.good.mono_dot_pos (hk.mono hg) hk.ne ⟨?_, hf.time⟩
  rw [← pull_apply, hf.pull, Matrix.smul_apply, eta_apply, ite_eq_left rfl, ite_eq_left rfl,
    smul_eq_mul, mul_neg_one, neg_neg_iff_pos]
  exact sq_pos_of_pos hf.scale

variable {j : Job} {s : Sample} {tilt} {g : Gate} {v y}
    (h : Dipped j s tilt g v y)
include h
local notation "p" => s.gate g
local notation "r" => fuse j.d s g v y

lemma gate_mem : g ∈ j.c.gates := (j.c.mem_writes.mp h.write).1

lemma swatch_pos : 0 < swatch s g v :=
  time_positive
    (h.regular.metric _ (j.c.mem_sockets.mp (in_mem h.gate_mem 0))).sliced_near.self_of_nhds
    (h.regular.tetrad _ h.gate_mem) h.sheen.wav

lemma a_pos : 0 < (r).a := inv_pos.mpr h.swatch_pos

lemma phase_pair : s.v g =ᶠ[𝓝 p] (fun z => (r).a * v z) ∧
    (s.frame g)ᵀ *ᵥ ((r).a • grad v p) = Hb.red := by
  obtain ⟨c, hc⟩ := h.germ
  have d : grad (s.v g) p = c • grad v p := funext fun _ => hc.pd_eq.trans (pd_const_mul _)
  have e := (h.regular.red h.top g h.write).2.2
  rw [d] at e
  have eq : (r).a = c := inv_eq_of_mul_eq_one_left (b := swatch s g v) (by
    rw [mulVec_smul] at e
    exact congrFun e 0)
  rw [eq]
  exact ⟨hc, e⟩

lemma normal_red : (s.frame g)ᵀ *ᵥ grad v p = (r).a⁻¹ • Hb.red := by
  rw [← h.phase_pair.2, mulVec_smul, inv_smul_smul₀ h.a_pos.ne']

lemma depth_ne : (j.d.J : ℕ∞ω) ≠ 0 := by
  exact_mod_cast (lt_of_lt_of_le (by decide) h.good.J).ne'

lemma diff_v : DifferentiableAt ℝ v p := h.cd_v.differentiableAt h.depth_ne

lemma diff_y : DifferentiableAt ℝ y p := h.cd_y.differentiableAt h.depth_ne

variable [ReadingAPI]

lemma det_replace (i) :
    (jacmat (fun x => Function.update (inputs s g x) i (v x)) p).det ≠ 0 :=
  h.toRegistered.replace h.write i h.diff_v (inv_ne_zero h.a_pos.ne') h.normal_red

lemma B_ne : (r).B p ≠ 0 := by
  refine mul_ne_zero h.a_pos.ne' ?_
  rw [affine, sub_self, mulVec_zero, ReadingAPI.quotient_zero]
  exact h.margins.fold h.top _ h.write

lemma T_zero : (r).T p = 0 := by
  change inputs s g p 0 + v p * _ = 0
  rw [h.toRegistered.inputs_zero h.gate_mem, Pi.zero_apply, zero_add, h.v_zero, zero_mul]

omit h in
lemma diff_b : DifferentiableAt ℝ (r).B p :=
  DifferentiableAt.const_mul
    (((ReadingAPI.cd_quotient ..).differentiable (by simp) _).comp p
      ((differentiableAt_const _).matrix_mulVec (differentiableAt_id.sub_const _))) _

lemma diff_T : DifferentiableAt ℝ (r).T p :=
  (differentiableAt_pi.mp (h.toRegistered.diff_inputs h.gate_mem) 0).add
    (h.diff_v.mul (diff_b (y := y)))

lemma grad_T : grad (r).T p = grad (fun x => inputs s g x 0) p + (r).B p • grad v p := by
  refine (grad_add (differentiableAt_pi.mp (h.toRegistered.diff_inputs h.gate_mem) 0)
    (h.diff_v.mul (show DifferentiableAt ℝ (r).B p from diff_b))).trans ?_
  congr 1
  funext i
  rw [grad, pd_mul h.diff_v diff_b, h.v_zero, zero_mul, add_zero, mul_comm]
  rfl

lemma cross : bil (s.g p)⁻¹ (grad (r).T p) (grad v p) < 0 := by
  have hf := h.regular.tetrad g h.gate_mem
  rw [h.grad_T, bil_add_left, bil_smul_left, h.sheen.wav.null, mul_zero, add_zero,
    ← bil_inv_pull _ hf.orient.ne', hf.pull, h.toRegistered.frame_inputs h.gate_mem,
    h.normal_red, bil_smul_right, Coord.inv_smul, inv_eta, bil, smul_mulVec, dotProduct_smul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr h.a_pos) <|
    mul_neg_of_pos_of_neg (inv_pos.mpr (sq_pos_of_pos hf.scale))
      ((h.toRegistered.write_data h.write).transverse 0)

lemma det : (jacmat (r).chart p).det ≠ 0 := by
  let e := (s.g p)⁻¹ *ᵥ grad v p
  let D := fderiv ℝ (r).T p
  have ve : fderiv ℝ v p e = 0 := (grad_dot ..).symm.trans h.sheen.wav.null
  have ye : fderiv ℝ y p e = 0 := by
    funext i
    have : fderiv ℝ (fun z => y z i) p e = 0 := (grad_dot ..).symm.trans (h.sheen.ortho i)
    rw [fderiv_apply h.diff_y] at this
    exact this
  have te : D e ≠ 0 := by
    dsimp only [D]
    rw [← grad_dot]
    exact h.cross.ne
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  intro z
  obtain ⟨w, hwv, hwy⟩ := h.rank (sp z 0) (sp (sp z))
  refine ⟨w + ((z 0 - D w) / D e) • e, ?_⟩
  rw [jacmat_mulVec]
  change fderiv ℝ (fun x => tx ((r).T x) (tx (v x) (y x))) p _ = z
  rw [diff_tx h.diff_T (h.diff_v.tx h.diff_y), diff_tx h.diff_v h.diff_y]
  change tx (D _) _ = z
  simp only [map_add, map_smul, ye, ve, hwv, hwy, smul_zero, add_zero]
  rw [smul_eq_mul, div_mul_cancel₀ _ te, add_sub_cancel, tx_sp, tx_sp]

end Dipped

/-! ## Calibration from aligned slots -/

open SmoothBranching.Frame (Rates Slot coords seam inAligned)

variable {a : ℕ}

section
variable (G : Bichar.Met) (r : Rates) (q : ℝ → Slot a) (τ : ℝ)

/-- Red coordinates normalized at a given time. -/
def washAt (x : V 4) := r.dil τ * coords G r q x

def washV (x : V 4) := washAt G r q τ x 0

def washY (x : V 4) := sp (washAt G r q τ x)

/-- Read the labels in slot coordinates. -/
def comb (t) (x) := washAt G r q τ (tx t ((q t).X x))

end

/-- Additional alignment of the zoom with a sample. -/
structure Dye (j : Job) (s : Sample) (tilt : TiltKey → ℝ) (r : Rates) (q : ℝ → Slot a)
    : Prop extends Registered j s tilt where
  a_eq : a = j.a
  aligned : Frame.Aligned j.P s.g r q
  reg : Frame.RayReg j.P s.g (seam q) (j.depth + 4 * j.a + 5 : ℕ)
  gate : s.gate = gateAt s.g s.z (seam q)
  phase : s.v = writePhase j s.g s.z (seam q)

/-- Exact optics at a calibrated point, independent of the packet of
regularity estimates used nearby. -/
lemma wash_sheen {G : Bichar.Met} {r : Rates} {q : ℝ → Slot a} {x}
    (hg : Sliced (G x)) (h : Frame.CoordinatesAt G r q x) (τ : ℝ) :
    Sheen (G x) (washV G r q τ) (washY G r q τ) x := by
  have dv : grad (washV G r q τ) x = r.dil τ 0 • grad (Frame.optical G r q) x :=
    funext fun _ => pd_const_mul _
  constructor
  · rw [dv]
    exact Bichar.Wav.smul ⟨h.null.1, h.null.2⟩ (Real.exp_pos _)
  · intro i
    have dy : grad (fun z => washY G r q τ z i) x =
        r.dil τ i.succ • grad (fun z => coords G r q z i.succ) x := by
      simp only [washY, washAt, sp_apply, Pi.mul_apply]
      exact funext fun _ => pd_const_mul _
    rw [dv, dy, bil_smul_left, bil_smul_right, bil_comm hg.isSymm.inv, h.orthogonal,
      mul_zero, mul_zero]

namespace Dye

variable {j : Job} {s : Sample} {tilt} {r : Rates} {q : ℝ → Slot a}
    (h : Dye j s tilt r q) {g : Gate}
include h

lemma ready : Frame.Ready j.P s.g r q :=
  ⟨h.aligned, h.reg.mono (Nat.cast_le.mpr (by rw [h.a_eq]; omega))⟩

variable [Frame.ReadingAPI]

lemma center (hg : g ∈ j.c.writes) : (q (s.gate g 0)).pt (s.gate g 0) = s.gate g := by
  obtain ⟨hm, hw⟩ := j.c.mem_writes.mp hg
  rw [h.regular.time g hm, h.aligned.facts.pt, h.gate, gateAt, ite_eq_left hw]

variable [Frame.ZoomAPI]

lemma cd_coords (t) : ContDiffAt ℝ (j.d.J + a : ℕ) (coords s.g r q) ((q t).pt t) :=
  h.aligned.cd_coords (by have := h.good.J; omega)
    (h.reg.mono (Nat.cast_le.mpr (by rw [h.a_eq, h.toRegistered.depth]; omega))) t

lemma cd_washAt (τ t) :
    ContDiffAt ℝ (j.d.J + a : ℕ) (washAt s.g r q τ) ((q t).pt t) :=
  contDiffAt_pi.mpr fun i => contDiffAt_const.mul (contDiffAt_pi.mp (h.cd_coords t) i)

lemma diff_washAt (τ t) : DifferentiableAt ℝ (washAt s.g r q τ) ((q t).pt t) :=
  (h.cd_washAt τ t).differentiableAt (by exact_mod_cast (by have := h.good.J; omega :
    j.d.J + a ≠ 0))

lemma diff_comb (τ t) : DifferentiableAt ℝ (comb s.g r q τ t) 0 :=
  (h.diff_washAt τ t).comp 0
    ((differentiableAt_const t).tx
      ((Frame.Slot.cd_X contDiffAt_const contDiffAt_id).differentiableAt one_ne_zero))

lemma cd_inAligned (t) : ContDiffAt ℝ (j.d.J + a : ℕ) (inAligned s.g r q t) 0 :=
  (h.cd_coords t).comp 0 (contDiffAt_const.tx (Frame.Slot.cd_X contDiffAt_const contDiffAt_id))

lemma diff_inAligned (t) : DifferentiableAt ℝ (inAligned s.g r q t) 0 :=
  (h.cd_inAligned t).differentiableAt (by exact_mod_cast (by have := h.good.J; omega :
    j.d.J + a ≠ 0))

lemma pd_comb (τ t i k) :
    pd i (comb s.g r q τ t) 0 k = r.dil τ k * pd i (inAligned s.g r q t) 0 k := by
  rw [← pd_apply (h.diff_comb τ t) k, ← pd_apply (h.diff_inAligned t) k]
  exact pd_const_mul _

lemma pd_v (τ t) :
    pd 0 (comb s.g r q τ t) 0 0 = Real.exp ((τ - t) * r.κ) := by
  rw [h.pd_comb, h.ready.facts.pd_v, sub_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add]
  rfl

lemma pd_theta (τ t) (i : Fin 2) :
    pd i.succ (comb s.g r q τ t) 0 = Pi.single i.succ (Real.exp ((τ - t) * r.b i)) := by
  funext k
  rw [h.pd_comb, h.ready.facts.pd_theta]
  by_cases he : k = i.succ
  · subst k
    rw [Pi.single_eq_same, Pi.single_eq_same, Frame.Rates.dil, Frame.Rates.speed, tx_succ,
      sub_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add]
  · simp only [Pi.single_eq_of_ne he, mul_zero]

lemma comb_theta (τ t) (y) :
    fderiv ℝ (comb s.g r q τ t) 0 (tx 0 y) =
      tx 0 (fun i => Real.exp ((τ - t) * r.b i) * y i) := by
  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, tx_zero, zero_smul, zero_add]
  funext i
  rw [Finset.sum_apply]
  simp only [tx_succ, h.pd_theta, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  cases i using Fin.cases
  · simp [Ne.symm (Fin.succ_ne_zero _)]
  · simp [mul_comm]

lemma rank_comb (t) (c : ℝ) (b : V 2) :
    ∃ w, fderiv ℝ (comb s.g r q t t) 0 w = tx c b := by
  let col := c • pd 0 (comb s.g r q t t) 0
  have e : col 0 = c := by simp [col, h.pd_v]
  refine ⟨c • Pi.single 0 1 + tx 0 (b - sp col), ?_⟩
  rw [map_add, map_smul, h.comb_theta]
  simp only [sub_self, zero_mul, Real.exp_zero, one_mul]
  change col + tx 0 (b - sp col) = _
  conv => lhs; lhs; rw [← tx_sp col]
  rw [← tx_add, e, add_zero, add_sub_cancel]

lemma rank (t) (c : ℝ) (b : V 2) :
    ∃ w, fderiv ℝ (washV s.g r q t) ((q t).pt t) w = c ∧
      fderiv ℝ (washY s.g r q t) ((q t).pt t) w = b := by
  obtain ⟨w, hw⟩ := h.rank_comb t c b
  let k := fun y => tx t ((q t).X y)
  have dk : DifferentiableAt ℝ k 0 := (differentiableAt_const t).tx
    ((Frame.Slot.cd_X contDiffAt_const contDiffAt_id).differentiableAt one_ne_zero)
  have dm : DifferentiableAt ℝ (washAt s.g r q t) (k 0) := h.diff_washAt t t
  change fderiv ℝ (washAt s.g r q t ∘ k) 0 w = _ at hw
  rw [fderiv_comp _ dm dk, ContinuousLinearMap.comp_apply] at hw
  refine ⟨fderiv ℝ k 0 w, ?_, ?_⟩
  · change fderiv ℝ (fun z => washAt s.g r q t z 0) (k 0) _ = _
    rw [fderiv_apply dm]
    exact congrFun hw 0
  · change fderiv ℝ (spCLM 2 ∘ washAt s.g r q t) (k 0) _ = _
    rw [fderiv_comp _ (spCLM _).differentiableAt dm, (spCLM _).fderiv,
      ContinuousLinearMap.comp_apply, hw, spCLM_apply, sp_tx]

omit [Frame.ReadingAPI] in
lemma wash_zero (τ t) : washAt s.g r q τ ((q t).pt t) = 0 := by
  rw [washAt, h.ready.facts.coords_zero, mul_zero]

lemma red_germ (t) :
    ∃ c, redOptical j s.g (seam q) =ᶠ[𝓝 ((q t).pt t)]
      fun z => c * washV s.g r q t z := by
  obtain rfl := h.a_eq
  let d := Frame.unitNorms.ratio (q 0).norms
  have hd : d.normsOK := Frame.unitNorms_OK.ratio (h.aligned.good 0).ok.normsOK
  refine ⟨(d.speed 0)⁻¹ * (r.dil t 0)⁻¹, ?_⟩
  rw [redOptical, h.aligned.facts.red.facts.read_eq,
    h.aligned.facts.readSlots_dilate Frame.unitNorms_OK]
  filter_upwards [h.ready.facts.dilate_coords hd t] with x hx
  rw [Frame.optical, hx, Pi.div_apply, washV, washAt, Pi.mul_apply, mul_assoc,
    inv_mul_cancel_left₀ (show r.dil t 0 ≠ 0 from Real.exp_ne_zero _), div_eq_inv_mul]

lemma dipped (hg : g ∈ j.c.writes) :
    Dipped j s tilt g (washV s.g r q (s.gate g 0)) (washY s.g r q (s.gate g 0)) := by
  let t := s.gate g 0
  have e : (q t).pt t = s.gate g := h.center hg
  have cd : ContDiffAt ℝ j.d.J (washAt s.g r q t) (s.gate g) := by
    rw [← e]
    exact (h.cd_washAt t t).of_le (Nat.cast_le.mpr (by omega))
  have z := h.wash_zero t t
  rw [e] at z
  refine ⟨h.toRegistered,
    ⟨contDiffAt_pi.mp cd 0, cd.sp, congrFun z 0, congrArg sp z, ?_, ?_, ?_⟩, hg⟩
  · intro c b
    simpa only [e] using h.rank t c b
  · obtain ⟨c,hc⟩ := h.red_germ t
    rw [e] at hc
    refine ⟨c / (grad (redOptical j s.g (seam q)) (gateAt s.g s.z (seam q) g) ⬝ᵥ
      (rawFrame s.z g).col 0), ?_⟩
    rw [h.phase]
    filter_upwards [hc] with z hz
    simp only [writePhase, hz, div_mul_eq_mul_div, t]
  · simpa only [e] using wash_sheen (h.aligned.good t).reg.sliced_near.self_of_nhds
      (h.ready.facts.coordinatesAt t).self_of_nhds t

lemma deriv_v (τ t) :
    deriv (fun v => comb s.g r q τ t (tx v 0) 0) 0 = Real.exp ((τ - t) * r.κ) := by
  have d := h.diff_comb τ t
  have d' := differentiableAt_pi.mp d 0
  rw [← tx_zero_zero] at d'
  rw [← h.pd_v τ t, ← pd_apply d, ← tx_zero_zero (n := 2)]
  exact (hasDerivAt_tx_left d').deriv

lemma deriv_y (τ t) (y) :
    fderiv ℝ (fun z => sp (comb s.g r q τ t (tx 0 z))) 0 y =
      fun i => Real.exp ((τ - t) * r.b i) * y i := by
  have d := h.diff_comb τ t
  have k : DifferentiableAt ℝ (tx 0) (0 : V 2) := (differentiableAt_const _).tx differentiableAt_id
  rw [← tx_zero_zero] at d
  change fderiv ℝ (spCLM 2 ∘ comb s.g r q τ t ∘ tx 0) 0 y = _
  rw [fderiv_comp _ (spCLM _).differentiableAt (d.comp _ k), fderiv_comp _ d k,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, (spCLM _).fderiv,
    tx_zero_zero, ← jacmat_mulVec (tx 0), jacmat_tx_mulVec, h.comb_theta, spCLM_apply, sp_tx]

lemma align (hg : g ∈ j.c.writes) (w : RedFuse)
    (hv : w.V = washV s.g r q (s.gate g 0)) (hy : w.Y = washY s.g r q (s.gate g 0))
    (hp : ∀ τ t, jnorm a (fun y => comb s.g r q τ t (tx 0 y) 0) 0 = 0)
    (i : ℤ) :
    (w.echo (i • j.P)).Aligned a r (Frame.chart q) (s.gate g + tx (i • j.P) 0) := by
  let d := i • j.P
  let τ := s.gate g 0
  let p := s.gate g + tx d 0
  have jump (t x) : Frame.chart q (tx t x) - tx d 0 = tx (t-d) ((q (t-d)).X x) := by
    rw [Frame.chart_tx, ← tx_sub, sub_zero, (show q (t-d) = q t from
      (h.aligned.periodic.zsmul i).sub_eq t)]
  have ev (t x) : (w.echo d).V (Frame.chart q (tx t x)) = comb s.g r q τ (t-d) x 0 := by
    simp only [RedFuse.echo, hv, jump]; rfl
  have ey (t x) : (w.echo d).Y (Frame.chart q (tx t x)) = sp (comb s.g r q τ (t-d) x) := by
    simp only [RedFuse.echo, hy, jump]; rfl
  have gap (t) : p 0 - t = τ - (t-d) := by rw [sub_sub_eq_add_sub]; rfl
  change (w.echo d).Aligned _ _ _ p
  constructor
  · apply sub_eq_iff_eq_add.mp
    rw [jump, show p 0 - d = τ from add_sub_cancel_right ..]
    exact h.center hg
  · intro t
    rw [ev, tx_zero_zero]
    exact congrFun (h.wash_zero τ (t-d)) 0
  · intro t
    simp only [ev, hp]
  · intro t
    simp only [ev, gap]
    exact h.deriv_v τ (t-d)
  · intro t
    rw [ey, tx_zero_zero]
    exact congrArg sp (h.wash_zero τ (t-d))
  · intro t y k
    simp only [ey, gap]
    exact congrFun (h.deriv_y τ (t-d) y) k

end Dye

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas
