module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Completeness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastWedgeFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.QuietRef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Commute
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Null
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FarStability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarTrace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed

/-!
# Exterior solution and complete interior extension

1. Gauge estimates for reference interior and perturbed collar.
2. Launch, assuming a sequence of data satisfying scaled convergence:
   apply the Through the Gate result to obtain the exterior, then adjust
   the collar.
3. Given a reference solution we now have all the input for a perturbed
   interior solution. Get past completeness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions

/-! # Gauge estimates -/

section
namespace Gauge
open scoped Ultra.Grow

open _root_.Filter Topology Ultra _root_.Matrix PDE LR
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## Good derivative estimates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ} {p : Hy (V 4)} {a b : Hy ℝ} {g : Hy WP.MetricFn}

def good (f : V 4 → E) (i : Fin 4) (x : V 4) :=
  pd i f x + η x i • pd 0 f x

lemma j_good (hp : Good p) {f : Hy (V 4 → E)} (hf : J (k + 1) a f p) (i : Fin 4) :
    J k ((t p)⁻¹ * a) (good f i) p := by
  cases i using Fin.cases with
  | zero => exact J.zero.congr_all (by simp [good, η])
  | succ i => exact (hf.X hp i).congr_all (by simp [good, η, X])

def sym (F : V 4 → V 4) (x : V 4) : Mat 4 4 :=
  (2 : ℝ) • Ein.symGrad (grad F x)

lemma sym_eq (F : V 4 → V 4) (x : V 4) (i j : Fin 4) :
    sym F x i j = pd i F x j + pd j F x i := by
  rw [sym, Ein.symGrad, symmMat_apply, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  rfl

lemma j_gradient (hp : Good p) {F : Hy (V 4 → V 4)}
    (hs : J k ((t p)⁻¹ * a) (sym F) p)
    (hf : J (k + 1) a F p) :
    J k ((t p)⁻¹ * a) (grad F) p := by
  have h00 : J k ((t p)⁻¹ * a) (fun x => pd 0 F x 0) p := by
    refine ((J.std (2⁻¹ : ℝ)).smul_one_left (hs.entry 0 0)).congr_all fun _ => ?_
    rw [sym_eq, smul_eq_mul]
    ring
  have h0 : J k ((t p)⁻¹ * a) (pd 0 F) p := by
    refine .pi fun j => (((hs.entry 0 j).sub ((j_good hp hf j).apply 0)).add
      ((hp.j_η.apply j).smul_one_left h00)).congr_all fun _ => ?_
    rw [sym_eq, good, Pi.add_apply, Pi.smul_apply]
    abel
  refine .pi fun i => ((j_good hp hf i).sub
    ((hp.j_η.apply i).smul_one_left h0)).congr_all fun _ => ?_
  rw [good, add_sub_cancel_right]
  rfl

/-! ## Inverse matrix algebra -/

variable {m n₁ : Hy WP.MetricFn} {v w : Hy (V 4 → V 4)}

lemma j_mv (hm : J k a m p) (hv : J k b v p) :
    J k (a * b) (fun x => m x *ᵥ v x) p := by
  refine .pi fun i => ?_
  change J k _ (fun x => ∑ j, m x i j * v x j) p
  exact .sum fun j => (hm.entry i j).mul (hv.apply j)

lemma j_mat (hm : J k a m p) (hn : J k b n₁ p) :
    J k (a * b) (fun x => m x * n₁ x) p := by
  refine .matrix fun i j => ?_
  change J k _ (fun x => ∑ l, m x i l * n₁ x l j) p
  exact .sum fun l => (hm.entry i l).mul (hn.entry l j)

lemma j_dot (hv : J k a v p) (hw : J k b w p) :
    J k (a * b) (fun x => v x ⬝ᵥ w x) p := by
  change J k _ (fun x => ∑ i, v x i * w x i) p
  exact .sum fun i => (hv.apply i).mul (hw.apply i)

def A (g : WP.MetricFn) (x : V 4) := (g x)⁻¹

def long (g : WP.MetricFn) (x : V 4) := dev g x *ᵥ L x

lemma inv_diff {g : WP.MetricFn} {x : V 4} (hd : (g x).det ≠ 0) :
    dev (A g) x = -(A g x * (dev g x * eta 4)) := by
  rw [dev, dev, sub_mul, eta_mul_eta, mul_sub, ← mul_assoc, A, nonsing_inv_mul _ hd.isUnit,
    one_mul, mul_one, neg_sub]

lemma eta_L (x : V 4) : eta 4 *ᵥ η x = L x := by
  funext i
  rw [eta_mulVec_apply]
  cases i using Fin.cases <;> simp [η, L]

lemma eta_bil (x : V 4) : bil (eta 4) (η x) (η x) = -θ x := by
  rw [η, bil_eta_tx, θ]
  ring

lemma κ_eq {g : WP.MetricFn} {x : V 4} (hd : (g x).det ≠ 0) :
    κ g x = -(η x ⬝ᵥ A g x *ᵥ long g x) := by
  change bil (dev (A g) x) _ _ = _
  rw [inv_diff hd, neg_bil, bil, ← mulVec_mulVec, ← mulVec_mulVec, eta_L]
  rfl

/-! ## Shared pointwise analysis -/

structure Deep (p : Hy (V 4)) : Prop where
  time : Near atTop (t p)
  zone : Ev (-1 ≤ WP.α p)

lemma Deep.late (h : Deep p) : 1 ≺ t p := Half.large h.time

lemma Deep.gap (h : Deep p) : Ev (1 ≤ t p - rad (sp p)) :=
  h.zone.mono fun h => by unfold WP.α at h; linarith only [h]

lemma Deep.good (h : Deep p) : Good p :=
  h.gap.mono fun h => sub_pos.mp (one_pos.trans_le h)

lemma Deep.ran (h : Deep p) : Ev (1 ≤ Q p ∧ Q p ≤ t p) :=
  (h.gap.and h.good.ev).mono fun h => ⟨h.1.trans h.2.sub_le_Q, h.2.Q_le⟩

structure Base (g : Hy WP.MetricFn) (p : Hy (V 4)) : Prop extends Deep p where
  vac : Ev (WP.VacuumAt 100 g p)
  field : J 64 (t p ^ (-0.5 : ℝ)) (dev g) p
  der : J 63 (t p * Q p)⁻¹ (grad g) p
  long : J 64 (t p)⁻¹ (long g) p

namespace Base

lemma det (h : Base g p) : Ev (∀ᶠ x in 𝓝 p, (g x).det ≠ 0) :=
  h.vac.mono fun h => h.sliced.mono fun _ h => h.det_ne

lemma reg (h : Base g p) : LR.Reg 2 g p := h.vac.mono fun h => h.cd.of_le (by decide)

lemma inv (h : Base g p) : J 64 1 (A g) p := by
  have hg : J 64 1 g p := ((h.field.mono (by ugrow [h.ran])).add
    (J.std (eta 4))).congr_all fun x => (sub_add_cancel _ _).symm
  have hn : Near (𝓝 (eta 4)) (g p) := by
    rw [near_nhds_iff]
    simp only [dist_eq_norm]
    exact (h.field.val h.good).trans_strict (by ugrow [h.late, h.ran])
  exact hg.map_jet (g := fun z => z⁻¹) h.good (.of_near (contDiffAt_id.matrix_inv (sliced_eta 4).det_ne) hn)

lemma inv_dev (h : Base g p) : J 64 (t p ^ (-0.5 : ℝ)) (dev (A g)) p := by
  have hd := (j_mat h.inv (j_mat h.field (J.std (eta 4)))).neg
  simp only [mul_one, one_mul] at hd
  exact hd.congr h.good (h.det.mono fun h => h.mono fun _ => inv_diff)

lemma kappa (h : Base g p) (hl : J 64 a (Gauge.long g) p) :
    J 64 a (κ g) p := by
  have hd := (j_dot h.good.j_η (j_mv h.inv hl)).neg
  simp only [one_mul] at hd
  exact hd.congr h.good (h.det.mono fun h => h.mono fun _ => κ_eq)

lemma null (h : Base g p) :
    J 64 (1 * θ p) (fun x => bil (A g x) (η x) (η x)) p := by
  simp only [one_mul]
  have hθ : Ev (t p * θ p = Q p) := .of_forall (t_mul_θ _)
  have hk := (h.kappa h.long).mono (b := θ p) (by ugrow [h.ran, hθ, h.good.θ_pos])
  refine (hk.add h.good.j_θ.neg).congr_all fun x => ?_
  rw [κ, sub_bil, eta_bil, sub_add_cancel]
  rfl

lemma wave (h : Base g p) :
    J 62 ((t p)⁻¹ * (t p * Q p)⁻¹)
      (fun x => wavePrincipal (A g x) g x) p := by
  simpa only [mul_one] using j_wavePrincipal h.good
    (h.inv.of_le (by decide : 62 ≤ _)) (h.null.of_le (by decide)) h.reg h.der

/-! ## Vacuum identity and gauge gradient -/
lemma metric (h : Base g p) :
    Ev (∀ᶠ x in 𝓝 p, Coord.IsMetricAt 2 g x ∧ Coord.ricci g x = 0) := by
  refine h.vac.mono fun hv => ?_
  filter_upwards [hv.cd.eventually (by decide), hv.sliced.eventually_nhds, hv.ricci]
    with x hd hs hr
  exact ⟨⟨hd.of_le (by decide), hs.mono fun _ h => h.isSymm, hs.self_of_nhds.det_ne⟩, hr⟩

lemma gauge_mild (h : Base g p) :
    J 63 (t p * Q p)⁻¹ (H g) p := by
  have hz := (h.inv.of_le (by decide : 63 ≤ _)).bilinear Null.gaugeB h.der
  simp only [one_mul] at hz
  exact hz.congr_all fun _ => Null.H_eq ..

lemma quad (h : Base g p) :
    J 63 ((t p)⁻¹ * (t p * Q p)⁻¹) (fun x => Null.quad (A g x) (grad g x)) p := by
  have hz := (h.inv.of_le (by decide : 63 ≤ _)).bilinear Null.pairB h.der
  exact ((hz.bilinear Null.polarB hz).mono (by ugrow [h.ran])).congr_all
    fun _ => Null.quad_eq ..

lemma grad_gauge (h : Base g p) :
    J 62 ((t p)⁻¹ * (t p * Q p)⁻¹) (grad (H g)) p := by
  refine j_gradient h.good ?_ h.gauge_mild
  refine (h.wave.sub (h.quad.of_le (by decide))).congr h.good ?_
  refine h.metric.mono fun hx => hx.mono fun x hx => ?_
  dsimp only
  rw [A, Null.reduction hx.1, hx.2, sub_zero, add_sub_cancel_left]
  rfl

lemma gauge (h : Base g p) (hz : J 61 (t p ^ (-1.25 : ℝ)) (H g) p) :
    WP.Gauge g p :=
  ⟨hz, (h.grad_gauge.of_le (by decide)).mono (by ugrow [h.ran])⟩

end Base

/-! ## Reference improvement by comparison to a point deeper inside -/

def later (x : V 4) (s : ℝ) : V 4 := x + s • Pi.single 0 1

lemma Deep.later {s : Hy ℝ} (h : Deep p) (hs : Ev (0 ≤ s)) :
    Deep (later p s) ∧ Ev (t p ≤ t (later p s) ∧ s ≤ Q (later p s)) := by
  have gap : Ev (t p ≤ t (Gauge.later p s) ∧
      1 + s ≤ t (Gauge.later p s) - rad (sp (Gauge.later p s))) := by
    filter_upwards [hs, h.gap] with _ hs' hg
    simp only [Gauge.later, t, Pi.add_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, sp_add, ← Pi.single_smul, sp_single_zero, add_zero]
    unfold t at hg
    exact ⟨le_add_of_nonneg_right hs', by linarith only [hg]⟩
  have deep : Deep (Gauge.later p s) := by
    refine ⟨tendsto_atTop_mono' _ (gap.mono fun h => h.1) h.time.tendsto, ?_⟩
    filter_upwards [hs, gap] with _ hs' hg
    unfold WP.α
    linarith only [hs', hg.2]
  refine ⟨deep, ?_⟩
  filter_upwards [gap, deep.good.ev] with _ hg hx
  exact ⟨hg.1, ((le_add_of_nonneg_left zero_le_one).trans hg.2).trans hx.sub_le_Q⟩

open _root_.Set in
lemma segment {x : V 4} {f : V 4 → E} {C : ℝ} (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ u : ℝ, 0 ≤ u → DifferentiableAt ℝ f (later x u) ∧ ‖pd 0 f (later x u)‖ ≤ C) :
    ‖f x‖ ≤ ‖f (later x s)‖ + C * s := by
  have hd : ∀ u ∈ Icc 0 s, HasDerivWithinAt (f ∘ later x) (pd 0 f (later x u)) (Icc 0 s) u := by
    intro u hu
    have hu' : HasDerivAt (later x) (Pi.single 0 1) u := by
      have w := ((hasDerivAt_id' u).smul_const (Pi.single 0 (1 : ℝ))).const_add x
      rw [one_smul] at w
      exact w
    exact ((h u hu.1).1.hasFDerivAt.comp_hasDerivAt u hu').hasDerivWithinAt
  have hz := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun u hu => (h u hu.1).2) s ⟨hs, le_rfl⟩
  rw [Function.comp_apply, Function.comp_apply, show later x 0 = x from by simp [later],
    sub_zero] at hz
  rw [norm_sub_rev] at hz
  exact (norm_le_insert' ..).trans (by gcongr)

lemma improve {f : Hy (V 4 → E)} (hp : Deep p)
    (h : ∀ q : Hy (V 4), Deep q →
      Ev (DifferentiableAt ℝ f q) ∧ (‖f q‖ ≲ (t q * Q q)⁻¹) ∧
      (‖pd 0 f q‖ ≲ (t q)⁻¹ * (t q * Q q)⁻¹)) :
    ‖f p‖ ≲ t p ^ (-1.25 : ℝ) := by
  have hd : Ev (∀ u : ℝ, 0 ≤ u → DifferentiableAt ℝ f (later p u) ∧
      ‖pd 0 f (later p u)‖ ≤ t p ^ (-1.75 : ℝ)) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨hd, hc⟩ := hp.later hu
    exact (h _ hd).1.and (by ugrow [hc, (h _ hd).2.2, hp.ran, hp.late, hd.ran])
  have hs : Ev (0 ≤ √(t p)) := .of_forall (Real.sqrt_nonneg _)
  obtain ⟨he, hc⟩ := hp.later hs
  have hv : Ev (‖f p‖ ≤ ‖f (later p √(t p))‖ + t p ^ (-1.75 : ℝ) * √(t p)) :=
    (hs.and hd).mono fun h => segment _ h.1 h.2
  ugrow [hv, hc, hp.ran, he.ran, (h _ he).2.1]

lemma reference_der (hp : Good p) (hf : J 64 (t p)⁻¹ (dev g) p) :
    J 63 (t p * Q p)⁻¹ (grad g) p := by
  simp only [_root_.mul_inv_rev]
  refine .pi fun i => ((J.pd (k := 63) hf hp i).congr_all fun x => ?_)
  exact (pd_sub_const (eta 4)).symm

lemma reference_base (h : Deep p) (hv : Ev (WP.VacuumAt 100 g p))
    (hf : J 64 (t p)⁻¹ (dev g) p) : Base g p := by
  refine ⟨h, hv, hf.mono (by ugrow [h.ran]), reference_der h.good hf, ?_⟩
  exact (j_mv hf h.good.j_L).mono (by ugrow [])

lemma global_gauge (h : ∀ q : Hy (V 4), Deep q → Base g q) (hp : Deep p) :
    WP.Gauge g p := by
  have hm := (h p hp).gauge_mild
  refine (h p hp).gauge (J.of_word hp.good ((hm.reg hp.good).of_le (by decide)) fun I hI =>
    improve hp fun q hq => ?_)
  have hb := h q hq
  have hd := hb.gauge_mild.reg hq.good
  have hd₁ := hd.Zpow I (l := 1) (by omega)
  exact ⟨(hd₁.diff le_rfl).mono fun h => h.self_of_nhds,
    hb.gauge_mild.word hq.good I (by omega),
    hb.grad_gauge.grad_word hq.good hd I (by omega) 0⟩

lemma reference {g : WP.MetricFn} {T : ℝ}
    (hv : ∀ p, T ≤ t p → WP.VacuumAt 100 g p)
    (hf : ∀ p : Hy (V 4), Near atTop (t p) → Ev (-1 ≤ WP.α p) → J 64 (t p)⁻¹ (dev g) p) :
    WP.Ref T g := by
  have hb (p : Hy (V 4)) (hp : Deep p) : Base g p :=
    reference_base hp ((hp.time.eventually (eventually_ge_atTop T)).mono fun _ h => hv _ h)
      (hf p hp.time hp.zone)
  refine ⟨hv, fun {p} ht hz => ⟨global_gauge hb ⟨ht, hz⟩,
    (hf p ht hz).of_le (by decide), (hb p ⟨ht, hz⟩).der.of_le (by decide)⟩⟩

/-! ## Collar improvement by the pure direction formula -/

lemma good_dev (g : WP.MetricFn) (i : Fin 4) (x : V 4) :
    good (dev g) i x = good g i x := by
  unfold good dev
  rw [pd_sub_const, pd_sub_const]

lemma j_good_field (hp : Good p) (hd : J (k + 1) a (dev g) p) (i : Fin 4) :
    J k ((t p)⁻¹ * a) (good g i) p :=
  (j_good hp hd i).congr_all fun _ => (good_dev ..).symm

lemma collar_base (h : Deep p) (hc : Ev (WP.α p ≤ 1))
    (hv : Ev (WP.VacuumAt 100 g p)) (hw : Collar.Weak g p) : Base g p := by
  have hq : Ev (Q p ≤ 6) :=
    (h.good.ev.and hc).mono fun h => h.1.Q_le_twice.trans (by
      have hh := h.2
      unfold WP.α at hh
      linarith only [hh])
  refine ⟨h, hv, hw.field, .pi (fun i => ?_), ?_⟩
  · have hd : J 63 (t p)⁻¹ (pd 0 g) p := hw.der
    have hf : J 64 (t p ^ (-0.5 : ℝ)) (dev g) p := hw.field
    refine J.mono (a := (t p)⁻¹) ?_ (by ugrow [h.ran, hq])
    have hj := (j_good_field (k := 63) h.good hf i).mono (b := (t p)⁻¹) (by ugrow [h.ran])
    exact (hj.sub ((h.good.j_η.apply i).smul_one_left hd)).congr_all fun x =>
      (add_sub_cancel_right _ _).symm
  · have hl : J 64 (t p ^ (-1.25 : ℝ)) (long g) p := hw.long
    exact hl.mono (by ugrow [h.ran])

lemma collar_bounds (h : Base g p) (hl : J 64 (t p ^ (-1.25 : ℝ)) (long g) p) :
    CollarBounds g p :=
  ⟨h.field.of_le (by decide),
   (h.der.of_le (by decide)).mono (by ugrow [h.ran]),
   ((h.kappa hl).of_le (by decide)).mono (by ugrow [h.ran])⟩

lemma L_scale {x : V 4} (hx : Inside x) : t x • L x = x :=
  t_sp_ext (mul_one _) (by rw [L, ← tx_smul, sp_tx, smul_n hx.t_pos.ne'])

lemma collar_der (h : Base g p) (hl : J 64 (t p ^ (-1.25 : ℝ)) (long g) p) :
    J 63 (t p ^ (-1.25 : ℝ)) (fun x => pd 0 g x *ᵥ L x) p := by
  have hi := h.good
  have hj : J 64 (t p * t p ^ (-1.25 : ℝ)) (fun x => dev g x *ᵥ id x) p :=
    ((j_t p).smul hl).congr_inside hi fun x hx => by rw [long, ← mulVec_smul, L_scale hx, id_eq]
  have hj' : J 63 (t p * t p ^ (-1.25 : ℝ))
      (fun x => pd 0 (fun z => dev g z *ᵥ id z) x - dev g x *ᵥ Pi.single 0 1) p :=
    ((hj.pd (k := 63) hi 0).mono (by ugrow [h.ran])).sub
      ((j_mv (h.field.of_le (by decide)) (J.std _)).mono (by ugrow [h.ran]))
  refine ((hi.j_t_inv.smul hj').mono (by ugrow [h.ran])).congr hi ?_
  refine (hi.ev.and ((h.field.reg hi).diff (by decide))).mono fun h =>
    (h.1.eventually.and h.2).mono ?_
  rintro x ⟨hx, hd⟩
  dsimp only
  rw [pd_matrix_mulVec hd differentiableAt_id, pd_id, add_sub_cancel_right, ← mulVec_smul,
    id_eq, ← (eq_inv_smul_iff₀ hx.t_pos.ne').mpr (L_scale hx)]
  unfold dev
  rw [pd_sub_const]

lemma pure_gauge (h : Base g p) (hw : Collar.Weak g p) :
    J 63 (t p ^ (-1.25 : ℝ))
      (fun x => Null.gaugeB (eta 4) (Null.pureDir (η x) (pd 0 g x))) p := by
  have ht : J 63 (t p ^ (-1.25 : ℝ)) (fun x => (eta 4 * pd 0 g x).trace) p := hw.trace
  have hl := collar_der h hw.long
  have hz := (J.std (2⁻¹ : ℝ)).smul_one_left ht
  refine (hl.sub (hz.smul_one_right h.good.j_η)).congr h.good ?_
  refine h.metric.mono fun hx => hx.mono fun x hx => ?_
  dsimp only
  rw [Null.gaugeB_apply, Null.gauge_pure (sliced_eta 4).isSymm (pd_symm hx.1.eventually_isSymm _),
    Null.gaugeDir, eta_L, div_eq_inv_mul, smul_eq_mul]

lemma mink_gauge (h : Base g p) (hw : Collar.Weak g p) :
    J 63 (t p ^ (-1.25 : ℝ))
      (fun x => Null.gaugeB (eta 4) (grad g x)) p := by
  have hg : J 63 (t p ^ (-1.25 : ℝ))
      (fun x => grad g x + Null.pureDir (η x) (pd 0 g x)) p :=
    .pi fun i => (j_good_field (k := 63) h.good h.field i).mono (by ugrow [h.ran])
  have hz := (J.std (eta 4)).bilinear Null.gaugeB hg
  simp only [one_mul] at hz
  refine (hz.sub (pure_gauge h hw)).congr_all fun _ => ?_
  rw [map_add, add_sub_cancel_right]

lemma collar (hp : Near atTop (t p)) (hz : Ev (|WP.α p| ≤ 1))
    (hv : Ev (WP.VacuumAt 100 g p)) (hw : Collar.Weak g p) :
    WP.Gauge g p ∧ CollarBounds g p := by
  have h := collar_base ⟨hp, hz.mono fun h => (abs_le.mp h).1⟩
    (hz.mono fun h => (abs_le.mp h).2) hv hw
  refine ⟨h.gauge (J.of_le ?_ (by decide : 61 ≤ 63)), collar_bounds h hw.long⟩
  have hdev := (h.inv_dev.of_le (by decide : 63 ≤ _)).bilinear Null.gaugeB h.der
  refine ((hdev.mono (by ugrow [h.ran])).add (mink_gauge h hw)).congr_all fun _ => ?_
  rw [Null.H_eq, dev, map_sub, _root_.sub_apply, A, sub_add_cancel]

end Gauge
end

/-! # Launch

Our middle strip has zero duration; the gate is the bottom. In middle
coordinates we work with the germ at time zero of metrics in a frame
with label-range parameter ℓ; we eventually take ℓ tied to the initial
time T in Cartesian coordinates.

`turn` gives the transition from middle to DN coordinates for the
reference. Physical past corresponds to decreasing DN height. -/

section
namespace Exterior
open Ultra.NearJet.Extensions

open _root_.Set _root_.Filter Topology Far Middle
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {m T : ℝ} {p : V 4} {x : V 3}

def clip (x : V 3) : ℝ := -Real.log (max 1 (rad x))

@[expose] public def turn (p : V 4) : V 4 := tx (1 - p 0) (sp p)

@[expose] public def gm (m : ℝ) := Coord.pullback turn (phys (Wedge.h m))

def frame (m ℓ : ℝ) : Base where
  A := clip
  lo := ℓ - 1
  last := ℓ - 1
  hi := ℓ + 3
  G := 1
  Z := id
  gm := gm m
  h := Wedge.h m

lemma frame_low (m ℓ : ℝ) : (frame m ℓ).low = ℓ := by
  unfold Base.low Base.mid
  dsimp [frame]
  ring

lemma sliced_phys {g : WP.MetricFn} (dn : DN (g p) p) (hp : 0 < p 0) : Sliced (phys g p) := by
  have hy := pow_pos (inv_pos.mpr (show 0 < y p from mul_pos (Real.exp_pos _) hp)) 2
  apply (sliced_smul_iff hy).mpr
  apply dn.good.reverse.sliced
  intro v hv hv'
  have hn := (Cone.reverse_causal _ _).mp hv
  have ht := dn.mono_dt _ hn
  have hu := dn.mono_neg_dy _ hn
  rw [neg_dotProduct, neg_nonneg] at hu
  have h := dn.temporal _ hn (neg_ne_zero.mpr hv')
  rw [sub_dotProduct] at h
  rw [single_one_dotProduct]
  by_contra! hle
  have h0 : 0 ≤ (-v) 0 := neg_nonneg.mpr hle
  have hh : 0 ≤ dy p ⬝ᵥ (-v) := by
    rw [dy_dot dn.sp_ne]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg h0 (mul_nonneg hp.le ht))
  have ht' := hh.trans_lt (sub_pos.mp h)
  rw [dy_dot dn.sp_ne] at hu
  exact (mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos h0 (mul_pos hp ht'))).not_ge hu

lemma physical {g : WP.MetricFn} {k : ℕ∞ω} (hc : ContDiffAt ℝ k g p)
    (hn : ∀ᶠ x in 𝓝 p, DN (g x) x) (hp : 0 < p 0) :
    Coord.IsMetricAt k (phys g) p ∧ Sliced (phys g p) := by
  have hs := sliced_phys hn.self_of_nhds hp
  have hy : 0 < y p := mul_pos (Real.exp_pos _) hp
  exact ⟨⟨(((contDiffAt_y hn.self_of_nhds.sp_ne).inv hy.ne').pow 2).smul hc,
      hn.mono (fun _ hd => hd.isSymm.smul _), hs.det_ne⟩, hs⟩

variable {k : ℕ}

lemma turn_cd {r : ℕ∞ω} : ContDiff ℝ r turn :=
  (contDiff_const.sub (contDiff_apply ..)).tx contDiff_sp

lemma turn_sign (p : V 4) : jacmat turn p 0 0 = -1 := by
  have e := (pd_apply (turn_cd.differentiable one_ne_zero p) (i := 0) 0).symm
  refine e.trans ?_
  change pd 0 (fun x : V 4 => 1 - x 0) p = _
  rw [pd_fun_sub (differentiableAt_const _) (differentiableAt_apply ..), pd_const, pd_proj]
  simp

lemma turn_slice (p : V 4) : SliceJac (jacmat turn p) 1 := by
  rw [← tx_sp p, ← jacmat_id (z := sp p)]
  exact sliceJac (t' := 1 - p 0) (turn_cd.differentiable one_ne_zero _)
    (.of_forall fun _ => by simp [turn])

lemma turn_det (p : V 4) : (jacmat turn p).det ≠ 0 := by
  rw [(turn_slice p).det, turn_sign, Matrix.det_one]
  simp

lemma radius_clip (hx : clip x < 0) : 1 < rad x := by
  by_contra! h
  simp [clip, max_eq_left h] at hx

lemma clip_germ (hx : 1 < rad x) : clip =ᶠ[𝓝 x] L :=
  (continuous_rad.continuousAt.eventually (le_mem_nhds hx)).mono fun _ h => by
    rw [clip, max_eq_right h]; rfl

lemma clip_iff {s : ℝ} (hs : s < 0) : clip x < s ↔ x ∈ outside s := by
  constructor
  · intro h
    have hx := radius_clip (h.trans hs)
    exact ⟨rad_pos_iff.mp (one_pos.trans hx), (clip_germ hx).eq_of_nhds ▸ h⟩
  · rintro ⟨hn, hx⟩
    have hr : 1 < rad x := by
      rw [← Real.log_pos_iff (rad_nonneg x)]
      exact neg_neg_iff_pos.mp (hx.trans hs)
    exact (clip_germ hr).eq_of_nhds.symm ▸ hx

lemma radial {s : ℝ} (hs : s < 0) (hk : 1 ≤ k) : Radial k clip s := by
  have hpos x := one_pos.trans_le (le_max_left (1 : ℝ) (rad (n := 3) x))
  refine ⟨by exact_mod_cast hk,
    ((continuous_const.max continuous_rad).log (fun x => (hpos x).ne')).neg,
    by simpa [clip], ?_, ?_, ?_⟩
  · exact tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun x => (norm_le_rad x).trans (le_max_right _ _))
        tendsto_norm_cocompact_atTop))
  · intro x hx
    have hr := radius_clip (hx.trans_lt hs)
    exact (L_cd (rad_pos_iff.mp (one_pos.trans hr))).congr_of_eventuallyEq (clip_germ hr)
  · intro x hx
    have hr := radius_clip (hx.trans_lt hs)
    have hp := one_pos.trans hr
    have hn := rad_pos_iff.mp hp
    have h : HasFDerivAt L _ x := ((differentiableAt_rad hn).hasFDerivAt.log hp.ne').neg
    rw [(clip_germ hr).fderiv_eq, h.fderiv, neg_apply, smul_apply, smul_eq_mul,
      fderiv_rad hn, dir, smul_dotProduct, smul_eq_mul, ← rad_sq]
    exact neg_neg_of_pos (by positivity)

/-- A label range sufficiently far out. -/
structure Early (m ℓ R : ℝ) : Prop where
  mass : 0 ≤ m
  neg : ℓ + 3 < 0
  room : max (Wedge.base m) R < Real.exp (-(ℓ + 3))

variable {ℓ R : ℝ}

lemma early (hm : 0 ≤ m) : ∀ᶠ ℓ in atBot, Early m ℓ R := by
  have ht := tendsto_atBot_add_const_right atBot (3 : ℝ) tendsto_id
  have he := Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp ht)
  filter_upwards [ht.eventually (eventually_lt_atBot 0),
    he.eventually (eventually_gt_atTop (max (Wedge.base m) R))] with ℓ ht' he'
  exact ⟨hm, ht', he'⟩

lemma Early.region (h : Early m ℓ R) :
    (frame m ℓ).region (frame m ℓ).hi = outside (ℓ + 3) := Set.ext fun _ => clip_iff h.neg

lemma Early.area (h : Early m ℓ R) (hx : x ∈ outside (ℓ + 3)) :
    Wedge.End m x ∧ R < rad x := by
  have hr : Real.exp (-(ℓ + 3)) < rad x := by
    rw [← Real.lt_log_iff_exp_lt (rad_pos_iff.mpr hx.1)]
    exact neg_lt.mp hx.2
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (h.room.trans hr)
  exact ⟨⟨h.mass, h₁⟩, h₂⟩

lemma turn_zone (hx : Wedge.End m (sp p)) (hp : p 0 ∈ Ioo (-0.01) 0.01) :
    Wedge.Zone m (turn p) ∧ 0 < turn p 0 := by
  have ht : 1 - p 0 ∈ Ioo (-(1/20)) (21/20) :=
    ⟨by linarith only [hp.2], by linarith only [hp.1]⟩
  exact ⟨⟨by simpa [turn], ht⟩, show 0 < 1 - p 0 from by linarith only [hp.2]⟩

section

variable [Wedge.Chart] [CurvatureAPI]

lemma vac (hx : Wedge.End m (sp p)) (hp : p 0 ∈ Ioo (-0.01) 0.01) :
    VacAt k (gm m) p := by
  obtain ⟨hz, hy⟩ := turn_zone hx hp
  have hf := hz.metricFacts
  obtain ⟨hg, hs⟩ := physical hf.smooth.cd
    (hz.eventually.mono fun _ h => h.metricFacts.dn) hy
  have he := hg.pullback turn_cd.contDiffAt (turn_det p)
  refine ⟨he.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), (turn_slice p).sliced hs (turn_det p), ?_⟩
  rw [gm, (hg.of_le (by decide)).ricci_pullback turn_cd.contDiffAt (turn_det p),
    Coord.pullback, hf.ricci hy, zero_pull]

lemma Early.ok (h : Early m ℓ R) (hk : 1 ≤ k) : (frame m ℓ).Ok 0 k := by
  refine ⟨le_rfl, one_pos, le_rfl, show ℓ - 1 < ℓ + 3 from by linarith,
    radial h.neg hk, ?_, fun hn => ((lt_irrefl _ hn).elim), ?_, ?_, ?_, ?_⟩
  · rintro p ⟨⟨hp₁, hp₂⟩, hx⟩
    have ht : p 0 ∈ Ioo (-0.01) 0.01 := by rw [hp₂.antisymm hp₁]; norm_num
    have hw := (h.area ((clip_iff h.neg).mp hx)).1
    filter_upwards [continuous_sp.continuousAt.eventually hw.eventually,
      (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds ht)]
      with _ hx' ht' using vac hx' ht'
  · rw [h.region]
    exact ⟨bijOn_id _, fun _ => contDiffAt_id, fun _ => by simp [frame, jacmat_id]⟩
  · intro z hz
    exact Or.inl (clip_germ (radius_clip (hz.trans h.neg))).eq_of_nhds
  · exact fun hx => (h.area hx).1.bottom_zone.eventually.mono fun _ hz => hz.metricFacts.dn
  · exact fun _ => ⟨turn, turn_cd.contDiffAt, turn_det _,
      (turn_sign _).trans_lt (by norm_num), .of_forall (by simp [turn, frame]), .rfl⟩

end

/-! ## Static bottom data

Compute them using `isot`, transition to isotropic coordinates near
bottom. The time-orientation sign is immaterial for static slice data. -/

def isot (m : ℝ) := (Static.Ξ m ∘ Wedge.raw m) ∘ turn

section
variable [Wedge.Chart] [Static.API]

lemma isot_zero (hx : Wedge.End m x) :
    isot m (tx 0 x) = tx 0 (Wedge.mark m x) := by
  have hf := hx.markFacts
  rw [isot, Function.comp_apply, Function.comp_apply, turn, tx_zero, sub_zero,
    sp_tx, hf.raw_bottom, hf.outer.bottomFacts.Ξ_bottom]

lemma isot_facts (hz : Wedge.Zone m (turn p)) (hp : 0 < Wedge.raw m (turn p) 0) :
    ContDiffAt ℝ ∞ (isot m) p ∧
      (jacmat (isot m) p).det ≠ 0 ∧
      |m|/2 < rad (sp (isot m p)) ∧
      Coord.pullback (isot m) (Static.iso m) p = gm m p := by
  have hr := hz.rawFacts
  have hi := hr.zone.interiorFacts hp
  have hc := hi.Ξ_smooth.cd.comp (turn p) hr.smooth.cd
  have hcr := hr.smooth.cd.differentiableAt (by decide)
  have hci := hi.Ξ_smooth.cd.differentiableAt (by decide)
  have hcd := hc.differentiableAt (by decide)
  have hct := turn_cd.differentiable one_ne_zero p
  refine ⟨hc.comp _ turn_cd.contDiffAt, ?_, ?_, ?_⟩
  · rw [isot, jacmat_comp hcd hct, jacmat_comp hci hcr, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hi.Ξ_det hr.det) (turn_det _)
  · rw [abs_of_nonneg hz.1.1]
    exact hi.Ξ_radius
  · have e : Coord.pullback (Static.Ξ m ∘ Wedge.raw m) (Static.iso m) (turn p) =
        phys (Wedge.h m) (turn p) := by
      rw [Coord.pullback_comp hci hcr, Coord.pullback, hi.pull_Ξ]
      exact hr.pull
    rw [isot, Coord.pullback_comp hcd hct, Coord.pullback, e]
    rfl

omit [Wedge.Chart] [Static.API] in
lemma flip_schwarz : (Data.schwarzschild m).flipK = Data.schwarzschild m := by
  funext z
  simp [Data.flipK, Data.h, Data.k, Data.schwarzschild]

lemma data_gm [SecondAPI] (hx : Wedge.End m x) :
    Coord.sliceData (gm m) 0 x = (Data.schwarzschild m).pullback (Wedge.mark m) x := by
  have ht : turn (tx 0 x) = tx 1 x := by simp [turn]
  have hz : Wedge.Zone m (turn (tx 0 x)) := ht.symm ▸ hx.bottom_zone
  have hp : 0 < Wedge.raw m (turn (tx 0 x)) 0 := by
    rw [ht, hx.markFacts.raw_bottom, Static.bottom, tx_zero]
    exact lt_trans (by norm_num) hx.markFacts.outer.outerFacts.F_lower
  obtain ⟨hc, hd, hr, -⟩ := isot_facts hz hp
  have eg : Coord.pullback (isot m) (Static.iso m) =ᶠ[𝓝 (tx 0 x)] gm m := by
    have t : ContinuousAt turn (tx 0 x) := turn_cd (r := ∞) |>.continuous.continuousAt
    filter_upwards [t.eventually hz.eventually,
      (((continuous_apply 0).continuousAt.comp (hz.rawFacts.smooth.cd.continuousAt.comp t)).eventually
        (lt_mem_nhds hp))] with p hz hp using (isot_facts hz hp).2.2.2
  rw [isot_zero hx] at hr
  have hi := Static.API.isoFacts hr
  have eq := hi.sliceData
  rw [tx_zero, sp_tx] at eq
  have he : isot m ∘ tx 0 =ᶠ[𝓝 x] tx 0 ∘ Wedge.mark m :=
    hx.eventually.mono fun _ => isot_zero
  have hn := hd
  rw [(sliceJac (hc.differentiableAt (by decide)) he).det] at hn
  have hg := hi.metric.of_le (show (1 : ℕ∞ω) ≤ ∞ from by decide)
  rw [← Coord.sliceData_congr eg]
  rcases (left_ne_zero_of_mul hn).lt_or_gt with h | h
  · rw [Coord.sliceData_pullback_neg hg hi.sliced (hc.of_le (by decide)) he hd h]
    apply Data.pullback_congr
    simpa only [flip_schwarz] using Data.flipK_congr eq
  · rw [Coord.sliceData_pullback' hg hi.sliced (hc.of_le (by decide)) he hd h]
    exact Data.pullback_congr eq

lemma Early.bottom [SecondAPI] (h : Early m ℓ R) {d : Data} (hd : d.StaticEnd m R)
    (hx : x ∈ outside (ℓ + 3)) :
    d.flipK.pullback (Wedge.mark m) x = Coord.sliceData (gm m) 0 x := by
  obtain ⟨ha, hb⟩ := h.area hx
  rw [data_gm ha]
  apply Data.pullback_congr
  simpa only [flip_schwarz] using Data.flipK_congr (hd _ (hb.trans ha.markFacts.lower).le)

end

/-! ## At infinity -/

section

variable [Wedge.Chart] {c : ℝ}

lemma dil_phys (hc : 0 < c) (hp : Wedge.Zone m p) :
    Coord.pullback (Static.dil c) (phys (Wedge.h (c*m))) p =
      c ^ 2 • phys (Wedge.h m) p := by
  have hz := (Wedge.zone_dil hc).mpr hp
  have hy : (y (Static.dil c p))⁻¹ = c * (y p)⁻¹ := by
    rw [Wedge.y_eq hp.sp_ne, Wedge.y_eq hz.sp_ne, inv_div, inv_div, Wedge.D, Wedge.D,
      Static.sp_dil, Static.dil_zero, rad_smul, abs_of_pos hc, mul_div_assoc]
  rw [Coord.pullback, phys, phys, hy, smul_pull, mul_pow, smul_smul,
    ← hp.metricFacts.pull_dil hc]
  rfl

lemma dil_gm (hc : 0 < c) (hp : Wedge.Zone (m/c) (turn p)) :
    gm (m/c) p = (c ^ 2)⁻¹ • Coord.pullback (Static.dil c) (gm m) p := by
  have he : turn ∘ Static.dil c = Static.dil c ∘ turn := by funext x; simp [turn, Static.dil]
  have hd : ContDiff ℝ 1 (Static.dil c) :=
    (contDiff_apply ..).tx ((contDiff_const (c := c)).smul contDiff_sp)
  have h := dil_phys hc hp
  rw [mul_div_cancel₀ _ hc.ne'] at h
  rw [gm, gm, ← Coord.pullback_comp (turn_cd.differentiable one_ne_zero _)
      (hd.differentiable one_ne_zero _), he, Coord.pullback_comp
      (hd.differentiable one_ne_zero _) (turn_cd.differentiable one_ne_zero _),
      Coord.pullback, Coord.pullback, h, smul_pull,
      inv_smul_smul₀ (pow_ne_zero _ hc.ne')]

lemma gm_limit (hp : Wedge.Zone 0 (turn p)) (hy : 0 < turn p 0) :
    TendsCAt ∞ (𝓝 0) gm (gm 0) p := by
  have hpos : 0 < y (turn p) := mul_pos (Real.exp_pos _) hy
  have hg : TendsCAt ∞ (𝓝 0) (fun m => phys (Wedge.h m)) (phys (Wedge.h 0)) (turn p) :=
    (((contDiffAt_y hp.sp_ne).inv hpos.ne').pow 2).tendsCAt.smul hp.metricFacts.smooth.tends
  have ht := turn_cd (r := ∞) |>.contDiffAt (x := p)
  exact ((ht.tendsCAt.andThen hg).prodMk (ht.jacmat (by simp)).tendsCAt).post
    (contDiffAt_fst.pull contDiffAt_snd)

end

lemma flat_end (hx : x ≠ 0) : Wedge.End 0 x :=
  ⟨le_rfl, by simpa [Wedge.base] using rad_pos_iff.mpr hx⟩

lemma scaled_end {ι : Type} {l : Filter ι} {c : ι → ℝ} {z : ι → V 3}
    (hm : 0 ≤ m) (hc : Tendsto c l atTop) (hz : Tendsto z l (𝓝 x)) (hx : x ≠ 0) :
    ∀ᶠ i in l, Wedge.End (m/c i) (z i) := by
  have hb : Tendsto (fun i => Wedge.base (m/c i)) l (𝓝 (Wedge.base 0)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hc)
  filter_upwards [hc.eventually (eventually_ge_atTop 0),
      hb.eventually_lt (continuous_rad.continuousAt.tendsto.comp hz) (flat_end hx).2]
      with _ hi hi'
  exact ⟨div_nonneg hm hi, hi'⟩

lemma scaled_limit [Wedge.Chart] (hm : 0 ≤ m) (ht : p 0 ∈ Ioo (-0.01) 0.01) (hx : sp p ≠ 0) :
    TendsCAt ∞ atTop (fun c : ℝ => (c ^ 2)⁻¹ • Coord.pullback (Static.dil c) (gm m)) (gm 0) p := by
  have hz := turn_zone (flat_end hx) ht
  refine ((gm_limit hz.1 hz.2).reindex (a := fun c => m/c)
    (tendsto_const_nhds.div_atTop tendsto_id)).congr ?_ .rfl
  have hv : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0),
      scaled_end hm tendsto_fst (continuous_sp.continuousAt.tendsto.comp hv) hx,
      ((continuous_apply 0).continuousAt.tendsto.comp hv).eventually (isOpen_Ioo.mem_nhds ht)]
      with _ hc he ht'
  exact dil_gm hc (turn_zone he ht').1

/-! ## The Wide tail after relabeling -/

@[expose] public def marked (m : ℝ) (d : Data) : Data := d.flipK.pullback (Wedge.mark m)

lemma zero_marked (m : ℝ) : marked m 0 = 0 := by
  funext x
  simp [marked, Data.pullback, Data.flipK, Data.h, Data.k, Coord.pullback, zero_pull]

lemma sub_marked (m : ℝ) (d e : Data) :
    marked m (d - e) = marked m d - marked m e := by
  funext x
  apply Prod.ext <;>
    simp [marked, Data.pullback, Data.flipK, Data.h, Data.k, Coord.pullback, sub_pull, neg_pull]
  abel

lemma marked_zoom {c : ℝ} (hc : 0 < c) (d : Data) :
    marked (m/c) (√c • d.zoom c) = √c • (marked m d).zoom c := by
  have he : (fun x => Wedge.mark m (c • x)) = c • Wedge.mark (m/c) := by
    funext x
    rw [Pi.smul_apply]
    simpa only [mul_div_cancel₀ _ hc.ne'] using Wedge.mark_smul (m := m/c) (ζ := x) hc
  funext x
  have hj : jacmat (Wedge.mark m) (c • x) = jacmat (Wedge.mark (m/c)) x := by
    have hf : fderiv ℝ (Wedge.mark m) (c • x) = fderiv ℝ (Wedge.mark (m/c)) x := by
      rw [← smul_right_inj hc.ne', ← fderiv_comp_smul, he, fderiv_const_smul_field]
      rfl
    unfold jacmat pd
    rw [hf]
  have hx : Wedge.mark m (c • x) = c • Wedge.mark (m/c) x := congrFun he x
  apply Prod.ext <;>
    simp [marked, Data.pullback, Data.flipK, Data.h, Data.k, Data.zoom, Coord.pullback,
      hx, hj, smul_pull, neg_pull]

lemma outside_scale {ι : Type} {l : Filter ι} {c : ι → ℝ} {z : ι → V 3}
    (s : ℝ) (hc : Tendsto c l atTop) (hz : Tendsto z l (𝓝 x)) (hx : x ≠ 0) :
    ∀ᶠ i in l, c i • z i ∈ outside s := by
  have hr : Tendsto (fun i => rad (c i • z i)) l atTop := by
    simp only [rad_smul]
    exact (tendsto_abs_atTop_atTop.comp hc).atTop_mul_pos (rad_pos_iff.mpr hx)
      (continuous_rad.continuousAt.tendsto.comp hz)
  exact (hr.eventually (eventually_gt_atTop (Real.exp (-s)))).mono fun _ h =>
    let hp := (Real.exp_pos _).trans h
    ⟨rad_pos_iff.mp hp, neg_lt.mp ((Real.lt_log_iff_exp_lt hp).mpr h)⟩

/-- Data assumptions for past perturbation. Field tail is exactly the
scaled decay used from Wide. -/
structure Sequence (m R : ℝ) (d : Data) (e : ℕ → Data) : Prop where
  farEnd : d.StaticEnd m R
  smooth (n : ℕ) : (e n).SmoothVac
  tends (k : ℕ) (x : V 3) : TendsCAt k atTop e d x
  tail (k : ℕ) (x : V 3) : x ≠ 0 → TendsCAt k (atTop ×ˢ atTop)
    (fun i : ℕ × ℝ => √(i.2) • (e i.1 - d).zoom i.2) 0 x

variable {d : Data} {e : ℕ → Data}

lemma Early.tails [Wedge.Chart] [Static.API] [SecondAPI] (h : Early m ℓ R)
    (he : Sequence m R d e) (k : ℕ) (hx : x ≠ 0) :
    TendsCAt k (atTop ×ˢ atTop)
      (fun i : ℕ × ℝ => √(i.2) •
        (marked m (e i.1) - Coord.sliceData (gm m) 0).zoom i.2) 0 x := by
  let l : Filter (ℕ × ℝ) := atTop ×ˢ atTop
  have hm : Tendsto (fun i => m/i.2) l (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_snd
  have hf := (flat_end hx).markFacts
  have ht : TendsCAt k l
      (fun i => marked (m/i.2) (√(i.2) • (e i.1 - d).zoom i.2)) (marked 0 0) x := by
    have hmark : TendsCAt (↑k+1) l (fun i => Wedge.mark (m/i.2)) (Wedge.mark 0) x :=
      (hf.smooth.tends.reindex hm).of_le (by exact_mod_cast (le_top : (k : ℕ∞) + 1 ≤ ⊤))
    exact (he.tail k _ hf.outer.ne_zero).data_flipK.data_pullback hmark
  rw [zero_marked] at ht
  refine ht.congr ?_ .rfl
  have hi : Tendsto (fun j => j.1.2) (l ×ˢ 𝓝 x) atTop := tendsto_snd.comp tendsto_fst
  filter_upwards [hi.eventually (eventually_gt_atTop 0),
      outside_scale (ℓ + 3) hi tendsto_snd hx] with j hj hz
  rw [marked_zoom hj, sub_marked]
  have hz' : marked m d (j.1.2 • j.2) = _ := h.bottom he.farEnd hz
  simp [Pi.smul_apply, Data.zoom, Data.h, Data.k, hz']

/-! ## Applying the middle and far theory -/

lemma vacuum_data [CurvatureAPI] {f : V 3 → V 3} (hd : d.SmoothVac)
    (hf : ContDiffAt ℝ 3 f x) (hdet : (jacmat f x).det ≠ 0) :
    (d.flipK.pullback f).VacAt x := by
  have h := hd.flipK
  exact (h.vac _).pullback (h.cd.contDiffAt.of_le (by decide))
    (.of_forall fun y => (h.vac y).toValidAt) hf hdet

namespace Early

lemma accepts [Wedge.RefAPI] [FarAPI] (h : Early m ℓ R) (hk : 100 ≤ k) :
    ∃ j, (frame m ℓ).Accepts j k := by
  obtain ⟨j, hj⟩ := FarAPI.large hk one_pos le_rfl (by norm_num)
    (fun k => Wedge.RefAPI.ref k h.mass (max_lt_iff.mp h.room).1)
  exact ⟨j, _, le_rfl, hj⟩

variable [Wedge.Chart] [CurvatureAPI]

lemma behavior (h : Early m ℓ R) (hk : 1 ≤ k) :
    (frame m ℓ).End 0 k (gm 0) := by
  refine ⟨⟨0, fun _ _ => rfl⟩, ⟨0.01, by norm_num, ?_⟩, 0.01, by norm_num, ?_, ?_⟩
  · rintro p ⟨ht, hx⟩
    have he := h.area ((clip_iff h.neg).mp (hx.trans (h.ok hk).high_hi))
    exact vac he.1 (by simpa using ht)
  · exact fun p hp => (scaled_limit h.mass (by simpa using hp.1) hp.2).of_le
      (WithTop.coe_le_coe.mpr le_top)
  · exact fun p hp => (vac (k := k) (flat_end hp.2) (by simpa using hp.1)).sliced

variable [SecondAPI]

lemma starts [Static.API] (h : Early m ℓ R) (he : Sequence m R d e) (k : ℕ) :
    Starts (frame m ℓ) k (marked m ∘ e) := by
  constructor <;> rw [h.region]
  · exact .of_forall fun n x hx =>
      have hf := (h.area hx).1.markFacts
      vacuum_data (he.smooth n) (hf.smooth.cd.of_le (by decide)) hf.det
  · intro x hx
    have hc : ContDiffAt ℝ (↑k+1) (Wedge.mark m) x :=
      (h.area hx).1.markFacts.smooth.cd.of_le
        (by exact_mod_cast (le_top : (k : ℕ∞) + 1 ≤ ⊤))
    exact ((he.tends k _).data_flipK.data_pullback hc.tendsCAt).congr
      (.of_forall fun _ => rfl)
      ((outside_open _).eventually_mem hx |>.mono fun _ => h.bottom he.farEnd)

open Collar (last)

lemma matches_bottom (h : Early m ℓ R) (hℓ : last m T = ℓ) {gmid g : Met}
    {b : OpenPartialHomeomorph (V 4) (V 4)} {ε C : ℝ}
    (hj : Joins (frame m ℓ) 0 180 ℓ gmid id b (phys g))
    (hd : EqOn (Coord.sliceData gmid 0) (marked m d) ((frame m ℓ).region (frame m ℓ).mid))
    (hg : FarOutput 180 false (Wedge.h m) g g 1 ℓ ε C) :
    Bottom m T g d.flipK := by
  intro x hx ht
  rw [hℓ] at ht
  have hv := hg.vac _ (by simpa using hx) ⟨one_pos, le_rfl⟩ ht
  obtain ⟨hv', hs⟩ := physical hv.cd hv.dn one_pos
  have hL : L x < ℓ := by simpa [t, L] using ht
  have hm : clip x < (frame m ℓ).mid := by
    have hl : clip x < ℓ := (clip_iff (by linarith only [h.neg])).mpr ⟨hx, hL⟩
    exact hl.trans (by simpa only [frame_low] using (h.ok le_rfl).low_mid)
  have hb : BridgeAt 180 0 1 id gmid (phys g) b x := (hj x hm hL).2
  refine ⟨hs, Eq.trans ?_ (hd hm)⟩
  rw [Coord.sliceData_congr hb.metric, Coord.sliceData_pullback_neg (ψ := id)
    (hv'.of_le (by decide)) hs (hb.cd.of_le (by decide)) hb.gate hb.jac hb.sign, Data.pullback_id]

end Early

open Ultra
open Wedge (Chart RefAPI)
open Collar (A last Adjusted CollarAPI)
open Ultra.UIdx (index)

lemma via_index : Tendsto (@index) uf atTop := tendsto_atTop.mpr ev_index

lemma through [Chart] [CurvatureAPI] [SecondAPI] [Static.API] [RefAPI] [FarAPI]
    [Middle.WideAPI] (h : Early m (last m T) R) (he : Sequence m R d e) :
    ∃ (C : ℝ) (ε : Hy ℝ) (g : Hy Met), Near (𝓝 0) ε ∧
      Ev ((∃ g₀, FarOutput 180 false (Wedge.h m) g₀ g 1 (last m T) ε C) ∧
        Bottom m T g (e index).flipK) := by
  obtain ⟨j, hj⟩ := h.accepts (by decide : 100 ≤ 180)
  have hk : 1 ≤ j + 180 + 500 := by omega
  obtain ⟨gmid, g, b, -, hd, hr, hb⟩ :=
    Middle.WideAPI.solve (by decide) (h.ok hk) (h.behavior hk) hj (h.starts he _)
      (fun _ => h.tails he _)
  obtain ⟨C, -, ε, hε, hfar⟩ := hr
  rw [frame_low] at hfar hb
  refine ⟨C, ε index, g index, hε.comp via_index, ?_⟩
  filter_upwards [via_index.eventually hfar, via_index.eventually hd, via_index.eventually hb]
    with _ hf hd hb
  exact ⟨⟨_, hf.2⟩, h.matches_bottom rfl hb hd hf.2⟩

/-- Completed launch in Cartesian exterior, including adjusted collar. -/
structure Made (m T : ℝ) (e : ℕ → Data) (g : Hy Met) (pm : Hy (V 4 → V 4))
    (ε : Hy ℝ) (C : ℝ) : Prop where
  room : Room m T
  small : Near (𝓝 0) ε
  ready : Ev (Ready m T ε C g pm)
  bottom : Ev (Bottom m T g (e index).flipK)
  adj : Adjusted m T g pm

lemma launch [Chart] [CurvatureAPI] [SecondAPI] [Static.API] [RefAPI] [FarAPI]
    [Middle.WideAPI] [CollarAPI] (hm : 0 ≤ m) (he : Sequence m R d e) :
    ∀ᶠ T in atTop, ∃ g pm ε C, Made m T e g pm ε C := by
  have ht : Tendsto (fun T => A T + 4) atTop atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)
  have hl : Tendsto (last m) atTop atBot := (Chart.tA_tendsto hm).comp ht
  filter_upwards [eventually_ge_atTop 20, ht.eventually (eventually_lt_atBot (Wedge.cut m)),
    hl.eventually (early (R := R) hm)] with T hT hcut h
  have hr : Room m T := ⟨hm, hT, hcut⟩
  obtain ⟨C, ε, g, hε, hf⟩ := through h he
  have hi : Collar.Input m T g := ⟨hm, hT, hcut, C, ε, hε, hf.mono fun h => h.1⟩
  obtain ⟨pm, ha⟩ := CollarAPI.adjust hi
  exact ⟨g, pm, ε, C, hr, hε, (hf.and ha.ok).mono (fun h => ⟨hr, h.1.1, h.2⟩), hf.mono And.right, ha⟩

/-! # Completion of the exterior argument

After launch we check derivative control at Scri (`edge`), compact-local
jet convergence of the exterior (`near_ext`), sequence assumptions from
the Wide norm hypotheses (`sequence`). With the reference, we can now
get an input for WP, then a half-space solution, then past completeness
(`success`). -/

lemma edge {G T C : ℝ} {g : Met} (h : SkyEst 180 g G T C) : Edge T g := by
  intro z hz
  obtain ⟨D, _, hb⟩ := (SkyEst.half (k := 179) h (by decide) hz).bound
  let F (x : V 4) := √(Real.exp (t x)) * (D * (√(x 0) + 1))
  have hf : ContinuousAt F z :=
    (contDiffAt_t (k := 1) hz.1).continuousAt.rexp.sqrt.mul
      (continuousAt_const.mul ((continuous_apply _).continuousAt.sqrt.add continuousAt_const))
  refine ⟨max (F z + 1) D, ?_⟩
  filter_upwards [hb, hf.eventually (ge_mem_nhds (lt_add_one (F z)))] with x hb hf
  intro hx
  have he : hExt g =ᶠ[𝓝 x] g := ((continuous_apply _).continuousAt.eventually
    (lt_mem_nhds hx)).mono fun _ => hExt_pos
  have hv := (hb hx.ne').2
  rw [he.fderiv_eq] at hv
  constructor
  · apply le_max_of_le_left
    refine (mul_le_mul_of_nonneg_left (hv (Pi.single 0 1)) (Real.sqrt_nonneg _)).trans ?_
    simp only [Sky.cost, Pi.norm_single, norm_one, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, abs_one, Sky.scale, ↓reduceIte, abs_of_pos hx]
    rw [y, Real.sqrt_mul (Real.exp_pos _).le, mul_assoc, mul_left_comm (√(x 0)), mul_add,
      mul_one, mul_one_div_cancel (by positivity)]
    exact hf
  · intro i
    apply le_max_of_le_right
    simpa [pd, Sky.cost, Pi.norm_single] using hv (Pi.single i.succ 1)

variable {g : Hy Met} {pm : Hy (V 4 → V 4)} {ε : Hy ℝ} {C : ℝ}
variable {q : Hy (V 4)}

lemma near_raw [Chart] (h : Made m T e g pm ε C)
    (hp : Near (𝓝 p) q) (hz : Wedge.Zone m p) (ht : 0 < p 0)
    (hq : Ev (q 0 ∈ Ioc 0 1 ∧ t q < last m T)) :
    NearJet 180 g (Wedge.h m) q p := by
  obtain ⟨D, -, hd⟩ := FarOutput.local_close 180 false hz.sp_ne ht
  have hc : ContDiffAt ℝ (180 : ℕ) (Wedge.h m) p :=
    hz.metricFacts.smooth.cd.of_le (by decide)
  refine .of_jnorm_sub hp ?_ hc ?_
  · filter_upwards [h.ready, hq, hp.eventually hz.eventually] with _ hr hq hz
    obtain ⟨_, hf⟩ := hr.far
    exact (hf.vac q hz.sp_ne hq.1 hq.2).cd.of_le (by decide)
  · have hub : Near (𝓝 0) (D * ε) := by simpa [Near] using h.small.tendsto.const_mul D
    refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_ hub.tendsto
    filter_upwards [h.ready, hq, hp.eventually hd,
      hp.eventually (hc.eventually (by decide))] with _ hr hq hd hc
    obtain ⟨_, hf⟩ := hr.far
    exact hd hf hq.1 hq.2 hc

lemma near_jac {f : V 4 → V 4} (hf : NearJet 110 pm f q p) :
    NearJet 100 (jacmat pm) (jacmat f) q p := by
  have e (u : V 4 → V 4) : jacmat u = fun y => (matCL 4 4).symm (fderiv ℝ u y) :=
    funext fun y => by rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]
  simp only [e]
  exact (hf.fderiv_right (by decide)).post (ContinuousLinearEquiv.contDiff _).contDiffAt

lemma near_ext [Chart] (h : Made m T e g pm ε C)
    (hp : Near (𝓝 p) q) (h₀ : Collar.Exterior T p) (hq : Ev (Collar.Exterior T q)) :
    NearJet 100 (ext g pm) (Wedge.exterior m T) q p := by
  have hf := (h.room.wedge h₀).invFacts
  have hv : NearJet 110 pm (Wedge.inv m T) q p := (h.adj.tends p h₀).nearJet hp
  have hr := near_raw h hv.near hf.zone hf.pos ((h.ready.and hq).mono fun hh =>
    ⟨(hh.1.ok _ hh.2).height, (hh.1.ok _ hh.2).label⟩)
  have hp' : 0 < y (Wedge.inv m T p) := mul_pos (Real.exp_pos _) hf.pos
  have hu : NearJet 100 (phys g) (phys (Wedge.h m)) (pm q) (Wedge.inv m T p) :=
    ((((contDiffAt_y hf.zone.sp_ne).inv hp'.ne').pow 2).nearJet hv.near).smul
      (hr.of_le (by decide))
  exact (((hv.of_le (by decide)).andThen hu).prodMk (near_jac hv)).post
    (contDiffAt_fst.pull contDiffAt_snd)

lemma sequence (hd : d.SmoothVac) (hstatic : d.StaticEnd m R) (he : ∀ n, (e n).SmoothVac)
    (ht : ∀ k, Tendsto (fun n => wideSq k (e n - d)) atTop (𝓝 0)) :
    Sequence m R d e := by
  let := makeWideAPI
  have hk (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hc (k : ℕ) : ∀ᶠ n in atTop, ContDiff ℝ k (e n - d) :=
    .of_forall fun n => ((he n).cd.sub hd.cd).of_le (hk k)
  refine ⟨hstatic, he, fun k => SmoothBranching.WideAPI.tends
    (fun _ => (hd.cd.of_le (hk k)).contDiffAt.tendsCAt) (hc _) (ht _), fun k x hx => ?_⟩
  have h := Data.tendsCOn_zoom k 1 _ le_rfl (hc (k+4)) (ht _) x hx
  simp only [pow_one] at h
  exact h

section
variable [Chart] [FrameAPI] [CurvatureAPI] [ConformalAPI] [SecondAPI] [SurfaceAPI]
variable [Lor.PathTheory] [Lor.LimitAPI] [Lor.GeoAPI] [WP.API]

lemma success (he : ∀ n, (e n).SmoothVac) (het : ∀ x, TendsCAt 100 atTop e d x)
    (h : Made m T e g pm ε C)
    {g₀ : Met} (hr : WP.Ref T g₀) {σ f : V 3 → V 3}
    (hσ : ContDiff ℝ 101 σ) (hf : ContDiff ℝ 101 f)
    (h₁ : Function.LeftInverse σ f) (h₂ : Function.LeftInverse f σ)
    (hd : Coord.sliceData g₀ T = d.flipK.pullback σ)
    (hl : ∀ x, WP.α (tx T x) ≤ 1 → σ =ᶠ[𝓝 x] Wedge.label m)
    (hm : ∀ p, Collar.Exterior T p → g₀ =ᶠ[𝓝 p] Wedge.exterior m T) :
    ∃ n, Complete (e n) := by
  have hj (x : V 3) : (jacmat σ x).det ≠ 0 := by
    have hj := congrArg Matrix.det (jacmat_comp (hf.differentiable (by decide) _)
      (hσ.differentiable (by decide) x))
    rw [h₂.id, jacmat_id, Matrix.det_one, Matrix.det_mul] at hj
    exact right_ne_zero_of_mul (hj.symm.trans_ne one_ne_zero)
  have hs : ContDiff ℝ (100+1) σ := hσ.of_le (by decide)

  have ho : Ev (WP.Ext T ((e index).flipK.pullback σ) (ext g pm)) :=
    (h.ready.and h.bottom).mono fun h' => h'.1.exterior h'.2 hl
  have hi : WP.Input T g₀ ((e index).flipK.pullback σ) (ext g pm) := by
    refine ⟨h.room.time, hr, .of_forall ?_, ?_, ho, ?_, ?_⟩
    · intro i
      refine ⟨contDiff_iff_contDiffAt.mpr fun x => Data.contDiffAt_pullback
        ((he _).flipK.cd.contDiffAt.of_le (by decide)) hs.contDiffAt, ?_⟩
      exact fun x => vacuum_data (he _) (hσ.contDiffAt.of_le (by decide)) (hj x)
    · rw [hd]
      exact fun x => ((het _).data_flipK.reindex via_index).data_pullback
        hs.contDiffAt.tendsCAt
    · intro q p hp hq
      have hc : IsClosed {z : V 4 | Collar.Exterior T z} :=
        (isClosed_le continuous_const (continuous_apply _)).inter
          (isClosed_le Half.continuous_α continuous_const)
      have h₀ := hc.mem_of_tendsto hp.tendsto hq
      exact ((near_ext h hp h₀ hq).congr (.of_forall .rfl) (hm p h₀).symm).jnorm_sub
    · intro p ht ha
      refine Gauge.collar ht ha ?_ (h.adj.weak ht ha)
      filter_upwards [ho, ht.eventually (eventually_ge_atTop T), ha] with _ ho ht ha
      exact ho.vacuum p ht (abs_le.mp ha).2

  obtain ⟨G, hsol⟩ := WP.API.solve hi
  have hw : Ev (Complete (e index)) := by
    refine Half.complete (hf.of_le (by decide)) (hσ.of_le (by decide)) h₁ h₂ hsol ?_
    filter_upwards [h.ready, hsol.globalSol] with _ hr hs
    obtain ⟨_, hf⟩ := hr.far
    exact hr.outer (edge hf.sky) hs
  obtain ⟨i, hi⟩ := hw.exists
  exact ⟨_, hi⟩

public theorem provider [Static.API] [RefAPI] [FarAPI] [Middle.WideAPI] [CollarAPI] :
    ExteriorAPI where
  stable {_ _ _} _ hm hd hs href he ht := by
    have he := sequence hd hs he ht
    obtain ⟨_, ⟨_, _, _, _, hx⟩, _, _, hr⟩ := ((launch hm he).and href).exists
    refine success he.smooth (he.tends 100) hx ?_
      (hr.cd.of_le (by decide)) (hr.cd_inv.of_le (by decide))
      (Function.rightInverse_invFun hr.bij.2) (Function.leftInverse_invFun hr.bij.1)
      hr.data hr.label (fun p h => hr.exterior p h.1 h.2)
    refine Gauge.reference ?_ fun p ht ha => (hr.decay ht ha).of_le (by decide)
    intro p hp
    have hv := hr.vacuum p hp
    exact ⟨hv.cd.of_le (by decide), hv.sliced, hv.ricci⟩
end

end Exterior
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.Exterior.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past
