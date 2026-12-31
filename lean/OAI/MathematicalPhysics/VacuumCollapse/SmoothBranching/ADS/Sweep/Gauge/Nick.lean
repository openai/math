module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The wall gauge

Null cylinder geometry (`GemAPI`), smooth retraction onto
pointwise admissible gauge (`RetractorAPI`).
Also:

* The shadow, its compatibility identities, gauge synchronization
  and the tangential tracking criterion (`ShadowCalc`).
* The induced wall metric identity and orientation from differentiating
  the tracked null ray (`Image`, `WallPointCalc`).
* Wall tractor bases (`Usable`); computing `bridgeNick`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan _root_.Filter _root_.Matrix
open CEFE hiding adj skew
open _root_.Set hiding pair_comm
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Cylinder algebra

Write the embedding in terms of a copy of (3,2)-space. -/

def prism (s t : ℝ) (x : V 3) : V 6 := tx s (tx (-s/2) (tx t x))

lemma pair_prism (s t : ℝ) (x : V 3) (u v : ℝ) (y : V 3) :
    pair (prism s t x) (prism u v y) = -s*u - t*v + x ⬝ᵥ y := by
  rw [prism, prism, pair_slots, middle_tx, middle_tx, bil_eta_tx]
  change s * (-u/2) + -s/2 * u + _ = _
  ring

lemma gem_prism (z : V 4) : gem z = prism (Real.cos (z 0)) (Real.sin (z 0)) (sp z) := rfl
lemma dual_prism (z : V 4) :
    gemDual z = (2 : ℝ)⁻¹ • prism (-Real.cos (z 0)) (-Real.sin (z 0)) (sp z) := by
  rw [prism, neg_neg]; rfl

lemma unit_sp {z : V 4} (h : z ∈ range cylMap) : sp z ⬝ᵥ sp z = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [cylMap, sp_tx]; exact q.2.property

lemma cd_gem' (k : ℕ∞ω) : ContDiff ℝ k gem := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hz : ContDiffAt ℝ k id z := contDiffAt_id
  have ht := contDiffAt_pi.mp hz 0
  exact ht.cos.tx ((ht.cos.neg.div_const 2).tx (ht.sin.tx hz.sp))

lemma fderiv_gem (z v : V 4) :
    fderiv ℝ gem z v =
      prism (-Real.sin (z 0) * v 0) (Real.cos (z 0) * v 0) (sp v) := by
  funext i
  have hz := (cd_gem' 1).differentiable one_ne_zero z
  refine (congrArg (· v) (fderiv_apply hz i).symm).trans ?_
  have ht := hasFDerivAt_apply (𝕜 := ℝ) 0 z
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ ?_)) i
  · exact congrArg (· v) ht.cos.fderiv
  · change fderiv ℝ (fun x : V 4 => -Real.cos (x 0)/2) z v = -(-Real.sin (z 0)*v 0)/2
    simp_rw [div_eq_inv_mul]
    exact congrArg (· v) (ht.cos.neg.const_mul (2:ℝ)⁻¹).fderiv
  · exact congrArg (· v) ht.sin.fderiv
  · exact fun j => congrArg (· v) (hasFDerivAt_apply (𝕜 := ℝ) j.succ z).fderiv

lemma time_prism (z : V 4) :
    gemTime z = prism (-Real.sin (z 0)) (Real.cos (z 0)) 0 := by
  have hs : sp (Pi.single 0 1 : V 4) = 0 :=
    funext fun i => Pi.single_eq_of_ne i.succ_ne_zero 1
  rw [gemTime, pd, fderiv_gem, Pi.single_eq_same, mul_one, mul_one, hs]

public lemma makeGemAPI : GemAPI where
  cd_gem := cd_gem'
  cd_gemDual k := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hz : ContDiffAt ℝ k id z := contDiffAt_id
    have ht := contDiffAt_pi.mp hz 0
    exact (ht.cos.neg.tx ((ht.cos.div_const 2).tx (ht.sin.neg.tx hz.sp))).const_smul (2:ℝ)⁻¹
  cd_gemTime k := contDiff_iff_contDiffAt.mpr fun _ => (cd_gem' _).contDiffAt.pd 0 le_rfl
  null_gem {z} hz := by
    rw [gem_prism, pair_prism, unit_sp hz]
    linear_combination -Real.sin_sq_add_cos_sq (z 0)
  null_gemDual {z} hz := by
    rw [dual_prism, pair_smul_left, pair_smul_right, pair_prism, unit_sp hz]
    linear_combination -Real.sin_sq_add_cos_sq (z 0) / 4
  pair_gem_gemDual {z} hz := by
    rw [dual_prism, pair_smul_right, gem_prism, pair_prism, unit_sp hz]
    linear_combination Real.sin_sq_add_cos_sq (z 0) / 2
  unit_pole := by
    rw [pair_slots, pole, middle_tx, bil_zero_right]
    change 1*(1/2) + (1/2)*1 + 0 = (1:ℝ)
    norm_num
  pair_gem_pole z := by
    rw [pair_slots, pole, middle_tx, bil_zero_right]
    change Real.cos (z 0) * (1/2) + (-Real.cos (z 0) / 2) * 1 + 0 = 0
    ring
  unit_gemTime z := by
    rw [time_prism, pair_prism, dotProduct_zero]
    linear_combination -Real.sin_sq_add_cos_sq (z 0)
  pair_gem_gemTime z := by
    rw [time_prism, gem_prism, pair_prism, dotProduct_zero]
    ring
  metric_gem z v w := by
    rw [fderiv_gem, fderiv_gem, pair_prism, bil_eta]
    linear_combination -v 0 * w 0 * Real.sin_sq_add_cos_sq (z 0)
  time_gem z v := by
    rw [fderiv_gem, time_prism, pair_prism, dotProduct_zero]
    linear_combination -v 0 * Real.sin_sq_add_cos_sq (z 0)

/-! ## Completing a tractor basis -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {x : E}

/-- Like Cartan.dual but with an auxiliary y, assumed paired to 1;
see also Cartan.IsFrame.basis. -/
public lemma basis_companion {ξ y : V 6} {f : Frame} (hf : IsFrame ξ f)
    (hy : pair ξ y = 1) : IsBasis ξ f (companion ξ f y) := by
  let p := y - evalOne f (horizontal f y)
  have hp : pair ξ p = 1 := by
    unfold p
    rw [pair_sub_right, hf.eval, sub_zero, hy]
  change IsBasis ξ f (p - (pair p p / 2) • ξ)
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [pair_sub_right, hp, pair_smul_right, hf.null, mul_zero, sub_zero]
  · clear_value p
    rw [pair_sub_left, pair_smul_left, pair_sub_right, pair_sub_right,
        pair_smul_right, pair_smul_right, pair_comm p ξ, hp, hf.null]
    ring
  · intro i
    rw [pair_sub_left, pair_smul_left, hf.orth, mul_zero, sub_zero, pair_comm]
    unfold p
    rw [pair_sub_right, pair_evalOne_horizontal hf.det, sub_self]

public lemma cd_companion {ξ y : E → V 6} {f : E → Frame}
    (hξ : ContDiffAt ℝ k ξ x) (hf : ContDiffAt ℝ k f x) (hy : ContDiffAt ℝ k y x)
    (hd : (gram (f x)).det ≠ 0) :
    ContDiffAt ℝ k (fun z => companion (ξ z) (f z) (y z)) x :=
  let hp := hy.sub (cd_evalOne hf (cd_horizontal hf hd hy))
  hp.sub (((cd_pair hp hp).div_const 2).smul hξ)

/-! ## Retractor construction

Given `z` and `H`, project H-images of the standard middle basis
orthogonally to `gem z` (along `gemDual z`). The Gram matrix g of
these four vectors may not be exactly Minkowski, but we can adjust
on the *source* side to match g, using Cholesky. Complete to null
bases on both sides, and form the isometry; then apply the adapter
on the internal side. -/

public lemma cd_tint [GemAPI] {z : E → V 4} {h : E → Mat 6 6}
    (hz : ContDiffAt ℝ k z x) (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun p => tint (z p) (h p)) x :=
  cd_pair (hh.matrix_mulVec contDiffAt_const) ((cd_gemDual k).contDiffAt.comp _ hz)

namespace Radial

abbrev D := V 4 × Mat 6 6

def ray (b : D) := tint b.1 b.2 • gem b.1

def proj (b : D) : Frame := fun i =>
  let v := b.2 *ᵥ frameMid 1 i
  v - pair (gem b.1) v • gemDual b.1

def src (b : D) : Frame := frameMid (sliceCoframe (gram (proj b)))
def back (b : D) :=
  companion (ray b) (proj b) ((tint b.1 b.2)⁻¹ • gemDual b.1)

def mat (b : D) :=
  byBasis X (src b) Y₀ (ray b) (proj b) (back b)

structure Good (b : D) : Prop where
  pos : 0 < tint b.1 b.2
  sliced : Sliced (gram (proj b))

variable {b : D}

lemma gr_src (h : Good b) : gram (src b) = gram (proj b) := by
  rw [src, gram_frameMid, h.sliced.sliceCoframe_pull]

lemma basis_src (h : Good b) : IsBasis X (src b) Y₀ :=
  basis_frameMid h.sliced.det_sliceCoframe_pos.ne'

lemma mat_ray (h : Good b) : mat b *ᵥ X = ray b :=
  (basis_src h).byBasis_ξ ..

lemma mat_ortho [GemAPI] (h : Good b) (hz : b.1 ∈ range cylMap) : IsOrtho (mat b) := by
  refine (basis_src h).byBasis_ortho (basis_companion ?_ ?_) (gr_src h).symm
  · refine ⟨?_, fun i => ?_, ?_⟩
    · rw [ray, pair_smul_left, pair_smul_right, null_gem hz, mul_zero, mul_zero]
    · rw [ray, proj, pair_smul_left]
      rw [pair_sub_right, pair_smul_right, pair_gem_gemDual hz,
        mul_one, sub_self, mul_zero]
    · rw [← gr_src h]
      exact (basis_src h).det
  · rw [ray, pair_smul_left, pair_smul_right, pair_gem_gemDual hz,
      mul_one, mul_inv_cancel₀ h.pos.ne']

lemma basis_self : IsBasis X (frameMid 1) Y₀ :=
  basis_frameMid (by rw [det_one]; exact one_ne_zero)

lemma proj_nick (h : Nick b.1 b.2) : proj b = fun i => b.2 *ᵥ frameMid 1 i := by
  funext i
  have he := h.ortho.pair_map X (frameMid 1 i)
  rw [h.ray, basis_self.orth, pair_smul_left] at he
  rw [proj, (mul_eq_zero.mp he).resolve_left h.pos.ne', zero_smul, sub_zero]

lemma gram_nick (h : Nick b.1 b.2) : gram (proj b) = eta 4 := by
  rw [proj_nick h, h.ortho.gram_map, gram_frameMid, pull_one]

lemma good_nick (h : Nick b.1 b.2) : Good b where
  pos := h.pos
  sliced := by rw [gram_nick h]; exact sliced_eta 4

variable [GemAPI]

lemma mat_nick (h : Nick b.1 b.2) : mat b = b.2 := by
  have g := good_nick h
  refine (basis_src g).ortho_ext (mat_ortho g h.cyl) h.ortho ?_ ?_
  · exact (mat_ray g).trans h.ray.symm
  · intro i
    rw [mat, (basis_src g).byBasis_frame]
    rw [src, gram_nick h, sliceCoframe_eta 3, proj_nick h]

lemma cd_proj : ContDiffAt ℝ ∞ proj b := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hv : ContDiffAt ℝ ∞ (fun w : D => w.2 *ᵥ frameMid 1 i) b :=
    contDiffAt_snd.matrix_mulVec contDiffAt_const
  exact hv.sub ((cd_pair ((cd_gem _).contDiffAt.comp _ contDiffAt_fst) hv).smul
    ((cd_gemDual _).contDiffAt.comp _ contDiffAt_fst))
lemma cd_tint' : ContDiffAt ℝ ∞ (fun w : D => tint w.1 w.2) b :=
  cd_tint contDiffAt_fst contDiffAt_snd

lemma cd_mat (h : Good b) : ContDiffAt ℝ ∞ mat b :=
  let hs : ContDiffAt ℝ ∞ src b :=
    cd_frameMid (h.sliced.contDiffAt_sliceCoframe.comp (f := fun w => gram (proj w)) b (cd_gram cd_proj))
  let hr : ContDiffAt ℝ ∞ ray b :=
    cd_tint'.smul ((cd_gem _).contDiffAt.comp _ contDiffAt_fst)
  let hd := (basis_src h).det
  let hy : ContDiffAt ℝ ∞ back b :=
    cd_companion hr cd_proj
      ((cd_tint'.inv h.pos.ne').smul ((cd_gemDual _).contDiffAt.comp _ contDiffAt_fst))
      (by rw [← gr_src h]; exact hd)
  cd_byBasis contDiffAt_const hs contDiffAt_const hd hr cd_proj hy

lemma good_eventually (h : Good b) : ∀ᶠ w in 𝓝 b, Good w :=
  ((cd_tint'.continuousAt.eventually (lt_mem_nhds h.pos)).and
    ((cd_gram cd_proj).continuousAt.tendsto.eventually_sliced h.sliced
      (Eventually.of_forall fun _ => isSymm_gram _))).mono fun _ hw => ⟨hw.1,hw.2⟩

def tr (b : D) := Tcr.ofVec (adj (mat b) *ᵥ pole)

def restore (b : D) := mat b * adj (adapter (tr b))

variable [AdapterAPI]

lemma restore_nick (h : Nick b.1 b.2) : restore b = b.2 := by
  rw [restore, tr, mat_nick h, adapter_fixed h.adapted, adj_one, mul_one]

lemma cd_restore (h : Good b) : ContDiffAt ℝ ∞ restore b :=
  let ht : ContDiffAt ℝ ∞ tr b :=
    Tcr.cd_ofVec ((cd_adj (cd_mat h)).matrix_mulVec contDiffAt_const)
  (cd_mat h).matrix_mul (cd_adj (cd_adapter.contDiffAt.comp b ht))

lemma nick_restore (h : Good b) (hz : b.1 ∈ range cylMap)
    (ht : timelike (middle (adj (restore b) *ᵥ gemTime b.1))) :
    Nick b.1 (restore b) := by
  have hm := mat_ortho h hz
  have ha := (future_adapter (tr b)).gauge
  have hr : restore b *ᵥ X = tint b.1 b.2 • gem b.1 := by
    rw [restore, ha.ortho.adj_eq, ← mulVec_mulVec, ha.inv_map_X,
      factor_adapter, one_smul, mat_ray h]
    rfl
  have et : tint b.1 (restore b) = tint b.1 b.2 := by
    rw [tint, hr, pair_smul_left, pair_gem_gemDual hz, mul_one]
  refine ⟨hz, hm.mul ha.ortho.ortho_adj, et.symm ▸ h.pos, by rw [et, hr], ht, ?_⟩
  have ho : (tr b).Ω = 0 := by
    change (adj (mat b) *ᵥ pole) 0 = 0
    rw [← pair_X_left (adj (mat b) *ᵥ pole), pair_adj_right, mat_ray h, ray,
      pair_smul_left, pair_gem_pole, mul_zero]
  have hu : (tr b).dot (tr b) = 1 := by
    rw [← Tcr.pair_vec, tr, Tcr.vec_ofVec, hm.ortho_adj.pair_map, unit_pole]
  simpa only [restore, adj_mul, adj_adj, ← mulVec_mulVec, gaugeI, tr, Tcr.vec_ofVec]
    using adapted_adapter ho hu

lemma near_restore (h : Nick b.1 b.2) :
    ∀ᶠ w in 𝓝 b, ContDiffAt ℝ ∞ restore w ∧ (w.1 ∈ range cylMap → Nick w.1 (restore w)) := by
  let f (w : D) := middle (adj (restore w) *ᵥ gemTime w.1)
  have g := good_nick h
  have hf : ContDiffAt ℝ ∞ f b :=
    cd_middle ((cd_adj (cd_restore g)).matrix_mulVec
      ((cd_gemTime _).contDiffAt.comp _ contDiffAt_fst))
  have ht : timelike (f b) := by
    dsimp only [f]
    rw [restore_nick h]
    exact h.time
  filter_upwards [hf.continuousAt (isOpen_timelike.mem_nhds ht), good_eventually g] with w ht hw
  exact ⟨cd_restore hw, fun hz => nick_restore hw hz ht⟩

lemma spec : Retractor restore where
  fixed {z H} := restore_nick (b := (z,H))
  near {z H} := near_restore (b := (z,H))

end Radial

public lemma makeRetractorAPI [GemAPI] [AdapterAPI] : RetractorAPI where
  retractor := Classical.epsilon_spec ⟨_, Radial.spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeGemAPI
  SmoothBranching.ADS.Sweep.Gauge.makeRetractorAPI

/-! ## Calculating the wall shadow -/

namespace ShadowCalc
open scoped VRing

public lemma cd_map (k : ℕ∞ω) : ContDiff ℝ k shadowMap :=
  contDiff_iff_contDiffAt.mpr fun b =>
    let hk := cd_adj (k := k) (contDiffAt_fst (p := b))
    (Tcr.cd_ofVec (hk.matrix_mulVec contDiffAt_const)).prodMk
      (contDiffAt_pi.mpr fun i =>
        TAlg.cd_ofMat (hk.matrix_mul (contDiffAt_pi.mp contDiffAt_snd i)))

variable {d : Drum} {p : V 4} {H : V 4 → Mat 6 6}

public lemma cd (hh : ContDiffAt ℝ (k+1) (H ∘ d.retract) p) :
    ContDiffAt ℝ k (shadow d H) p :=
  (cd_map k).contDiffAt.comp p ((hh.of_le le_self_add).prodMk
    (contDiffAt_pi.mpr fun i => hh.pd i le_rfl))

/-- Raw field for computing shadow curvature on the whole collar. -/
@[expose] public def field (d : Drum) (H : V 4 → Mat 6 6) (q : V 4) : Raw :=
  ((shadow d H q).I, (shadow d H q).A, 0)

public lemma cd_field (hh : ContDiffAt ℝ (k+1) (H ∘ d.retract) p) :
    ContDiffAt ℝ k (field d H) p :=
  (cd hh).fst.prodMk ((cd hh).snd.prodMk contDiffAt_const)

lemma adj_diff (hf : DifferentiableAt ℝ H p) :
    DifferentiableAt ℝ (adj ∘ H) p :=
  ((cd_adj (k := 1) (x := H p) contDiffAt_id).differentiableAt one_ne_zero).comp p hf

lemma change_eq (hh : DifferentiableAt ℝ H p) (ho : ∀ᶠ q in 𝓝 p, IsOrtho (H q)) (i : Fin 4) :
    changeGauge 0 (adj ∘ H) p i = adj (H p) * pd i H p := by
  have he : (fun q => (adj ∘ H) q * H q) =ᶠ[𝓝 p] fun _ => 1 :=
    ho.mono fun _ h => isOrtho_iff_adj.mp h
  have hd := he.pd_eq (i := i)
  rw [pd_const, pd_matrix_mul (adj_diff hh) hh] at hd
  have h := ho.self_of_nhds
  have hi : (adj (H p))⁻¹ = H p := by rw [← h.ortho_adj.adj_eq, adj_adj]
  rw [changeGauge, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_sub, neg_mul,
    Function.comp_apply, hi]
  exact neg_eq_of_add_eq_zero_right hd

lemma conn_eq (hh : DifferentiableAt ℝ (H ∘ d.retract) p)
    (ho : ∀ᶠ q in 𝓝 p, IsOrtho ((H ∘ d.retract) q)) :
    rawConn (field d H) p = changeGauge 0 (adj ∘ (H ∘ d.retract)) p := by
  funext i
  have hs := skew_changeGauge (A := 0) (adj_diff hh) (ho.mono fun _ h => h.ortho_adj) i skew_zero
  rw [change_eq hh ho i] at hs ⊢
  exact TAlg.mat_ofMat hs

lemma F_zero (i j : Fin 4) : F 0 p i j = 0 := by
  simp [F, pd]

lemma insert_zero (i : Tcr) : insertJ i 0 = 0 := by vring

public lemma field_constraints [GaugeAPI]
    (hh : ContDiffAt ℝ 2 (H ∘ d.retract) p)
    (ho : ∀ᶠ q in 𝓝 p, IsOrtho ((H ∘ d.retract) q)) :
    (unsplitAt (field d H) p 0).E = 0 ∧ (unsplitAt (field d H) p 0).F = 0 := by
  let K := adj ∘ (H ∘ d.retract)
  have hk : ContDiffAt ℝ 2 K p := cd_adj hh
  have hd : (K p).det ≠ 0 := ho.self_of_nhds.ortho_adj.det_ne
  have hu := (cd_field (k := 1) hh).differentiableAt one_ne_zero
  have ht : rawTr (field d H) = (fun q => K q *ᵥ pole) := funext fun _ => Tcr.vec_ofVec _
  have he : rawConn (field d H) =ᶠ[𝓝 p] changeGauge 0 K := by
    filter_upwards [hh.eventually (by decide), ho.eventually_nhds] with q hq ho
    exact conn_eq (hq.differentiableAt (by decide)) ho
  rw [E_eq_zero_iff hu, F_eq_zero_iff hu]
  constructor
  · rw [D_congr he.eq_of_nhds .rfl, ht]
    funext i
    rw [D_changeGauge hd (hk.differentiableAt (by decide)) (differentiableAt_const pole),
      D_const, Pi.zero_apply, Pi.zero_apply, zero_mulVec, mulVec_zero]
    rfl
  · intro i j
    have hz : (field d H p).r.get i j = 0 := by
      change (0 : Two LorAlg).get i j = 0
      fin_cases i <;> fin_cases j <;> first | rfl | exact neg_zero
    rw [F_congr he, F_changeGauge (A := 0) (differentiableAt_const 0) hk hd,
      F_zero, mul_zero, zero_mul, hz, insert_zero, TAlg.mat_zero]

lemma slow_eq {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (f : V 4 → N) :
    slowParts 1 f p = parts f p := by
  funext i
  rw [slowParts, show slow 1 i = 1 by fin_cases i <;> rfl, one_smul]

public lemma shadow_I_wall (hp : p ∈ d.wall) (H : V 4 → Mat 6 6) :
    (shadow d H p).I = Tcr.ofVec (adj (H p) *ᵥ pole) := by
  change Tcr.ofVec (adj (H (d.retract p)) *ᵥ pole) = _
  rw [Drum.retract_eq hp]

variable {B : Plate}

public lemma nick_head (h : B.Valid d k p) (hp : p ∈ d.wall) : Nick (B.z p) (B.H p) :=
  (h.nick hp).self_of_nhdsWithin hp

public lemma nick_retract (h : B.Valid d k p) (hp : p ∈ d.wall) :
    ∀ᶠ q in 𝓝 p, Nick ((B.z ∘ d.retract) q) ((B.H ∘ d.retract) q) :=
  (Drum.tendsto_retract hp).eventually (h.nick hp)

lemma law [GaugeAPI] (h : B.Valid d 2 p) (hp : p ∈ d.wall) : Law d 1 (shadow d B.H) p := by
  obtain ⟨he,hf⟩ := field_constraints (h.reg_H hp).self_of_nhds
    ((nick_retract h hp).mono fun _ h => h.ortho)
  let I := (shadow d B.H p).I
  have hz : CEFE.map₂ (insertJ I) 0 = 0 :=
    Prod.ext (funext fun _ => insert_zero I) (funext fun _ => insert_zero I)
  change _ - CEFE.map₂ (insertJ I) 0 = 0 at hf
  rw [hz, sub_zero] at hf
  constructor
  · rw [shadow_I_wall hp]
    exact (nick_head h hp).adapted
  · rw [slow_eq]
    change pull₁ _ (unsplitAt (field d B.H) p 0).E = 0
    rw [he]
    funext i
    simp [pull₁, push, sum4_eq]
  · rw [slow_eq]
    refine (congrArg (pull₂ (d.tang p)) hf).trans ?_
    have z (i j : Fin 4) : (0 : Two TAlg).get i j = 0 := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact neg_zero
    refine Two.ext fun i j => ?_
    simp [pull₂_get, z, sum4_eq]

public lemma valid [GaugeAPI] (hk : 2 ≤ k) (h : B.Valid d k p) :
    (B.problem d).Valid d p where
  allows := ⟨one_pos, Or.inl rfl⟩
  cd_a := h.reg.self_of_nhds.of_le hk
  cd_force _ := contDiffAt_const
  cd_shadow hp := cd ((h.reg_H hp).self_of_nhds.of_le hk)
  wallLaw hp := by
    refine ⟨law (h.of_le hk) hp, h.sync hp, Prod.ext rfl ?_⟩
    funext i
    let n := d.normal (sp p)
    change (0 : TAlg) - n i • (sum3 fun j => n j • (0 : TAlg)) = 0
    simp [sum3_eq]

public lemma tag (h : B.Valid d k p) (hp : p ∈ d.wall) (u : V 4 → Raw) :
    cylMap ((B.marked u).mark p) = B.z p :=
  Function.invFun_eq (nick_head h hp).cyl

public lemma diff_retract (ho : ∀ᶠ q in 𝓝 p, IsOrtho ((H ∘ d.retract) q))
    (hh : DifferentiableAt ℝ (H ∘ d.retract) p)
    (i : Fin 4) :
    pd i (H ∘ d.retract) p = (H ∘ d.retract) p * ((shadow d H p).A i).mat := by
  have hu := ho.self_of_nhds
  change _ = _ * rawConn (field d H) p i
  rw [conn_eq hh ho, change_eq hh ho, ← mul_assoc, hu.adj_eq, mat_mul_inv hu.det_ne, one_mul]

public lemma diff_wall (hp : p ∈ d.wall)
    (ho : ∀ᶠ q in 𝓝[d.wall] p, IsOrtho (H q))
    (hh : DifferentiableAt ℝ (H ∘ d.retract) p)
    (i : Fin 4) :
    pd i (H ∘ d.retract) p = H p * ((shadow d H p).A i).mat := by
  rw [diff_retract ((Drum.tendsto_retract hp).eventually ho) hh,
    Function.comp_apply, Drum.retract_eq hp]

public lemma eval_pull {N : Type} [AddCommGroup N] [Module ℝ N]
    (m : Mat 4 4) (a : Frm N) (v : V 4) :
    evalOne (pull₁ m a) v = evalOne a (m *ᵥ v) := by
  simp only [evalOne, pull₁, push, sum4_eq, mulVec, dotProduct, transpose_apply,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (v _) (m _ _)]

public lemma pull_eq_iff {N : Type} [AddCommGroup N] [Module ℝ N]
    (hp : p ∈ d.wall) (a b : Frm N) :
    pull₁ (d.tang p) a = pull₁ (d.tang p) b ↔
      ∀ v, d.conormal p ⬝ᵥ v = 0 → evalOne a v = evalOne b v := by
  constructor
  · intro h v hv
    rw [← Drum.tang_mulVec_eq hv, ← eval_pull, ← eval_pull, h]
  · intro h
    funext i
    rw [← evalOne_single (pull₁ _ a), ← evalOne_single (pull₁ _ b),
      eval_pull, eval_pull, h _ (Drum.conormal_dot_tang hp _)]

public lemma eval_mat (a : Frm TAlg) (v : V 4) :
    (evalOne a v).mat = evalOne (fun i => (a i).mat) v := by
  change TAlg.matCL (evalOne a v) = _
  simp only [evalOne, map_sum, map_smul]
  rfl

public lemma tracks (hp : p ∈ d.wall)
    (ho : ∀ᶠ q in 𝓝[d.wall] p, IsOrtho (H q))
    (hh : DifferentiableAt ℝ (H ∘ d.retract) p)
    (b : Raw) :
    Tracks d H p b ↔
      H p *ᵥ b.I.vec = pole ∧
      ∀ v, d.conormal p ⬝ᵥ v = 0 →
        fderiv ℝ (H ∘ d.retract) p v = H p * evalOne b.conn v := by
  have hm := ho.self_of_nhdsWithin hp
  have hi : H p *ᵥ (shadow d H p).I.vec = pole := by
    rw [shadow_I_wall hp, Tcr.vec_ofVec, mulVec_mulVec, hm.adj_eq,
      mat_mul_inv hm.det_ne, one_mulVec]
  have hu : IsUnit (H p) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm.det_ne)
  have ha (v) :
      (fderiv ℝ (H ∘ d.retract) p v = H p * evalOne b.conn v) ↔
      evalOne b.A v = evalOne (shadow d H p).A v := by
    rw [eq_comm, ← TAlg.mat_injective.eq_iff]
    refine Iff.trans ?_ hu.mul_right_inj
    rw [eval_mat, eval_mat]

    change (_ = _) ↔ H p * evalOne b.conn v = _
    rw [fderiv_apply_eq_sum_pd]
    simp only [diff_wall hp ho hh, evalOne, Finset.mul_sum, Matrix.mul_smul]
  rw [← hi, (mulVec_injective_of_isUnit hu).eq_iff, Tcr.vec_injective.eq_iff]
  simp_rw [ha]
  rw [← pull_eq_iff hp]
  exact ⟨fun h => ⟨h.I,h.A⟩, fun h => ⟨h.1,h.2⟩⟩
public lemma nick_gauge_eq {z : V 4} {H K : Mat 6 6} (h : Nick z H) (h' : Nick z K) :
    IsGauge (adj K * H) ∧ factor (adj K * H) = tint z K / tint z H := by
  have e : (adj K * H) *ᵥ X = (tint z H / tint z K) • X := by
    rw [← mulVec_mulVec, show H *ᵥ X = (tint z H / tint z K) • (K *ᵥ X) from ?_]
    · rw [mulVec_smul, mulVec_mulVec, isOrtho_iff_adj.mp h'.ortho, one_mulVec]
    · rw [h.ray, h'.ray, smul_smul, div_mul_cancel₀ _ h'.pos.ne']
  exact ⟨⟨h'.ortho.ortho_adj.mul h.ortho, _, e⟩, (factor_eq e).trans (inv_div ..)⟩

end ShadowCalc

/-! ## The induced wall metric -/

public structure Image (p : V 4) (ξ : V 4 → V 6)
    (σ : V 4 → ℝ) (z : V 4 → V 4) : Prop where
  scale : DifferentiableAt ℝ σ p
  diff : DifferentiableAt ℝ z p
  cyl : ∀ᶠ q in 𝓝 p, z q ∈ range cylMap
  eq : ξ =ᶠ[𝓝 p] fun q => σ q • gem (z q)

public lemma fderiv_pair {u v : V 4 → V 6} {p : V 4}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (w : V 4) :
    fderiv ℝ (fun q => pair (u q) (v q)) p w =
      pair (fderiv ℝ u p w) (v p) + pair (u p) (fderiv ℝ v p w) := by
  simp only [fderiv_apply_eq_sum_pd, pair_sum_left, pair_sum_right, pair_smul_left,
    pair_smul_right, pd_pair hu hv, smul_eq_mul, mul_add, Finset.sum_add_distrib]

lemma orth_null {u : V 4 → V 6} {p : V 4} (hu : DifferentiableAt ℝ u p)
    (h : ∀ᶠ q in 𝓝 p, pair (u q) (u q) = 0) (w : V 4) :
    pair (u p) (fderiv ℝ u p w) = 0 := by
  have he := fderiv_pair hu hu w
  have ho : (fun q => pair (u q) (u q)) =ᶠ[𝓝 p] fun _ => 0 := h
  rw [ho.fderiv_eq, fderiv_fun_const, pair_comm] at he
  exact (add_self_eq_zero.mp he.symm)

variable {p : V 4}

/-- Solder evaluation. -/
@[expose] public def leg (b : Raw) (v : V 4) := evalOne (e b.conn) v

public lemma middle_leg (b : Raw) (v : V 4) : middle (leg b v) = b.cof *ᵥ v := by
  rw [leg, ← coframe_mulVec, Raw.coframe_conn]

public lemma top_leg (b : Raw) (v : V 4) : leg b v 0 = 0 := by
  rw [leg, evalOne_e]
  exact (skew_evalOne b.conn b.skew_conn v).mulVec_X_zero

public lemma pair_leg (b : Raw) (v w : V 4) :
    pair (leg b v) (leg b w) = bil b.metric v w := by
  rw [leg, leg, pair_evalOne, ← b.metric_conn]
  rfl

namespace Image

variable [GemAPI] {ξ : V 4 → V 6} {σ : V 4 → ℝ} {z : V 4 → V 4}

lemma dz (h : Image p ξ σ z) : DifferentiableAt ℝ (gem ∘ z) p :=
  ((cd_gem 1).contDiffAt.differentiableAt one_ne_zero).comp _ h.diff

public lemma dξ (h : Image p ξ σ z) : DifferentiableAt ℝ ξ p :=
  (h.scale.smul h.dz).congr_of_eventuallyEq h.eq

public lemma null (h : Image p ξ σ z) : ∀ᶠ q in 𝓝 p, pair (ξ q) (ξ q) = 0 := by
  filter_upwards [h.cyl, h.eq] with q hc e
  rw [e, pair_smul_left, pair_smul_right, null_gem hc, mul_zero, mul_zero]

public lemma orth (h : Image p ξ σ z) (v : V 4) :
    pair (ξ p) (fderiv ℝ ξ p v) = 0 := orth_null h.dξ h.null _

public lemma pole_zero (h : Image p ξ σ z) : ∀ᶠ q in 𝓝 p, pair (ξ q) pole = 0 := by
  filter_upwards [h.eq] with q e
  rw [e, pair_smul_left, pair_gem_pole, mul_zero]

public lemma d_pole_zero (h : Image p ξ σ z) (v : V 4) :
    pair (fderiv ℝ ξ p v) pole = 0 := by
  have he := fderiv_pair h.dξ (differentiableAt_const pole) v
  have ho : (fun q => pair (ξ q) pole) =ᶠ[𝓝 p] fun _ => 0 := h.pole_zero
  rw [ho.fderiv_eq] at he
  simpa [pair_zero_right] using he.symm

lemma d_eq (h : Image p ξ σ z) (v : V 4) :
    fderiv ℝ ξ p v = σ p • fderiv ℝ (gem ∘ z) p v + fderiv ℝ σ p v • gem (z p) :=
  congrArg (· v) ((h.eq.fderiv_eq).trans (fderiv_fun_smul h.scale h.dz))

lemma dg (h : Image p ξ σ z) (v : V 4) :
    fderiv ℝ (gem ∘ z) p v = fderiv ℝ gem (z p) (fderiv ℝ z p v) :=
  congrArg (· v) (fderiv_comp _ ((cd_gem 1).contDiffAt.differentiableAt one_ne_zero) h.diff)
public lemma metric (h : Image p ξ σ z) (v w : V 4) :
    pair (fderiv ℝ ξ p v) (fderiv ℝ ξ p w) =
      σ p ^ 2 * bil (eta 4) (fderiv ℝ z p v) (fderiv ℝ z p w) := by
  have e (a : V 4) : pair (gem (z p)) (fderiv ℝ (gem ∘ z) p a) = 0 :=
    orth_null h.dz (h.cyl.mono fun _ => null_gem) _
  rw [h.d_eq, h.d_eq]
  simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right]
  rw [e, pair_comm (fderiv ℝ (gem ∘ z) p v) (gem (z p)), e, null_gem h.cyl.self_of_nhds,
    h.dg, h.dg, metric_gem]
  ring

public lemma time (h : Image p ξ σ z) (v : V 4) :
    pair (fderiv ℝ ξ p v) (gemTime (z p)) = σ p * -(fderiv ℝ z p v 0) := by
  rw [h.d_eq, pair_add_left, pair_smul_left, pair_smul_left, h.dg, time_gem,
    pair_gem_gemTime, mul_zero, add_zero]

public lemma tick {b : Raw} {v : V 4} {H : Mat 6 6} (h : Image p ξ σ z)
    (hs : 0 < σ p)
    (hv : timelike (b.cof *ᵥ v)) (ho : IsOrtho H)
    (hx : H *ᵥ X = ξ p) (he : H *ᵥ leg b v = fderiv ℝ ξ p v) :
    timelike (middle (adj H *ᵥ gemTime (z p))) ↔ 0 < fderiv ℝ z p v 0 := by
  let w := adj H *ᵥ gemTime (z p)
  have hw : w 0 = 0 :=
    calc
      _ = pair X w := (pair_X_left w).symm
      _ = 0 := by
        rw [pair_adj_right, hx, h.eq.eq_of_nhds, pair_smul_left, pair_gem_gemTime, mul_zero]
  have reduce (s : V 6) (h₀ : s 0 = 0) :
      bil (Cone.minkowski 4).g (middle s) (middle w) = pair s w := by
    rw [pair_slots, h₀, hw, zero_mul, mul_zero, add_zero, zero_add]
    rfl
  rw [timelike_iff_time, (Cone.good_minkowski 4).time_iff (timelike_iff_time.mp hv),
    reduce w hw, ← middle_leg, reduce _ (top_leg ..)]
  dsimp only [w]
  rw [ho.ortho_adj.pair_map, unit_gemTime, pair_adj_right, he, h.time,
    mul_neg, neg_lt_zero, and_iff_right zero_lt_one, neg_lt_zero, mul_pos_iff_of_pos_left hs]

end Image

open ShadowCalc

namespace WallPointCalc

/-- Pointwise relation of a tracked raw value at the wall. -/
public structure Point (B : Plate) (d : Drum) (p : V 4) (b : Raw) : Prop where
  valid : B.Valid d 1 p
  hp : p ∈ d.wall
  tracks : Tracks d B.H p b

@[expose] public def image (B : Plate) (d : Drum) (p : V 4) :=
  (B.H ∘ d.retract) p *ᵥ X

@[expose] public def scale (B : Plate) (d : Drum) (p : V 4) :=
  tint ((B.z ∘ d.retract) p) ((B.H ∘ d.retract) p)
variable {B : Plate} {d : Drum} {b : Raw} (h : Point B d p b)
include h

namespace Point

public lemma nick : Nick (B.z p) (B.H p) :=
  nick_head h.valid h.hp

lemma sm : DifferentiableAt ℝ (B.H ∘ d.retract) p :=
  (h.valid.reg_H h.hp).self_of_nhds.differentiableAt one_ne_zero

lemma ta :
    B.H p *ᵥ b.I.vec = pole ∧
    ∀ v, d.conormal p ⬝ᵥ v = 0 →
      fderiv ℝ (B.H ∘ d.retract) p v = B.H p * evalOne b.conn v :=
  (ShadowCalc.tracks h.hp ((h.valid.nick h.hp).mono fun _ h => h.ortho) h.sm b).mp h.tracks

public lemma adapted : Adapted b.I := by
  rw [h.tracks.I, shadow_I_wall h.hp]
  exact h.nick.adapted

public lemma solder {v} (hv : d.conormal p ⬝ᵥ v = 0) :
    fderiv ℝ (image B d) p v = B.H p *ᵥ evalOne (e b.conn) v := by
  refine (isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply h.sm
    (differentiableAt_const X) v).trans ?_
  rw [h.ta.2 v hv, evalOne_e, mulVec_mulVec]
  simp

variable [GemAPI]

lemma img : Image p (image B d) (scale B d) (B.z ∘ d.retract) where
  scale := (cd_tint (h.valid.reg_z h.hp).self_of_nhds
    (h.valid.reg_H h.hp).self_of_nhds).differentiableAt one_ne_zero
  diff := (h.valid.reg_z h.hp).self_of_nhds.differentiableAt one_ne_zero
  cyl := (nick_retract h.valid h.hp).mono fun _ h => h.cyl
  eq := (nick_retract h.valid h.hp).mono fun _ h => h.ray

public lemma metric {v w} (hv : d.conormal p ⬝ᵥ v = 0) (hw : d.conormal p ⬝ᵥ w = 0) :
    bil b.metric v w = tint (B.z p) (B.H p) ^ 2 *
      bil (eta 4) (fderiv ℝ (B.z ∘ d.retract) p v) (fderiv ℝ (B.z ∘ d.retract) p w) := by
  have e := h.img.metric v w
  rw [h.solder hv, h.solder hw, h.nick.ortho.pair_map, scale,
    Function.comp_apply, Function.comp_apply, Drum.retract_eq h.hp] at e
  exact (pair_leg ..).symm.trans e

public lemma time {v} (hv : d.conormal p ⬝ᵥ v = 0)
    (ht : timelike (b.cof *ᵥ v)) :
    0 < fderiv ℝ (B.z ∘ d.retract) p v 0 := by
  have hs : 0 < scale B d p := by
    rw [scale, Function.comp_apply, Function.comp_apply, Drum.retract_eq h.hp]
    exact h.nick.pos
  have hx : B.H p *ᵥ X = image B d p := by rw [image, Function.comp_apply, Drum.retract_eq h.hp]
  rw [← h.img.tick hs ht h.nick.ortho hx (h.solder hv).symm, Function.comp_apply, Drum.retract_eq h.hp]
  exact h.nick.time

public lemma orth {v} (hv : d.conormal p ⬝ᵥ v = 0) :
    pair (leg b v) b.I.vec = 0 := by
  have e := h.img.d_pole_zero v
  rw [h.solder hv, ← h.ta.1, h.nick.ortho.pair_map] at e
  exact e

public lemma unit : b.I.dot b.I = 1 := by
  rw [← Tcr.pair_vec, ← h.nick.ortho.pair_map, h.ta.1, unit_pole]

end Point

end WallPointCalc

/-! ## The tractor basis adapted to a wall

Along the wall we have three tangent vectors and a scale tractor,
orthogonal to them and spacelike. These four vectors have
vanishing top slot. Hence they serve as a tractor frame: together
with X and the null companion they give a basis.

`wallFrame` packages these four vectors into a frame in a global way
via projection from the full tangent space; we normalize the scale
tractor here so that this frame will go directly to one on the model
side where we use the pole.
-/

@[expose] public def unitTractor (b : Raw) :=
  (Real.sqrt (b.I.dot b.I))⁻¹ • b.I.vec

public structure Usable (d : Drum) (p : V 4) (b : Raw) : Prop where
  det : b.cof.det ≠ 0
  hp : p ∈ d.wall
  pos : 0 < b.I.dot b.I
  top : b.I.Ω = 0
  orth : ∀ v : V 4, d.conormal p ⬝ᵥ v = 0 → pair (leg b v) b.I.vec = 0

public lemma eval_wallFrame (d : Drum) (p : V 4) (b : Raw) (v : V 4) :
    evalOne (wallFrame (d.conormal p) b) v =
      leg b (d.tang p *ᵥ v) + (d.conormal p ⬝ᵥ v) • unitTractor b := by
  rw [Drum.tang_mulVec, leg, wallFrame]
  let n := d.conormal p
  let f := e b.conn
  let w := evalOne f n
  have e : evalOne f (v - (n ⬝ᵥ v) • n) = evalOne f v - (n ⬝ᵥ v) • w := by
    simp [w, evalOne, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  let u := unitTractor b - w
  change evalOne (fun i => f i + n i • u) v = _
  rw [e]
  calc
    _ = evalOne f v + (v ⬝ᵥ n) • u := by
      simp only [evalOne, dotProduct, smul_add, smul_smul, Finset.sum_add_distrib,
        Finset.sum_smul]
    _ = _ := by
      rw [dotProduct_comm]
      change evalOne f v + (n ⬝ᵥ v) • (unitTractor b - w) =
        evalOne f v - (n ⬝ᵥ v) • w + (n ⬝ᵥ v) • unitTractor b
      rw [smul_sub]; abel

variable {d : Drum} {b : Raw}

namespace Usable

variable (h : Usable d p b)
include h

public lemma unit : pair (unitTractor b) (unitTractor b) = 1 := by
  rw [unitTractor, pair_smul_left, pair_smul_right, Tcr.pair_vec, ← mul_assoc,
    ← pow_two, inv_pow, Real.sq_sqrt h.pos.le, inv_mul_cancel₀ h.pos.ne']

public lemma unit_top : unitTractor b 0 = 0 := by
  change (Real.sqrt _)⁻¹ * b.I.Ω = 0
  rw [h.top, mul_zero]

public lemma unit_orth {v : V 4} (hv : d.conormal p ⬝ᵥ v = 0) :
    pair (leg b v) (unitTractor b) = 0 := by
  rw [unitTractor, pair_smul_right, h.orth _ hv, mul_zero]

lemma eval_top (v : V 4) : evalOne (wallFrame (d.conormal p) b) v 0 = 0 := by
  rw [eval_wallFrame, Pi.add_apply, top_leg, Pi.smul_apply, h.unit_top, smul_zero, add_zero]

public lemma eval_unit (v : V 4) :
    pair (evalOne (wallFrame (d.conormal p) b) v) (unitTractor b) = d.conormal p ⬝ᵥ v := by
  rw [eval_wallFrame, pair_add_left, pair_smul_left, h.unit,
    h.unit_orth (Drum.conormal_dot_tang h.hp _), mul_one, zero_add]

public lemma gram_eval (v w : V 4) :
    bil (gram (wallFrame (d.conormal p) b)) v w =
      bil b.metric (d.tang p *ᵥ v) (d.tang p *ᵥ w) +
        (d.conormal p ⬝ᵥ v) * (d.conormal p ⬝ᵥ w) := by
  rw [← pair_evalOne, eval_wallFrame, pair_add_left, pair_smul_left,
    pair_comm (unitTractor b), h.eval_unit, eval_wallFrame,
    pair_add_right, pair_leg, pair_smul_right, h.unit_orth (Drum.conormal_dot_tang h.hp _),
    mul_zero, add_zero]

lemma mid_inj (v : V 4)
    (h0 : middle (evalOne (wallFrame (d.conormal p) b) v) = 0) :
    v = 0 := by
  have hv : d.conormal p ⬝ᵥ v = 0 := by
    rw [← h.eval_unit, pair_slots, h.eval_top, h.unit_top, h0, bil_zero_left]; ring
  rw [eval_wallFrame, Drum.tang_mulVec_eq hv, hv, zero_smul, add_zero, middle_leg] at h0
  exact mulVec_injective_iff.mp (mulVec_injective_iff_det_ne.mpr h.det) v h0

public lemma frame : IsFrame X (wallFrame (d.conormal p) b) where
  null := by rw [pair_X_left]; rfl
  orth i := by rw [pair_X_left, ← evalOne_single (wallFrame _ _), h.eval_top]
  det := by
    let f := wallFrame (d.conormal p) b
    let m := Matrix.of fun i j => middle (f j) i
    have e (v : V 4) : m *ᵥ v = middle (evalOne f v) := by
      funext i
      simp only [m, mulVec, dotProduct, of_apply, evalOne, middle_sum,
        Finset.sum_apply, middle_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    have g : gram f = pull (eta 4) m := by
      refine bil_ext fun v w => ?_
      rw [bil_pull, e, e, ← pair_evalOne, pair_slots, h.eval_top, h.eval_top,
        zero_mul, mul_zero, zero_add, zero_add]
    have hd : m.det ≠ 0 := mulVec_injective_iff_det_ne.mp (mulVec_injective_iff.mpr fun v hv =>
      h.mid_inj v ((e v).symm.trans hv))
    have ht := Radial.basis_self.det
    rw [gram_frameMid, pull_one] at ht
    rw [g, det_pull]
    exact mul_ne_zero (pow_ne_zero _ hd) ht

public lemma basis :
    IsBasis X (wallFrame (d.conormal p) b) (dual X (wallFrame (d.conormal p) b)) :=
  h.frame.basis (by rw [pair_X_right]; exact one_ne_zero)

end Usable
public lemma cd_unitTractor {u : E → Raw}
    (hi : ContDiffAt ℝ k (fun q => (u q).I.vec) x)
    (hp : 0 < (u x).I.dot (u x).I) :
    ContDiffAt ℝ k (fun q => unitTractor (u q)) x :=
  let h : ContDiffAt ℝ k (fun q => (u q).I.dot (u q).I) x := by
    simp_rw [← Tcr.pair_vec]
    exact cd_pair hi hi
  ((h.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne').smul hi

public lemma cd_wallFrame {u : E → Raw} {v : E → V 4}
    (hv : ContDiffAt ℝ k v x)
    (hi : ContDiffAt ℝ k (fun q => (u q).I.vec) x)
    (he : ContDiffAt ℝ k (fun q => e (u q).conn) x)
    (hp : 0 < (u x).I.dot (u x).I) :
    ContDiffAt ℝ k (fun q => wallFrame (v q) (u q)) x :=
  contDiffAt_pi.mpr fun i =>
    (contDiffAt_pi.mp he i).add ((contDiffAt_pi.mp hv i).smul
      ((cd_unitTractor hi hp).sub (cd_evalOne he hv)))

public lemma cd_wallFrame' {u : E → Raw} {v : E → V 4}
    (hv : ContDiffAt ℝ k v x)
    (hu : ContDiffAt ℝ k u x)
    (hp : 0 < (u x).I.dot (u x).I) :
    ContDiffAt ℝ k (fun q => wallFrame (v q) (u q)) x :=
  cd_wallFrame hv (Tcr.cd_vec (cd_rawI hu)) (cd_e (cd_rawconn hu)) hp

/-! ## Changing the wall frame -/

/-- Coordinate time vector. -/
@[expose] public def axis : V 4 := Pi.single 0 1

public lemma axis_tx : axis = tx 1 0 := by funext i; fin_cases i <;> rfl

public lemma axis_tangent (d : Drum) (p : V 4) : d.conormal p ⬝ᵥ axis = 0 := by
  rw [axis, dotProduct_single, Drum.conormal_zero, zero_mul]

public lemma axis_bil (g : Mat 4 4) : bil g axis axis = g 0 0 := by
  rw [axis, bil_single]

public lemma axis_time {m : Mat 4 4} (h : Thread m 0) : timelike (m *ᵥ axis) := by
  rw [show axis = CEFE.join 1 0 by funext i; fin_cases i <;> rfl]
  exact h.time

public lemma axis_negative (h : Thread b.cof 0) : b.metric 0 0 < 0 := by
  rw [← axis_bil b.metric, Raw.metric, bil_pull, ← mdot_eq_bil]
  exact (axis_time h).2

public lemma cd_bridge {b' : Raw} (h : Usable d p b) (h' : Usable d p b') :
    ContDiffAt ℝ ∞ (fun s : V 4 × Raw × Raw => bridgeNick s.1 s.2.1 s.2.2)
      (d.conormal p, b, b') :=
  let z := (d.conormal p,b,b')
  let hv := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := z)
  let hf := cd_wallFrame' hv contDiffAt_snd.fst h.pos
  let hf' := cd_wallFrame' hv contDiffAt_snd.snd h'.pos
  let hx : ContDiffAt ℝ ∞ (fun _ => X) z := contDiffAt_const
  let e : pair Y₀ X ≠ 0 := by rw [pair_X_right]; exact one_ne_zero
  cd_byBasis hx hf (cd_dual hx hf e h.frame.det) h.frame.det hx hf'
    (cd_dual hx hf' e h'.frame.det)

namespace WallPointCalc.Point

variable [GemAPI] {B B' : Plate} {b' : Raw}

public lemma usable (h : Point B d p b) (hf : Thread b.cof 0) : Usable d p b where
  det := hf.det
  hp := h.hp
  pos := by rw [h.unit]; exact one_pos
  top := h.adapted.Ω
  orth _ := h.orth

lemma unit_image (h : Point B d p b) : B.H p *ᵥ unitTractor b = pole := by
  rw [unitTractor, h.unit, Real.sqrt_one, inv_one, one_smul, h.ta.1]

lemma axis_metric (h : Point B d p b) :
    let v := fderiv ℝ (B.z ∘ d.retract) p axis
    b.metric 0 0 = tint (B.z p) (B.H p) ^ 2 * bil (eta 4) v v :=
  (axis_bil _).symm.trans (h.metric (axis_tangent d p) (axis_tangent d p))

public lemma tint_same (h : Point B d p b) (h' : Point B' d p b')
    (hf : Thread b.cof 0)
    (hz : B.z =ᶠ[𝓝[d.wall] p] B'.z)
    (hg : b.metric 0 0 = b'.metric 0 0) :
    tint (B.z p) (B.H p) = tint (B'.z p) (B'.H p) := by
  have hn := (axis_negative hf).ne
  have he := hz.comp_tendsto (Drum.tendsto_retract h.hp)
  rw [h.axis_metric, he.fderiv_eq] at hn hg
  rw [h'.axis_metric] at hg
  exact (sq_eq_sq₀ h.nick.pos.le h'.nick.pos.le).mp
    (mul_right_cancel₀ (right_ne_zero_of_mul hn) hg)

omit [GemAPI] in
lemma image_p (h : Point B d p b) : image B d p = B.H p *ᵥ X := by
  rw [image, Function.comp_apply, Drum.retract_eq h.hp]

lemma wall_image (h : Point B d p b) (i : Fin 4) :
    let v := Pi.single i 1
    B.H p *ᵥ wallFrame (d.conormal p) b i =
      fderiv ℝ (image B d) p (d.tang p *ᵥ v) + (d.conormal p ⬝ᵥ v) • pole := by
  dsimp only
  rw [← evalOne_single (wallFrame _ _), eval_wallFrame, mulVec_add, mulVec_smul,
    h.unit_image, h.solder (Drum.conormal_dot_tang h.hp _)]
  rfl

public lemma bridge_same (h : Point B d p b) (h' : Point B' d p b')
    (hf : Thread b.cof 0) (hf' : Thread b'.cof 0)
    (hz : B.z =ᶠ[𝓝[d.wall] p] B'.z)
    (hs : ∀ᶠ q in 𝓝[d.wall] p,
      tint (B.z q) (B.H q) = tint (B'.z q) (B'.H q)) :
    let Q := bridgeNick (d.conormal p) b b'
    Q = adj (B'.H p) * B.H p ∧ IsGauge Q ∧ factor Q = 1 := by
  have he : image B d =ᶠ[𝓝 p] image B' d := by
    refine h.img.eq.trans (EventuallyEq.trans ?_ h'.img.eq.symm)
    filter_upwards [(Drum.tendsto_retract h.hp).eventually (hs.and hz)]
      with p hp
    simp only [scale, Function.comp_apply]
    rw [hp.1, hp.2]
  let R := adj (B'.H p) * B.H p
  have ho := h'.nick.ortho.ortho_adj.mul h.nick.ortho
  have map {u v} (he : B.H p *ᵥ u = B'.H p *ᵥ v) : R *ᵥ u = v := by
    unfold R
    rw [← mulVec_mulVec, he, mulVec_mulVec, isOrtho_iff_adj.mp h'.nick.ortho, one_mulVec]
  have hx : R *ᵥ X = X := map (by rw [← h.image_p, ← h'.image_p, he.eq_of_nhds])
  have hm (i) : R *ᵥ wallFrame (d.conormal p) b i = wallFrame (d.conormal p) b' i :=
    map (by rw [h.wall_image, h'.wall_image, he.fderiv_eq])
  have f := (h.usable hf).basis
  have hy := f.map_y (h'.usable hf').basis ho hx hm
  have hr : bridgeNick (d.conormal p) b b' = R :=
    f.ext_mat ((f.byBasis_ξ ..).trans hx.symm) ((f.byBasis_y ..).trans hy.symm)
      (fun i => (f.byBasis_frame ..).trans (hm i).symm)
  dsimp only
  rw [hr]
  have hx' : R *ᵥ X = (1:ℝ) • X := by rw [hx, one_smul]
  exact ⟨rfl, ⟨ho, _, hx'⟩, (factor_eq hx').trans inv_one⟩

end WallPointCalc.Point

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge
