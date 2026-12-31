module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas.Isotopy
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Finite compatible atlas with extendable overlaps
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped ContDiff Matrix Topology

/-!
## Compatibility via a common cometric and volume
-/

section

abbrev Chart (M : Mfd 3) := OpenPartialHomeomorph M X
abbrev Sq := Mat 3 3

variable {M : Mfd 3} {e f : Chart M} {p : M}

abbrev j (e : Chart M) (p : M) := jac M (flat 3) e p
abbrev ji (e : Chart M) (p : M) := jac (flat 3) M e.symm (e p)

def push (e : Chart M) (g : M → Sq) (p : M) : Sq :=
  j e p * g p * (j e p)ᵀ

theorem push_change (g : M → Sq) {A : Sq} (h : A * j e p = j f p) :
    push f g p = A * push e g p * Aᵀ := by
  rw [push, push, ← h, Matrix.transpose_mul]
  simp only [mul_assoc]

def Round (A : Sq) : Prop :=
  ∀ v, 0.995 * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v ∧ v ⬝ᵥ A *ᵥ v ≤ 1.005 * (v ⬝ᵥ v)

structure Good (g : M → Sq) (e : Chart M) : Prop where
  cd : IsChart M ∞ e
  pos : ∀ {p}, p ∈ e.source → 0 < (j e p).det
  round : ∀ {p}, p ∈ e.source → (push e g p).det = 1 ∧ Round (push e g p)

theorem cross_cd (ce : IsChart M ∞ e) (cf : IsChart M ∞ f)
    {x} (hx : x ∈ e.target) (hf : e.symm x ∈ f.source) :
    ContDiffAt ℝ ∞ (f ∘ e.symm) x :=
  cdAt_flat_iff.mp ((cf.cdAt hf).comp _ (ce.symm_cdAt hx))

theorem cross_jac (ce : IsChart M ∞ e) (cf : IsChart M ∞ f)
    (he : p ∈ e.source) (hf : p ∈ f.source) :
    jacmat (f ∘ e.symm) (e p) = j f p * ji e p := by
  change jac (flat 3) (flat 3) (f ∘ e.symm) (e p) = _
  rw [jac_comp _ ((cf.of_le (by simp)).cdAt ((e.left_inv he).symm ▸ hf))
    ((ce.of_le (by simp)).symm_cdAt (e.map_source he)), e.left_inv he]

namespace Good
variable {g : M → Sq}

theorem cj (ce : Good g e) (cf : Good g f)
    (he : p ∈ e.source) (hf : p ∈ f.source) :
    jacmat (f ∘ e.symm) (e p) * j e p = j f p := by
  rw [cross_jac ce.cd cf.cd he hf, mul_assoc]
  unfold j ji
  rw [(ce.cd.of_le (by simp)).jac_left_inv he, mul_one]

theorem cross_det (ce : Good g e) (cf : Good g f)
    (he : p ∈ e.source) (hf : p ∈ f.source) :
    (jacmat (f ∘ e.symm) (e p)).det = 1 := by
  have pos : 0 < (jacmat (f ∘ e.symm) (e p)).det := by
    apply pos_of_mul_pos_left _ (ce.pos he).le
    rw [← Matrix.det_mul, ce.cj cf he hf]
    exact cf.pos hf
  apply (sq_eq_sq₀ pos.le zero_le_one).mp
  have h := (cf.round hf).1
  rw [push_change g (ce.cj cf he hf), Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    (ce.round he).1, mul_one] at h
  rwa [one_pow, sq]

open Matrix

theorem cross_bound (ce : Good g e) (cf : Good g f)
    (he : p ∈ e.source) (hf : p ∈ f.source) (v : X) :
    √(∑ k, ((jacmat (f ∘ e.symm) (e p))ᵀ *ᵥ v) k ^ 2) ≤ 1.01 * √(∑ k, (v k)^2) := by
  let A := jacmat (f ∘ e.symm) (e p)
  let w := Aᵀ *ᵥ v
  have low := ((ce.round he).2 w).1
  have up := ((cf.round hf).2 v).2
  rw [push_change g (ce.cj cf he hf), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose] at up
  have bound := low.trans up
  simp only [sq]
  change √(w ⬝ᵥ w) ≤ 1.01 * √(v ⬝ᵥ v)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have pos : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [mul_pow, Real.sq_sqrt pos]
  linarith

end Good

variable {g : M → Sq}

def clip (e : Chart M) (s : Set X) : Chart M := (e.symm.restr s).symm

theorem clip_cd (ce : IsChart M ∞ e) (s : Set X) : IsChart M ∞ (clip e s) :=
  ⟨fun _ h => (ce.cdAt h.1).cdWithinAt, fun _ h => (ce.symm_cdAt h.1).cdWithinAt⟩

theorem Good.clip_good (ce : Good g e) (s : Set X) : Good g (clip e s) :=
  ⟨clip_cd ce.cd _, fun h => ce.pos h.1, fun h => ce.round h.1⟩

theorem post_cd (ce : IsChart M ∞ e) {h : X ≃ₜ X}
    (cd : ContDiff ℝ ∞ h) (inv : ContDiff ℝ ∞ h.symm) :
    IsChart M ∞ (e.transHomeomorph h) :=
  ⟨fun _ hx => ((cdAt_flat_iff.mpr cd.contDiffAt).comp _ (ce.cdAt hx)).cdWithinAt,
    fun _ hx => ((ce.symm_cdAt hx).comp _ (cdAt_flat_iff.mpr inv.contDiffAt)).cdWithinAt⟩

theorem post_j (ce : IsChart M ∞ e) (hp : p ∈ e.source)
    (h : X ≃ₜ X) (A : Sq) (der : HasFDerivAt h (matCL 3 3 A) (e p)) :
    j (e.transHomeomorph h) p = A * j e p :=
  ((hasJacAt_flat_iff.mpr der).comp _ ((ce.cdAt hp).hasJacAt (by simp))).jac

def shift (e : Chart M) (v : X) : Chart M :=
  e.transHomeomorph (Homeomorph.addRight v)

def scale (e : Chart M) {a : ℝ} (ha : 0 < a) : Chart M :=
  e.transHomeomorph (Homeomorph.smulOfNeZero a ha.ne')

theorem Good.shift_good (ce : Good g e) (v : X) : Good g (shift e v) := by
  have eq {q} (h : q ∈ e.source) : j (shift e v) q = j e q := by
    rw [shift, post_j ce.cd h _ 1, one_mul]
    rw [matCL_one]
    exact (hasFDerivAt_id _).add_const v
  refine ⟨post_cd ce.cd (contDiff_id.add contDiff_const)
    (contDiff_id.sub contDiff_const), fun h => ?_, fun h => ?_⟩
  · rw [eq h]; exact ce.pos h
  · rw [push, eq h]; exact ce.round h

theorem Good.scale_good (ce : Good g e) {a : ℝ} (ha : 0 < a) :
    Good (fun x => a⁻¹ • a⁻¹ • g x) (scale e ha) := by
  have eq {q} (h : q ∈ e.source) : j (scale e ha) q = a • j e q := by
    rw [scale, post_j ce.cd h _ (a • 1), smul_mul_assoc, one_mul]
    rw [map_smul, matCL_one]
    exact (hasFDerivAt_id _).const_smul a
  refine ⟨post_cd ce.cd (contDiff_id.const_smul a) (contDiff_id.const_smul a⁻¹),
    fun h => ?_, fun h => ?_⟩
  · rw [eq h, Matrix.det_smul]
    exact mul_pos (pow_pos ha _) (ce.pos h)
  · rw [push, eq h, Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_inv_smul₀ ha.ne', mul_smul_comm, smul_mul_assoc,
      smul_inv_smul₀ ha.ne']
    exact ce.round h

end

/-!
## Almost orthonormal charts compatible with volume

Construct a smooth cometric as a finite sum of cutoff flat metrics.
Choose local volume coordinates by integrating its density along one
coordinate; a unimodular linear change aligns the metric at one point.
-/

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Matrix

variable {M : Mfd 3} {e f : Chart M} {p : M}

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

private def Tensor (g : M → Sq) : Prop :=
  ∀ (f : Chart M), IsChart M ∞ f → ∀ x ∈ f.target,
    ContDiffAt ℝ ∞ (push f g ∘ f.symm) x

private theorem smooth_cross (ce : IsChart M ∞ e) (cf : IsChart M ∞ f)
    {x} (hf : x ∈ f.target) (he : f.symm x ∈ e.source) :
    ContDiffAt ℝ ∞ (fun y => j f (f.symm y) * ji e (f.symm y)) x := by
  have h := cross_cd ce cf (e.map_source he)
    (by rw [e.left_inv he]; exact f.map_target hf)
  have h' : ContDiffAt ℝ ∞ (jacmat (f ∘ e.symm)) ((e ∘ f.symm) x) := h.jacmat (by simp)
  apply (h'.comp x (cross_cd cf ce hf he)).congr_of_eventuallyEq
  filter_upwards [f.open_target.eventually_mem hf, (f.continuousAt_symm hf).eventually
    (e.open_source.eventually_mem he)] with y hf he
  exact (cross_jac ce cf he (f.map_target hf)).symm

private theorem piece (reg : Reg M ∞) (x : M) :
    ∃ g : M → Sq, Tensor g ∧ (∀ q, (g q).PosSemidef) ∧ (∀ᶠ q in 𝓝 x, (g q).PosDef) := by
  let e := M.chart x
  have ce := reg.isChart x
  obtain ⟨b, cd, pos, one, supp, _⟩ :=
    M.exists_bump (e.open_source.mem_nhds (M.mem x))
  refine ⟨fun q => b q • (ji e q * (ji e q)ᵀ), ?_, ?_, ?_⟩
  · intro f cf y hy
    by_cases h : f.symm y ∈ tsupport b
    · have B : ContDiffAt ℝ ∞ (b ∘ f.symm) y := cd le_rfl (cf.symm_cdAt hy)
      have C := smooth_cross ce cf hy (supp h)
      simpa only [Function.comp_def, push, transpose_mul, mul_smul_comm, smul_mul_assoc,
        _root_.mul_assoc] using B.fun_smul (C.matrix_mul C.matrix_transpose)
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [(f.continuousAt_symm hy).eventually
        (notMem_tsupport_iff_eventuallyEq.mp h)] with z hz
      simp [push, show b (f.symm z) = 0 from hz]
  · intro q
    exact (by simpa using posSemidef_self_mul_conjTranspose (ji e q) :
      (ji e q * (ji e q)ᵀ).PosSemidef).smul (pos q).1
  · filter_upwards [one, e.open_source.eventually_mem (M.mem x)] with q eq hq
    have bq : 0 < b q := by rw [eq]; exact zero_lt_one
    have unit : IsUnit (ji e q) := IsUnit.of_mul_eq_one _
      ((ce.of_le (by simp)).jac_left_inv hq)
    apply PosDef.smul _ bq
    simpa using PosDef.one.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit unit)

private theorem cometric [CompactSpace M] (reg : Reg M ∞) :
    ∃ g : M → Sq, Tensor g ∧ ∀ p, (g p).PosDef := by
  classical
  choose G tensor semi pos using piece reg
  obtain ⟨s, _, h⟩ := isCompact_univ.elim_nhds_subcover (fun x => {p | (G x p).PosDef})
    (fun x _ => pos x)
  refine ⟨fun p => ∑ x ∈ s, G x p, ?_, ?_⟩
  · intro f cf p hp
    simpa only [Function.comp_def, push, Finset.mul_sum, Finset.sum_mul] using
      (ContDiffAt.sum (s := s) (fun x _ => tensor x f cf p hp))
  · intro p
    obtain ⟨x, hx, pos⟩ := mem_iUnion₂.mp (h (mem_univ p))
    dsimp only
    rw [← Finset.add_sum_erase _ _ hx]
    exact PosDef.add_posSemidef pos (posSemidef_sum _ (fun y _ => semi y p))

open Function in
private theorem primitive {g : X → ℝ} (cg : ContDiff ℝ ∞ g) :
    ∃ h : X → X, ContDiff ℝ ∞ h ∧ ∀ x, (jacmat h x).det = g x := by
  have upd : ContDiff ℝ ∞ (fun z : X × ℝ => update z.1 0 z.2) := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = 0
    · simp only [hi, update_self]
      exact contDiff_snd
    · simp only [update_of_ne hi]
      exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
  let I x := ∫ t in 0..x 0, g (update x 0 t)
  have cI : ContDiff ℝ ∞ I := contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_const.integral (contDiff_apply ℝ ℝ 0).contDiffAt
      (fun _ _ => (cg.comp upd).contDiffAt) (by simp)
  let h x := update x 0 (I x)
  have ch : ContDiff ℝ ∞ h := upd.comp (contDiff_id.prodMk cI)
  refine ⟨h, ch, fun x => ?_⟩
  have dh := ch.differentiable (by simp) x
  have row i k (hi : i ≠ 0) : jacmat h x i k = if i = k then 1 else 0 := by
    rw [jacmat_apply, ← pd_apply dh]
    simp only [h, update_of_ne hi, pd_proj]
  rw [det_fin_three]
  simp [row]
  rw [jacmat_apply, ← pd_apply dh]
  simp only [h, update_self]
  have d := (cI.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (x 0) (hasDerivAt_update x 0 _) (update_eq_self _ _).symm
  apply d.unique
  have c : Continuous (fun t => g (update x 0 t)) :=
    (cg.comp upd).continuous.comp (continuous_const.prodMk continuous_id)
  simpa [Function.comp_def, I] using intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable 0 (x 0)) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

private theorem push_pos {g : M → Sq} (pos : (g p).PosDef)
    (ce : IsChart M ∞ e) (he : p ∈ e.source) : (push e g p).PosDef := by
  have unit : IsUnit (j e p) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ((ce.of_le (by simp)).det_jac_ne he))
  simpa [push] using pos.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit unit)

private theorem realize {f : M → X} {s : Set M} (hs : s ∈ 𝓝 p)
    (cd : ∀ q ∈ s, CdAt M (flat 3) ∞ f q)
    (det : ∀ q ∈ s, (jac M (flat 3) f q).det ≠ 0) :
    ∃ e : Chart M, p ∈ e.source ∧ e.source ⊆ s ∧ IsChart M ∞ e ∧ f = e := by
  have hp := mem_of_mem_nhds hs
  obtain ⟨e, he, rfl, _⟩ := (cd p hp).local_inverse' (by simp) (det p hp)
  have sub : (e.restr s).source ⊆ s := fun _ h => interior_subset h.2
  have c : CdOn M (flat 3) ∞ (e.restr s) (e.restr s).source :=
    fun q h => (cd q (sub h)).cdWithinAt
  exact ⟨e.restr s, ⟨he, mem_interior_iff_mem_nhds.mpr hs⟩, sub,
    ⟨c, c.symm (by simp) (fun q h => det q (sub h))⟩, rfl⟩

private theorem coordinates (reg : Reg M ∞) (ori : Oriented M)
    {g : M → Sq} (tensor : Tensor g) (pos : ∀ p, (g p).PosDef) (p : M) :
    ∃ f : Chart M, p ∈ f.source ∧ IsChart M ∞ f ∧
      ∀ q ∈ f.source, 0 < (j f q).det ∧ (push f g q).det = 1 := by
  let e := M.chart p
  have ce := reg.isChart p
  have he : p ∈ e.source := M.mem p
  let D q := (push e g q).det
  have dp q (h : q ∈ e.source) : 0 < D q := (push_pos (pos q) ce h).det_pos
  have cd : ContDiffOn ℝ ∞ (fun x => (√(D (e.symm x)))⁻¹) e.target := by
    intro x hx
    have d := dp _ (e.map_target hx)
    exact (((tensor e ce x hx).matrix_det.sqrt d.ne').inv
      (Real.sqrt_pos.mpr d).ne').contDiffWithinAt
  obtain ⟨_, c, eq⟩ := PDE.exists_global_contDiff le_rfl isClosed_singleton e.open_target
    (singleton_subset_iff.mpr (e.map_source he)) cd
  obtain ⟨h, ch, det⟩ := primitive c
  let A q := jacmat h (e q)
  let s := {q | q ∈ e.source ∧ (A q).det = (√(D q))⁻¹}
  have hs : s ∈ 𝓝 p := by
    filter_upwards [e.open_source.eventually_mem he, (e.continuousAt he).eventually
      (eq _ rfl)] with q he eq
    refine ⟨he, (det _).trans (eq.trans ?_)⟩
    rw [e.left_inv he]
  have C x : CdAt (flat 3) (flat 3) ∞ h x := cdAt_flat_iff.mpr ch.contDiffAt
  have J q (hq : q ∈ s) : jac M (flat 3) (h ∘ e) q = A q * j e q :=
    jac_comp (N := flat 3) q ((C _).of_le (by simp)) ((ce.cdAt hq.1).of_le (by simp))
  have jp q (hq : q ∈ s) : 0 < (jac M (flat 3) (h ∘ e) q).det := by
    rw [J q hq, det_mul, hq.2]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (dp q hq.1))) (ori _ _ hq.1)
  obtain ⟨f, hp, sub, cf, ef⟩ := realize hs (fun q hq => (C _).comp q (ce.cdAt hq.1))
    (fun q hq => (jp q hq).ne')
  rw [ef] at jp J
  refine ⟨f, hp, cf, fun q hq => ⟨jp q (sub hq), ?_⟩⟩
  rw [push_change g (J q (sub hq)).symm, det_mul, det_mul, det_transpose, (sub hq).2]
  change (√(D q))⁻¹ * D q * (√(D q))⁻¹ = 1
  have d := dp q (sub hq).1
  field_simp
  rw [Real.sq_sqrt d.le]

private theorem round : ∀ᶠ A : Sq in 𝓝 1, Round A := by
  have H : ∀ᶠ A : Sq in 𝓝 1, ∀ v ∈ Metric.sphere (0 : X) 1,
      0.995 * (v ⬝ᵥ v) < v ⬝ᵥ A *ᵥ v ∧ v ⬝ᵥ A *ᵥ v < 1.005 * (v ⬝ᵥ v) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have pos : 0 < v ⬝ᵥ v := by
      have : v ≠ 0 := by rintro rfl; simp at hv
      simpa using dotProduct_star_self_pos_iff.mpr this
    have c₁ : Continuous (fun z : Sq × X => z.2 ⬝ᵥ z.2) := by fun_prop
    have c₂ : Continuous (fun z : Sq × X => z.2 ⬝ᵥ z.1 *ᵥ z.2) := by fun_prop
    exact (((c₁.const_mul _).continuousAt).eventually_lt c₂.continuousAt
      (by simp; linarith)).and (c₂.continuousAt.eventually_lt
        (c₁.const_mul _).continuousAt (by simp; linarith))
  filter_upwards [H] with A h v
  by_cases hv : v = 0
  · simp [hv]
  let r := ‖v‖
  let w := r⁻¹ • v
  have nr : r ≠ 0 := norm_ne_zero_iff.mpr hv
  obtain ⟨l,u⟩ := h w (by simp [w, norm_smul, r, hv])
  rw [← show r • w = v from smul_inv_smul₀ nr v]
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left l.le (sq_nonneg r)]
  · linarith [mul_le_mul_of_nonneg_left u.le (sq_nonneg r)]

open scoped MatrixOrder in
private theorem normalize {G : Sq} (pos : G.PosDef) (det : G.det = 1) :
    ∃ A : Sq, A.det = 1 ∧ A * G * Aᵀ = 1 := by
  let B := CFC.sqrt G
  have sq : B * B = G := by
    rw [← _root_.sq]
    exact CFC.sq_sqrt G pos.posSemidef.nonneg
  have sym : Bᵀ = B := by
    simpa using (CFC.sqrt_nonneg G).posSemidef.isHermitian.eq
  have one : B.det = 1 := by simp [B, pos.posSemidef.det_sqrt, det]
  have unit : IsUnit B.det := by simp [one]
  refine ⟨B⁻¹, by simp [one], ?_⟩
  rw [transpose_nonsing_inv, sym]
  calc
    _ = B⁻¹ * (B * B) * B⁻¹ := by rw [sq]
    _ = 1 := by rw [← _root_.mul_assoc _ _ B, nonsing_inv_mul _ unit, one_mul,
      mul_nonsing_inv _ unit]

theorem good_cover [CompactSpace M] (reg : Reg M ∞) (ori : Oriented M) :
    ∃ g : M → Sq, ∀ p : M, ∃ e : Chart M, Good g e ∧ p ∈ e.source := by
  obtain ⟨g, tensor, pos⟩ := cometric reg
  refine ⟨g, fun p => ?_⟩
  obtain ⟨f, hp, cf, det⟩ := coordinates reg ori tensor pos p
  obtain ⟨A, one, norm⟩ := normalize (push_pos (pos p) cf hp) (det p hp).2
  let L := (SpecialLinearGroup.toLin' ⟨A,one⟩).toContinuousLinearEquiv
  let e := f.transHomeomorph L.toHomeomorph
  have ce : IsChart M ∞ e := post_cd cf L.contDiff L.symm.contDiff
  have eq {q} (h : q ∈ e.source) : j e q = A * j f q :=
    post_j cf h _ _ L.hasFDerivAt
  let s := {x | Round (push e g (e.symm x))}
  have hs : s ∈ 𝓝 (e p) := by
    have c := (tensor e ce _ (e.map_source hp)).continuousAt.tendsto
    rw [Function.comp_apply, e.left_inv hp, push_change g (eq hp).symm, norm] at c
    exact c.eventually round
  refine ⟨clip e s, ⟨clip_cd ce s, fun {q} h => ?_, fun {q} h => ?_⟩,
    hp, mem_interior_iff_mem_nhds.mpr hs⟩
  · change 0 < (j e q).det
    rw [eq h.1, det_mul, one, one_mul]
    exact (det _ h.1).1
  · have hq : Round (push e g (e.symm (e q))) :=
      show e q ∈ s from interior_subset h.2
    rw [e.left_inv h.1] at hq
    refine ⟨?_, hq⟩
    change (push e g q).det = _
    rw [push_change g (eq h.1).symm, det_mul, det_mul, det_transpose, one,
      (det _ h.1).2, one_mul, one_mul]

end

/-!
## Tiny equal-sized charts with extendable overlap maps

Given a compatible cover, refine so each pair of patches interacts
via an exact global diffeomorphism (and isotopy). Local construction
near any point-pair, then tube lemma across the product.
-/

section

open Metric

variable {M : Mfd 3}

/-- `I` identifies the copies pointwise with no false crossings. -/
def Link (e f : Chart M) (I : Iso) : Prop :=
  ∀ p ∈ e.source, ∀ q ∈ f.source, I.f 1 (e p) = f q ↔ p = q

structure Frame (M : Mfd 3) where
  n : ℕ
  patch : Fin n → Chart M
  g : M → Sq
  good (i) : Good g (patch i)
  c : Fin n → X
  r : ℝ
  hr : 0 < r
  target (i) : (patch i).target = ball (c i) r
  pref : M → Fin n
  onto : Function.Surjective pref
  mem (p) : p ∈ (patch (pref p)).source
  inner (p) : patch (pref p) p ∈ ball (c (pref p)) (r/4)

variable {g : M → Sq} {e f : Chart M} {p q : M}

private theorem local_pair (ce : Good g e) (cf : Good g f)
    (hp : p ∈ e.source) (hq : q ∈ f.source) :
    ∃ I : Iso, ∀ᶠ z : M × M in 𝓝 (p,q), I.f 1 (e z.1) = f z.2 ↔ z.1 = z.2 := by
  by_cases same : p = q
  · subst q
    have cd : ∀ᶠ x in 𝓝 (e p), ContDiffAt ℝ ∞ (f ∘ e.symm) x := by
      have hs : e.symm (e p) ∈ f.source := by rwa [e.left_inv hp]
      filter_upwards [e.open_target.eventually_mem (e.map_source hp),
        (e.continuousAt_symm (e.map_source hp)).eventually
          (f.open_source.eventually_mem hs)] with x hx hs using
          cross_cd ce.cd cf.cd hx hs
    obtain ⟨I, eq⟩ := extend_germ cd (ce.cross_det cf hp hq)
    refine ⟨I, ?_⟩
    have h : ∀ᶠ y in 𝓝 p, y ∈ f.source ∧ I.f 1 (e y) = f y := by
      filter_upwards [e.open_source.eventually_mem hp, f.open_source.eventually_mem hq,
        (e.continuousAt hp).eventually eq] with y he hf eq
      exact ⟨hf, eq.trans (congrArg f (e.left_inv he))⟩
    have a : Tendsto Prod.fst (𝓝 (p,p)) (𝓝 p) := continuous_fst.continuousAt
    have b : Tendsto Prod.snd (𝓝 (p,p)) (𝓝 p) := continuous_snd.continuousAt
    filter_upwards [a.eventually h, b.eventually h] with z h₁ h₂
    rw [h₁.2]
    exact ⟨f.injOn h₁.1 h₂.1, congrArg f⟩
  · obtain ⟨x,hx⟩ := exists_ne (f q)
    obtain ⟨I,hI⟩ := extend_translate (isCompact_singleton (x := e p)) (x - e p)
    refine ⟨I, ?_⟩
    have a : ContinuousAt (fun z : M × M => I.f 1 (e z.1)) (p,q) :=
      (I.continuous 1).continuousAt.comp ((e.continuousAt hp).comp continuousAt_fst)
    have b : ContinuousAt (fun z : M × M => f z.2) (p,q) :=
      (f.continuousAt hq).comp continuousAt_snd
    have ne : I.f 1 (e p) ≠ f q := by rw [hI _ rfl, add_sub_cancel]; exact hx
    have sep : ∀ᶠ z in 𝓝 (p,q), z.1 ≠ z.2 :=
      (continuousAt_fst.ne_iff_eventually_ne continuousAt_snd).mp same
    filter_upwards [(a.ne_iff_eventually_ne b).mp ne, sep]
      with z h k using iff_of_false h k

private def disk (e : Chart M) (p : M) (r : ℝ) := clip e (ball (e p) r)

private theorem tiny (hp : p ∈ e.source) {s : Set M} (hs : s ∈ 𝓝 p)
    {Z : Type} {l : Filter Z} {a : Z → M} {b : Z → ℝ}
    (ap : Tendsto a l (𝓝 p)) (b0 : Tendsto b l (𝓝 0)) :
    ∀ᶠ z in l, (disk e (a z) (b z)).source ⊆ s ∧
      (disk e (a z) (b z)).target = ball (e (a z)) (b z) := by
  have h := e.map_source hp
  obtain ⟨δ,δpos,hδ⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds h)
    ((e.continuousAt_symm h) (show s ∈ 𝓝 (e.symm (e p)) by rwa [e.left_inv hp])))
  have ea : Tendsto (fun z => e (a z)) l (𝓝 (e p)) := (e.continuousAt hp).tendsto.comp ap
  have close : ∀ᶠ z in l, dist (e (a z)) (e p) + b z < δ :=
    ((ea.dist tendsto_const_nhds).add b0).eventually (gt_mem_nhds (by simpa))
  filter_upwards [close] with z hz
  have sub : ball (e (a z)) (b z) ⊆ e.target ∩ (e.symm ⁻¹' s) :=
    (ball_subset_ball' (by rw [add_comm]; exact hz.le)).trans hδ
  constructor
  · intro q hq
    have v : e.symm (e q) ∈ s := (sub (interior_subset hq.2)).2
    rwa [e.left_inv hq.1] at v
  · change e.target ∩ interior (ball _ _) = _
    rw [isOpen_ball.interior_eq, inter_eq_self_of_subset_right
      (sub.trans inter_subset_left)]

private def OK (e f : Chart M) (r : ℝ) (p q : M) : Prop :=
  (disk e p r).target = ball (e p) r ∧ ∃ I, Link (disk e p r) (disk f q r) I

private theorem uniform (ce : Good g e) (cf : Good g f)
    {K L : Set M} (kc : IsCompact K) (lc : IsCompact L)
    (ke : K ⊆ e.source) (lf : L ⊆ f.source) :
    ∀ᶠ r in 𝓝 0, ∀ z ∈ K ×ˢ L, OK e f r z.1 z.2 := by
  apply (kc.prod lc).eventually_forall_of_forall_eventually
  rintro ⟨p,q⟩ ⟨hp,hq⟩
  obtain ⟨I,h⟩ := local_pair ce cf (ke hp) (lf hq)
  obtain ⟨s,hs,t,ht,sub⟩ := mem_nhds_prod_iff.mp h
  let l := 𝓝 ((0 : ℝ), p, q)
  have P : Tendsto (fun z => z.2.1) l (𝓝 p) := continuous_snd.fst.continuousAt
  have Q : Tendsto (fun z => z.2.2) l (𝓝 q) := continuous_snd.snd.continuousAt
  have R : Tendsto Prod.fst l (𝓝 0) := continuousAt_fst
  filter_upwards [tiny (ke hp) hs P R, tiny (lf hq) ht Q R] with z hz hz'
  exact ⟨hz.2, I, fun a ha b hb => @sub (a,b) ⟨hz.1 ha, hz'.1 hb⟩⟩

variable [CompactSpace M]

private theorem assign (cover : ∀ p, ∃ e : Chart M, Good g e ∧ p ∈ e.source) :
    ∃ (E : M → Chart M) (r : ℝ), 0 < r ∧ (∀ p, Good g (E p)) ∧
      (∀ p, p ∈ (E p).source) ∧ ∀ p q, OK (E p) (E q) r p q := by
  choose e ce mem using cover
  choose K kc kn sub using fun p =>
    exists_compact_subset (e p).open_source (mem p)
  obtain ⟨s, _, h⟩ := isCompact_univ.elim_nhds_subcover K (fun p _ => mem_interior_iff_mem_nhds.mp (kn p))
  have ev : ∀ᶠ r in 𝓝 0, ∀ i j : ↥s, ∀ z ∈ K i ×ˢ K j, OK (e i) (e j) r z.1 z.2 := by
    simpa only [eventually_all] using (fun i j : ↥s =>
      uniform (ce i) (ce j) (kc i) (kc j) (sub i) (sub j))
  obtain ⟨r,hr,ok⟩ := (eventually_mem_nhdsWithin.and (ev.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  choose i hi hp using fun p => mem_iUnion₂.mp (h (mem_univ p))
  exact ⟨fun p => e (i p), r, hr, fun _ => ce _, fun p => sub _ (hp p),
    fun p q => ok ⟨_,hi p⟩ ⟨_,hi q⟩ (p,q) ⟨hp p,hp q⟩⟩

def Frame.Linked (F : Frame M) : Prop :=
  ∀ i j, ∃ I, Link (F.patch i) (F.patch j) I

theorem linked_cover (cover : ∀ p, ∃ e : Chart M, Good g e ∧ p ∈ e.source) :
    ∃ F : Frame M, F.Linked := by
  classical
  obtain ⟨E,r,hr,ce,mem,ok⟩ := assign cover
  let P p := disk (E p) p r
  let c (p : M) := E p p
  let s p := (P p).source ∩ ((P p) ⁻¹' ball (c p) (r/4))
  have hs (p) : s p ∈ 𝓝 p := by
    have h : p ∈ (P p).source :=
      ⟨mem p, mem_interior_iff_mem_nhds.mpr (ball_mem_nhds _ hr)⟩
    exact inter_mem ((P p).open_source.mem_nhds h)
      ((P p).continuousAt h (ball_mem_nhds _ (by positivity : 0 < r/4)))
  obtain ⟨t, _, cov⟩ := isCompact_univ.elim_nhds_subcover s (fun p _ => hs p)
  choose a ha good using fun p => mem_iUnion₂.mp (cov (mem_univ p))
  have : Finite (range a) := (t.finite_toSet.subset (range_subset_iff.mpr ha)).to_subtype
  let b := Finite.equivFin (range a)
  let y i := (b.symm i).1
  let u := b ∘ rangeFactorization a
  have sel (p) : p ∈ s (y (u p)) := by
    simp only [y, u, Function.comp_apply, Equiv.symm_apply_apply]
    exact good p
  let F : Frame M := {
    n := Nat.card (range a)
    patch := fun i => P (y i)
    g := g
    good := fun i => (ce (y i)).clip_good _
    c := fun i => c (y i)
    r := r
    hr := hr
    target := fun i => (ok (y i) (y i)).1
    pref := u
    onto := b.surjective.comp rangeFactorization_surjective
    mem := fun p => (sel p).1
    inner := fun p => (sel p).2 }
  exact ⟨F, fun i j => (ok (y i) (y j)).2⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas
