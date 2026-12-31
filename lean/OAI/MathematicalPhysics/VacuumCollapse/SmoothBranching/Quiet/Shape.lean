module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Updating quiet cap shapes

Cf. Ak1; also geometry used in Rg. In particular we prove pole
persistence for the weak hypothesis of uniform control of a frame
connection and a parallel null tractor, not requiring vacuum or
any curvature control.

* For `Pole`, given perturbations, the middle slot `n` of the tractor
  is actually C¹-controlled. Thus we can update the vertex as its
  zero by implicit functions. In a ball the nonnegative scale makes
  the gradient causal (parallelism gives a null-norm identity with
  good coefficient). So the time component then distinguishes the
  cone branches. Outside, it suffices to impose nonnegative scale
  and time. We carve the new compactum using these inequalities.
* For geometric stability, we abstract the analytic solution
  properties: fields converging through the old cap, and vacuum (or
  frame structure) only on buffers of outflow type where the constraints
  are available. `Buffer.past` covers the past case.
  For the future, `swept` carves using also an outgoing defining
  function of the new face to control the aperture. This already
  handles `Widen`. Finally, `Buffer.future` constructs that function
  by optical perturbation along the old generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan CEFE Coord _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Reading derivatives

Write the coframe as `e`, tractor as `(Ω, n, s)`, grading part as
`λ`. Read off `∂Ω = eᵀη n - Ω λ`. Hence
`g(grad Ω, grad Ω) = - Ω Q` with `Q` positive near a past vertex.
All quantities here, including `∂n`, are controlled from the given
frame data by continuous formulas.
-/

namespace FrameAt

variable {c : Cap} {u : V 4 → FrameData} {p : V 4}

def E (z : FrameData) := legsMat (legs z.2)
def G (z : FrameData) := pull (eta 4) (E z)
def L (z : FrameData) : V 4 := fun i => (z.2 i).lam

def N (z : FrameData) := z.1.n
def O (z : FrameData) := z.1.Ω
def S (z : FrameData) := z.1.s
def DN (z : FrameData) : Mat 4 4 :=
  Matrix.of fun a i => -(((z.2 i).act z.1).n a)

def DO (z : FrameData) : V 4 :=
  (E z)ᵀ *ᵥ eta 4 *ᵥ N z - O z • L z

def Vect (z : FrameData) := (G z)⁻¹ *ᵥ DO z
def W (z : FrameData) := (G z)⁻¹ *ᵥ L z

def Q (z : FrameData) : ℝ :=
  2 * S z + bil (G z) (Vect z) (W z) + bil (G z) (W z) (Vect z) +
    O z * bil (G z) (W z) (W z)

section
variable {z : FrameData}

lemma cd_N : ContDiffAt ℝ 2 N z := contDiffAt_id.fst.snd.fst
lemma cd_O : ContDiffAt ℝ 2 O z := contDiffAt_id.fst.fst
lemma cd_S : ContDiffAt ℝ 2 S z := contDiffAt_id.fst.snd.snd
lemma cd_A (i) : ContDiffAt ℝ 2 (fun z => z.2 i) z := contDiffAt_pi.mp contDiffAt_id.snd i

lemma cd_Ei (i) : ContDiffAt ℝ 2 (fun z => (z.2 i).e) z := (cd_A i).snd.fst

lemma cd_E : ContDiffAt ℝ 2 E z :=
  contDiffAt_matrix.mpr fun a i => contDiffAt_pi.mp (cd_Ei i) a

lemma cd_L : ContDiffAt ℝ 2 L z := contDiffAt_pi.mpr fun i => (cd_A i).fst

lemma act (z : FrameData) (i) :
    ((z.2 i).act z.1).n =
      O z • (z.2 i).p + (z.2 i).γ.mat *ᵥ N z + S z • (z.2 i).e := by
  rw [LorAlg.mat_mulVec]
  rfl

lemma cd_DN : ContDiffAt ℝ 2 DN z := by
  rw [contDiffAt_matrix]
  intro a i
  have h : ContDiffAt ℝ 2 (fun z => ((z.2 i).act z.1).n) z := by
    simp only [act]
    exact ((cd_O.smul (cd_A i).snd.snd.fst).add
      ((LorAlg.cd_mat (cd_A i).snd.snd.snd).matrix_mulVec cd_N)).add (cd_S.smul (cd_Ei i))
  exact (contDiffAt_pi.mp h a).neg

lemma cd_G : ContDiffAt ℝ 2 G z := contDiffAt_const.pull cd_E

lemma cd_DO : ContDiffAt ℝ 2 DO z :=
  (cd_E.matrix_transpose.matrix_mulVec (contDiffAt_const.matrix_mulVec cd_N)).sub
    (cd_O.smul cd_L)

lemma cd_Vect (h : (G z).det ≠ 0) : ContDiffAt ℝ 2 Vect z :=
  (cd_G.matrix_inv h).matrix_mulVec cd_DO

lemma continuousAt_Q (h : (G z).det ≠ 0) : ContinuousAt Q z :=
  have hv := (cd_Vect h).continuousAt
  have hw : ContinuousAt W z := ((cd_G.matrix_inv h).matrix_mulVec cd_L).continuousAt
  have g : ContinuousAt G z := cd_G.continuousAt
  (((continuousAt_const.mul cd_S.continuousAt).add (g.bil hv hw)).add
    (g.bil hw hv)).add (cd_O.continuousAt.mul (g.bil hw hw))

end

lemma par_slot (h : FrameAt c u p) (i) :
    pd i (fun q => (u q).1) p = -((u p).2 i).act (u p).1 :=
  eq_neg_of_add_eq_zero_left (congrFun h.parallel i)

lemma dn (h : FrameAt c u p) (i) :
    pd i (N ∘ u) p = -(((u p).2 i).act (u p).1).n := by
  have d := (h.cd.differentiableAt (by decide)).fst
  exact (pd_fst d.snd).trans ((congrArg Prod.fst (pd_snd d)).trans
    (congrArg Tcr.n (h.par_slot i)))

lemma jac (h : FrameAt c u p) : jacmat (N ∘ u) p = DN (u p) := by
  ext a i
  rw [jacmat_apply, h.dn]
  rfl

lemma detG (h : FrameAt c u p) : (G (u p)).det ≠ 0 := by
  rw [← show c.g p = G (u p) from h.metric]
  exact h.sliced.det_ne

lemma detE (h : FrameAt c u p) : (E (u p)).det ≠ 0 := by
  have h := h.detG
  rw [G, det_pull] at h
  exact fun e => h (by rw [e]; simp)

def Holds (c : Cap) (u : V 4 → FrameData) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, FrameAt c u q

namespace Holds
variable (h : Holds c u p)
include h

lemma here : FrameAt c u p := Eventually.self_of_nhds h

lemma scale : c.Ω =ᶠ[𝓝 p] O ∘ u := Eventually.mono h fun _ e => e.Ω

lemma cd : ContDiffAt ℝ 2 c.Ω p :=
  (cd_O.comp p h.here.cd).congr_of_eventuallyEq h.scale

lemma dscale (i) : pd i c.Ω p =
    bil (eta 4) ((u p).2 i).e (N (u p)) - c.Ω p * L (u p) i := by
  rw [h.scale.pd_eq, h.here.Ω, mul_comm, ← mdot_eq_bil, ← neg_sub]
  exact (pd_fst (h.here.cd.differentiableAt (by decide)).fst).trans
    (congrArg Tcr.Ω (h.here.par_slot i))

lemma dscale_vec : grad c.Ω p = DO (u p) := by
  funext i
  rw [grad, dscale h, h.here.Ω]
  rfl

lemma gradient : gradUp c.g c.Ω p = Vect (u p) := by
  change (c.g p)⁻¹ *ᵥ grad c.Ω p = _
  rw [h.dscale_vec, h.here.metric]
  rfl

lemma coframe :
    E (u p) *ᵥ (Vect (u p) + O (u p) • W (u p)) = N (u p) := by
  rw [Vect, W, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, DO, sub_add_cancel]
  obtain ⟨v, e⟩ := mulVec_surjective_iff_det_ne.mpr h.here.detE (N (u p))
  rw [← e, Matrix.mulVec_mulVec _ _ (eta 4), Matrix.mulVec_mulVec _ _ (E _),
    ← pull, ← G, inv_mulVec_mulVec₀ h.here.detG]

lemma null :
    bil (c.g p) (gradUp c.g c.Ω p) (gradUp c.g c.Ω p) = -(c.Ω p * Q (u p)) := by
  let z := u p
  have m : O z * S z + mdot (N z) (N z) + S z * O z = 0 := h.here.norm
  rw [mdot_eq_bil, ← h.coframe, ← bil_pull, ← G,
    bil_add_left, bil_add_right, bil_add_right, bil_smul_left, bil_smul_right,
    bil_smul_left, bil_smul_right] at m
  rw [h.gradient, h.here.Ω, h.here.metric]
  change bil (G z) (Vect z) (Vect z) = -(O z * Q z)
  change O z * S z + _ + S z * O z = 0 at m
  rw [Q]
  linear_combination m

lemma helpers (ho : c.Ω p = 0) :
    O (u p) = 0 ∧ E (u p) *ᵥ gradUp c.g c.Ω p = N (u p) := by
  have o := h.scale.eq_of_nhds.symm.trans ho
  change O _ = 0 at o
  refine ⟨o, ?_⟩
  rw [h.gradient, ← h.coframe, o, zero_smul, add_zero]

lemma q_vert (ho : c.Ω p = 0) (hv : gradUp c.g c.Ω p = 0) : Q (u p) = 2 * S (u p) := by
  rw [Q, (h.helpers ho).1, ← h.gradient, hv, bil_zero_left, bil_zero_right,
    zero_mul, add_zero, add_zero, add_zero]

lemma dn_vert (ho : c.Ω p = 0) (hn : N (u p) = 0) (i) :
    pd i (N ∘ u) p = (-S (u p)) • ((u p).2 i).e := by
  rw [h.here.dn, act, (h.helpers ho).1, hn, zero_smul, Matrix.mulVec_zero, zero_add, zero_add, neg_smul]

lemma hess_vert (ho : c.Ω p = 0) (hn : N (u p) = 0) :
    hessian c.g c.Ω p = (-S (u p)) • c.g p := by
  have hz i : pd i c.Ω p = 0 := by rw [h.dscale, hn, ho, bil_zero_right, zero_mul, sub_zero]
  ext i j
  let e q := ((u q).2 j).e
  let l q := L (u q) j
  have de : DifferentiableAt ℝ e p := ((cd_Ei j).comp p h.here.cd).differentiableAt (by decide)
  have dl : DifferentiableAt ℝ l p :=
    ((contDiffAt_pi.mp cd_L j).comp p h.here.cd).differentiableAt (by decide)
  have do' := h.cd.differentiableAt (by decide)
  have dn := (cd_N.comp p h.here.cd).differentiableAt (by decide)
  have f := differentiableAt_const (𝕜 := ℝ) (x := p) (eta 4)
  have eqn : pd j c.Ω =ᶠ[𝓝 p] fun q =>
      bil (eta 4) (e q) ((N ∘ u) q) - c.Ω q * l q :=
    (eventually_eventually_nhds.mpr h).mono fun _ h => Holds.dscale h j
  simp only [hessian, Matrix.of_apply, hz, mul_zero, Finset.sum_const_zero, sub_zero,
    Matrix.smul_apply, smul_eq_mul]
  rw [eqn.pd_eq, pd_fun_sub (f.bil de dn) (do'.fun_mul dl), pd_bil f de dn,
    pd_fun_mul do' dl, hz, ho, zero_mul, zero_mul, zero_add, sub_zero, h.dn_vert ho hn,
    Function.comp_apply, hn, bil_zero_right, bil_zero_right, zero_add, zero_add, bil_smul_right,
    h.here.sliced.isSymm.apply j i, h.here.metric, pull_apply]
  rfl

lemma old_vertex {K} (s : PastShape c K p) :
    N (u p) = 0 ∧ 0 < S (u p) ∧ 0 < Q (u p) := by
  have hv : gradUp c.g c.Ω p = 0 := by
    change (c.g p)⁻¹ *ᵥ grad c.Ω p = _
    rw [grad_zero s.crit, Matrix.mulVec_zero]
  have hn : N (u p) = 0 := by rw [← (h.helpers s.Ω_zero).2, hv, Matrix.mulVec_zero]
  obtain ⟨b, hb, he⟩ := s.hess
  rw [h.hess_vert s.Ω_zero hn] at he
  have ne : c.g p ≠ 0 := fun h0 => h.here.sliced.det_ne (by rw [h0, Matrix.det_zero])
  have e := smul_left_injective ℝ ne he
  subst b
  rw [neg_neg_iff_pos] at hb
  exact ⟨hn, hb, (h.q_vert s.Ω_zero hv).symm ▸ mul_pos two_pos hb⟩

lemma jac_inv (ho : c.Ω p = 0) (hn : N (u p) = 0) (hs : 0 < S (u p)) :
    (fderiv ℝ (N ∘ u) p).IsInvertible := by
  have e : jacmat (N ∘ u) p = (-S (u p)) • E (u p) := by
    ext a i
    rw [jacmat_apply, h.dn_vert ho hn]
    rfl
  have hd : (jacmat (N ∘ u) p).det ≠ 0 := by
    rw [e, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hs.ne')) h.here.detE
  have hi : Function.Injective (fderiv ℝ (N ∘ u) p) := by
    rw [← show Matrix.mulVec _ = ⇑(fderiv ℝ (N ∘ u) p) from funext (jacmat_mulVec _ _)]
    exact mulVec_injective_iff_det_ne.mpr hd
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (N ∘ u) p).toLinearMap hi
    ).toContinuousLinearEquiv, rfl⟩

lemma vertex (hn : N (u p) = 0) (hs : 0 < S (u p)) :
    c.Ω p = 0 ∧ gradUp c.g c.Ω p = 0 ∧ fderiv ℝ c.Ω p = 0 ∧
    ∃ b : ℝ, b < 0 ∧ hessian c.g c.Ω p = b • c.g p := by
  have m : O (u p) * S (u p) + mdot (N (u p)) (N (u p)) + S (u p) * O (u p) = 0 :=
    h.here.norm
  rw [hn, mdot_eq_bil, bil_zero_left, add_zero, mul_comm, ← two_mul] at m
  rw [mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero, or_iff_right hs.ne'] at m
  have ho := h.scale.eq_of_nhds.trans m
  have hv : gradUp c.g c.Ω p = 0 :=
    (mulVec_injective_iff_det_ne.mpr h.here.detE)
      (by rw [(h.helpers ho).2, hn, Matrix.mulVec_zero])
  exact ⟨ho, hv, ContinuousLinearMap.ext fun v => by rw [df h.here.sliced, hv, bil_zero_right]; rfl,
    -S (u p), neg_neg_iff_pos.mpr hs, h.hess_vert ho hn⟩

lemma strict (hq : 0 < Q (u p)) (hn : N (u p) ≠ 0)
    (ho : 0 ≤ c.Ω p) (ha : 0 ≤ gradUp c.g c.Ω p 0) :
    0 < gradUp c.g c.Ω p 0 := by
  refine ha.lt_of_ne' fun he => ?_
  have m := h.null
  have hv := h.here.sliced.spacelikeTime _ (m.le.trans
    (neg_nonpos.mpr (mul_nonneg ho hq.le))) he
  rw [hv, bil_zero_left, eq_comm, neg_eq_zero, mul_eq_zero, or_iff_left hq.ne'] at m
  exact hn (by rw [← (h.helpers m).2, hv, Matrix.mulVec_zero])

lemma out (ho : c.Ω p = 0) (ha : 0 < gradUp c.g c.Ω p 0) : Outflow c c.Ω p :=
  ⟨ha, by rw [h.null, ho, zero_mul, neg_zero]⟩

end Holds
end FrameAt

/-! ## Carving caps by closed inequalities -/

@[expose] public def Region (c : Cap) (H : V 4 → ℝ) (p : V 4) :=
  0 ≤ p 0 ∧ 0 ≤ c.Ω p ∧ 0 ≤ H p

def forward (p : V 4) := 𝓝[{q : V 4 | 0 ≤ q 0}] p

variable {ι : Type*} {l : Filter ι} {K : Set (V 4)} {p : V 4}

lemma eventually_forward {r : ι × V 4 → Prop} (h : ∀ᶠ z in l ×ˢ forward p, r z) :
    ∀ᶠ z in l ×ˢ 𝓝 p, 0 ≤ z.2 0 → r z := by
  obtain ⟨A, ha, S, hs, e⟩ := eventually_prod_iff.mp h
  obtain ⟨U, hu, g⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  exact eventually_prod_iff.mpr ⟨A, ha, U, hu, fun {_} a {_} b c => e a (g ⟨b, c⟩)⟩

lemma carve_region {c : Cap} {H : V 4 → ℝ} {C : ι → Cap} {H' : ι → V 4 → ℝ}
    (hK : IsCompact K) (old : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, q ∈ K ↔ Region c H q)
    (conv : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 →
      Tendsto (fun z => (C z.1).Ω z.2) (l ×ˢ forward q) (𝓝 (c.Ω q)) ∧
      Tendsto (fun z => H' z.1 z.2) (l ×ˢ forward q) (𝓝 (H q)))
    (reg : ∀ p ∈ K, ∀ᶠ z in l ×ˢ forward p,
      ContinuousAt (C z.1).Ω z.2 ∧ ContinuousAt (H' z.1) z.2) :
    ∃ S, Carved l K (fun i => Region (C i) (H' i)) S := by
  apply carve hK
  · intro p hp
    filter_upwards [old p hp, conv p hp] with q e h hn
    rcases lt_or_ge (q 0) 0 with ht | ht
    · exact (tendsto_snd.eventually ((continuous_apply 0).continuousAt.eventually
        (gt_mem_nhds ht))).mono fun _ h r => r.1.not_gt h
    have hm : min (c.Ω q) (H q) < 0 :=
      lt_of_not_ge fun hm => hn (e.mpr ⟨ht, le_min_iff.mp hm⟩)
    have neg := ((h ht).1.min (h ht).2).eventually (gt_mem_nhds hm)
    exact (eventually_forward neg).mono fun _ e r => (le_min_iff.mpr r.2).not_gt (e r.1)
  · intro p hp
    filter_upwards [eventually_forward (reg p hp)] with z h hn
    rcases lt_or_ge (z.2 0) 0 with ht | ht
    · exact ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)).mono
        fun _ h r => r.1.not_gt h
    have hm : min ((C z.1).Ω z.2) (H' z.1 z.2) < 0 :=
      lt_of_not_ge fun hm => hn ⟨ht, le_min_iff.mp hm⟩
    exact ((h ht).1.min (h ht).2).eventually (gt_mem_nhds hm) |>.mono
      fun _ h r => (le_min_iff.mpr r.2).not_gt h

/-! ## Pole update -/

namespace PoleProof

open FrameAt

structure Profile (l : Filter ι) (c : Cap) (u : V 4 → FrameData)
    (C : ι → Cap) (U : ι → V 4 → FrameData) (p : V 4) : Prop where
  old : Holds c u p
  frame : ∀ᶠ z in l ×ˢ forward p, Holds (C z.1) (U z.1) z.2
  conv : Tendsto (fun z => U z.1 z.2) (l ×ˢ forward p) (𝓝 (u p))
  bottom : ∀ᶠ z in l ×ˢ 𝓝 p, z.2 0 = 0 → (C z.1).Ω z.2 = c.Ω z.2

@[expose] public def speed (c : Cap) (p : V 4) := gradUp c.g c.Ω p 0

/-- The last defining function selects the cone branch in a ball about the vertex. -/
@[expose] public def mask (v : V 4) (r : ℝ) (c : Cap) (p : V 4) := max (dist p v - r) (speed c p)

variable {c : Cap} {C : ι → Cap} {u : V 4 → FrameData} {U : ι → V 4 → FrameData} {v : V 4} {r : ℝ}

lemma mask_near (hp : dist p v < r) :
    0 ≤ mask v r c p ↔ 0 ≤ speed c p := by
  rw [mask, le_max_iff, or_iff_right (sub_neg.mpr hp).not_ge]

lemma speed_cont (h : Holds c u p) : ContinuousAt (speed c) p := by
  have eqn : speed c =ᶠ[𝓝 p] fun q => Vect (u q) 0 :=
    (eventually_eventually_nhds.mpr h).mono fun _ h => congrFun (Holds.gradient h) 0
  exact ((continuous_apply 0).continuousAt.comp
    ((cd_Vect h.here.detG).continuousAt.comp h.here.cd.continuousAt)).congr eqn.symm

lemma mask_cont (h : Holds c u p) : ContinuousAt (mask v r c) p :=
  ((continuousAt_id.dist continuousAt_const).sub continuousAt_const).max (speed_cont h)

namespace Profile

variable (h : Profile l c u C U p)
include h

lemma scale :
    Tendsto (fun z => (C z.1).Ω z.2) (l ×ˢ forward p) (𝓝 (c.Ω p)) := by
  rw [h.old.scale.eq_of_nhds]
  exact (cd_O.continuousAt.tendsto.comp h.conv).congr'
    (h.frame.mono fun _ h => h.scale.eq_of_nhds.symm)

lemma speed_tendsto :
    Tendsto (fun z => speed (C z.1) z.2) (l ×ˢ forward p) (𝓝 (speed c p)) := by
  have g := (cd_Vect h.old.here.detG).continuousAt.tendsto.comp h.conv
  unfold speed
  rw [h.old.gradient]
  exact ((continuous_apply 0).continuousAt.tendsto.comp g).congr'
    (h.frame.mono fun _ h => congrFun h.gradient.symm 0)

lemma mask_tendsto :
    Tendsto (fun z => mask v r (C z.1) z.2) (l ×ˢ forward p) (𝓝 (mask v r c p)) :=
  (((tendsto_snd.mono_right nhdsWithin_le_nhds).dist tendsto_const_nhds).sub
    tendsto_const_nhds).max h.speed_tendsto

lemma tends_n (ht : 0 < p 0) : TendsCAt 1 l (fun i => N ∘ U i) (N ∘ u) p := by
  have e : forward p = 𝓝 p := nhdsWithin_eq_nhds.mpr
    ((continuous_apply 0).continuousAt.eventually (le_mem_nhds ht))
  have t := h.conv
  have f := h.frame
  rw [e] at t f
  have d : ∀ᶠ z in l ×ˢ 𝓝 p, ContDiffAt ℝ 2 (N ∘ U z.1) z.2 :=
    f.mono fun _ h => cd_N.comp _ h.here.cd
  have d0 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (N ∘ u) q :=
    Eventually.mono h.old fun _ h => cd_N.comp _ h.cd
  refine TendsCAt.succ (N := 0) (cd_N.continuousAt.tendsto.comp t)
    (d.mono fun _ h => h.differentiableAt (by decide))
    (d0.mono fun _ h => h.differentiableAt (by decide))
    (TendsCAt.zero ?_ (d.mono fun _ h => h.continuousAt_fderiv (by decide))
      (d0.mono fun _ h => h.continuousAt_fderiv (by decide)))
  rw [← matCL_jacmat, h.old.here.jac]
  refine ((matCL 4 4).continuous.continuousAt.tendsto.comp
    (cd_DN.continuousAt.tendsto.comp t)).congr' ?_
  filter_upwards [f] with z hz
  rw [← matCL_jacmat, hz.here.jac]
  rfl

lemma zero (s : PastShape c K p) :
    ∃ V : ι → SmoothBranching.V 4, Tendsto V l (𝓝 p) ∧
      ∀ᶠ z in l ×ˢ 𝓝 p, N (U z.1 z.2) = 0 ↔ z.2 = V z.1 := by
  obtain ⟨hn, hs, _⟩ := h.old.old_vertex s
  obtain ⟨g, g₀, t, hg, hg₀, hr, _⟩ := (h.tends_n s.time_pos).exists_inverse le_rfl
    (h.old.jac_inv s.Ω_zero hn hs)
  change (N ∘ u) p = 0 at hn
  rw [hn] at t hr
  have e := hg₀.self_of_nhds
  rw [hn] at e
  refine ⟨fun i => g i 0, e ▸ (t.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)), ?_⟩
  filter_upwards [hg, (tendsto_fst.prodMk tendsto_const_nhds).eventually hr] with z gl gr
  exact ⟨fun h => gl.symm.trans (congrArg _ h), fun h => (congrArg (N ∘ U z.1) h).trans gr⟩

end Profile

lemma zero_vertex (s : PastShape c K v) (hv : Holds c u v) :
    ∀ᶠ p in 𝓝 v, p ∈ K → p ≠ v → 0 < speed c p := by
  have hu := hv.here.cd.continuousAt
  obtain ⟨_, hs, hq⟩ := hv.old_vertex s
  filter_upwards [s.cone_iff, eventually_eventually_nhds.mpr hv,
    (cd_S.continuousAt.comp hu).eventually (lt_mem_nhds hs),
    ((continuousAt_Q hv.here.detG).comp hu).eventually (lt_mem_nhds hq)]
    with p e h hs' hq' hp hn
  obtain ⟨ho, ha⟩ := e.mp hp
  refine Holds.strict h hq' ?_ ho ha
  intro hz
  obtain ⟨ho, hv, _⟩ := Holds.vertex h hz hs'
  exact (s.scri hp hn ho).ne_zero hv

structure Masked (c : Cap) (K : Set (V 4)) (v : V 4) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < v 0
  strict {p : V 4} : p ∈ K → p ≠ v → 0 < mask v r c p
  local_iff {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, q ∈ K ↔ Region c (mask v r c) q

lemma choose (s : PastShape c K v) (hu : ∀ p ∈ K, Holds c u p) :
    ∃ r, Masked c K v r := by
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp (zero_vertex s (hu v s.vertex))
  obtain ⟨r, hr, h'⟩ := exists_between (lt_min hd s.time_pos)
  obtain ⟨hrd, hrt⟩ := lt_min_iff.mp h'
  have hm {p} (hp : p ∈ K) (hn : p ≠ v) : 0 < mask v r c p := by
    rcases lt_or_ge r (dist p v) with h | h₀
    · exact (sub_pos.mpr h).trans_le (le_max_left _ _)
    · exact (h (h₀.trans_lt hrd) hp hn).trans_le (le_max_right _ _)
  refine ⟨r, hr, hrt, hm, ?_⟩
  intro p hp
  by_cases he : p = v
  · subst p
    filter_upwards [s.cone_iff, Metric.ball_mem_nhds v hr,
      (continuous_apply 0).continuousAt.eventually (le_mem_nhds s.time_pos)]
      with q e hq ht
    rw [e, Region, and_iff_right ht, mask_near hq]
    rfl
  · filter_upwards [s.local_iff hp he,
      (mask_cont (hu p hp)).eventually (le_mem_nhds (hm hp he))] with q e hm
    rw [e, Region, and_iff_left hm]

def Nice (c : Cap) (u : V 4 → FrameData) (v w : V 4) (r : ℝ) (p : V 4) :=
  Region c (mask v r c) p → p ≠ w →
    Holds c u p ∧ 0 < mask v r c p ∧ (c.Ω p = 0 → 0 < speed c p)

lemma shape {w} (hK : IsCompact K)
    (loc : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, q ∈ K ↔ Region c (mask v r c) q)
    (vertex : w ∈ K ↔ Region c (mask v r c) w)
    (hd : dist w v < r) (ht : 0 < w 0)
    (hw : Holds c u w) (hn : N (u w) = 0) (hs : 0 < S (u w))
    (good : ∀ p ∈ K, Nice c u v w r p) : PastShape c K w := by
  obtain ⟨ho, hv, hc, hh⟩ := hw.vertex hn hs
  have hw : w ∈ K := vertex.mpr
    ⟨ht.le, ho.ge, (mask_near hd).mpr (by rw [speed, hv]; exact le_rfl)⟩
  have reg p hp := (loc p hp).self_of_nhds.mp hp
  refine ⟨hK, ?_, ?_, hw, ht, ho, hc, hh, ?_⟩
  · intro p hp hn
    obtain ⟨h, hm, _⟩ := good p hp (reg p hp) hn
    filter_upwards [loc p hp, (mask_cont h).eventually (le_mem_nhds hm)] with q e hq
    rw [e, Region, and_iff_left hq]
  · intro p hp hn ho
    obtain ⟨h, _, hg⟩ := good p hp (reg p hp) hn
    exact h.out ho (hg ho)
  · filter_upwards [loc w hw, (continuous_apply 0).continuousAt.eventually (le_mem_nhds ht),
      Metric.isOpen_ball.eventually_mem hd] with q e ht hd
    rw [e, Region, and_iff_right ht, mask_near hd]
    rfl

lemma nice (s : PastShape c K v) (m : Masked c K v r)
    (h : Profile l c u C U p) (hp : p ∈ K)
    {w : ι → V 4} (hz : ∀ᶠ z in l ×ˢ 𝓝 v, N (U z.1 z.2) = 0 ↔ z.2 = w z.1) :
    ∀ᶠ z in l ×ˢ 𝓝 p, Nice (C z.1) (U z.1) v (w z.1) r z.2 := by
  by_cases he : p = v
  · subst p
    obtain ⟨_, _, hq⟩ := h.old.old_vertex s
    have q := ((continuousAt_Q h.old.here.detG).tendsto.comp h.conv).eventually (lt_mem_nhds hq)
    filter_upwards [eventually_forward (h.frame.and q), hz,
      tendsto_snd.eventually (Metric.ball_mem_nhds v m.pos)]
      with z f hn hd reg ne
    obtain ⟨h, hq⟩ := f reg.1
    have a := h.strict hq (hn.not.mpr ne) reg.2.1 ((mask_near hd).mp reg.2.2)
    exact ⟨h, a.trans_le (le_max_right _ _), fun _ => a⟩
  · have g : ∀ᶠ z in l ×ˢ forward p, (C z.1).Ω z.2 = 0 → 0 < speed (C z.1) z.2 := by
      by_cases ho : c.Ω p = 0
      · have a : 0 < speed c p := (s.scri hp he ho).1
        exact (h.speed_tendsto.eventually (lt_mem_nhds a)).mono fun _ h _ => h
      · exact (h.scale.eventually (compl_singleton_mem_nhds ho)).mono fun _ h e => (h e).elim
    have mh := h.mask_tendsto.eventually (lt_mem_nhds (m.strict hp he))
    exact (eventually_forward (h.frame.and (mh.and g))).mono fun _ h reg _ => h reg.1

lemma region_bottom (hr : r < v 0) (hp : p 0 = 0) :
    Region c (mask v r c) p ↔ 0 ≤ c.Ω p := by
  have hd := dist_le_pi_dist p v 0
  rw [hp, Real.dist_eq, zero_sub, abs_neg] at hd
  have hm : 0 ≤ mask v r c p :=
    (sub_nonneg.mpr (hr.le.trans ((le_abs_self _).trans hd))).trans (le_max_left _ _)
  rw [Region, and_iff_left hm, and_iff_right hp.ge]

/-- New caps are uniformly carved with a common center, radius,
and with mask strictly positive off the new pole. -/
@[expose] public def Carving (l : Filter ι) (K : Set (V 4)) (v : V 4)
    (C : ι → Cap) (L : ι → Set (V 4)) (w : ι → V 4) :=
  ∃ r, Carved l K (fun i => Region (C i) (mask v r (C i))) L ∧
    ∀ᶠ i in l, ∀ p ∈ L i, p ≠ w i → 0 < mask v r (C i) p

lemma persist (s : PastShape c K v)
    (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → Profile l c u C U q)
    {A : Set (V 4)} (ha : A ∈ 𝓝ˢ K) :
    ∃ L w, Carving l K v C L w ∧
      ∀ᶠ i in l, PastShape (C i) (L i) (w i) ∧ L i ⊆ A ∧
        ∀ p : V 4, p 0 = 0 → (p ∈ L i ↔ p ∈ K) := by
  have g p (hp : p ∈ K) := (h p hp).self_of_nhds (s.nonneg hp).1
  obtain ⟨r, m⟩ := choose s (fun p hp => (g p hp).old)
  obtain ⟨L, b⟩ := carve_region (l := l) (C := C) (H' := fun i => mask v r (C i)) s.compact
    (fun _ => m.local_iff)
    (fun p hp => (h p hp).mono fun _ h a => ⟨(h a).scale, (h a).mask_tendsto⟩)
    (fun p hp => (g p hp).frame.mono fun _ f => ⟨f.cd.continuousAt, mask_cont f⟩)
  let B i (p : V 4) := p 0 = 0 → (p ∈ L i ↔ p ∈ K)
  have bot p (hp : p ∈ K) :
      ∀ᶠ z in l ×ˢ 𝓝 p, z.2 0 = 0 → (z.2 ∈ L z.1 ↔ z.2 ∈ K) := by
    filter_upwards [b.iff hp, tendsto_snd.eventually (m.local_iff hp), (g p hp).bottom]
      with z he he' hb ht
    rw [he, he', region_bottom m.small ht, region_bottom m.small ht, hb ht]
  have sub : ∀ᶠ i in l, ∀ p ∈ L i, p ∈ A :=
    b.tight fun p hp => tendsto_snd.eventually (mem_nhdsSet_iff_forall.mp ha p hp)

  have gv := g v s.vertex
  obtain ⟨w, hw, hz⟩ := gv.zero s
  have gd := b.tight (q := fun i => Nice (C i) (U i) v (w i) r)
    (fun p hp => nice s m (g p hp) hp hz)
  have t := tendsto_id.prodMk hw
  have f := gv.frame
  have ss := (cd_S.continuousAt.tendsto.comp gv.conv).eventually
    (lt_mem_nhds (gv.old.old_vertex s).2.1)
  refine ⟨L, w, ⟨r, b, ?_⟩, ?_⟩
  · filter_upwards [gd, b.local_iff] with i gd loc p hp hn
    exact (gd p hp ((loc p hp).self_of_nhds.mp hp) hn).2.1
  filter_upwards [b.compact, b.local_iff, gd, t.eventually (b.iff s.vertex),
    hw.eventually (Metric.ball_mem_nhds _ m.pos),
    hw.eventually ((continuous_apply _).continuousAt.eventually (lt_mem_nhds s.time_pos)),
    t.eventually (eventually_forward (f.and ss)), t.eventually hz,
    sub, b.tight (q := B) bot, tube (q := B) s.compact bot] with i hK loc gd vp hd ht hh ez sub u a
  obtain ⟨f, hs⟩ := hh ht.le
  exact ⟨shape hK loc vp hd ht f (ez.mpr rfl) hs gd, fun _ => sub _,
    fun p hp => ⟨fun h => (u p h hp).mp h, fun h => (a p h hp).mpr h⟩⟩

end PoleProof

open FrameAt PoleProof in
public theorem makePole : Pole where
  persists {c K v u} s h {A} ha := by
    let ok (c' : Cap) := ∃ K' v', PastShape c' K' v' ∧ K' ⊆ A ∧
      ∀ p : V 4, p 0 = 0 → (p ∈ K' ↔ p ∈ K)
    change ∃ δ > (0 : ℝ), ∀ c' u', _ → _ → _ → ok c'
    by_contra! bad
    choose C U he hf hd hn using fun i : ℕ => bad (1/(i+1)) (by positivity)
    have g : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → Profile atTop c u C U q := by
      intro p hp
      have a : ∀ᶠ q in 𝓝 p, q ∈ A := mem_nhdsSet_iff_forall.mp ha p hp
      filter_upwards [eventually_eventually_nhds.mpr a, eventually_eventually_nhds.mpr (h p hp)]
        with q aq fq _
      have b : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ forward q, z.2 ∈ A ∧ 0 ≤ z.2 0 :=
        tendsto_snd.eventually ((aq.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
      refine ⟨fq, b.mono (fun _ h => hf _ _ h.1 h.2), ?_,
        (tendsto_snd.eventually aq).mono fun _ h => he _ _ h⟩
      have t := fq.self_of_nhds.cd.continuousAt
      apply (t.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)).congr_dist
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
        (Eventually.of_forall fun _ => dist_nonneg) (b.mono fun z h => ?_)
      exact (dist_comm ..).le.trans (hd z.1 _ h.1 h.2).le
    obtain ⟨_, _, _, f⟩ := persist s g ha
    obtain ⟨i, e⟩ := f.exists
    exact hn i ⟨_, _, e⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.makePole

/-! ## Evolutions on a buffered collar

Abstract the analytic hypotheses needed in the cap argument. The
evolution provides fields converging through the old cap. Their
restoration to exact vacuum (including the Cauchy data) need only be
known for regions guarded in the *new* metric and having bottom
meeting a given condition `b`. Thus in the future case we can use the
new optical function to decide exactly where to use the constraints.
-/

namespace Buffer

open PDE

public structure Safe (g : V 4 → Mat 4 4) (L : Set (V 4)) : Prop where
  compact : IsCompact L
  time {p : V 4} : p ∈ L → 0 ≤ p 0
  step {p : V 4} : p ∈ L → 0 < p 0 → PastStep g L p

/-- Convergence of evolutions. -/
public structure Approx (n : ℕ∞ω) (l : Filter ι) (c : Cap) (K : Set (V 4)) (C : ι → Cap) :
    Prop where
  order : 1 ≤ n
  metric {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, TendsCAt n l (fun i => (C i).g) c.g q
  scale {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, TendsCAt 1 l (fun i => (C i).Ω) c.Ω q
  sliced {p : V 4} : p ∈ K → ∀ᶠ z in l ×ˢ 𝓝 p, Sliced ((C z.1).g z.2)
  bottom {p : V 4} : p ∈ K → ∀ᶠ z in l ×ˢ 𝓝 p,
    z.2 0 = 0 → (C z.1).Ω z.2 = c.Ω z.2

/-- Restoration on every safe buffer meeting the new data only in `b`. -/
@[expose] public def Recover (l : Filter ι) (R : ℝ) (K : Set (V 4)) (C : ι → Cap)
    (b : ι → V 3 → Prop) (P : ι → Set (V 4) → Prop) :=
  ∃ U ∈ 𝓝ˢ K, ∀ᶠ i in l, ∀ L ⊆ U, Safe (C i).g L →
    (∀ x, tx 0 x ∈ L → rad x ≤ R → b i x) → P i L

@[expose] public def Restores (k : ℕ∞ω) (l : Filter ι) (m R : ℝ) (K : Set (V 4)) (C : ι → Cap)
    (f : ι → Data) (b : ι → V 3 → Prop) :=
  Recover l R K C b (fun i => Leg k m R (f i) (C i))

/-- A frame witness for the pole. -/
@[expose] public def Framed (l : Filter ι) (R : ℝ) (c : Cap) (K : Set (V 4)) (C : ι → Cap)
    (b : ι → V 3 → Prop) :=
  ∃ (u : V 4 → FrameData) (F : ι → V 4 → FrameData),
    (∀ p ∈ K, ∀ᶠ q in 𝓝 p, FrameAt c u q) ∧
    (∀ p ∈ K, ∀ᶠ q in 𝓝 p, TendsCAt 0 l F u q) ∧
    Recover l R K C b (fun i L => ∀ p ∈ L, ∀ᶠ q in 𝓝 p, FrameAt (C i) (F i) q)

variable {c : Cap} {C : ι → Cap} {m R : ℝ} {k n : ℕ∞ω} {f : ι → Data}

/-- Fixed guard, safe even in the new evolutions. -/
public lemma Safe.guard {g : V 4 → Mat 4 4} {G : ι → V 4 → Mat 4 4}
    (order : 1 ≤ n) (metric : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, TendsCAt n l G g q)
    (s : Safe g K)
    (hg : ∀ p ∈ K, Sliced (g p)) {U} (hu : U ∈ 𝓝ˢ K) :
    ∃ L ⊆ U, (∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → q ∈ L) ∧
      ∀ᶠ i in l, Safe (G i) L := by
  have h : {q | TendsCAt n l G g q} ∈ 𝓝ˢ K :=
    mem_nhdsSet_iff_forall.mpr fun _ => metric _
  obtain ⟨L, hL, hsub, ht, hn, δ, hd, he⟩ := Quiet.guard s.compact
    (fun p hp => ⟨((metric _ hp).self_of_nhds.of_le order).contDiffAt, hg p hp⟩)
    (fun _ => s.step) (inter_mem hu h)
  have x : ∀ᶠ i in l, ∀ p ∈ L, dist ((G i) p) (g p) ≤ δ := by
    apply tube hL
    intro p hp
    have t : TendsCAt n l G g p := (hsub hp).2
    exact (t.tendsto.dist (t.contDiffAt.continuousAt.tendsto.comp tendsto_snd)).eventually
      (ge_mem_nhds (by simpa using hd : dist (g p) (g p) < δ))
  exact ⟨L, hsub.trans inter_subset_left, hn, x.mono fun i xi =>
    ⟨hL, ht _, fun hp h => he _ _ hp h (xi _ hp)⟩⟩

public lemma Approx.guard (a : Approx n l c K C) (s : Safe c.g K)
    (hg : ∀ p ∈ K, Sliced (c.g p)) {U} (hu : U ∈ 𝓝ˢ K) :
    ∃ L ⊆ U, (∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → q ∈ L) ∧
      ∀ᶠ i in l, Safe (C i).g L :=
  s.guard a.order (fun _ => a.metric) hg hu

public lemma through {X : Type*} [TopologicalSpace X] {x : X} {P : ι × X → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in l ×ˢ 𝓝 y, P z := by
  obtain ⟨A, a, B, b, e⟩ := eventually_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr b).mono fun _ b =>
    eventually_prod_iff.mpr ⟨A, a, B, b, e⟩

public lemma safe_past {v d} (cap : Past 2 m R d c K v) : Safe c.g K := by
  have g p (hp : p ∈ K) := (cap.vacuum hp).self_of_nhds
  exact ⟨cap.compact, fun hp => (cap.nonneg hp).1,
    fun hp ht => cap.step hp ht (g _ hp).sliced.self_of_nhds
      ((g _ hp).cd_g.of_le (by decide)) (g _ hp).cd_Ω⟩

public lemma past_carved {v d} (cap : Past 2 m R d c K v)
    (a : Approx n l c K C)
    (r : Restores k l m R K C f (fun _ _ => True))
    (fr : Framed l R c K C (fun _ _ => True)) :
    ∃ L w, PoleProof.Carving l K v C L w ∧
      ∀ᶠ i in l, Past k m R (f i) (C i) (L i) (w i) := by
  obtain ⟨U, hu, hr⟩ := r
  obtain ⟨u, F, old, t, W, hw, hfr⟩ := fr
  have g p (hp : p ∈ K) := (cap.vacuum hp).self_of_nhds
  have hs p hp := (g p hp).sliced.self_of_nhds
  obtain ⟨L, sub, hL, safe⟩ := a.guard (safe_past cap) hs (inter_mem hu hw)
  have profile : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → PoleProof.Profile l c u C F q := by
    intro p hp
    filter_upwards [eventually_eventually_nhds.mpr (old p hp),
      eventually_eventually_nhds.mpr (hL p hp), t p hp, through (a.bottom hp)]
      with q old Lq t b _
    refine ⟨old, ?_, t.tendsto.mono_left (prod_mono le_rfl nhdsWithin_le_nhds), b⟩
    have hl : ∀ᶠ q' in forward q, q' ∈ L :=
      ((Lq.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono fun _ h => h.1 h.2
    filter_upwards [tendsto_snd.eventually hl, tendsto_fst.eventually safe,
      tendsto_fst.eventually hfr]
      with z hz safe hf
    exact hf L (sub.trans inter_subset_right) safe (by simp) _ hz
  have mem : {p : V 4 | 0 ≤ p 0 → p ∈ L} ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.mpr hL
  obtain ⟨_, _, carving, h⟩ := PoleProof.persist cap.toPastShape profile mem
  refine ⟨_, _, carving, ?_⟩
  filter_upwards [h, hr, safe] with i ⟨s, sub', bot⟩ r safe
  have leg := r L (sub.trans inter_subset_left) safe (by simp)
  exact ⟨leg.restrict (fun _ hp => sub' hp (s.nonneg hp).1), s,
    fun {_} => (bot _ rfl).trans cap.bottom⟩

public lemma past {v d} (cap : Past 2 m R d c K v)
    (a : Approx n l c K C)
    (r : Restores k l m R K C f (fun _ _ => True))
    (fr : Framed l R c K C (fun _ _ => True)) :
    ∀ᶠ i in l, ∃ K' w, Past k m R (f i) (C i) K' w := by
  obtain ⟨_, _, _, h⟩ := past_carved cap a r fr
  exact h.mono fun _ p => ⟨_, _, p⟩

structure Sweep (k : ℕ∞ω) (l : Filter ι) (R : ℝ) (K : Set (V 4)) (C : ι → Cap)
    (α : V 3 → ℝ) (a : ℝ) (h : V 4 → ℝ)
    (β : ι → V 3 → ℝ) (b : ι → ℝ) (H : ι → V 4 → ℝ) : Prop where
  order : 2 ≤ k
  width : Tendsto b l (𝓝 a)
  nonneg : ∀ᶠ i in l, 0 ≤ b i
  outer : ∀ᶠ i in l, ∀ x, R ≤ rad x → b i < β i x
  below {x} : α x < 0 → ∀ᶠ z in l ×ˢ 𝓝 x, β z.1 z.2 < 0
  above {x} : a < α x → ∀ᶠ z in l ×ˢ 𝓝 x, b z.1 < β z.1 z.2
  conv {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, TendsCAt 1 l H h q
  trace {x} : 0 ≤ α x → α x ≤ a → ∀ᶠ z in l ×ˢ 𝓝 x,
    H z.1 (tx 0 z.2) = β z.1 z.2
  optical {p : V 4} : p ∈ K → h p ≤ a → ∀ᶠ z in l ×ˢ 𝓝 p,
    ContDiffAt ℝ k (H z.1) z.2 ∧ Outflow (C z.1) (H z.1) z.2

/-! ### Buffer selection -/

public lemma select {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {P : ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∃ U ∈ 𝓝ˢ K, ∀ᶠ i in l, ∀ x ∈ U, P i x := by
  have g : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨A, a, U, u, e⟩ := eventually_prod_iff.mp g
  exact ⟨U, u, a.mono fun _ ai _ hx => e ai hx⟩

public lemma select_bottom (hK : IsCompact K) {P : ι → V 3 → Prop}
    (h : ∀ x, tx 0 x ∈ K → ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∃ U ∈ 𝓝ˢ K, ∀ᶠ i in l, ∀ x, tx 0 x ∈ U → P i x := by
  let Q i (p : V 4) := p 0 = 0 → P i (sp p)
  have g p (hp : p ∈ K) : ∀ᶠ z in l ×ˢ 𝓝 p, Q z.1 z.2 := by
    by_cases ht : p 0 = 0
    · have hb : tx 0 (sp p) ∈ K := by rwa [← ht, tx_sp]
      exact ((tendsto_fst.prodMk ((continuous_sp.tendsto p).comp tendsto_snd)).eventually
        (h _ hb)).mono fun _ hz _ => hz
    · exact (tendsto_snd.eventually
        ((continuous_apply 0).continuousAt.eventually_ne ht)).mono fun _ hz he => (hz he).elim
  obtain ⟨U, u, e⟩ := select (P := Q) hK g
  exact ⟨U, u, e.mono fun _ ei x hx => by simpa using ei _ hx rfl⟩

public lemma near_split {P Q : V 3 → Prop} {x : V 3}
    (hp : rad x ≤ R → ∀ᶠ y in 𝓝 x, P y) (hq : R ≤ rad x → ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ y in 𝓝 x, (rad y ≤ R → P y) ∧ (R ≤ rad y → Q y) := by
  rw [eventually_and]
  constructor
  · rcases le_or_gt (rad x) R with h|h
    · exact (hp h).mono fun _ hy _ => hy
    · exact (continuous_rad.continuousAt.eventually (lt_mem_nhds h)).mono
        fun _ hy h => (hy.not_ge h).elim
  · rcases le_or_gt R (rad x) with h|h
    · exact (hq h).mono fun _ hy _ => hy
    · exact (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono
        fun _ hy h => (hy.not_ge h).elim

variable {d : Data}

lemma neighborhood (leg : Leg k m R d c K) (hK : IsCompact K) :
    ∃ U ∈ 𝓝ˢ K, Leg k m R d c U := by
  let P x := ∀ᶠ y in 𝓝 x, c.Ω (tx 0 y) = 1 ∧ sliceData c.physical 0 y = d y
  let Q x := ∀ᶠ y in 𝓝 x, c.Ω (tx 0 y) = (edge m R).Ω (tx 0 y) ∧
    (c.Ω (tx 0 y) ≠ 0 →
      sliceData c.physical 0 y = sliceData (edge m R).physical 0 y)
  obtain ⟨U, u, e⟩ := select_bottom (l := pure ())
    (P := fun _ x => (rad x ≤ R → P x) ∧ (R ≤ rad x → Q x))
    hK (fun _ hx => tendsto_snd.eventually (near_split
      (fun hr => eventually_eventually_nhds.mpr (leg.inner hx hr))
      (fun hr => eventually_eventually_nhds.mpr (leg.outer hx hr))))
  obtain ⟨_, e⟩ := e.exists
  have w : {p | ∀ᶠ q in 𝓝 p, c.Vacuum k q} ∈ 𝓝ˢ K :=
    mem_nhdsSet_iff_forall.mpr fun _ hp => eventually_eventually_nhds.mpr (leg.vacuum hp)
  exact ⟨_, inter_mem u w, fun hp => hp.2, leg.mass, leg.radius,
    fun hp => (e _ hp.1).1, fun hp => (e _ hp.1).2⟩

lemma Ω_iff [EdgeAPI] (leg : Leg k m R d c K) {x} (hx : tx 0 x ∈ K) :
    0 ≤ c.Ω (tx 0 x) ↔ rad x ≤ 10 * R := by
  rcases le_total (rad x) R with h|h
  · rw [(leg.inner hx h).self_of_nhds.1]
    exact iff_of_true zero_le_one (by linarith only [h, leg.radius_pos])
  · rw [(leg.outer hx h).self_of_nhds.1, le_iff_lt_or_eq, eq_comm,
      EdgeAPI.pos_bottom leg.radius (leg.static h),
      EdgeAPI.zero_bottom leg.radius (leg.static h), ← le_iff_lt_or_eq]

/-! ### One successful carve -/

structure Color (c : Cap) (R : ℝ) (α : V 3 → ℝ) (a : ℝ) (h : V 4 → ℝ)
    (x : V 3) : Prop where
  sign : 0 ≤ c.Ω (tx 0 x) ↔ rad x ≤ 10 * R
  trace : (h ∘ tx 0) =ᶠ[𝓝 x] α ∨ (a < h (tx 0 x) ∧ a < α x)

structure Good (k : ℕ∞ω) (c : Cap) (a : ℝ) (h : V 4 → ℝ) (p : V 4) : Prop where
  sliced : Sliced (c.g p)
  diff : ContDiffAt ℝ 1 h p
  optical : h p ≤ a → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k h q ∧ Outflow c h q
  outward : c.Ω p = 0 → 0 < gradUp c.g c.Ω p 0
  transverse : h p ≤ a → c.Ω p = 0 →
    0 < p 0 ∧ bil (c.g p) (gradUp c.g c.Ω p) (gradUp c.g h p) < 0

variable {a : ℝ} {h : V 4 → ℝ} {α : V 3 → ℝ} {x : V 3}

lemma Color.h_iff (col : Color c R α a h x) (ha : 0 ≤ a) :
    0 ≤ h (tx 0 x) ↔ 0 ≤ α x := by
  rcases col.trace with he|he
  · rw [show h (tx 0 x) = α x from he.self_of_nhds]
  · exact iff_of_true (ha.trans he.1.le) (ha.trans he.2.le)

lemma Color.region (col : Color c R α a h x) (ha : 0 ≤ a) :
    Region c h (tx 0 x) ↔ rad x ≤ 10 * R ∧ 0 ≤ α x := by
  rw [Region, and_iff_right (show (0:ℝ) ≤ tx 0 x 0 from le_rfl), col.sign, col.h_iff ha]

lemma Safe.clip (s : Safe c.g K) (ha : 0 ≤ a) (g : ∀ p ∈ K, Good k c a h p) :
    Safe c.g (K ∩ {p | 0 ≤ h p}) where
  compact := by
    have co : ContinuousOn h K :=
      fun p hp => (g p hp).diff.continuousAt.continuousWithinAt
    exact s.compact.of_isClosed_subset
      (co.preimage_isClosed_of_isClosed s.compact.isClosed isClosed_Ici) inter_subset_left
  time hp := s.time hp.1
  step hp ht :=
    have d := g _ hp.1
    (s.step hp.1 ht).inter (pastStep_ge d.sliced (d.diff.differentiableAt one_ne_zero)
      0 hp.2 (fun he => (d.optical (he.trans_le ha)).self_of_nhds.2))

lemma valid [ConformalAPI] (hk : 2 ≤ k) (ha : 0 ≤ a)
    (leg : Leg k m R d c K) (hK : IsCompact K)
    (loc : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, q ∈ K ↔ Region c h q)
    (g : ∀ p ∈ K, Good k c a h p) (col : ∀ x, tx 0 x ∈ K → Color c R α a h x)
    (bot : ∀ x, rad x ≤ 10 * R → 0 ≤ α x → tx 0 x ∈ K)
    (outer : ∀ x, R ≤ rad x → a < α x) :
    Future k m R d α a c K h where
  toLeg := leg
  compact := hK
  local_iff := loc _
  scri hp he := ⟨(g _ hp).outward he,
    vacuum_null ((leg.of_le hk).vacuum hp).self_of_nhds he⟩
  nonneg := ha
  outside hp hh := (g _ hp).diff.continuousAt.eventually (lt_mem_nhds hh)
  optical hp := (g _ hp).optical
  transverse hp := (g _ hp).transverse
  bottom := ⟨fun hp => ((col _ hp).region ha).mp ((loc _ hp).self_of_nhds.mp hp),
    fun hx => bot _ hx.1 hx.2⟩
  band {x} hx hx' := by
    have hr : rad x < R := lt_of_not_ge fun hr => (outer x hr).not_ge hx'
    have mem := bot x (by linarith only [hr, leg.radius_pos]) hx
    exact (col x mem).trace.resolve_right (fun he => he.2.not_ge hx')
  off_band hp hx := (col _ hp).trace.elim (fun he => hx.trans_eq he.self_of_nhds.symm) And.left
  outer_α := outer _

/-! ### Persistence through a swept face -/

variable {β : ι → V 3 → ℝ} {b : ι → ℝ} {H : ι → V 4 → ℝ}

lemma closed_test {X : Type*} [TopologicalSpace X] {s : Set X} {x : X} {v : ι → X}
    (t : Tendsto v l (𝓝 x)) (hs : IsClosed s) {P : ι → Prop}
    (h : x ∈ s → ∀ᶠ i in l, P i) : ∀ᶠ i in l, v i ∈ s → P i := by
  by_cases hx : x ∈ s
  · exact (h hx).mono fun _ hi _ => hi
  · exact (t.eventually (hs.isOpen_compl.mem_nhds hx)).mono fun _ hi hi' => (hi hi').elim

lemma grad_lim (s : Sliced (c.g p))
    (t : Tendsto (fun z => (C z.1).g z.2) (l ×ˢ 𝓝 p) (𝓝 (c.g p)))
    (d : TendsCAt 1 l H h p) :
    Tendsto (fun z => gradUp (C z.1).g (H z.1) z.2) (l ×ˢ 𝓝 p) (𝓝 (gradUp c.g h p)) :=
  (t.matrix_inv s.det_ne).matrix_mulVec <| tendsto_pi_nhds.mpr fun i =>
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.tendsto _).comp
      (d.fderiv_right (m := 0) (by simp)).tendsto

section
variable (cap : Future 2 m R d α a c K h)
  (ap : Approx n l c K C)
  (w : Sweep k l R K C α a h β b H)
include cap ap w

lemma good (hp : p ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 p, Good k (C z.1) (b z.1) (H z.1) z.2 := by
  have s := (cap.vacuum hp).self_of_nhds.sliced.self_of_nhds
  have g := (ap.metric hp).self_of_nhds.tendsto
  have o := (ap.scale hp).self_of_nhds
  have d := (w.conv hp).self_of_nhds
  have go := grad_lim s g o
  have gh := grad_lim s g d
  have band := d.tendsto.prodMk_nhds (w.width.comp tendsto_fst)
  have le : IsClosed {z : ℝ × ℝ | z.1 ≤ z.2} := isClosed_le continuous_fst continuous_snd
  have oz := (tendsto_pi_nhds.mp go) 0
  have t := ((continuous_apply 0).tendsto p).comp
    (tendsto_snd (f := l))
  have opt := closed_test band le (fun hh => (w.optical hp hh).eventually_snd)
  have out := closed_test o.tendsto (isClosed_singleton (x := 0))
    (fun hz => oz.eventually (lt_mem_nhds (cap.scri hp hz).1))
  have tr := closed_test band le fun hh => closed_test o.tendsto (isClosed_singleton (x := 0))
    (fun hz =>
      (t.eventually (lt_mem_nhds (cap.transverse hp hh hz).1)).and
        ((g.bil go gh).eventually (gt_mem_nhds (cap.transverse hp hh hz).2)))
  filter_upwards [ap.sliced hp, d.eventually_contDiffAt le_rfl (by decide), opt, out, tr]
    with z sl cd opt out tr
  exact ⟨sl, cd, opt, out, tr⟩

omit cap ap w in
lemma liftTx :
    Tendsto (fun z => (z.1, tx 0 z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (tx 0 x)) :=
  tendsto_fst.prodMk (((continuous_const.tx continuous_id).tendsto x).comp tendsto_snd)

lemma color [EdgeAPI] (hx : tx 0 x ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 x, Color (C z.1) R (β z.1) (b z.1) (H z.1) z.2 := by
  obtain ⟨U, u, leg⟩ := neighborhood cap.toLeg cap.compact
  have hu : ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), z.2 ∈ U :=
    tendsto_snd.eventually (mem_nhdsSet_iff_forall.mp u _ hx)
  have sign : ∀ᶠ z in l ×ˢ 𝓝 x, 0 ≤ (C z.1).Ω (tx 0 z.2) ↔ rad z.2 ≤ 10 * R := by
    filter_upwards [liftTx.eventually (ap.bottom hx), liftTx.eventually hu] with z hz hu
    rw [hz rfl]
    exact Ω_iff leg hu
  rcases le_or_gt (α x) a with ha|ha
  · filter_upwards [sign, (w.trace (cap.bottom.mp hx).2 ha).eventually_snd] with z s t
    exact ⟨s, .inl t⟩
  · have high := (w.width.comp tendsto_fst).eventually_lt (w.conv hx).self_of_nhds.tendsto
      (cap.off_band hx ha)
    filter_upwards [sign, liftTx.eventually high, w.above ha] with z s high above
    exact ⟨s, .inr ⟨high, above⟩⟩

lemma swept [ConformalAPI] [EdgeAPI]
    (r : Restores k l m R K C f (fun i x => 0 ≤ β i x)) :
    ∃ L, Carved l K (fun i => Region (C i) (H i)) L ∧
    ∀ᶠ i in l, Future k m R (f i) (β i) (b i) (C i) (L i) (H i) := by
  obtain ⟨L, car⟩ := carve_region (C := C) (H' := H) cap.compact (fun _ => cap.local_iff)
    (fun p hp => by
      filter_upwards [ap.scale hp, w.conv hp] with q o d _
      exact ⟨o.tendsto.mono_left (prod_mono le_rfl nhdsWithin_le_nhds),
        d.tendsto.mono_left (prod_mono le_rfl nhdsWithin_le_nhds)⟩)
    (l := l) (fun p hp => by
      apply Eventually.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)
      filter_upwards [(ap.scale hp).self_of_nhds.eventually_contDiffAt le_rfl (by decide),
        (w.conv hp).self_of_nhds.eventually_contDiffAt le_rfl (by decide)] with z o d
      exact ⟨o.continuousAt, d.continuousAt⟩)
  have bot : ∀ᶠ i in l, ∀ x, rad x ≤ 10 * R → rad x ≤ 10 * R → 0 ≤ β i x → tx 0 x ∈ L i := by
    apply tube (isCompact_rad_le (10*R))
    intro x hx
    -- Need rad bound in the tube predicate (not necessarily in full neighborhood).
    rcases lt_or_ge (α x) 0 with ha|ha
    · exact (w.below ha).mono fun _ hn _ hz => (hn.not_ge hz).elim
    have mem := cap.bottom.mpr ⟨hx, ha⟩
    filter_upwards [liftTx.eventually (car.iff mem), color cap ap w mem,
      tendsto_fst.eventually w.nonneg] with z e col ha hr hz
    exact e.mpr ((col.region ha).mpr ⟨hr, hz⟩)
  obtain ⟨U, u, r⟩ := r
  obtain ⟨W, hw, g⟩ := select cap.compact (P := fun i => Good k (C i) (b i) (H i))
    (fun _ => good cap ap w)
  obtain ⟨V, v, col⟩ := select_bottom cap.compact
    (P := fun i => Color (C i) R (β i) (b i) (H i)) (fun _ => color cap ap w)
  have vac p hp := (cap.vacuum (p := p) hp).self_of_nhds
  have hs p hp := (vac p hp).sliced.self_of_nhds
  have s : Safe c.g K := ⟨cap.compact, fun hp => (cap.values hp).1, fun hp ht =>
    cap.step (by decide) hp ht (hs _ hp) ((vac _ hp).cd_Ω.differentiableAt (by decide))⟩
  obtain ⟨A, sub, near, safe⟩ := ap.guard s hs (inter_mem u (inter_mem hw v))
  have inside : ∀ᶠ i in l, ∀ p ∈ L i, 0 ≤ p 0 → p ∈ A :=
    car.tight fun p hp => tendsto_snd.eventually (near p hp)
  refine ⟨L, car, ?_⟩
  filter_upwards [car.compact, car.local_iff, w.nonneg, w.outer, bot, r, g, col, safe, inside]
    with i hc e ha ho bot r g col sa inside
  have g p hp := g p (sub hp).2.1
  have col x hx := col x (sub hx).2.2
  have leg := r _ (fun _ hp => (sub hp.1).1) (sa.clip ha g)
    (fun x hx _ => ((col x hx.1).h_iff ha).mp hx.2)
  have sub : L i ⊆ A ∩ {p | 0 ≤ H i p} := by
    intro p hp
    obtain ⟨ht, _, hh⟩ := (e p hp).self_of_nhds.mp hp
    exact ⟨inside p hp ht, hh⟩
  exact valid w.order ha (leg.restrict sub) hc e
    (fun p hp => g p (sub hp).1) (fun x hx => col x (sub hx).1)
    (fun x hr => bot x hr hr) ho

end

/-! ### Widening a zero band -/

lemma still (leg : Leg 1 m R d c K) : Approx 1 l c K (fun _ => c) where
  order := le_rfl
  metric hp := (leg.vacuum hp).mono fun _ h => h.cd_g.tendsCAt
  scale hp := (leg.vacuum hp).mono fun _ h => h.cd_Ω.tendsCAt
  sliced hp := tendsto_snd.eventually (leg.vacuum hp).self_of_nhds.sliced
  bottom _ := Eventually.of_forall fun _ _ => rfl

public theorem makeWiden [ConformalAPI] [EdgeAPI] : Widen where
  centered {k m R d α c K h} hk leg below above outer := by
    have k₂ : 2 ≤ k := le_trans (by decide) hk
    obtain ⟨g, cap, cd, agree, high⟩ := (leg.of_le k₂).regularize (by decide)
    let l := 𝓝[>] (0 : ℝ)
    have width : Tendsto id l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have half : Tendsto (fun t => t/2) l (𝓝 0) := by simpa using width.div_const 2
    let β t x := α x + t/2
    have above' {t x b} (ht : t/2 < b) (hx : b < α x) : t < β t x := by
      dsimp [β]; linarith only [ht, hx]
    have w : Sweep k l R K (fun _ => c) α 0 g β id (fun t p => g p + t/2) :=
      { order := k₂
        width := width
        nonneg := (show ∀ᶠ t in l, 0 < t from self_mem_nhdsWithin).mono fun _ => le_of_lt
        outer := by
          obtain ⟨b, hb, e⟩ := outer
          exact (half.eventually (gt_mem_nhds hb)).mono fun _ ht x hx => above' ht (e x hx)
        below := fun hx => by
          obtain ⟨b, hb, e⟩ := below _ hx
          filter_upwards [tendsto_snd.eventually e, tendsto_fst.eventually
            (half.eventually (gt_mem_nhds (neg_pos.mpr hb)))] with z hy ht
          dsimp [β]
          linarith only [hy, ht]
        above := fun hx => by
          obtain ⟨b, hb, e⟩ := above _ hx
          filter_upwards [tendsto_snd.eventually e, tendsto_fst.eventually
            (half.eventually (gt_mem_nhds hb))] with z hy ht using above' ht hy
        conv := fun _ => Eventually.of_forall fun q => by
          have d : ContDiffAt ℝ 1 g q := cd.contDiffAt.of_le (by decide)
          simpa using d.tendsCAt.add (tendsCAt_const half)
        trace := fun h₁ h₂ => (tendsto_snd.eventually (cap.band h₁ h₂)).mono
          fun _ he => congrArg (· + _) he
        optical := fun {p} hp ha => by
          have h₀ : h p ≤ 0 := le_of_not_gt fun h' => (high p h').not_ge ha
          filter_upwards [tendsto_snd.eventually (agree p hp h₀).eventuallyEq_nhds,
            tendsto_snd.eventually (leg.optical hp h₀)] with z he ho
          refine ⟨(ho.1.congr_of_eventuallyEq he).add contDiffAt_const, ?_⟩
          simpa only [Outflow, gradUp, pd, fderiv_add_const, he.fderiv_eq] using ho.2 }
    obtain ⟨U, u, Uleg⟩ := neighborhood leg.toLeg leg.compact
    obtain ⟨L, carve, stable⟩ := swept (f := fun _ => d) cap (still (cap.toLeg.of_le (by decide))) w
      ⟨U, u, Eventually.of_forall fun _ _ sub _ _ => Uleg.restrict sub⟩
    let P t p := p ∈ K ↔ p ∈ L t ∧ t/2 ≤ g p + t/2
    have agreeK (p) (hp : p ∈ K) : ∀ᶠ z in l ×ˢ 𝓝 p, P z.1 z.2 := by
      filter_upwards [carve.iff hp, tendsto_snd.eventually (cap.local_iff hp),
        tendsto_fst.eventually w.nonneg] with z e ee ht
      unfold P
      rw [e, ee, Region, le_add_iff_nonneg_left]
      exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨⟨h₁,h₂,add_nonneg h₃ (div_nonneg ht (by norm_num))⟩, h₃⟩,
        fun ⟨⟨h₁,h₂,_⟩, h₃⟩ => ⟨h₁,h₂,h₃⟩⟩
    filter_upwards [stable, tube (q := P) cap.compact agreeK, carve.tight (q := P) agreeK]
      with t leg incl rest
    refine ⟨_, _, leg, ?_, ?_⟩
    · exact fun p => ⟨fun hp => (incl p hp).mp hp, fun hp => (rest p hp.1).mpr hp⟩
    · intro p hp
      rw [add_eq_right]
      rcases le_or_gt (h p) 0 with hlo | hhi
      · rw [(agree p hp hlo).self_of_nhds]
      · exact iff_of_false hhi.ne' (high p hhi).ne'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.Buffer.makeWiden

/-! ### Optical update -/

open Eikonal

lemma grad_neg : grad (-h) p = -grad h p := by
  ext i
  simp [grad, pd, fderiv_neg]

lemma optical (s : Sliced (c.g p)) :
    Bichar.Optical c.g (-h) p ↔ Outflow c h p := by
  rw [Bichar.Optical, grad_neg, bil_neg_left, bil_neg_right, neg_neg, Matrix.mulVec_neg,
    Pi.neg_apply, neg_lt_zero, and_comm, Outflow, gradUp]
  simp only [bil, mulVec_inv_mulVec₀ s.det_ne]
  rw [dotProduct_comm]
  rfl

lemma dir : direction c.g (-h) p = ray c h p := by
  simp only [direction, grad_neg, Matrix.mulVec_neg, Pi.neg_apply, inv_neg, neg_smul_neg]
  rfl

lemma solution (cap : Future 2 m R d α a c K h) (hp : p ∈ K) (ha : h p ≤ a) :
    Solution c.g (-h) p := by
  have v := (cap.vacuum hp).self_of_nhds
  refine ⟨⟨v.cd_g, v.sliced⟩, (cap.optical hp ha).self_of_nhds.1.neg, ?_⟩
  filter_upwards [v.sliced, cap.optical hp ha] with q s o using (optical s).mpr o.2

lemma reached (cap : Future 2 m R d α a c K h) (hp : p ∈ K) (ha : h p ≤ a) :
    ∃ γ, Reach c.g (-h) 0 p γ ∧ (∀ t ∈ uIcc 0 (p 0), γ t ∈ K) ∧
      α (sp (γ 0)) ∈ Icc 0 a := by
  let := makeFlowAPI
  obtain ⟨T, γ, g, _⟩ := FlowAPI.band le_rfl cap.toFutureShape (fun _ hp =>
    have v := ((cap.toLeg.of_le (l := 1) (by decide)).vacuum hp).self_of_nhds
    ⟨v.cd_g, v.cd_Ω, v.sliced.self_of_nhds⟩) hp ha
  have sub : uIcc 0 (p 0) ⊆ Icc 0 T := by
    rw [uIcc_of_le g.span.1]
    exact Icc_subset_Icc_right g.span.2
  refine ⟨γ, ⟨g.hit, fun t ht =>
    solution cap (g.stays t (sub ht)) ((g.level t (sub ht)).trans_le ha),
    fun t ht => g.time t (sub ht),
    fun t ht => by rw [dir]; exact g.deriv t (sub ht)⟩,
    fun t ht => g.stays t (sub ht), ?_⟩
  have ht := sub left_mem_uIcc
  have e : tx 0 (sp (γ 0)) = γ 0 :=
    (congrArg (fun t => tx t (sp (γ 0))) (g.time 0 ht).symm).trans (tx_sp _)
  have hx : tx 0 (sp (γ 0)) ∈ K := e.symm ▸ g.stays 0 ht
  refine ⟨(cap.bottom.mp hx).2, le_of_not_gt fun h' => ?_⟩
  have high := cap.off_band hx h'
  rw [e, g.level 0 ht] at high
  exact high.not_ge ha

variable [Eikonal.API]
  {C : ℕ → Cap} {β : ℕ → V 3 → ℝ}

lemma perturb_face (k₁ : 1 ≤ k) (k₂ : k < ∞)
    (cap : Future 2 m R d α a c K h)
    (ap : Approx (k+1) atTop c K C)
    (band : BandPerturbation (k+1) R α a β) :
    ∃ F : ℕ → V 4 → ℝ, ∀ p ∈ K, h p ≤ a →
      (∀ᶠ q in 𝓝 p, TendsCAt 1 atTop F h q) ∧
      (∀ᶠ z in atTop ×ˢ 𝓝 p,
        ContDiffAt ℝ k (F z.1) z.2 ∧ Outflow (C z.1) (F z.1) z.2 ∧
          (z.2 0 = 0 → F z.1 z.2 = β z.1 (sp z.2))) := by
  let gi i := (C i).g
  let Ai i := -β i
  let B := back c.g (-h) 0
  let Bi i := foot (gi i) 0 (Ai i) B
  let F i := -(Ai i ∘ Bi i)
  refine ⟨F, fun p hp ha => ?_⟩
  obtain ⟨γ, r, s, lo, hi⟩ := reached cap hp ha
  let S := {q | TendsCAt (k+1) atTop gi c.g q ∧
    ∀ᶠ z in atTop ×ˢ 𝓝 q, Sliced (gi z.1 z.2)}
  let Z := {q : V 4 | ((-h) ∘ tx 0 =ᶠ[𝓝 (sp q)] -α) ∧
    TendsCAt (k+1) atTop Ai (-α) (sp q)}
  have hS t ht : S ∈ 𝓝 (γ t) :=
    (ap.metric (s t ht)).and (through (ap.sliced (s t ht)))
  have e : (-h) ∘ tx 0 =ᶠ[𝓝 (sp (γ 0))] -α :=
    (cap.band lo hi).mono fun _ he => congrArg Neg.neg he
  have hZ : Z ∈ 𝓝 (γ 0) := continuous_sp.continuousAt.eventually
    (e.eventuallyEq_nhds.and ((band.converges lo hi).mono fun _ t => t.neg))
  have near : ∀ᶠ q in 𝓝 p, TendsCAt k atTop F h q ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 q, Foot (gi z.1) 0 (Ai z.1) (Bi z.1) z.2 := by
    filter_upwards [Eikonal.API.reach_eventually r hS hZ] with q ⟨η, rη, z, s⟩
    have t := Eikonal.API.perturb k₁ k₂.le rη z.1 z.2
      (fun t ht => (s t ht).1) (fun t ht => (s t ht).2)
    refine ⟨?_, t.eventually_foot⟩
    have v : TendsCAt k atTop F (- -h) q := t.tends_u.neg
    simpa using v
  refine ⟨near.mono fun _ t => t.1.of_le k₁, ?_⟩
  obtain ⟨t, ft⟩ := near.self_of_nhds
  filter_upwards [t.eventually_contDiffAt le_rfl k₂.ne, ft, ap.sliced hp] with z d f s
  refine ⟨d, (optical s).mp ?_, ?_⟩
  · rw [show -F z.1 = Ai z.1 ∘ Bi z.1 from neg_neg _]
    exact f.optical
  · intro hz
    simp [F, Ai, f.trace hz]

lemma sweep_perturb (k₁ : 2 ≤ k) (k₂ : k < ∞)
    (cap : Future 2 m R d α a c K h) (cd : ContDiff ℝ 2 h)
    (ap : Approx (k+1) atTop c K C)
    (band : BandPerturbation (k+1) R α a β) :
    ∃ H, Sweep k atTop R K C α a h β (fun _ => a) H := by
  obtain ⟨F, f⟩ := perturb_face (le_trans (by decide) k₁) k₂ cap ap band
  obtain ⟨χ, smooth, _, one, zero⟩ := cutoff (cap.compact_le le_rfl)
    (P := TendsCAt 1 atTop F h) (fun p hp => (f p hp.1 hp.2).1)
  let H i q := h q + χ q * (F i q - h q)
  have eqn p (hp : p ∈ K) (ha : h p ≤ a) :
      ∀ᶠ z in atTop ×ˢ 𝓝 p, H z.1 z.2 = F z.1 z.2 := by
    filter_upwards [tendsto_snd.eventually (one p ⟨hp, ha⟩)] with z hz
    simp [H, hz]
  refine ⟨H, k₁, tendsto_const_nhds, Eventually.of_forall (fun _ => cap.nonneg), band.outer,
    band.below, band.above, ?_, ?_, ?_⟩
  · intro p _
    refine Eventually.of_forall fun q => ?_
    have d : TendsCAt 1 atTop (fun _ : ℕ => h) h q :=
      (cd.contDiffAt.of_le (by decide)).tendsCAt
    rcases zero q with g|z
    · simpa using d.add ((smooth.contDiffAt.of_le (by decide)).tendsCAt.mul (g.sub d))
    · exact d.congr ((tendsto_snd.eventually z).mono fun _ hz => by simp [H, hz]) .rfl
  · intro x lo hi
    obtain ⟨hp, ha⟩ := cap.mem_of_band lo hi
    filter_upwards [liftTx.eventually (eqn _ hp ha), liftTx.eventually (f _ hp ha).2]
      with z he hf
    exact he.trans (by simpa using hf.2.2 rfl)
  · intro p hp ha
    filter_upwards [(eqn p hp ha).eventually_snd, (f p hp ha).2] with z he hf
    refine ⟨hf.1.congr_of_eventuallyEq he, ?_⟩
    rw [Outflow, grad_congr _ he]
    exact hf.2.1

public lemma future [ConformalAPI] [EdgeAPI] (k₁ : 2 ≤ k) (k₂ : k < ∞)
    (leg : Future 2 m R d α a c K h)
    (ap : Approx (k+1) atTop c K C)
    (band : BandPerturbation (k+1) R α a β)
    {f : ℕ → Data}
    (r : Restores k atTop m R K C f (fun i x => 0 ≤ β i x)) :
    ∀ᶠ i in atTop, ∃ K' h', Future k m R (f i) (β i) a (C i) K' h' := by
  obtain ⟨g, cap, cd, _⟩ := leg.regularize (by decide)
  obtain ⟨H, w⟩ := sweep_perturb k₁ k₂ cap cd ap band
  obtain ⟨_, _, valid⟩ := swept cap ap w r
  exact valid.mono fun _ f => ⟨_, _, f⟩

end Buffer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
