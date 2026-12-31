module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelCircleAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Geometry of the homogeneous model

Some structural calculations for `CircleAPI`, independent of
the mean integral construction. This geometry complements the CLK NM
model calculated in Means.

* `Tide`: elementary coordinate calculus of minus-one homogeneous
  linearized vacuum perturbations. In particular `Tide.maxwell` at the
  curvature level, and `Tide.radial_curl` via the scalar Hessian
  identity `Tide.electric`.
* `mass_tide`: Coulomb term and additional identities.
* `icon_trace`, `icon_dual`: calculations for the single-frequency
  polarization. These are the symbols of the linearized curvature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions
open scoped TensorRing.Gen

open _root_.Set _root_.Filter NP.Alt
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : V 4} {f g : V 4 → E}

/-- Continue derivative identities from open to closed wedge. -/
public lemma at_closed (hz : z ∈ closedWedge)
    {T : Type} [TopologicalSpace T] [T2Space T] {p q : V 4 → T}
    (hp : ContinuousAt p z) (hq : ContinuousAt q z) (e : EqOn p q wedge) :
    p z = q z :=
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (closedWedge_closure hz)
  tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[wedge] z)
    hp.continuousWithinAt hq.continuousWithinAt (eventually_mem_nhdsWithin.mono fun _ hw => e hw)

public lemma fderiv_closed (hz : z ∈ closedWedge)
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z)
    (e : EqOn f g wedge) :
    fderiv ℝ f z = fderiv ℝ g z :=
  at_closed hz (hf.fderiv_right (m := 0) (by simp)).continuousAt
    (hg.fderiv_right (m := 0) (by simp)).continuousAt
    (fun _ hw => (e.eventuallyEq_of_mem (isOpen_wedge.mem_nhds hw)).fderiv_eq)

public lemma pd_closed (hz : z ∈ closedWedge)
    (hf : ContDiffAt ℝ 1 f z) (hg : ContDiffAt ℝ 1 g z)
    (e : EqOn f g wedge) (i) :
    pd i f z = pd i g z := by
  rw [pd, pd, fderiv_closed hz hf hg e]

public lemma pd2_closed (hz : z ∈ closedWedge)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (e : EqOn f g wedge) (i j) :
    pd i (pd j f) z = pd i (pd j g) z :=
  pd_closed hz (hf.pd j (by decide)) (hg.pd j (by decide))
    (fun _ hw => (e.eventuallyEq_of_mem (isOpen_wedge.mem_nhds hw)).pd_eq) i

end

/-- Minus-one homogeneous linearized vacuum perturbation. -/
public structure Tide (k : ℕ∞ω) (f : V 4 → Mat 4 4) : Prop where
  cd {z} : z ∈ closedWedge → ContDiffAt ℝ k f z
  symm (z) : (f z).IsSymm
  homog {z} : z ∈ closedWedge → ∀ {d : ℝ}, 0 < d → d • f (d • z) = f z
  trace {z} : z ∈ closedWedge → ∀ j l, ∑ i, eta 4 i i * linR f z i j i l = 0

variable {z : V 4} {f g : V 4 → Mat 4 4} {k : ℕ∞ω}

public lemma linR_congr (h : f =ᶠ[𝓝 z] g) : linR f z = linR g z := by
  ext
  simp only [linR, (h.pd _).pd_eq]

public lemma linR_closed (hz : z ∈ closedWedge)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (e : EqOn f g wedge) : linR f z = linR g z := by
  ext
  simp only [linR, pd2_closed hz hf hg e]

public lemma linR_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    linR (f + g) z = linR f z + linR g z := by
  have H (i j) : pd i (pd j (f + g)) z = pd i (pd j f) z + pd i (pd j g) z :=
    congrArg (fun t => t.2 i j) (Coord.jet2_add hf hg)
  ext
  simp only [Pi.add_apply, linR, H, Matrix.add_apply]
  ring

namespace Tide

public lemma lower (hf : Tide k f) {m} (hm : m ≤ k) : Tide m f :=
  { hf with cd := fun hz => (hf.cd hz).of_le hm }

public lemma cd2 (hf : Tide ∞ f) (hz : z ∈ closedWedge) : ContDiffAt ℝ 2 f z :=
  (hf.cd hz).of_le (by decide)

public lemma add (hf : Tide ∞ f) (hg : Tide ∞ g) : Tide ∞ (f + g) where
  cd hz := (hf.cd hz).add (hg.cd hz)
  symm z := (hf.symm z).add (hg.symm z)
  homog hz _ hd := by rw [Pi.add_apply, Pi.add_apply, smul_add, hf.homog hz hd, hg.homog hz hd]
  trace hz j l := by
    simp only [linR_add (hf.cd2 hz) (hg.cd2 hz), Pi.add_apply, mul_add, Finset.sum_add_distrib,
      hf.trace hz, hg.trace hz, add_zero]

public lemma linR_homog (hf : Tide ∞ f) (hz : z ∈ closedWedge) {d : ℝ} (hd : 0 < d) :
    d ^ 3 • linR f (d • z) = linR f z := by
  let p := fun x => d • f (d • x)
  have hc : ContDiffAt ℝ 2 p z :=
    ((hf.cd2 (closedWedge_smul hz hd)).comp z (contDiffAt_id.const_smul d)).const_smul d
  rw [← linR_closed hz hc (hf.cd2 hz) (fun _ hw => hf.homog (wedge_closed hw) hd)]
  have aux (g : V 4 → Mat 4 4) (c : ℝ) (i) :
      pd i (fun x => c • g (d • x)) = fun x => (c * d) • pd i g (d • x) := by
    funext x
    change pd i (c • fun x => g (d • x)) x = _
    rw [pd_const_smul, pd, fderiv_comp_smul, smul_apply, mul_smul]
    rfl
  ext
  simp only [Pi.smul_apply, smul_eq_mul, linR, p, aux, Matrix.smul_apply]
  ring

/-! ## Linearized curvature -/

lemma fderiv_symm (hs : ∀ z, (f z).IsSymm) (z a) : (fderiv ℝ f z a).IsSymm := by
  let L := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toContinuousLinearEquiv
  have he : L ∘ f = f := funext hs
  have h := L.comp_fderiv (f := f) (x := z)
  rw [he] at h
  exact DFunLike.congr_fun h.symm a

lemma pd2_symm (hf : Tide k f) (z i j) : (pd i (pd j f) z).IsSymm :=
  fderiv_symm (f := pd j f) (fun x => fderiv_symm hf.symm x _) z _

lemma diag (r : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, (eta 4)⁻¹ i j * r i j = ∑ i, eta 4 i i * r i i := by
  rw [inv_eta]
  simp [eta, Matrix.diagonal_apply]

lemma weyl (hf : Tide 2 f) (hz : z ∈ closedWedge) : Weyl (eta 4) (linR f z) where
  skew_left := by intros; unfold linR; ring
  skew_right := by intros; unfold linR; ring
  swap := by
    intros
    simp only [linR, (hf.pd2_symm z _ _).apply, pd_comm (hf.cd hz)]
    ring
  bianchi := by
    intros
    simp only [linR, (hf.pd2_symm z _ _).apply, pd_comm (hf.cd hz)]
    ring
  trace j l := by rw [diag]; exact hf.trace hz j l

open Coord

lemma riem2_eq (hf : Tide k f) : riem2 (jet2 f z).2 = linR f z := by
  ext
  rw [riem2_apply]
  simp only [jet2, linR, (hf.pd2_symm z _ _).apply]
  ring

lemma jet2_const (A : Mat 4 4) (z) : jet2 (fun _ => A) z = ((A, 0), 0) := by
  have e (i) : pd i (fun _ : V 4 => A) = fun _ => 0 := funext fun _ => pd_const _
  simp only [jet2, e, pd_const]
  rfl

lemma contracted (hf : Tide k f) (hz : z ∈ closedWedge) :
    ricContract (eta 4)⁻¹ (linR f z) = 0 := by
  ext j l
  rw [ricContract_apply, diag]
  exact hf.trace hz j l

public lemma ricci (hf : Tide 2 f) (hz : z ∈ closedWedge) :
    HasDerivAt (fun s : ℝ => Coord.ricci (fun w => eta 4 + s • f w) z) 0 0 := by
  have h : IsMetricAt 2 (fun _ => eta 4) z :=
    ⟨contDiffAt_const, Eventually.of_forall (fun _ => isSymm_eta 4), (lorentz_eta 4).det_ne⟩
  have H := h.hasDerivAt_add_ricci (hf.cd hz) (Eventually.of_forall hf.symm)
  simp only [jet2_const, dRicExpr, dRiemExpr, riemExpr, christExpr, map_zero,
    zero_apply, add_zero, hf.riem2_eq, hf.contracted hz] at H
  exact H

/-! ## Maxwell equations -/

lemma cdpp (hf : Tide ∞ f) (hz : z ∈ closedWedge) (i j) :
    ContDiffAt ℝ ∞ (pd i (pd j f)) z :=
  ((hf.cd hz).pd j (m := ∞) (by decide)).pd i (by decide)

lemma cdpp' (hf : Tide ∞ f) (hz : z ∈ closedWedge) :
    ContDiffAt ℝ ∞ (fun x i j => pd i (pd j f) x) z :=
  contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => hf.cdpp hz i j

lemma Rcd (hf : Tide ∞ f) (hz : z ∈ closedWedge) :
    ContDiffAt ℝ ∞ (linR f) z := by
  rw [← show (fun x => riem2 (jet2 f x).2) = linR f from funext fun _ => hf.riem2_eq]
  exact riem2.contDiff.contDiffAt.comp z (hf.cdpp' hz)

lemma Rpd (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a) :
    pd a (linR f) z = riem2 (fun i j => pd a (pd i (pd j f)) z) := by
  let p := fun x i j => pd i (pd j f) x
  rw [← show (fun x => riem2 (p x)) = linR f from funext fun _ => hf.riem2_eq]
  have h : DifferentiableAt ℝ p z := (hf.cdpp' hz).differentiableAt (by decide)
  rw [pd_clm_comp riem2 h]
  congr 1
  funext i j
  rw [← pd_apply h]
  exact (pd_apply ((differentiableAt_pi.mp h) i) j).symm

lemma curl_right (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a i j k l) :
    pd a (linR f) z i j k l + pd k (linR f) z i j l a + pd l (linR f) z i j a k = 0 := by
  simp only [hf.Rpd hz, riem2_apply, pd_comm ((hf.cd hz).pd _ (by decide))]
  ring

lemma curl_left (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a i j k l) :
    pd a (linR f) z i j k l + pd i (linR f) z j a k l + pd j (linR f) z a i k l = 0 := by
  have e (a i j) : pd a (pd i (pd j f)) z = pd a (pd j (pd i f)) z := by
    apply Filter.EventuallyEq.pd_eq
    exact ((hf.cd2 hz).eventually (by decide)).mono (fun _ hw => pd_comm hw i j)
  simp only [hf.Rpd hz, riem2_apply, pd_comm ((hf.cd hz).pd _ (by decide)), e]
  ring

lemma skew (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a i j k l) :
    pd a (linR f) z i j k l = -pd a (linR f) z i j l k := by
  simp only [hf.Rpd hz, riem2_apply]
  ring

lemma trace_pd (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a j l) :
    ∑ i, eta 4 i i * pd a (linR f) z i j i l = 0 := by
  let L := ricContract (eta 4)⁻¹
  have hc : ContDiffAt ℝ 1 (fun x => L (linR f x)) z :=
    L.contDiff.contDiffAt.comp z ((hf.Rcd hz).of_le (by decide))
  have e := pd_closed hz hc (g := fun _ => 0) contDiffAt_const
    (fun _ hw => hf.contracted (wedge_closed hw)) a
  rw [pd_clm_comp L ((hf.Rcd hz).differentiableAt (by decide)), pd_const] at e
  have e' := congrArg (fun A => A j l) e
  dsimp only [L] at e'
  rw [ricContract_apply, diag] at e'
  exact e'

lemma div (hf : Tide ∞ f) (hz : z ∈ closedWedge) (j k l) :
    ∑ i, eta 4 i i * pd i (linR f) z i j k l = 0 := by
  have e (i) : pd i (linR f) z i j k l =
      pd k (linR f) z i j i l - pd l (linR f) z i j i k := by
    have h := hf.curl_right hz i i j k l
    rw [hf.skew hz k] at h
    linarith only [h]
  simp only [e, mul_sub, Finset.sum_sub_distrib, hf.trace_pd hz, sub_self]

public lemma maxwell (hf : Tide ∞ f) (hz : z ∈ closedWedge) :
    MaxwellAt (fun _ => eta 4) (linR f) z where
  cd := hf.Rcd hz
  weyl := (hf.lower (by decide)).weyl hz
  div j k l := by
    simp only [nabla4, christ_const, Pi.zero_apply, zero_mul, add_zero,
      Finset.sum_const_zero, sub_zero]
    rw [diag]
    exact hf.div hz j k l
  curl a i j k l := by
    simp only [nabla4, christ_const, Pi.zero_apply, zero_mul, add_zero,
      Finset.sum_const_zero, sub_zero]
    exact hf.curl_left hz a i j k l

end Tide

/-! ## Electric part and scalar Hessian -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Physical directional derivative. -/
@[expose] public def kick (a : V 4) (f : V 4 → E) (z : V 4) : E := fderiv ℝ f z a

variable {u : V 4 → E}

public lemma kick_cd {j} (hu : ContDiffAt ℝ k u z) (a) (hj : j + 1 ≤ k) :
    ContDiffAt ℝ j (kick a u) z :=
  (hu.fderiv_right hj).clm_apply contDiffAt_const

lemma kick2 (hu : ContDiffAt ℝ 2 u z) (a b) :
    kick a (kick b u) z = fderiv ℝ (fderiv ℝ u) z a b := by
  have hd := (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  unfold kick
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

public lemma kick_comm (hu : ContDiffAt ℝ 2 u z) (a b) :
    kick a (kick b u) z = kick b (kick a u) z := by
  rw [kick2 hu, kick2 hu]
  exact hu.isSymmSndFDerivAt (by simp) a b

public lemma kick2_sum (hu : ContDiffAt ℝ 2 u z) (a b) :
    kick a (kick b u) z = ∑ i, a i • ∑ j, b j • pd i (pd j u) z := by
  rw [kick, fderiv_apply_eq_sum_pd]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  change kick (Pi.single i 1) (kick b u) z = _
  rw [kick_comm hu, kick]
  change fderiv ℝ (pd i u) z b = _
  rw [fderiv_apply_eq_sum_pd]
  exact Finset.sum_congr rfl fun j _ => by rw [pd_comm hu]

end

public lemma linR_eval (hf : ContDiffAt ℝ 2 f z) (a b c d) :
    eval4 (linR f z) a b c d =
      (bil (kick c (kick b f) z) a d + bil (kick d (kick a f) z) b c -
        bil (kick c (kick a f) z) b d - bil (kick d (kick b f) z) a c) / 2 := by
  simp only [kick2_sum hf, sum_bil, smul_bil]
  simp only [eval4, linR, bil, Matrix.mulVec, dotProduct]
  tensor_ring!

/-- Scalar for the radial Hessian identity. -/
@[expose] public def span (f : V 4 → Mat 4 4) (z : V 4) : ℝ := bil (f z) z z

public lemma span_cd (hf : ContDiffAt ℝ k f z) : ContDiffAt ℝ k (span f) z :=
  hf.bil contDiffAt_id contDiffAt_id

namespace Tide

lemma kick_span (hd : DifferentiableAt ℝ f z) (hs : (f z).IsSymm) (a) :
    kick a (span f) z = span (kick a f) z + 2 * bil (f z) a z := by
  have h := fderiv_bil hd differentiableAt_id differentiableAt_id a
  refine h.trans ?_
  simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq]
  rw [hs.bil_comm z a, add_assoc, two_mul]
  rfl

lemma quad (hf : Tide ∞ f) (hz : z ∈ closedWedge) (b a) :
    kick b (kick a (span f)) z =
      span (kick b (kick a f)) z + 2 * bil (kick a f z) b z +
        2 * (bil (kick b f z) a z + bil (f z) a b) := by
  have e : kick a (span f) =ᶠ[𝓝 z] fun x => span (kick a f) x + 2 * bil (f x) a x := by
    filter_upwards [(hf.cd2 hz).eventually (by decide)] with x hx
    exact kick_span (hx.differentiableAt (by decide)) (hf.symm x) a
  have hd := (hf.cd hz).differentiableAt (by decide)
  have hdk := kick_cd (hf.cd hz) a (j := 1) (by decide)
  have hs : (kick a f z).IsSymm := fderiv_symm hf.symm z a
  have hid : DifferentiableAt ℝ (fun x => x) z := differentiableAt_id
  have hb := hd.bil (differentiableAt_const a) hid
  rw [← kick_span (hdk.differentiableAt one_ne_zero) hs, kick, e.fderiv_eq,
    fderiv_fun_add ((span_cd hdk).differentiableAt one_ne_zero) (hb.const_mul _),
    fderiv_const_mul hb, add_apply, smul_apply, smul_eq_mul,
    fderiv_bil hd (differentiableAt_const a) hid]
  simp [kick, bil_zero_left]

lemma euler (hf : Tide ∞ f) (hz : z ∈ closedWedge) : kick z f z = -f z := by
  have h : HasDerivAt (fun d : ℝ => d • z) z 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const z
  have hd : HasDerivAt (fun d : ℝ => f (d • z)) (kick z f z) 1 :=
    (show HasFDerivAt f (fderiv ℝ f z) ((1 : ℝ) • z) by
      rw [one_smul]; exact ((hf.cd hz).differentiableAt (by decide)).hasFDerivAt
    ).comp_hasDerivAt (𝕜 := ℝ) 1 h
  have zero := ((hasDerivAt_id' (1 : ℝ)).smul hd).unique
    ((hasDerivAt_const (1 : ℝ) (f z)).congr_of_eventuallyEq
      ((eventually_gt_nhds zero_lt_one).mono fun _ hr => hf.homog hz hr))
  simp only [one_smul] at zero
  exact eq_neg_of_add_eq_zero_left zero

lemma euler2 (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a) :
    kick a (kick z f) z = (-2 : ℝ) • kick a f z := by
  have hc := hf.cd2 hz
  have h1 := hc.fderiv_right (m := 1) (by decide)
  have e := fderiv_closed hz (h1.clm_apply contDiffAt_id)
    ((hc.of_le (by decide)).neg)
    (fun _ hw => hf.euler (wedge_closed hw))
  rw [fderiv_clm_apply (h1.differentiableAt one_ne_zero) differentiableAt_id, fderiv_id,
    fderiv_fun_neg] at e
  have h : kick a f z + kick a (kick z f) z = -kick a f z := by
    rw [kick2 hc]; exact DFunLike.congr_fun e a
  rw [neg_smul, two_smul]
  exact (eq_sub_of_add_eq' h).trans (by abel)

/-- For homogeneous perturbations the radial contraction of the
linearized Riemann tensor is a scalar Hessian (Euler). -/
public lemma electric (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a b) :
    radialE (linR f) a b z = -kick b (kick a (span f)) z / 2 := by
  have hs : (kick a f z).IsSymm := fderiv_symm hf.symm z a
  rw [radialE, linR_eval (hf.cd2 hz), hf.quad hz, span,
    kick_comm (hf.cd2 hz) z a, hf.euler2 hz a, hf.euler2 hz b, hf.euler2 hz z, hf.euler hz,
    smul_bil, hs.bil_comm z b, smul_bil, smul_bil, neg_bil]
  ring

public lemma radial_curl (hf : Tide ∞ f) (hz : z ∈ closedWedge) (a b c) :
    fderiv ℝ (radialE (linR f) a b) z c =
      fderiv ℝ (radialE (linR f) a c) z b := by
  let u := kick a (span f)
  have hu : ContDiffAt ℝ 2 u z := kick_cd (span_cd (hf.cd hz)) a (by decide)
  have h (v) : fderiv ℝ (radialE (linR f) a v) z =
      (-(2⁻¹) : ℝ) • fderiv ℝ (kick v u) z := by
    have hc : ContDiffAt ℝ 1 (radialE (linR f) a v) z :=
      ((hf.Rcd hz).of_le (by decide)).eval4 contDiffAt_id contDiffAt_const
        contDiffAt_id contDiffAt_const
    rw [← fderiv_const_mul ((kick_cd hu v (j := 1) (by decide)).differentiableAt one_ne_zero)]
    refine fderiv_closed hz hc (contDiffAt_const.mul (kick_cd hu v (by decide))) ?_
    intro x hx
    rw [hf.electric (wedge_closed hx)]
    dsimp [u]; ring
  rw [h, h, smul_apply, smul_apply]
  exact congrArg _ (kick_comm hu c b)

end Tide

/-! ## Coulomb (mass) term -/

@[expose] public def mass (m : ℝ) (z : V 4) : Mat 4 4 :=
  (2 * m / rad (sp z)) • 1

namespace Coulomb

def r (z : V 4) := rad (sp z)

lemma r_cd (hr : 0 < r z) : ContDiffAt ℝ k r z :=
  (contDiffAt_rad (rad_pos_iff.mp hr)).comp z (spCLM 3).contDiff.contDiffAt

def s (a b : V 4) := sp a ⬝ᵥ sp b

lemma s_comm (a b) : s a b = s b a := dotProduct_comm _ _

lemma sz (z : V 4) : s z z = r z ^ 2 := (rad_sq _).symm

lemma cd (hr : 0 < r z) (m) : ContDiffAt ℝ k (mass m) z :=
  (contDiffAt_const.div (r_cd hr) hr.ne').smul contDiffAt_const

lemma r_deriv (hr : 0 < r z) (a) :
    fderiv ℝ r z a = s a z / r z := by
  have hx : spCLM 3 z ≠ 0 := rad_pos_iff.mp hr
  change fderiv ℝ (rad ∘ spCLM 3) z a = _
  rw [fderiv_comp z (differentiableAt_rad hx) (spCLM 3).differentiableAt,
    (spCLM 3).fderiv, ContinuousLinearMap.comp_apply, fderiv_rad hx, dir,
    smul_dotProduct, s_comm a]
  exact inv_mul_eq_div _ _

def line (z a : V 4) (t : ℝ) := z + t • a

lemma d_line (z a) : HasDerivAt (line z a) a 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add z

lemma line0 (z a) : line z a 0 = z := by simp [line]

lemma on_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (hf : ContDiffAt ℝ 1 f z) (a) :
    HasDerivAt (fun t => f (line z a t)) (kick a f z) 0 :=
  (show HasFDerivAt f (fderiv ℝ f z) (line z a 0) by
      rw [line0]
      exact (hf.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt _ (d_line z a)

lemma first (hr : 0 < r z) (m a) :
    kick a (mass m) z = (-2 * m * s a z / (r z) ^ 3) • 1 := by
  have h := ((hasDerivAt_const (0 : ℝ) (2 * m)).div (on_line (r_cd hr) a)
    (by simpa only [line0] using hr.ne')).smul_const (1 : Mat 4 4)
  refine ((on_line (cd hr m) a).unique h).trans ?_
  rw [line0, kick, r_deriv hr]
  congr 1
  field_simp
  ring

def K (z a b : V 4) := 3 * s a z * s b z / (r z) ^ 2 - s a b

lemma second (hr : 0 < r z) (m b a) :
    kick b (kick a (mass m)) z = (2 * m / (r z) ^ 3 * K z a b) • 1 := by
  have hs : HasDerivAt (fun t => s a (line z b t)) (s a b) 0 := by
    have e (t) : s a (line z b t) = s a z + t * s a b := by
      change sp a ⬝ᵥ (sp z + t • sp b) = _
      rw [dotProduct_add, dotProduct_smul]; rfl
    simp only [e]
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (s a b)).const_add (s a z)
  have h := ((hs.const_mul (-2 * m)).div ((on_line (r_cd hr) b).pow 3) (by
    simp only [Pi.pow_apply, line0]; positivity)).smul_const (1 : Mat 4 4)
  have hc := on_line (kick_cd (cd (k := 2) hr m) a (by decide)) b
  refine (hc.unique (h.congr_of_eventuallyEq ?_)).trans ?_
  · have ht : Tendsto (line z b) (𝓝 0) (𝓝 z) :=
      by simpa only [ContinuousAt, line0] using (d_line z b).continuousAt
    filter_upwards [ht.eventually ((r_cd (k := 1) hr).continuousAt.eventually
      (eventually_gt_nhds hr))] with t ht
    exact first ht _ _
  · simp only [Pi.pow_apply, line0, kick, r_deriv hr, K]
    congr 1
    push_cast
    field_simp
    ring

lemma K_comm (z a b) : K z a b = K z b a := by
  simp only [K, s_comm a b]
  ring

lemma eval (hr : 0 < r z) (m a b c d) :
    eval4 (linR (mass m) z) a b c d = m / (r z) ^ 3 *
      (K z b c * (a ⬝ᵥ d) + K z a d * (b ⬝ᵥ c) -
        K z a c * (b ⬝ᵥ d) - K z b d * (a ⬝ᵥ c)) := by
  simp only [linR_eval (cd hr m), second hr, smul_bil, bil_one]
  ring

lemma Kru (hr : 0 < r z) (d) : K z z d = 2 * s z d := by
  rw [K, sz, s_comm d z]
  field_simp
  ring

lemma dot (a b : V 4) : a ⬝ᵥ b = a 0 * b 0 + s a b :=
  Fin.sum_univ_succ (fun i => a i * b i)

def window (z a d : V 4) : ℝ :=
  -s a d + (3 * s a z * z 0 / (r z) ^ 2 - 2 * a 0) * d 0

lemma radial (hr : 0 < r z) (m a c d) :
    eval4 (linR (mass m) z) z a c d = m / (r z) ^ 3 *
      (bil (eta 4) z c * window z a d - bil (eta 4) z d * window z a c) := by
  rw [eval hr, Kru hr, Kru hr]
  congr 1
  have e (c : V 4) : bil (eta 4) z c = -(z 0 * c 0) + s z c := bil_eta z c
  simp only [dot, K, window, e, s_comm c z, s_comm d z]
  ring

end Coulomb

open Coulomb

/-- Inserting the radius in the first pair gives a simple two-form with
a radial factor in the other pair. In particular the dual has zero
double radial contraction. -/
public lemma mass_simple (hz : z ∈ closedWedge) (m a) :
    ∃ p : V 4 → ℝ, ∀ c d,
      eval4 (linR (mass m) z) z a c d = bil (eta 4) z c * p d - bil (eta 4) z d * p c := by
  refine ⟨fun d => m / (r z) ^ 3 * window z a d, fun c d => ?_⟩
  rw [radial hz.2]
  ring

public lemma mass_edge (hz : 0 < rad (sp z)) (ht : z 0 = -rad (sp z)) (m a b) :
    radialE (linR (mass m)) a b z =
      -(2 * m) / rad (sp z) ^ 3 * bil (eta 4) z a * bil (eta 4) z b := by
  change 0 < r z at hz
  change z 0 = -r z at ht
  have e (c : V 4) : bil (eta 4) z c = -(z 0 * c 0) + s z c := bil_eta z c
  have w : window z a z = 2 * bil (eta 4) z a := by
    rw [window, e, s_comm z a, ht]
    field_simp
    ring
  rw [radialE, radial hz, e z, sz, ht, w, r]
  ring

namespace Coulomb

def u (i : Fin 4) : V 4 := Pi.single i 1

lemma uz : sp (u 0) = 0 := by
  funext i; simp [sp, u]

lemma us (i : Fin 3) : sp (u i.succ) = Pi.single i 1 := by
  funext j; simp [sp, u, Pi.single_apply]

lemma Kz (z a) : K z (u 0) a = 0 := by simp [K, s, uz]

lemma etaK (z a i) : eta 4 i i * K z (u i) a = K z (u i) a := by
  cases i using Fin.cases
  · simp only [Kz, mul_zero]
  simp [eta_apply]

lemma Ktrace (hr : 0 < r z) : ∑ i, K z (u i) (u i) = 0 := by
  rw [Fin.sum_univ_succ, Kz, zero_add]
  simp only [K, s, us, single_dotProduct, one_mul, Pi.single_eq_same]
  have e : ∑ i, sp z i * sp z i = r z ^ 2 := sz z
  simp only [mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, e,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma trace (hr : 0 < r z) (m j l) :
    ∑ i, eta 4 i i * linR (mass m) z i j i l = 0 := by
  have hu (i j) : u i ⬝ᵥ u j = if i = j then 1 else 0 := by
    simp only [u, single_dotProduct, Pi.single_apply, one_mul]
  have e (i) : linR (mass m) z i j i l = eval4 (linR (mass m) z) (u i) (u j) (u i) (u l) :=
    (eval4_single ..).symm
  have ht : ∑ i, eta 4 i i = 2 := by
    rw [Fin.sum_univ_succ]
    norm_num [eta_apply]
  simp only [e, eval hr, hu, ite_true]
  tensor_ring [Ktrace hr, ht, K_comm z, etaK z]

end Coulomb

public lemma mass_tide (m) : Tide ∞ (mass m) where
  cd hz := cd hz.2 m
  symm _ := Matrix.isSymm_one.smul _
  trace hz := trace hz.2 m
  homog {z} _ {d} hd := by
    have e : sp (d • z) = d • sp z := rfl
    rw [mass, mass, e, rad_smul, abs_of_pos hd, smul_smul, ← div_div,
      ← mul_div_assoc, mul_div_cancel₀ _ hd.ne']

/-! ## Single symbol

At a direction n, the curvature polarization is the following algebraic
Weyl tensor. We check trace and duality sitewise, before taking
the differentiated mean.
-/

@[expose] public def flag (n : V 3) : V 4 := tx 1 (-n)

@[expose] public def icon (B : V 3 → Mat 3 3) (n : V 3) : T4 4 := fun i j k l =>
  (flag n k * (flag n j * pad (B n) i l) + flag n l * (flag n i * pad (B n) j k) -
    flag n k * (flag n i * pad (B n) j l) - flag n l * (flag n j * pad (B n) i k)) / 2

variable {B : V 3 → Mat 3 3} {n : V 3}

public lemma flag_zero (n) : flag n 0 = 1 := rfl

public lemma flag_succ (n i) : flag n i.succ = -n i := by simp [flag]

public lemma flag_sp (hn : rad n = 1) :
    ∑ i : Fin 3, flag n i.succ * flag n i.succ = 1 := by
  simp only [flag_succ, neg_mul_neg]
  exact rad_eq_one.mp hn

public lemma flag_div (h : TT k B) (hn : rad n = 1) (j) :
    ∑ i : Fin 3, flag n i.succ * pad (B n) i.succ j = 0 := by
  cases j using Fin.cases with
  | zero => simp [pad_zero_right]
  | succ j =>
    have hs (i) : B n i j = B n j i := (h.symm _ hn).apply _ _
    simp only [flag_succ, pad_succ, neg_mul, Finset.sum_neg_distrib, hs, mul_comm (n _)]
    have hm := congrFun (h.tangent _ hn) j
    exact neg_eq_zero.mpr hm

public lemma pad_trace (h : TT k B) (hn : rad n = 1) : (pad (B n)).trace = 0 := by
  change ∑ i, pad (B n) i i = 0
  rw [Fin.sum_univ_succ, pad_zero_left, zero_add]
  simp only [pad_succ]
  exact h.trace _ hn

public lemma icon_trace (h : TT k B) (hn : rad n = 1) (j l) :
    ∑ i, eta 4 i i * icon B n i j i l = 0 := by
  have null : ∑ i, eta 4 i i * flag n i * flag n i = 0 := by
    rw [Fin.sum_univ_succ, flag_zero]
    simp [eta_apply, flag_sp hn]
  have trace : ∑ i, eta 4 i i * pad (B n) i i = 0 := by
    have t : ∑ i, pad (B n) i i = 0 := pad_trace h hn
    rw [← t, Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => pad (B n) i i)]
    simp [eta_apply, pad_zero_left]
  have d (j) : ∑ i, eta 4 i i * flag n i * pad (B n) i j = 0 := by
    rw [Fin.sum_univ_succ]
    simp [eta_apply, pad_zero_left, flag_div h hn]
  unfold icon
  tensor_ring [null, trace, d, (pad_symm (h.symm _ hn)).apply]

namespace Polar

def e (i : Fin 3) : V 3 := Pi.single i 1

def skew (A : Mat 3 3) : V 3 := ∑ i, e i ⨯₃ A i

lemma symm (A : Mat 3 3) (hs : skew A = 0) : A.IsSymm := by
  ext i j
  have h : e i ⨯₃ e j ⬝ᵥ skew A = 0 := by rw [hs, dotProduct_zero]
  rw [skew, dotProduct_sum] at h
  simp only [cross_dot_cross, e, single_dotProduct, one_mul, Pi.single_apply] at h
  symm
  simpa [Finset.sum_sub_distrib, sub_eq_zero] using h

lemma roll_symm (h : TT k B) (hn : rad n = 1) : (roll B n).IsSymm := by
  apply symm
  change ∑ i, e i ⨯₃ (-(n ⨯₃ B n i)) = 0
  simp only [map_neg, cross_cross_eq_smul_sub_smul', e,
    single_dotProduct, dotProduct_single, one_mul, mul_one, neg_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul]
  have ht : ∑ i, B n i i = 0 := h.trace _ hn
  rw [ht, zero_smul, sub_zero]
  rw [← h.tangent _ hn]
  funext j
  rw [Finset.sum_apply]
  change _ = ∑ i, B n j i * n i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, (h.symm _ hn).apply j i, smul_eq_mul, mul_comm]

end Polar

public lemma tt_roll (h : TT k B) : TT k (roll B) where
  symm _ := Polar.roll_symm h
  trace n hn := by
    simp [roll, Matrix.trace, Fin.sum_univ_succ, cross_apply]
    rw [(h.symm n hn).apply 0 1, (h.symm n hn).apply 0 2, (h.symm n hn).apply 1 2]
    ring
  tangent n _ := by
    funext i
    change -(n ⨯₃ B n i) ⬝ᵥ n = 0
    rw [neg_dotProduct, dotProduct_comm, dot_self_cross, neg_zero]
  cd n hn := by
    let L : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
      ((LinearMap.toContinuousLinearMap).toLinearMap.comp crossProduct).toContinuousLinearMap
    change ContDiffAt ℝ k (fun x i => -(L x (B x i))) n
    have hc : ContDiffAt ℝ k (fun x i => B x i) n := h.cd n hn
    exact contDiffAt_pi.2 fun i =>
      (L.contDiff.contDiffAt.clm_apply (contDiffAt_pi.mp hc i)).neg

namespace Polar

lemma orient_eq (a b c d) :
    orient a b c d =
      a 0 * (sp b ⬝ᵥ sp c ⨯₃ sp d) - b 0 * (sp a ⬝ᵥ sp c ⨯₃ sp d) +
      c 0 * (sp a ⬝ᵥ sp b ⨯₃ sp d) - d 0 * (sp a ⬝ᵥ sp b ⨯₃ sp c) := by
  simp only [triple_product_eq_det]
  rw [orient, Matrix.det_succ_column_zero]
  let r := ![a, b, c, d]
  have e (f : Fin 3 → Fin 4) : (Matrix.of r).submatrix f Fin.succ =
      Matrix.of ![sp (r (f 0)), sp (r (f 1)), sp (r (f 2))] := by
    ext i j
    fin_cases i <;> rfl
  simp only [show ![a, b, c, d] = r from rfl, e]
  norm_num [Fin.sum_univ_four, sub_eq_add_neg]
  rfl

lemma orient_skew (a b c d) : orient a b c d = -orient a b d c := by
  simp only [orient_eq]
  rw [← cross_anticomm (sp c) (sp d), dotProduct_neg, dotProduct_neg]
  ring

lemma vol_skew (i j k l) : vol4 i j k l = -vol4 i j l k := orient_skew ..

lemma lin (a b c) : IsLinearMap ℝ (orient a b c) := by
  constructor
  · intro d e
    simp only [orient_eq, sp_add, map_add, dotProduct_add, Pi.add_apply]
    ring
  · intro t d
    simp only [orient_eq, sp_smul, map_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul]
    ring

lemma expand_last (a b c d) : orient a b c d =
    ∑ i, d i * orient a b c (Pi.single i 1) :=
  clm_apply_eq_sum ((lin a b c).mk' _).toContinuousLinearMap d

lemma expand_third (a b c d) : orient a b c d =
    ∑ i, c i * orient a b (Pi.single i 1) d := by
  rw [orient_skew, expand_last, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [orient_skew a b d, mul_neg, neg_neg]

/-- Second-slot Hodge operation on a null polarization factor,
using vector triple products. -/
lemma spiral (hn : rad n = 1) {v : V 3} (hv : n ⬝ᵥ v = 0) (a b : V 4) :
    orient a b (tx (-1) (-n)) (tx 0 v) =
      (a 0 - sp a ⬝ᵥ n) * (sp b ⬝ᵥ -(n ⨯₃ v)) -
      (b 0 - sp b ⬝ᵥ n) * (sp a ⬝ᵥ -(n ⨯₃ v)) := by
  have e := cross_dot_cross (sp a) (sp b) n (-(n ⨯₃ v))
  have t : n ⨯₃ -(n ⨯₃ v) = v := by
    rw [map_neg, cross_cross_eq_smul_sub_smul', rad_eq_one.mp hn,
      hv, one_smul, zero_smul, zero_sub, neg_neg]
  rw [t, dotProduct_comm _ v, triple_product_permutation] at e
  rw [orient_eq, sp_tx, sp_tx, tx_zero, tx_zero, map_neg, LinearMap.neg_apply, e]
  ring

public lemma flag_eq (n) (i) :
    (Pi.single i 1 : V 4) 0 - sp (Pi.single i 1) ⬝ᵥ n = flag n i := by
  cases i using Fin.cases
  · rw [sp_single_zero, Pi.single_eq_same, flag_zero, zero_dotProduct, sub_zero]
  · rw [sp_single_succ, single_dotProduct, flag_succ]
    simp

lemma read (w : V 3) (i) : sp (Pi.single i 1) ⬝ᵥ w = tx 0 w i := by
  cases i using Fin.cases <;> simp [sp_single_zero, sp_single_succ]

lemma spin (hn : rad n = 1) {v : V 3} (hv : n ⬝ᵥ v = 0) (k l) :
    ∑ p, ∑ q, vol4 k l p q * eta 4 p p * eta 4 q q * flag n p * tx 0 v q =
      flag n k * tx 0 (-(n ⨯₃ v)) l - flag n l * tx 0 (-(n ⨯₃ v)) k := by
  have e := spiral hn hv (Pi.single k 1) (Pi.single l 1)
  rw [flag_eq, flag_eq, read, read] at e
  rw [← e, expand_third]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [expand_last, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : eta 4 p p * flag n p = tx (-1) (-n) p := by
    cases p using Fin.cases <;> simp [eta_apply, flag]
  have e2 : eta 4 q q * tx 0 v q = tx 0 v q := by
    cases q using Fin.cases <;> simp [eta_apply]
  calc
    _ = (eta 4 p p * flag n p) * ((eta 4 q q * tx 0 v q) * vol4 k l p q) := by ring
    _ = _ := by rw [e1, e2]; rfl

lemma row (h : TT k B) (hn : rad n = 1) (i a b) :
    ∑ p, ∑ q, vol4 a b p q * eta 4 p p * eta 4 q q * flag n p * pad (B n) i q =
      flag n a * pad (roll B n) i b - flag n b * pad (roll B n) i a := by
  cases i using Fin.cases with
  | zero => simp [pad_zero_left]
  | succ i =>
    have e (A : Mat 3 3) (j) : pad A i.succ j = tx 0 (A i) j := by
      cases j using Fin.cases <;> simp [pad_zero_right, pad_succ]
    simp only [e]
    have ht : n ⬝ᵥ B n i = 0 := by
      rw [dotProduct_comm]
      exact congrFun (h.tangent n hn) i
    exact spin hn ht a b

end Polar

public lemma icon_dual (h : TT k B) (hn : rad n = 1) :
    dual2 (icon B n) = icon (roll B) n := by
  ext i j p q
  simp only [dual2, icon]
  tensor_ring [Polar.vol_skew, Polar.row h hn]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel
