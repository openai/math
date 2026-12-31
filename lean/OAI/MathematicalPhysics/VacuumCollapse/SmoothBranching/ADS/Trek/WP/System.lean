module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Continue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI

/-!
# The wave system for sweep continuation

For the leg Cauchy lemma of `WP`. See `Sweep` on gauge/forcing
and propagation in the physical coordinates. Here we pull the
operator to the sweep coordinates, formulate as an abstract
quasilinear wave equation and set up the periodic problem.

* `system` is the abstract equation and `backdrop` its periodized
  parameters (constant in a large radial buffer).
* Until reaching target time, a periodic solution gives a physical
  `Voyage`. The bounds from `Sweep` then allow continuation.
* For smooth families, we get standard stability of these periodic
  Cauchy developments by perturbation and uniqueness on slabs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

section
namespace Sys
open SmoothBranching.Extensions
open scoped RealLinear

open _root_.Set _root_.Filter Past PDE PDE.Ein
open Past.LR (t)
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

section

/-! ## Operator in a chart -/

abbrev Hess := Fin 4 → Fin 4 → V 4

def hess (Z : V 4 → V 4) (p : V 4) : Hess :=
  fun i j => pd i (pd j Z) p

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def drift (A : Mat 4 4) (D : Hess) (w : Fin 4 → E) : E :=
  ∑ i, ∑ j, A i j • ∑ a, D i j a • w a

def carry (J : Mat 4 4) (w : Fin 4 → E) : Fin 4 → E :=
  fun i => ∑ a, J a i • w a

lemma carry_mul (J K : Mat 4 4) (w : Fin 4 → E) :
    carry J (carry K w) = carry (K * J) w := by
  funext i
  simp only [carry, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (J _ _)]

lemma carry_one (w : Fin 4 → E) : carry 1 w = w := by
  funext i
  simp [carry, Matrix.one_apply]

variable {Z : V 4 → V 4} {p : V 4} {g : V 4 → E}

lemma gradient (hz : DifferentiableAt ℝ Z p) (hg : DifferentiableAt ℝ g (Z p)) :
    grad (g ∘ Z) p = carry (jacobian Z p) (grad g (Z p)) :=
  funext fun _ => (pd_fun_comp hg hz).trans (sum_smul_grad ..).symm

omit [NormedSpace ℝ E] in
lemma reverse4 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ b, ∑ a, ∑ j, ∑ i, f i j a b := by
  simp only [show ∀ i j, ∑ a, ∑ b, f i j a b = ∑ b, ∑ a, f i j a b from
    fun _ _ => Finset.sum_comm,
    show ∀ i, ∑ j, ∑ b, ∑ a, f i j a b = ∑ b, ∑ j, ∑ a, f i j a b from
      fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [show ∀ i, ∑ j, ∑ a, f i j a b = ∑ a, ∑ j, f i j a b from
    fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma second (A J : Mat 4 4) (d : Fin 4 → Fin 4 → E) :
    ∑ i, ∑ j, A i j • ∑ a, J a j • ∑ b, J b i • d b a =
    ∑ b, ∑ a, (J * A * Jᵀ) b a • d b a := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [reverse4]
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  rw [← mul_assoc, mul_comm, ← mul_assoc]

lemma principal (A : Mat 4 4)
    (hz : ContDiffAt ℝ 2 Z p) (hg : ContDiffAt ℝ 2 g (Z p)) :
    wavePrincipal A (g ∘ Z) p = drift A (hess Z p) (grad g (Z p)) +
      wavePrincipal (jacobian Z p * A * (jacobian Z p)ᵀ) g (Z p) := by
  have hz' := hz.differentiableAt (by decide)
  have h1 j : pd j (g ∘ Z) =ᶠ[𝓝 p]
      (fun q => ∑ a, pd j Z q a • pd a g (Z q)) := by
    filter_upwards [hz.eventually (by decide),
      hz.continuousAt.eventually (hg.eventually (by decide))] with q hq hq'
    exact congrFun (gradient (hq.differentiableAt (by decide))
      (hq'.differentiableAt (by decide))) j
  have hij i j : pd i (pd j (g ∘ Z)) p =
      (∑ a, hess Z p i j a • pd a g (Z p)) +
      ∑ a, jacobian Z p a j • ∑ b, jacobian Z p b i • pd b (pd a g) (Z p) := by
    have hd := (hz.pd j (m := 1) le_rfl).differentiableAt (by decide)
    have hgd a := (hg.pd a (m := 1) le_rfl).differentiableAt (by decide)
    have hu := differentiableAt_pi.mp hd
    have hv a : DifferentiableAt ℝ (fun q => pd a g (Z q)) p := (hgd a).comp p hz'
    rw [(h1 j).pd_eq, pd_fun_sum (fun a _ => (hu a).fun_smul (hv a)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [pd_fun_smul (hu a) (hv a), pd_apply hd, pd_fun_comp (hgd a) hz',
      ← sum_smul_grad]
    rfl
  simp only [wavePrincipal, hij, smul_add, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (second A _ (fun b a => pd b (pd a g) (Z p)))

end

lemma pull_sliced {J G : Mat 4 4} (hd : J.det ≠ 0) (hg : Sliced G)
    (ht : bil G⁻¹ (J 0) (J 0) < 0) :
    Sliced (pull G J⁻¹) := by
  refine ⟨hg.toLorentz.pull (mat_inv_det_ne hd), ?_⟩
  rw [inv_pull, mat_inv_inv hd, Matrix.mul_assoc]
  exact ht

/-! ## State and parameters -/

def subspace : Submodule ℝ (Mat 4 4) where
  carrier := {G | G.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := Matrix.IsSymm.add
  smul_mem' r _ h := Matrix.IsSymm.smul h r

def Sym := ↥subspace
instance : NormedAddCommGroup Sym := show NormedAddCommGroup ↥subspace from inferInstance
instance : NormedSpace ℝ Sym := show NormedSpace ℝ ↥subspace from inferInstance
instance : FiniteDimensional ℝ Sym := show FiniteDimensional ℝ ↥subspace from inferInstance

def forget : Sym →L[ℝ] Mat 4 4 :=
  subspace.subtypeL

def project : Mat 4 4 →L[ℝ] Sym :=
  symmMat.codRestrict subspace (fun _ => isSymm_symmMat _)

lemma sym (g : Sym) : (forget g).IsSymm := g.2

lemma recover {G} (h : G.IsSymm) : forget (project G) = G :=
  symmMat_of_isSymm h

lemma recover' (g : Sym) : project (forget g) = g :=
  Subtype.ext (recover (sym g))

abbrev ParamsProd :=
  (Mat 4 4 × Hess × (ℝ × V 4)) × (Settings × (Fin 4 → Settings) × Mat 4 4)

/-- Parameters of the equation: Jacobian, Hessian, edge phase
and gradient; gauge settings and gradient; forcing. -/
def Params := ParamsProd
instance : NormedAddCommGroup Params :=
  show NormedAddCommGroup ParamsProd from inferInstance
instance : NormedSpace ℝ Params :=
  show NormedSpace ℝ ParamsProd from inferInstance
instance : FiniteDimensional ℝ Params :=
  show FiniteDimensional ℝ ParamsProd from inferInstance

def Params.J (a : Params) := a.1.1
def Params.D (a : Params) := a.1.2.1
def Params.phase (a : Params) := a.1.2.2
def Params.gauge (a : Params) := a.2.1
def Params.grad (a : Params) := a.2.2.1
def Params.forcing (a : Params) := a.2.2.2

def Good (s : Track) (a : Params) (G : Mat 4 4) :=
  a.J.det ≠ 0 ∧ Sliced G ∧ bil G⁻¹ (a.J 0) (a.J 0) < 0 ∧
    (a.phase.1 ∈ Icc (-1) s.δ → Forward G a.phase.2)

def lifted (J : Mat 4 4) (w : Fin 4 → Sym) : Fin 4 → Mat 4 4 :=
  forget ∘ carry J w

def rhs (s : Track) (a : Params) (G : Mat 4 4) (w : Fin 4 → Sym) : Sym :=
  project (PΛ s.Λ a.gauge a.grad G (lifted a.J w) + a.forcing) -
    drift G⁻¹ a.D w

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {a : X → Params} {G : X → Mat 4 4}

lemma carry_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hg : ContDiffAt ℝ ∞ G x) {w : X → Fin 4 → E} (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => carry (G y) (w y)) x :=
  contDiffAt_pi.mpr fun i => ContDiffAt.sum fun j _ =>
    (hg.matrix_elem j i).smul (contDiffAt_pi.mp hw j)

lemma drift_cd {D : X → Hess} {w : X → Fin 4 → Sym}
    (hg : ContDiffAt ℝ ∞ G x)
    (hd : ContDiffAt ℝ ∞ D x) (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => drift (G y) (D y) (w y)) x := by
  simp only [Hess, V, contDiffAt_pi] at hd hw
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hg.matrix_elem i j).smul (ContDiffAt.sum fun m _ => (hd i j m).smul (hw m))

lemma g_cd (ha : ContDiffAt ℝ ∞ a x) (hg : ContDiffAt ℝ ∞ G x)
    (hd : (a x).J.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => pull (G y) (a y).J⁻¹) x := by
  have hi := ha.fst.fst.matrix_inv hd
  exact (hi.matrix_transpose.matrix_mul hg).matrix_mul hi

lemma rhs_cd {w : X → Fin 4 → Sym} (s : Track)
    (ha : ContDiffAt ℝ ∞ a x) (hg : ContDiffAt ℝ ∞ G x)
    (hw : ContDiffAt ℝ ∞ w x) (hd : (G x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => rhs s (a y) (G y) (w y)) x := by
  have hl : ContDiffAt ℝ ∞ (fun y => lifted (a y).J (w y)) x :=
    contDiffAt_pi.mpr fun i => forget.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mp (carry_cd ha.fst.fst hw) i)
  have hp := (PΛ_cd s.Λ ha.snd.fst ha.snd.snd.fst hg hl hd).add ha.snd.snd.snd
  exact (project.contDiff.contDiffAt.comp x hp).sub
    (drift_cd (hg.matrix_inv hd) ha.fst.snd.fst hw)

omit [NormedSpace ℝ X] in
lemma good_nhds {s : Track}
    (ha : ContinuousAt a x) (hg : ContinuousAt G x) (hs : ∀ y, (G y).IsSymm)
    (hx : Good s (a x) (G x)) : ∀ᶠ y in 𝓝 x, Good s (a y) (G y) := by
  obtain ⟨hd, hl, ht, he⟩ := hx
  have hi := hg.matrix_inv hl.det_ne
  have hJ : ContinuousAt (fun y => (a y).J) x := ha.fst.fst
  have h0 : ContinuousAt (fun y => (a y).J 0) x :=
    continuousAt_pi.mp hJ 0
  have hp : ContinuousAt (fun y => (a y).phase) x := ha.fst.snd.snd
  have he' : ∀ᶠ y in 𝓝 x, (a y).phase.1 ∈ Icc (-1) s.δ →
      Forward (G y) (a y).phase.2 := by
    by_cases hm : (a x).phase.1 ∈ Icc (-1) s.δ
    · obtain ⟨he1, he2⟩ := he hm
      filter_upwards [(hi.bil hp.snd hp.snd).eventually (gt_mem_nhds he1),
        (hi.bil continuousAt_const hp.snd).eventually (gt_mem_nhds he2)] with _ h1 h2 _
      exact ⟨h1,h2⟩
    · filter_upwards [hp.fst.eventually (isClosed_Icc.isOpen_compl.mem_nhds hm)] with _ hn h
      exact (hn h).elim
  filter_upwards [hJ.matrix_det.eventually_ne hd,
    hg.eventually hl.eventually_symm,
    (hi.bil h0 h0).eventually (gt_mem_nhds ht), he'] with y h1 h2 h3 h4
  exact ⟨h1, h2 (hs y), h3, h4⟩

end

def system (s : Track) : Wave Params Sym where
  dom := {z | Good s z.1 (forget z.2)}
  g z := pull (forget z.2) z.1.J⁻¹
  F z := rhs s z.1.1 (forget z.1.2) z.2
  open_dom := isOpen_iff_mem_nhds.mpr fun _ hz =>
    good_nhds continuousAt_id.fst
      (forget.continuous.continuousAt.comp continuousAt_id.snd) (fun _ => sym _) hz
  smooth_g _ hz :=
    (g_cd contDiffAt_id.fst
      (forget.contDiff.contDiffAt.comp _ contDiffAt_id.snd) hz.1).contDiffWithinAt
  smooth_F _ hz :=
    (rhs_cd s contDiffAt_id.fst.fst
      (forget.contDiff.contDiffAt.comp _ contDiffAt_id.fst.snd)
      contDiffAt_id.snd hz.1.2.1.det_ne).contDiffWithinAt
  sliced _ hz := pull_sliced hz.1 hz.2.1 hz.2.2.1

/-! ## Application to the sweep chart -/

def input (s : Track) (f : Rep) (p : V 4) : Params :=
  ((jacobian s.chart p, hess s.chart p, s.φ p, grad s.φ p),
   s.post f p, grad (s.post f) p, s.fuel f p)

def physical (s : Track) (y : V 4 → Sym) (p : V 4) : Mat 4 4 :=
  forget (y (s.chart p))

variable {s : Track} {k : ℕ∞ω} {p : V 4} {f : Rep} {y : V 4 → Sym}

lemma grad_physical (h : s.Good k) (hp : t p ∈ s.interval)
    (hy : DifferentiableAt ℝ y (s.chart p)) :
    grad (physical s y) p =
      lifted (jacobian s.chart p) (grad y (s.chart p)) := by
  have hz := (h.chart_cd hp).differentiableAt (by decide)
  change grad (fun x => forget ((y ∘ s.chart) x)) p = _
  rw [grad_clm _ (hy.comp p hz), gradient hz hy]
  rfl

lemma domain (h : s.Good k) (hp : t p ∈ s.interval) (f : Rep)
    {G : Mat 4 4} (hg : Sliced G) (he : s.safeEdge p G) :
    (input s f p, project G) ∈ (system s).dom := by
  change Good s (input s f p) (forget (project G))
  rw [recover hg.isSymm]
  refine ⟨h.chart_det hp, hg, ?_, he⟩
  change bil G⁻¹ (jacobian s.chart p 0) (jacobian s.chart p 0) < _
  rw [h.jacobian_time hp]
  have ht := h.sweep_temporal hp hg he
  exact hg.good.temporal_bil ht ht

lemma forced (h : s.Good k) (hf : s.Initial k f) (hp : t p ∈ s.interval)
    (hy : ContDiffAt ℝ 2 y (s.chart p)) {a : V 4 → Params}
    (ha : a (s.chart p) = input s f p)
    (hr : (system s).resid a y (s.chart p) = 0) :
    FΛ s.Λ (s.post f) (physical s y) p = s.fuel f p := by
  let G := physical s y p
  let J := jacobian s.chart p
  let N := PΛ s.Λ (s.post f p) (grad (s.post f) p) G (lifted J (grad y (s.chart p)))
  have hd : J.det ≠ 0 := h.chart_det hp
  have hys := (h.chart_cd hp).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hw : wavePrincipal G⁻¹ (y ∘ s.chart) p = project (N + s.fuel f p) := by
    rw [Wave.resid, Wave.metric, ha, sub_eq_zero] at hr
    change wavePrincipal (pull G J⁻¹)⁻¹ y (s.chart p) =
      project (N + s.fuel f p) - _ at hr
    rw [inv_pull, mat_inv_inv hd] at hr
    exact (principal _ hys hy).trans (eq_sub_iff_add_eq'.mp hr)
  rw [FΛ_wave, grad_physical h hp (hy.differentiableAt (by decide))]
  change wavePrincipal G⁻¹ (fun x => forget ((y ∘ s.chart) x)) p - N = s.fuel f p
  rw [wavePrincipal_clm _ _ (hy.comp p hys), hw,
    recover ((PΛ_symm ..).add (h.fuel_symm hf hp)), add_sub_cancel_left]

lemma jac_cd (h : s.Good k) (hp : t p ∈ s.interval) :
    ContDiffAt ℝ ∞ (jacobian s.chart) p := by
  have hg := (h.chart_cd hp).grad (k := ∞) (by decide)
  change ContDiffAt ℝ ∞ (fun x => (Matrix.of (grad s.chart x))ᵀ) p
  exact (show ContDiffAt ℝ ∞ (fun x => Matrix.of (grad s.chart x)) p from hg).matrix_transpose

lemma hess_cd (h : s.Good k) (hp : t p ∈ s.interval) :
    ContDiffAt ℝ ∞ (hess s.chart) p :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun j =>
    ((h.chart_cd hp).pd j (m := ∞) (by decide)).pd _ (by decide)

lemma tends_input (h : s.Good k) (hf : s.Initial k f)
    {I : Type} {ff : I → Rep} {l : Filter I}
    (ht : TendsCOn (k + 100) l ff f s.start)
    (hp : t p ∈ s.interval) :
    TendsCAt (k + 10) l (fun i => input s (ff i)) (input s f) p := by
  have h10 : k + 10 ≤ k + 12 := add_le_add_right (by decide) k
  have h11 : k + 10 + 1 ≤ k + 12 := by
    rw [add_assoc]; exact add_le_add_right (by decide) k
  obtain ⟨hs, -, hb⟩ := h.prescription hp hf ht
  have hφ := (h.phase p hp).1
  exact (((jac_cd h hp).prodMk ((hess_cd h hp).prodMk
    (hφ.prodMk (hφ.grad (by decide))))).of_le (h10.trans h.top12)).tendsCAt.prodMk
    ((hs.of_le h10).prodMk ((tends_grad (hs.of_le h11)).prodMk (hb.of_le h10)))

lemma input_cd (h : s.Good k) (hf : s.Initial k f) (hp : t p ∈ s.interval) :
    ContDiffAt ℝ (k + 10) (input s f) p :=
  (tends_input h hf (Track.Good.initial_tends hf) hp).contDiffAt

def plain (s : Track) : Mat 4 4 :=
  .of (Fin.cases (Pi.single 0 1)
    (fun i j => if i.succ = j then s.span⁻¹ else 0))

lemma phase_flat (h : s.Good k) (hp : t p ∈ s.interval) (hu : u p < 0) :
    s.φ =ᶠ[𝓝 p] fun _ => -4 := by
  filter_upwards [s.nhds_interval hp,
    cu.continuousAt.eventually (gt_mem_nhds hu)] with q hq hh
  exact (h.phase q hq).2.2 (by rlinear [hh])

lemma jac_flat (h : s.Good k) (hp : t p ∈ s.interval) (hu : u p < 0) :
    jacobian s.chart p = plain s := by
  have he : s.sweep =ᶠ[𝓝 p] t := by
    filter_upwards [phase_flat h hp hu] with q hq
    exact h.sweep_low (by rw [hq]; norm_num)
  have hg : grad t p = Pi.single 0 1 := by
    funext i
    change pd i (fun q => q 0) p = _
    simp only [pd_proj, Pi.single_apply, eq_comm]
  ext i j
  cases i using Fin.cases with
  | zero =>
    rw [h.jacobian_time hp, grad_congr he, hg]
    rfl
  | succ i => exact h.jacobian_space hp i j

lemma hess_flat (h : s.Good k) (hp : t p ∈ s.interval) (hu : u p < 0) :
    hess s.chart p = 0 := by
  funext i j
  have he : pd j s.chart =ᶠ[𝓝 p] fun _ a => plain s a j := by
    filter_upwards [s.nhds_interval hp,
      cu.continuousAt.eventually (gt_mem_nhds hu)] with q hq hh
    exact funext fun a => congrFun (congrFun (jac_flat h hq hh) a) j
  exact he.pd_eq.trans (pd_const _)

/-- Constant parameters in the far region. -/
lemma input_flat [Reduction] (h : s.Good k) (hf : s.Initial k f) :
    ∃ b : Params, ∀ q, t q ∈ s.interval → u q < 0 → input s f q = b := by
  let m := target (-gaugePrincipal (eta 4) 0)
  refine ⟨((plain s, 0, -4, 0), m, 0, FΛ s.Λ (fun _ => m) (fun _ => eta 4) 0),
    fun q hq hu => ?_⟩
  have he := phase_flat h hq hu
  have ho := h.post_far hf hq hu.le
  rw [input, jac_flat h hq hu, hess_flat h hq hu,
    he.eq_of_nhds, grad_congr he, grad_const,
    ho.eq_of_nhds, grad_congr ho, grad_const, h.fuel_far hf hq hu.le]

lemma carry_cont {X : Type} [TopologicalSpace X] {x : X}
    {A : X → Mat 4 4} {d : X → Fin 4 → Sym}
    (ha : ContinuousAt A x) (hd : ContinuousAt d x) :
    ContinuousAt (fun y => carry (A y) (d y)) x :=
  continuousAt_pi.mpr fun i => tendsto_finsetSum _ fun j _ =>
    (continuousAt_pi.mp (continuousAt_pi.mp ha j) i).smul
      (continuousAt_pi.mp hd j)

/-- Physical to system state test including first derivatives. -/
def convertTest (s : Track) (f : Rep) (r : Track.Test) :=
  ((input s f r.1, project r.2.1),
    carry (jacobian s.chart r.1)⁻¹ (project ∘ r.2.2))

lemma convertTest_cont (h : s.Good k) (hf : s.Initial k f)
    {r : Track.Test} (hr : t r.1 ∈ s.interval) :
    ContinuousAt (convertTest s f) r :=
  (((input_cd h hf hr).continuousAt.comp continuousAt_id.fst).prodMk
    (project.continuous.continuousAt.comp continuousAt_id.snd.fst)).prodMk
    (carry_cont (((jac_cd h hr).continuousAt.comp continuousAt_id.fst).matrix_inv
      (h.chart_det hr))
      (continuousAt_pi.mpr fun i => project.continuous.continuousAt.comp
        (continuousAt_pi.mp continuousAt_id.snd.snd i)))

lemma convertTest_eq (h : s.Good k) (hp : t p ∈ s.interval) (f : Rep)
    (hy : DifferentiableAt ℝ y (s.chart p)) :
    convertTest s f (Track.test (physical s y) p) =
      ((input s f p, y (s.chart p)), grad y (s.chart p)) := by
  have hg : project ∘ grad (physical s y) p =
      carry (jacobian s.chart p) (grad y (s.chart p)) := by
    rw [grad_physical h hp hy]
    exact funext fun _ => recover' _
  refine Prod.ext (Prod.ext rfl (recover' _)) ?_
  change carry (jacobian s.chart p)⁻¹ (project ∘ grad (physical s y) p) = _
  rw [hg, carry_mul, mat_mul_inv (h.chart_det hp), carry_one]

/-! ## Unit-period problem -/

lemma dichotomy (z : V 4) (hz : ‖sp z‖ < 0.8) :
    reduce4 z = z ∨ (0.2 ≤ ‖sp z‖ ∧ 0.2 ≤ ‖sp (reduce4 z)‖) := by
  obtain ⟨n, hn⟩ := exists_reduce4 z
  rcases lt_or_ge ‖latt n‖ 1 with h|h
  · have he : n = 0 := by
      funext i
      have hx : |(n i : ℝ)| < 1 := (norm_le_pi_norm (latt n) i).trans_lt h
      have hh : |n i| < 1 := by exact_mod_cast hx
      exact Int.abs_lt_one_iff.mp hh
    left
    rw [hn, he, latt4_zero, add_zero]
  · have hi := norm_sub_le (sp (reduce4 z)) (sp z)
    rw [show sp (reduce4 z) - sp z = latt n from by
      rw [hn, sp_add_latt4, add_sub_cancel_left]] at hi
    exact .inr (by rlinear [hz, hi, h, (reduce4_mem_slabReps
      (show z ∈ slab univ by trivial)).2])

lemma far (h : s.Good k) {z} (hz : z ∈ slab s.interval)
    (hh : 0.2 ≤ ‖sp z‖) :
    u (s.pull z) < 0 := by
  obtain ⟨ht, he⟩ := h.pull_spec hz
  rw [← he, h.chart_distance] at hh
  rlinear (expand := [u]) [(le_div_iff₀ h.span_pos).mp hh, ht.2, h.room, h.b_pos,
    norm_le_rad (sp (s.pull z))]

section

variable {E : Type}

/-- Fields in sweep coordinates with unit period. -/
def tile (s : Track) (F : V 4 → E) (z : V 4) :=
  F (s.pull (reduce4 z))

lemma tile_per {F : V 4 → E} {I : Set ℝ} : PerOn I (tile s F) :=
  perOn_reduce4.comp (F ∘ s.pull)

def Fits (s : Track) (F : V 4 → E) : Prop :=
  ∀ z ∈ slab s.interval, ‖sp z‖ < 0.8 → tile s F z = F (s.pull z)

lemma fits (h : s.Good k) {F : V 4 → E}
    (hf : ∃ b, ∀ p, t p ∈ s.interval → u p < 0 → F p = b) :
    Fits s F := by
  intro z hz hr
  unfold tile
  rcases dichotomy z hr with he|⟨hb,hb'⟩
  · rw [he]
  obtain ⟨b, hb0⟩ := hf
  have hh {y} (hy : y ∈ slab s.interval) (hh : 0.2 ≤ ‖sp y‖) :=
    hb0 _ (h.pull_spec hy).1 (far h hy hh)
  exact (hh (show reduce4 z ∈ slab s.interval from hz) hb').trans (hh hz hb).symm

lemma fits_chart (h : s.Good k) {F : V 4 → E} (hf : Fits s F)
    (hp : p ∈ s.zone s.interval) :
    tile s F (s.chart p) = F p := by
  rw [hf _ hp.2.1 (by rw [h.chart_distance, div_lt_iff₀ h.span_pos]; exact hp.2.2),
    h.pull_chart hp.1]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma tends_tile (h : s.Good k)
    {m : ℕ∞ω} (hm : m ≤ ∞) {I : Type} {l : Filter I}
    {F : I → V 4 → E} {F₀ : V 4 → E}
    (hf : ∀ᶠ i in l, Fits s (F i)) (hf₀ : Fits s F₀)
    (ht : TendsCOn m l F F₀ (slab s.interval)) :
    TendsCOn m l (fun i => tile s (F i)) (tile s F₀) (slab s.interval) := by
  intro z hz
  obtain ⟨n, hn⟩ := exists_reduce4 z
  let B (x) := s.pull (x + latt4 n)
  have hz' := hn ▸ reduce4_mem_slabReps hz
  have hi : B z ∈ slab s.interval := (h.pull_spec hz'.1).1
  have hb : ContDiffAt ℝ m B z :=
    ((h.pull_cd hz'.1).of_le hm).comp z (contDiffAt_id.add contDiffAt_const)
  have e : ∀ᶠ q in 𝓝 z, ∀ f : V 4 → E, Fits s f → f (B q) = tile s f q := by
    have hh := continuousAt_id.add (x := z) (continuousAt_const (y := latt4 n))
    have hh' := (cs.continuousAt.comp hh).norm
    filter_upwards [hh.eventually ((isOpen_slab isOpen_Ioo).mem_nhds hz'.1),
      hh'.eventually (gt_mem_nhds (hz'.2.trans_lt (show (1:ℝ)/2 < 0.8 by norm_num)))]
      with q hq hq' f he
    exact (he _ hq hq').symm.trans
      (tile_per.add_latt4 (show q ∈ slab univ by trivial) n)
  refine (hb.tendsCAt.andThen (ht _ hi)).congr ?_ (e.mono fun _ he => he _ hf₀)
  filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually e] with _ h1 h2
  exact h2 _ h1

end

def backdrop (s : Track) (f : Rep) : V 4 → Params := tile s (input s f)

def raw (s : Track) (f : Rep) : V 4 → Sym := project ∘ s.seed f

def start (s : Track) (f : Rep) : V 4 → Sym := tile s (raw s f)

def d₀ (s : Track) (f : Rep) := slice (start s f) s.a
def d₁ (s : Track) (f : Rep) := slice (pd 0 (start s f)) s.a

lemma fits_raw (h : s.Good k) (hf : s.Initial k f) : Fits s (raw s f) :=
  fits h ⟨project (eta 4), fun _ hp hu =>
    congrArg project (h.seed_far hf hp hu.le).eq_of_nhds⟩

section

variable (h : s.Good k) (hf : s.Initial k f)
include h hf

lemma starts_in {z} (hz : t z = s.a) :
    (backdrop s f z, start s f z) ∈ (system s).dom := by
  have ht : t (reduce4 z) ∈ s.interval := h.sub_interval
    ⟨hz.ge, hz.le.trans h.ab⟩
  obtain ⟨hi, he⟩ := h.pull_spec ht
  let p := s.pull (reduce4 z)
  have hk : s.harbor p := by
    have hh : t p ≤ s.a := by
      have := h.le_sweep (p := p)
      rw [← s.chart_time, he] at this
      exact this.trans hz.le
    exact .inl (by rlinear [hh, h.late])
  exact domain h hi f (h.seed_slice hf hi) (h.seed_safe hf hi hk)

variable [Reduction]

lemma backdrop_eq (hp : p ∈ s.zone s.interval) :
    backdrop s f (s.chart p) = input s f p :=
  fits_chart h (fits h (input_flat h hf)) hp

lemma data_tends
    {I : Type} {ff : I → Rep} {l : Filter I}
    (he : ∀ᶠ i in l, s.Initial k (ff i))
    (ht : TendsCOn (k + 100) l ff f s.start) :
    TendsCOn (k + 10) l (backdrop s ∘ ff) (backdrop s f) (slab s.interval) ∧
    TendsCOn (k + 100) l (start s ∘ ff) (start s f) (slab s.interval) :=
  ⟨tends_tile h ((add_le_add_left h.top _).trans (by decide))
      (he.mono fun _ hh => fits h (input_flat h hh))
      (fits h (input_flat h hf)) (fun _ => tends_input h hf ht),
   tends_tile h h.top100 (he.mono fun _ hh => fits_raw h hh) (fits_raw h hf)
      (fun _ hp => (h.seed_tends hp ht).post project.contDiff.contDiffAt)⟩

lemma start_high {z} (hz : z ∈ slab s.interval) :
    ContDiffAt ℝ (k + 10 + 1) (start s f) z :=
  ((data_tends h hf (Eventually.of_forall fun _ => hf)
    (Track.Good.initial_tends hf)).2 z hz).contDiffAt.of_le
      (by rw [add_assoc]; exact add_le_add_right (by decide) k)

lemma problem :
    (system s).PerData k s.interval s.a (backdrop s f) 0 (d₀ s f) (d₁ s f) := by
  have ha := h.sub_interval ⟨le_rfl, h.ab⟩
  have hper : PerOn s.interval (start s f) := tile_per
  have ht := (data_tends h hf (Eventually.of_forall fun _ => hf)
    (Track.Good.initial_tends hf)).1
  refine ⟨h.high, h.top, isOpen_Ioo, ordConnected_Ioo, ha, tile_per, .const _,
    hper _ ha, hper.pd isOpen_Ioo 0 _ ha,
    (fun _ hz => (ht _ hz).contDiffAt.contDiffWithinAt),
    contDiffOn_const, ?_, ?_, fun _ => starts_in h hf rfl⟩
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      ((start_high h hf (z := tx s.a x) ha).of_le le_self_add).comp x
        (contDiffAt_const.tx contDiffAt_id)
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      ((start_high h hf (z := tx s.a x) ha).pd 0 le_rfl).comp x
        (contDiffAt_const.tx contDiffAt_id)

end

/-! ## Sweep existence -/

lemma grad_physical_eq (h : s.Good k) (hp : t p ∈ s.interval)
    {y' : V 4 → Sym}
    (hy : DifferentiableAt ℝ y (s.chart p))
    (hy' : DifferentiableAt ℝ y' (s.chart p))
    (he : pd 0 y (s.chart p) = pd 0 y' (s.chart p)) :
    pd 0 (physical s y) p = pd 0 (physical s y') p := by
  change grad _ _ 0 = grad _ _ 0
  rw [grad_physical h hp hy, grad_physical h hp hy']
  exact congrArg forget (Finset.sum_congr rfl fun i _ => by
    cases i using Fin.cases with
    | zero => exact congrArg (_ • ·) he
    | succ i =>
      rw [h.jacobian_space hp, ite_eq_right (Fin.succ_ne_zero i), zero_smul, zero_smul])

lemma physical_start (h : s.Good k) (hf : s.Initial k f)
    (hp : p ∈ s.zone s.interval) :
    physical s (start s f) =ᶠ[𝓝 p] s.seed f := by
  filter_upwards [s.nhds_interval hp.1,
    (h.sweep_cd hp.1).continuousAt.eventually (isOpen_Ioo.mem_nhds hp.2.1),
    (cs.tendsto p).norm.eventually (gt_mem_nhds hp.2.2)]
    with q hq hs hb
  rw [physical, start, fits_chart h (fits_raw h hf) ⟨hq,hs,hb⟩, raw]
  exact recover (h.seed_slice hf hq).isSymm

abbrev Evolves (s : Track) (k : ℕ∞ω) (f : Rep) :=
  (system s).ContinuingSol k s.interval s.a (backdrop s f) 0 (d₀ s f) (d₁ s f)

variable {J : Set ℝ}

lemma Evolves.high (hy : Evolves s k f J y) {z} (hz : z ∈ slab J) :
    ContDiffAt ℝ k y z :=
  hy.cd.contDiffAt ((isOpen_slab hy.isOpen).mem_nhds hz)

variable [Reduction]

lemma Evolves.voyage (h : s.Good k) (hf : s.Initial k f)
    (hy : Evolves s k f J y) :
    s.Voyage k f J (physical s y) := by
  have z {p} (hp : p ∈ s.zone J) : p ∈ s.zone s.interval :=
    ⟨hp.1, hy.subset hp.2.1, hp.2.2⟩
  have m {p} (hp : p ∈ s.zone J) : s.chart p ∈ slab J := hp.2.1
  have hd {p} (hp : p ∈ s.zone J) : Good s (input s f p) (physical s y p) := by
    rw [← backdrop_eq h hf (z hp)]
    exact hy.dom _ (m hp)
  refine ⟨h, hf, hy.isOpen, hy.subset, hy.ordConnected, hy.mem,
    ?_, (fun _ hp => (hd hp).2.1), (fun _ hp => (hd hp).2.2.2), ?_, ?_⟩
  · exact fun p hp => forget.contDiff.contDiffAt.comp p
      ((hy.high (m hp)).comp p ((h.chart_cd hp.1).of_le h.top))
  · exact fun _ hp => forced h hf hp.1 ((hy.high (m hp)).of_le h.two)
      (backdrop_eq h hf (z hp)) (hy.resid (m hp))
  intro p hp he
  have ht : t (s.chart p) = s.a :=
    (Track.sweep_early (by rlinear [he])).trans he
  have hp' : s.chart p ∈ slab s.interval := hy.subset (m hp)
  have e := physical_start h hf (z hp)
  have eq {u v : V 4 → Sym} (hs : slice u s.a = slice v s.a) :
      u (s.chart p) = v (s.chart p) := by
    rw [← ht] at hs
    simpa only [t, slice_sp] using congrFun hs (sp (s.chart p))
  rw [← e.eq_of_nhds, ← e.pd_eq]
  refine ⟨congrArg forget (eq hy.slice_val), grad_physical_eq h hp.1 ?_ ?_
    (eq hy.slice_der)⟩
  · exact ((hy.high (m hp)).of_le h.two).differentiableAt (by decide)
  · exact ((start_high h hf hp').of_le (h.two.trans
      (le_self_add.trans le_self_add))).differentiableAt (by decide)

variable [Evolution]

lemma Evolves.through_b (h : s.Good k) (hf : s.Initial k f)
    (hc : s.Control k f) (hy : Evolves s k f J y) :
    s.b ∈ J := by
  have v := hy.voyage h hf
  obtain ⟨K, hk, hd, hb⟩ := v.bounds hc
  refine hy.through h.b_end h.ab (.const 1) contDiffOn_const
    (fun _ _ h => (h rfl).elim)
    (hk.image_of_continuousOn
      (fun _ hr => (convertTest_cont h hf (hd _ hr).1).continuousWithinAt))
    ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact domain h (hd _ hr).1 _ (hd _ hr).2.1 (hd _ hr).2.2
  rintro z ⟨hz, ht⟩ _
  have zm : z ∈ slab J := hz
  have hg : grad y (reduce4 z) = grad y z :=
    funext fun i => (hy.per.pd hy.isOpen i).reduce4 zm
  have hp : PerOn J (backdrop s f) := tile_per
  rw [← hg, ← hp.reduce4 zm, ← hy.per.reduce4 zm]
  have hz' := reduce4_mem_slabReps zm
  obtain ⟨hi, eq⟩ := h.pull_spec (z := reduce4 z) (hy.subset hz'.1)
  rw [← eq] at hz' ⊢
  let q := s.pull (reduce4 z)
  have hq : s.inner J q :=
    ⟨hi, hz'.1, (div_lt_iff₀ h.span_pos).mp
      ((h.chart_distance.symm.trans_le hz'.2).trans_lt (by norm_num))⟩
  have he : s.sweep q = t z := congrArg t eq
  have hv := v.zone_inner hq
  have e := convertTest_eq h hi f
    (((hy.high hz'.1).of_le h.two).differentiableAt (by decide))
  refine ⟨_, hb q hq (he.symm ▸ ht), ?_⟩
  rw [backdrop_eq h hf ⟨hi, hy.subset hz'.1, hv.2.2⟩]
  exact e

lemma Evolves.solves (h : s.Good k) (hf : s.Initial k f)
    (hc : s.Control k f) (hy : Evolves s k f J y) :
    s.Solves k f (physical s y) s.b 0 :=
  (hy.voyage h hf).solves_top (hy.through_b h hf hc)

lemma solve [Wave.ContinuationAPI]
    (h : s.Good k) (hf : s.Initial k f) (hc : s.Control k f) :
    ∃ g, s.Solves k f g s.b 0 := by
  obtain ⟨_, _, hy⟩ := Wave.ContinuationAPI.solve (problem h hf)
  exact ⟨_, Evolves.solves h hf hc hy⟩

end

/-! ## Family continuity -/

section
variable {ι : Type} {l : Filter ι}
    {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Wave P E}

lemma tends_resid {p : ι → V 4 → P} {p₀ : V 4 → P}
    {v : ι → V 4 → E} {v₀ : V 4 → E} {x}
    (hp : TendsCAt ∞ l p p₀ x) (hv : TendsCAt ∞ l v v₀ x)
    (h : (p₀ x, v₀ x) ∈ W.dom) :
    TendsCAt ∞ l (fun i => W.resid (p i) (v i)) (W.resid p₀ v₀) x := by
  have hu := hp.prodMk hv
  have ha := hu.post ((W.smooth_g.contDiffAt (W.open_dom.mem_nhds h)).matrix_inv
    (W.sliced _ h).det_ne)
  exact (tends_principal ha hv).sub
    ((hu.prodMk (tends_grad hv)).post (W.smooth_F.contDiffAt
      ((W.open_dom.prod isOpen_univ).mem_nhds ⟨h, trivial⟩)))

lemma tends_gap {d : ι → V 3 → E} {d₀ : V 3 → E}
    (hd : TendsCOn ∞ l d d₀ univ) :
    TendsCOn ∞ l (fun i => d i - d₀) 0 univ := by
  intro x hx
  have h := hd x hx
  simpa only [sub_self] using! h.sub h.contDiffAt.tendsCAt

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {I : Set ℝ} {a b : ℝ}

lemma agrees [FinitePropagation]
    {p : V 4 → P} {d e : V 3 → E} {J : Set ℝ} {v : V 4 → E}
    (h : W.PerData ∞ I a p 0 d e)
    (hv : W.ContinuingSol ∞ I a p 0 d e J v) (hb : b ∈ J)
    {L : Set ℝ} (hL : IsOpen L) (hab : a < b) (hs : Ico a b ⊆ L)
    {u : V 4 → E} (hu : ContDiffOn ℝ ∞ u (slab L))
    (hdu : ∀ x ∈ slab L, (p x, u x) ∈ W.dom)
    (h0 : slice u a = d) (h1 : slice (pd 0 u) a = e)
    (hr : EqOn (W.resid p u) 0 (slab L)) :
    EqOn u v (slab (Ioo a b)) := by
  have hj : Ico a b ⊆ J :=
    Ico_subset_Icc_self.trans (hv.ordConnected.out hv.mem hb)
  have hi := hj.trans hv.subset
  have : a ∈ Ico a b := ⟨le_rfl,hab⟩
  have he := W.slab_unique ordConnected_Ico this
    (fun x hx => (h.cd_p.contDiffAt
      ((isOpen_slab h.isOpen).mem_nhds (slab_mono hi hx))).of_le (by decide))
    (fun x hx => (hv.cd.contDiffAt
      ((isOpen_slab hv.isOpen).mem_nhds (slab_mono hj hx))).of_le (by decide))
    (fun x hx => (hu.contDiffAt
      ((isOpen_slab hL).mem_nhds (slab_mono hs hx))).of_le (by decide))
    (fun _ hx => hv.dom _ (slab_mono hj hx)) (fun _ hx => hdu _ (slab_mono hs hx))
    (h.per_p.mono hi) (hv.per.mono hj)
    (fun _ hx => (hv.resid (slab_mono hj hx)).trans (hr (slab_mono hs hx)).symm)
    (hv.slice_val.trans h0.symm) (hv.slice_der.trans h1.symm)
  exact fun _ hx => (he _ (slab_mono Ioo_subset_Ico_self hx)).1.symm

lemma tends_solution [WaveSmoothAPI] [FinitePropagation]
    {p : ι → V 4 → P} {p₀ : V 4 → P}
    {d e : ι → V 3 → E} {d₀ e₀ : V 3 → E}
    {J : ι → Set ℝ} {J₀ : Set ℝ}
    {v : ι → V 4 → E} {v₀ : V 4 → E}
    (hab : a < b)
    (hv₀ : W.ContinuingSol ∞ I a p₀ 0 d₀ e₀ J₀ v₀) (hb₀ : b ∈ J₀)
    (hp : TendsCOn ∞ l p p₀ (slab I))
    (hd : TendsCOn ∞ l d d₀ univ) (he : TendsCOn ∞ l e e₀ univ)
    (h : ∀ᶠ i in l, W.PerData ∞ I a (p i) 0 (d i) (e i) ∧
      W.ContinuingSol ∞ I a (p i) 0 (d i) (e i) (J i) (v i) ∧ b ∈ J i) :
    TendsCOn ∞ l v v₀ (slab (Ioo a b)) := by
  obtain ⟨a', ha', ha⟩ := ((frequently_lt_nhds a).and_eventually
    (hv₀.isOpen.mem_nhds hv₀.mem)).exists
  have hsub := hv₀.ordConnected.out ha hb₀
  have hm {x} (hx : x ∈ slab J₀) := (isOpen_slab hv₀.isOpen).mem_nhds hx
  have hp' : TendsCOn ∞ l p p₀ (slab J₀) :=
    fun _ hx => hp _ (slab_mono hv₀.subset hx)
  have hv' : TendsCOn ∞ l (fun _ => v₀) v₀ (slab J₀) :=
    fun _ hx => (hv₀.cd.contDiffAt (hm hx)).tendsCAt
  obtain ⟨u, hu, hu'⟩ := WaveSmoothAPI.solve W (r := fun _ => 0) (t := fun _ => 1)
    (d := d) (e := e)
    (by decide : 10 ≤ (∞ : ℕ∞ω)) le_rfl (.inl rfl)
    hv₀.isOpen hsub ⟨ha', hab⟩ hp' hv' hv₀.dom
    (.of_forall fun _ => ⟨one_ne_zero, le_rfl⟩)
    (by simp only [inv_one, one_smul, hv₀.slice_val]; exact tends_gap hd)
    (by simp only [inv_one, one_smul, hv₀.slice_der]; exact tends_gap he)
    (by
      simp only [inv_one, one_smul, zero_sub]
      intro x hx
      refine (tends_resid (hp' x hx) (hv' x hx) (hv₀.dom x hx)).neg.congr
        (.of_forall fun _ => rfl) ?_
      filter_upwards [hm hx] with y hy
      exact neg_eq_zero.mpr (hv₀.resid hy))
    (by
      filter_upwards [h] with i hi
      obtain ⟨f, -⟩ := hi
      exact ⟨f.per_p.mono hv₀.subset, hv₀.per, .const _, f.per_d, f.per_e,
        f.cd_p.mono (slab_mono hv₀.subset), contDiffOn_const, f.cd_d, f.cd_e⟩)
  have hs : Ico a b ⊆ Ioo a' b := fun _ hz => ⟨ha'.trans_le hz.1, hz.2⟩
  have hag : ∀ᶠ i in l, EqOn (u i) (v i) (slab (Ioo a b)) := by
    filter_upwards [h, hu'] with i hi hi'
    obtain ⟨-, hu, hdu, h0, h1, hr⟩ := hi'
    exact agrees hi.1 hi.2.1 hi.2.2 isOpen_Ioo hab hs hu hdu h0 h1 hr
  intro x hx
  have hx' := slab_mono hs (slab_mono Ioo_subset_Ico_self hx)
  simp only [inv_one, one_smul] at hu
  refine ((hu x hx').add (hv' x (hsub (Ioo_subset_Icc_self hx')))).congr ?_
    (.of_forall fun y => zero_add _)
  filter_upwards [tendsto_fst.eventually hag,
    tendsto_snd.eventually ((isOpen_slab isOpen_Ioo).mem_nhds hx)] with z e hz
  exact (sub_add_cancel ..).trans (e hz)

end

lemma family [Reduction] [Evolution] [Wave.ContinuationAPI] [WaveSmoothAPI] [FinitePropagation]
    {I : Type} [TopologicalSpace I] {s : Track} {A : Set I} {f : I → Rep}
    (h : s.Good ∞)
    (hf : ∀ i ∈ A, s.Initial ∞ (f i) ∧ s.Control ∞ (f i))
    (ht : ∀ i ∈ A, TendsCOn ∞ (𝓝[A] i) f (f i) s.start) :
    ∃ g : I → Rep, ∀ i ∈ A, s.Solves ∞ (f i) (g i) s.b 0 ∧
      ∀ p ∈ s.past s.b 0, t p ∈ Ioo s.a s.b → TendsCAt ∞ (𝓝[A] i) g (g i) p := by
  choose! J y hy using fun i hi => Wave.ContinuationAPI.solve (problem h (hf i hi).1)
  have hb i hi := Evolves.through_b h (hf i hi).1 (hf i hi).2 (hy i hi)
  refine ⟨physical s ∘ y, fun i hi =>
    ⟨Evolves.solves h (hf i hi).1 (hf i hi).2 (hy i hi), ?_⟩⟩
  have em : ∀ᶠ j in 𝓝[A] i, j ∈ A := self_mem_nhdsWithin
  obtain ⟨hp, hd⟩ := data_tends h (hf i hi).1
    (em.mono fun j hj => (hf j hj).1) (ht i hi)
  have hx (x) := hd (tx s.a x) (h.sub_interval ⟨le_rfl, h.ab⟩)
  have tin (x : V 3) : TendsCAt ∞ (𝓝[A] i) (fun _ => tx s.a) (tx s.a) x :=
    (contDiffAt_const.tx contDiffAt_id).tendsCAt
  have hv : TendsCOn ∞ (𝓝[A] i) y (y i) (slab (Ioo s.a s.b)) :=
    tends_solution (d := d₀ s ∘ f) (e := d₁ s ∘ f) (J := J)
      (by rlinear [h.late, h.later]) (hy i hi) (hb i hi) hp
      (fun x _ => (tin x).andThen (hx x))
      (fun x _ => (tin x).andThen (tends_pd (hx x) 0))
      (em.mono fun j hj => ⟨problem h (hf j hj).1, hy j hj, hb j hj⟩)
  intro p hp hm
  have hz : s.chart p ∈ slab (Ioo s.a s.b) := by
    change s.sweep p ∈ Ioo s.a s.b
    rw [h.sweep_low hp.2]
    exact hm
  have hc := h.chart_cd (h.sub_interval (Ioo_subset_Icc_self hm))
  exact (hc.tendsCAt.andThen (hv _ hz)).post forget.contDiff.contDiffAt

end Sys
end

section

open PDE PDE.Ein

theorem provide [Reduction] [Evolution] [Wave.ContinuationAPI]
    [WaveSmoothAPI] [FinitePropagation] : API where
  safe_pos := safe_spec.1
  safe_sliced := safe_spec.2
  solve := Sys.solve
  family h _ := Sys.family h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Trek.WP.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.WP
