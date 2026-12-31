module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Optical.Comparison
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Var
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Slices

/-!
# Area comparison along generators via world function barriers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false

noncomputable section
open SmoothBranching

/-!
## Uniform local second derivative bound

At a minimum of a scalar along a curve, the differential evaluated on the curve's
acceleration is bounded below by minus the Hessian evaluated on velocity. We need a form
which controls that error by speed squared times a local constant, for velocities in a
suitable spacelike hyperplane.
-/

section
namespace Optical
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances

variable {M : Mfd 4} {g : Lor M} {U : Set M} {x : M} {F : M → ℝ}

@[expose] public def Bound (g : Lor M) (F : M → ℝ) (x : M) (C : ℝ) : Prop :=
  ∃ p, SpacelikeKer (g.mat x) p ∧
    ∀ c : ℝ → M, CdAt line M 2 c 0 → c 0 = x → IsLocalMin (F ∘ c) 0 →
    p ⬝ᵥ vel M c 0 = 0 →
    0 ≤ C * bil (g.mat x) (vel M c 0) (vel M c 0) +
      (jac M line F x *ᵥ M.accel g.mat c 0) 0

lemma chain {f : V 4 → ℝ} {c : ℝ → V 4}
    (hf : ContDiffAt ℝ 2 f (c 0)) (hc : ContDiffAt ℝ 2 c 0)
    (hm : IsLocalMin (f ∘ c) 0) (G : V 4 → Mat 4 4) :
    0 ≤ bil (Coord.hessian G f (c 0)) (deriv c 0) (deriv c 0) +
      fderiv ℝ f (c 0) (deriv (deriv c) 0 +
        Coord.christApply G (c 0) (deriv c 0) (deriv c 0)) := by
  have eq : deriv (f ∘ c) =ᶠ[𝓝 0] fun t => fderiv ℝ f (c t) (deriv c t) := by
    filter_upwards [hc.eventually (by decide),
      hc.continuousAt.eventually (hf.eventually (by decide))] with t h k
    exact ((k.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
      (h.differentiableAt (by decide)).hasDerivAt).deriv
  have hc' : ContDiffAt ℝ 1 (deriv c) 0 := by
    rw [show deriv c = (fun t => fderiv ℝ c t 1) from
      funext (fun _ => fderiv_apply_one_eq_deriv.symm)]
    exact (hc.fderiv_right le_rfl).clm_apply contDiffAt_const
  have f' := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)).hasFDerivAt
  have d := (f'.comp_hasDerivAt _ (hc.differentiableAt (by decide)).hasDerivAt).clm_apply
    (hc'.differentiableAt (by decide)).hasDerivAt
  have hn := Cau.Var.second_nonneg (hf.comp 0 hc) hm
  rw [(d.congr_of_eventuallyEq eq).deriv] at hn
  rw [Coord.bil_hessian hf, map_add]
  rw [Function.comp_apply] at hn
  linarith only [hn]

lemma local_alg {g b : V 4 → Mat 4 4} {x : V 4}
    (hl : Lorentz (g x)) (hg : ContinuousAt g x) (hb : ContinuousAt b x) :
    ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∃ p, SpacelikeKer (g y) p ∧
      ∀ v, p ⬝ᵥ v = 0 → bil (b y) v v ≤ C * bil (g y) v v := by
  obtain ⟨p, hp⟩ : ∃ p, SpacelikeKer (g x) p := by
    obtain ⟨n, hn⟩ := hl.exists_neg
    exact ⟨_, hl.spacelikeKer hn⟩
  have ev : ∀ᶠ y in 𝓝 x, SpacelikeKer (g y) p :=
    (hg.tendsto.prodMk_nhds tendsto_const_nhds).eventually hp.eventually
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ ∀ᶠ y in 𝓝 x, SpacelikeKer (g y - t • b y) p := by
    apply exists_threshold
    have f : Tendsto (fun z => g z.2 - z.1 • b z.2) (𝓝 (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (g x)) := by
      have t : Tendsto Prod.fst (𝓝 (0 : ℝ) ×ˢ 𝓝 x) (𝓝 0) := tendsto_fst
      simpa using! (hg.tendsto.comp tendsto_snd).sub
        (t.smul (hb.tendsto.comp tendsto_snd))
    exact (f.prodMk_nhds tendsto_const_nhds).eventually hp.eventually
  refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
  filter_upwards [ev, e] with y h₁ h₂
  refine ⟨p, h₁, fun v hv => ?_⟩
  obtain rfl | ne := eq_or_ne v 0
  · simp [bil_zero_left]
  have a := h₂ hv ne
  rw [sub_bil, smul_bil, sub_pos] at a
  exact (le_inv_mul_iff₀ ht).mpr a.le

variable [ConnectAPI]

lemma transfer {e : OpenPartialHomeomorph M (V 4)}
    (he : IsChart M 2 e) (hx : x ∈ e.source) (hg : M.IsMetricAt 1 g.mat x)
    {G : V 4 → Mat 4 4} {f : V 4 → ℝ} (hG : G = M.inChart g.mat e)
    (hf : ContDiffAt ℝ 2 f (e x)) (eq : F =ᶠ[𝓝 x] f ∘ e)
    {p : V 4} (hp : SpacelikeKer (G (e x)) p) {C : ℝ}
    (hb : ∀ v, p ⬝ᵥ v = 0 →
      bil (Coord.hessian G f (e x)) v v ≤ C * bil (G (e x)) v v) :
    Bound g F x C := by
  let J := jac M (flat 4) e x
  have he₁ := he.of_le (show 1 ≤ 2 by decide)
  have dot v : Jᵀ *ᵥ p ⬝ᵥ v = p ⬝ᵥ J *ᵥ v := by
    rw [dotProduct_comm, dot_transpose_mulVec, dotProduct_comm]
  have gr v : bil (g.mat x) v v = bil (G (e x)) (J *ᵥ v) (J *ᵥ v) := by
    rw [hG, ← bil_pull]
    exact congrArg (fun g => bil g v v) (Mfd.pullback_inChart he₁ hx g.mat).symm
  refine ⟨Jᵀ *ᵥ p, ?_, ?_⟩
  · intro v hv ne
    rw [gr]
    rw [dot] at hv
    exact hp hv (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (he₁.det_jac_ne hx)) ne)
  · intro c hc h0 hm hv
    subst x
    have m : IsLocalMin (f ∘ (e ∘ c)) 0 :=
      hm.congr (hc.continuousAt.eventually eq)
    have hc' := (he.cdAt hx).comp _ hc
    rw [cdAt_iff_contDiffAt] at hc'
    have d := chain hf hc' m G
    have a := hc.accel_chart hg he hx
    have v := ((hc.hasVelAt (by decide)).chart he₁ hx).deriv
    rw [← hG] at a
    rw [Function.comp_apply, ← a, v] at d
    rw [dot] at hv
    rw [gr]
    have f₁ : CdAt (flat 4) line 1 f (e (c 0)) := by
      rw [cdAt_iff_contDiffAt]
      exact hf.of_le (by decide)
    rw [jac_congr eq, jac_comp _ f₁ (he₁.cdAt hx), ← Matrix.mulVec_mulVec,
      jac_mulVec (flat 4) line]
    exact d.trans (add_le_add (hb _ hv) le_rfl)

public lemma bound (hg : g.Regular 2 U) (hx : x ∈ U) (hF : CdAt M line 2 F x) :
    ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, Bound g F y C := by
  let e := M.chart x
  let G := M.inChart g.mat e
  have mem : x ∈ e.source := M.mem x
  have hl : Lorentz (G (e x)) := by
    dsimp only [G, e]
    rw [M.inChart_center]
    exact (hg.good _ hx).toLorentz
  have m : Coord.IsMetricAt 1 G (e x) :=
    ((hg.isMetricAt hx).of_le (by decide)).coord
  have f := cdAt_iff_forall_chart_symm.mp hF x mem
  rw [cdAt_iff_contDiffAt] at f
  have b := (m.hessian_contDiffAt (r := 0) f).continuousAt
  obtain ⟨C, hC, ev⟩ := local_alg hl m.contDiffAt.continuousAt b
  refine ⟨C, hC, ?_⟩
  have t := e.continuousAt mem
  filter_upwards [hg.isOpen.eventually_mem hx, e.open_source.eventually_mem mem,
    t.eventually (f.eventually (by decide)), t.eventually ev] with y hy hmem hf ev
  obtain ⟨p, hp, hb⟩ := ev
  refine transfer (hg.reg₂.isChart x) hmem ((hg.isMetricAt hy).of_le (by decide))
    rfl hf ?_ hp hb
  filter_upwards [e.open_source.eventually_mem hmem] with z hz
  exact congrArg F (e.left_inv hz).symm

end Optical
end

/-!
## Nondegeneration by local barriers

Suppose a tube admits a local support along a generator with normal positively proportional
to the generator. The second derivative test bounds the second form from above by a constant
times the Gram form. Hence a vanishing screen Jacobi column must remain zero forward along
the generator. Supports with opposite sign give backward propagation.
-/

section
namespace Optical
open Set Filter
open scoped Matrix Topology ContDiff SmoothBranching.FastInstances

variable {M : Mfd 4} {g : Lor M} {U : Set M} {σ : D → M} {z : D}

@[expose] public def Support (g : Lor M) (σ : D → M) (z : D) (F : M → ℝ) (r : ℝ) : Prop :=
  IsLocalMin (F ∘ σ) z ∧ ∀ w, (jac M line F (σ z) *ᵥ w) 0 =
    r * bil (g.mat (σ z)) (ray σ z) w

@[expose] public def Supported (g : Lor M) (σ : D → M) (z : D) (s : ℝ) : Prop :=
  ∃ F, CdAt M line 2 F (σ z) ∧ ∃ δ, 0 < δ ∧ ∀ᶠ t in 𝓝 z.1,
    ∃ r, δ ≤ r ∧ Support g σ (t, z.2) F (r * s)

public lemma col_add (σ : D → M) (z u v : D) :
    col σ z (u + v) = col σ z u + col σ z v := by
  simp only [col, map_add, Matrix.mulVec_add]

public lemma col_smul (σ : D → M) (z : D) (r : ℝ) (v : D) :
    col σ z (r • v) = r • col σ z v := by
  simp only [col, map_smul, Matrix.mulVec_smul]

lemma spatial_col (σ : D → M) (z : D) (v : V 2) :
    col σ z (0, v) = cols σ z *ᵥ v := by
  have eq : ∑ i, v i • spatial i = (0, v) := by
    apply Prod.ext
    · simp [spatial]
    · simpa [spatial] using sum_smul_single_one v
  rw [← eq, Fin.sum_univ_two, col_add, col_smul, col_smul, Matrix.mulVec_eq_sum, Fin.sum_univ_two,
      op_smul_eq_smul, op_smul_eq_smul]
  rfl

namespace Tube
open SmoothBranching.Extensions

variable (h : Tube g U σ z)
include h

public lemma pairing_nonneg (u : D) : 0 ≤ pairing g σ z u u :=
  h.lor.perp_nonneg' (h.orth e).le h.ne (h.orth u)

public lemma pairing_shift (u v : D) (r s : ℝ) :
    pairing g σ z (u + r • e) (v + s • e) = pairing g σ z u v := by
  unfold pairing
  rw [col_add, col_smul, bil_add_left, bil_smul_left, h.orth, mul_zero, add_zero,
    col_add, col_smul, bil_add_right, bil_smul_right]
  rw [show bil (g.mat (σ z)) (col σ z u) (col σ z e) = 0 by rw [h.lor.bil_comm, h.orth],
    mul_zero, add_zero]

lemma det_iff : 0 < (gram g σ z).det ↔
    ∀ v : V 2, v ≠ 0 → 0 < pairing g σ z (0, v) (0, v) := by
  rw [gram_eq]
  have b v : pairing g σ z (0, v) (0, v) = bil (pull (g.mat (σ z)) (cols σ z)) v v := by
    rw [pairing, spatial_col, bil_pull]
  have hs := h.lor.isSymm.pull (cols σ z)
  have ps := posSemidef_iff_bil.mpr ⟨hs, fun v => by rw [← b]; exact h.pairing_nonneg _⟩
  simp only [b]
  constructor
  · intro d v hv
    exact (ps.posDef_iff_det_ne_zero.mpr d.ne').bil_pos hv
  · intro p
    exact (posDef_iff_bil.mpr ⟨hs, p⟩).det_pos

variable [ConnectAPI] [VariationAPI]

lemma second_shift (u : D) (r : ℝ) :
    second g σ z (u + r • e) (u + r • e) = second g σ z u u := by
  have t : Tendsto (fun t => (t, z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  exact (h.pairing_self (u + r • e)).unique ((h.pairing_self u).congr_of_eventuallyEq
    ((t.eventually h.eventually).mono fun _ hy => hy.pairing_shift u u r r))

lemma second_bound {F : M → ℝ} {r C : ℝ} (hs : Support g σ z F r)
    (hb : Bound g F (σ z) C) (u : D) :
    r * second g σ z u u ≤ C * pairing g σ z u u := by
  obtain ⟨p, hp, hb⟩ := hb
  obtain ⟨s, hv⟩ : ∃ s : ℝ, p ⬝ᵥ col σ z (u + s • e) = 0 := by
    refine ⟨-(p ⬝ᵥ col σ z u / (p ⬝ᵥ col σ z e)), ?_⟩
    rw [col_add, col_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_mul,
        div_mul_cancel₀ _ (hp.dot_ne (h.orth e).le h.ne), add_neg_cancel]
  let v := u + s • e
  have low := hb (σ ∘ step z v)
    (CdAt.comp _ (by rw [step_zero]; exact h.cd) (cd_step ..))
    (by rw [Function.comp_apply, step_zero])
    (by
      change ∀ᶠ t in 𝓝 0, (F ∘ σ) (step z v 0) ≤ (F ∘ σ) (step z v t)
      rw [step_zero]
      exact (tends_step z v).eventually hs.1)
    (by rw [vel_step (h.cd.of_le (by decide))]; exact hv)
  rw [vel_step (h.cd.of_le (by decide)), hs.2, ← hess_self g h.rg.reg₂ h.cd] at low
  rw [← h.second_shift u s, ← h.pairing_shift u u s s, h.second_eq, mul_neg]
  exact neg_le_iff_add_nonneg.mpr low

end Tube

lemma bound_alg {δ C f b r s : ℝ} (p : 0 < δ) (c : 0 < C) (hf : 0 < f)
    (hr : δ ≤ r) (h : r * s * b ≤ C * f) :
    2 * b * s ≤ (2 * C / δ) * f := by
  apply le_of_mul_le_mul_left _ (p.trans_le hr)
  calc
    r * (2 * b * s) ≤ 2 * (C * f) := by linarith only [h]
    _ = δ * ((2 * C / δ) * f) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)

variable [ConnectAPI] [VariationAPI]

public lemma nonfocal {a b s : ℝ} {τ : ℝ → ℝ} {q : V 2} (hab : a ≤ b)
    (dτ : ∀ t, HasDerivAt τ s t)
    (tube : ∀ t ∈ Icc a b, Tube g U σ (τ t, q))
    (hs : ∀ t ∈ Ico a b, Supported g σ (τ t, q) s)
    (hb : 0 < (gram g σ (τ b, q)).det) :
    0 < (gram g σ (τ a, q)).det := by
  rw [(tube _ (right_mem_Icc.mpr hab)).det_iff] at hb
  rw [(tube _ (left_mem_Icc.mpr hab)).det_iff]
  intro v hv
  let u : D := (0, v)
  let f t := pairing g σ (τ t, q) u u
  have d t (h : Tube g U σ (τ t, q)) :
      HasDerivAt f (2 * second g σ (τ t, q) u u * s) t :=
    (h.pairing_self u).comp t (dτ t)
  by_contra! bad
  refine (hb v hv).not_ge (propagate (f := f) hab ?_ ?_ bad)
  · exact fun t ht => (d t (tube t ht)).continuousAt.continuousWithinAt
  intro t ht
  have h := tube t (Ico_subset_Icc_self ht)
  obtain ⟨F, hF, δ, hδ, ev⟩ := hs t ht
  obtain ⟨C, hC, hb⟩ := bound h.rg h.mem hF
  refine ⟨2 * C / δ, Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
  have c := (dτ t).continuousAt
  have c' := c.tendsto.prodMk_nhds (tendsto_const_nhds (x := q))
  filter_upwards [c.eventually ev, c'.eventually h.eventually,
    (h.cd.continuousAt.tendsto.comp c').eventually hb] with t' ht' h' hb' hf
  obtain ⟨r, hr, hs'⟩ := ht'
  exact ⟨_, d t' h', bound_alg hδ hC hf hr (h'.second_bound hs' hb' u)⟩

end Optical
end

/-!
## Local family of generators

Null rays orthogonal to their starting cut sweep an orthogonal null tube on their
entire joint domain, without any assumption of full rank here.
-/

section
open Set Filter Optical
open scoped Matrix Topology ContDiff SmoothBranching.FastInstances

section
variable {M : Mfd 4} (g : Lor M) (U E : Set M)

public structure Generator (p : Tangent M) : Prop where
  causal : g.IsCausal p
  ne : p.vec ≠ 0
  null : g.normSq p = 0
  good : ∀ t : ℝ, 0 ≤ t → g.Lives U p t ∧ g.pos U p t ∈ E

public structure Fan (f : V 2 → Tangent M) (x : V 2) : Prop where
  vac : g.Vacuum ∞ U
  gen : Generator g U E (f x)
  cd : CdAt (flat 2) (M.TM vac.reg₂) 3 f x
  orth : ∀ v, bil (g.mat (f x).base) (f x).vec
    (jac (flat 2) M (Tangent.base ∘ f) x *ᵥ v) = 0

@[expose] public def spray (f : V 2 → Tangent M) (z : D) : M := g.pos U (f z.2) z.1

end

variable {M : Mfd 4} {g : Lor M} {U E : Set M} {f : V 2 → Tangent M} {x : V 2} {z : D}

@[expose] public def Family (g : Lor M) (U E : Set M) (f : V 2 → Tangent M) (x : V 2) : Prop :=
  ∀ᶠ y in 𝓝 x, Fan g U E f y

public lemma Family.fan (h : Family g U E f x) : Fan g U E f x := h.self_of_nhds

public lemma Family.ev (h : Family g U E f x) : ∀ᶠ y in 𝓝 x, Family g U E f y :=
  h.eventually_nhds

public lemma Family.rg (h : Family g U E f x) : g.Regular 2 U :=
  h.fan.vac.toRegular.of_le (by decide)

public structure Live (g : Lor M) (U E : Set M) (f : V 2 → Tangent M) (z : D) : Prop where
  family : Family g U E f z.2
  lives : g.Lives U (f z.2) z.1

public lemma Family.zero (h : Family g U E f x) : Live g U E f (0, x) :=
  ⟨h, (h.fan.gen.good 0 le_rfl).1⟩

public lemma spray_zero (g : Lor M) (U : Set M) (f : V 2 → Tangent M) (x : V 2) :
    spray g U f (0, x) = (f x).base := g.pos_zero _ _

namespace Live
variable (h : Live g U E f z)
include h

public lemma vac : g.Vacuum ∞ U := h.family.fan.vac
public lemma rg : g.Regular 2 U := h.family.rg
public lemma gen : Generator g U E (f z.2) := h.family.fan.gen
public lemma mem : spray g U f z ∈ U := h.lives.pos_mem

lemma args : CdAt domain (M.TM h.rg.reg₂ ×ᵐ line) 3 (fun y => (f y.2, y.1)) z := by
  have hc : CdAt domain (flat 2) 3 Prod.snd z := by
    rw [cdAt_iff_contDiffAt]
    exact contDiffAt_snd
  refine (h.family.fan.cd.comp (M := domain) z hc).prodMk ?_
  rw [cdAt_iff_contDiffAt]
  exact contDiffAt_fst

variable [Lor.GeoAPI]

public lemma ev : ∀ᶠ y in 𝓝 z, Live g U E f y := by
  have c : ContinuousAt Prod.snd z := continuous_snd.continuousAt
  filter_upwards [c.eventually h.family.ev, h.args.continuousAt.eventually
    (h.rg.isOpen_lives.eventually_mem h.lives)] with y hy hm
  exact ⟨hy, hm⟩

public lemma cd : CdAt domain M 3 (spray g U f) z := by
  have p := h.lives.cdAt_pos (k := 3) (h.vac.toRegular.of_le (by decide)) (by decide) (by decide)
  exact p.comp (M := domain) z h.args

public lemma ray_eq : ray (spray g U f) z = (g.flow U (f z.2) z.1).vec := by
  have c : HasDerivAt (fun t => (t, z.2)) e z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (hasVel_col (h.cd.of_le (by decide)) c).unique (h.lives.hasVelAt_pos h.rg)

lemma zero_sq : bil (g.mat (spray g U f z)) (ray (spray g U f) z) (ray (spray g U f) z) = 0 := by
  rw [h.ray_eq]
  exact (h.lives.normSq_flow h.rg).trans h.gen.null

lemma null : Null g U (spray g U f) z :=
  ⟨h.rg, h.mem, h.cd.of_le (by decide), h.ev.mono (fun _ hy => hy.zero_sq)⟩

variable [ConnectAPI]

public lemma affine : hess g (spray g U f) z e e = 0 := by
  have c := (h.rg.geoOn_flow _ _ h.lives).hasCovAt ((h.rg.isOpen_life _).mem_nhds h.lives)
  have d := (ConnectAPI.comp (f := fun t => z.1 + t) (t := 0) (by rw [add_zero]; exact c)
    ((hasDerivAt_id' _).const_add _).hasDerivWithinAt (mapsTo_univ _ (univ : Set ℝ)))
  rw [smul_zero] at d
  have e₁ : spray g U f ∘ step z e = (fun t => (g.flow U (f z.2) t).base) ∘
      (fun t => z.1 + t) := by funext t; rw [Function.comp_apply, step_e]; rfl
  have e₂ : ray (spray g U f) ∘ step z e =ᶠ[𝓝 0]
      (fun t => (g.flow U (f z.2) t).vec) ∘ (fun t => z.1 + t) := by
    filter_upwards [(tends_step z e).eventually h.ev] with t ht
    rw [Function.comp_apply, ht.ray_eq, step_e]
    rfl
  unfold hess cov
  rw [e₁]
  exact ConnectAPI.eq_covAlong (d.congr_of_eventuallyEq .rfl
    (e₂.filter_mono nhdsWithin_le_nhds) rfl e₂.eq_of_nhds)

end Live

lemma jac_graph {S : D → M} {τ : V 2 → ℝ} (hc : CdAt domain M 1 S (τ x, x))
    (ht : CdAt (flat 2) line 1 τ x) (v : V 2) :
    jac (flat 2) M (fun y => S (τ y, y)) x *ᵥ v = col S (τ x, x) (fderiv ℝ τ x v, v) := by
  let F (y : V 2) := (τ y, y)
  have cf : CdAt (flat 2) domain 1 F x := ht.prodMk ((reg_linear (flat 2)) x)
  rw [cdAt_iff_contDiffAt] at ht
  have d := ((ht.differentiableAt (by decide)).hasFDerivAt).prodMk (hasFDerivAt_id x)
  change jac (flat 2) M (S ∘ F) _ *ᵥ _ = _
  change HasFDerivAt F _ _ at d
  rw [jac_comp (M := flat 2) (N := domain) (f := F) x hc cf, ← Matrix.mulVec_mulVec,
    jac_mulVec (flat 2) domain, d.fderiv]
  rfl

variable [Lor.GeoAPI]

lemma initial (h : Family g U E f x) (u : D) :
    pairing g (spray g U f) (0, x) e u = 0 := by
  have jac₀ := jac_graph (τ := fun _ => 0) (h.zero.cd.of_le (by decide)) cdAt_const u.2
  simp only [spray_zero, fderiv_fun_const, Pi.zero_apply, zero_apply] at jac₀
  unfold pairing
  have sp : u = (0, u.2) + u.1 • e := by ext <;> simp [e]
  rw [sp, col_add, col_smul, bil_add_right, bil_smul_right]
  have n := h.zero.zero_sq
  unfold ray at n
  rw [n, mul_zero, add_zero, ← jac₀]
  have r := h.zero.ray_eq
  unfold ray at r
  rw [r, spray_zero]
  simpa only [Lor.flow_zero] using! h.fan.orth u.2

variable [ConnectAPI] [VariationAPI]

lemma Live.radical (h : Live g U E f z) : Radical g (spray g U f) z := by
  constructor
  · rw [h.ray_eq]; exact h.lives.flow_vec_ne_zero h.rg h.gen.ne
  intro u
  let W t := pairing g (spray g U f) (t, z.2) e u
  have d t (ht : t ∈ g.life U (f z.2)) : HasDerivAt W 0 t := by
    have l : Live g U E f (t, z.2) := ⟨h.family, ht⟩
    exact l.null.pairing_e u l.affine
  have he : W z.1 = W 0 :=
    (h.rg.isOpen_life _).is_const_of_deriv_eq_zero (g.life_ordConnected _ _).isPreconnected
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (d t ht).deriv)
      h.lives h.family.zero.lives
  exact he.trans (initial h.family u)

public lemma Live.tube (h : Live g U E f z) : Tube g U (spray g U f) z :=
  ⟨h.null, h.ev.mono fun _ hy => hy.radical⟩

public lemma Live.full (h : Live g U E f z) (hp : 0 < (gram g (spray g U f) z).det) :
    Full g U (spray g U f) z :=
  ⟨h.tube, h.cd, hp, h.vac.ricci _ h.mem⟩

/-- Tilting a section along generators leaves its pointwise metric unchanged. -/
public lemma Live.graph {τ : V 2 → ℝ}
    (h : Live g U E f (τ x, x)) (ht : CdAt (flat 2) line 1 τ x) :
    pull (g.mat (spray g U f (τ x, x)))
      (jac (flat 2) M (fun y => spray g U f (τ y, y)) x) = gram g (spray g U f) (τ x, x) := by
  let z := (τ x, x)
  let r (i : Fin 2) := fderiv ℝ τ x (Pi.single i 1)
  have c i : (jac (flat 2) M (fun y => spray g U f (τ y, y)) x).col i =
      col (spray g U f) z (spatial i + r i • e) := by
    rw [← Matrix.mulVec_single_one, jac_graph (h.cd.of_le (by decide)) ht]
    simp [spatial, e, r, z]
  ext i j
  rw [pull_apply, c, c]
  exact h.tube.pairing_shift (spatial i) (spatial j) (r i) (r j)

end

/-!
## Area comparison along generators

Take a local family of generators (starting at the cut, parameter 0). Suppose the central
generator goes through a horizon point at parameter a ≤ 0. Using this point and achronality,
get one-sided world-function supports at interior times a < t < 0, based at slightly earlier
events on the ray. At positive times, use supports based at slightly later events. Thus by
the optical nonfocal lemma we have full rank throughout (a, ∞) provided we do at the cut.
Expansion comparison then yields monotonicity for area densities.
-/

open Set Filter Optical
open scoped Matrix Topology ContDiff SmoothBranching.FastInstances

variable {M : Mfd 4} {g : Lor M} {U E : Set M} {f : V 2 → Tangent M} {x : V 2}
  {a t : ℝ}

public structure Segment (g : Lor M) (U E : Set M) (f : V 2 → Tangent M) (x : V 2) (a : ℝ) :
    Prop where
  gh : g.GH U
  hz : Horizon g U E
  start : Live g U E f (a, x)
  mem : spray g U f (a, x) ∈ E
  nonpos : a ≤ 0

namespace Segment

variable (h : Segment g U E f x a)
include h
local notation "S" => spray g U f

lemma live (ht : a ≤ t) : Live g U E f (t, x) := by
  refine ⟨h.start.family, ?_⟩
  rcases le_total 0 t with ht'|ht'
  · exact (h.start.gen.good t ht').1
  · exact h.start.lives.of_mem (mem_uIcc.mpr (.inr ⟨ht, ht'⟩))

variable [Lor.GeoAPI] [Lor.PathTheory] [Lor.PushAPI]

lemma not_chron {q : ℝ} (hq : a ≤ q) {z : D} (hz : Live g U E f z) :
    ¬ g.Chron U (S (q, x)) (S z) := by
  intro c
  have u := h.start.rg.causal_pos h.start.gen.causal h.start.lives (h.live hq).lives hq
  let t := max z.1 0
  obtain ⟨l, m⟩ := hz.gen.good t (le_max_right _ _)
  have v := hz.rg.causal_pos hz.gen.causal hz.lives l (le_max_left _ _)
  have p := (h.start.rg.of_le (by decide)).pushUp
  exact h.hz.achronal _ h.mem _ m (p.right u (p.left c v))

omit [Lor.PushAPI] in
lemma not_chron_other {q : ℝ} (ht : a ≤ t) (hq : a ≤ q) (dir : q < t ∨ 0 < t ∧ 0 < q) :
    ∀ᶠ z in 𝓝 (t, x), ¬ g.Chron U (S z) (S (q, x)) := by
  have l := h.live ht
  have k := h.live hq
  rcases dir with d | ⟨d, d'⟩
  · have bad : ¬ g.Causal U (S (t, x)) (S (q, x)) := by
      intro c
      have fwd := k.rg.causal_pos k.gen.causal k.lives l.lives d.le
      exact d.ne (h.gh.strong.injOn_pos k.rg k.gen.causal k.gen.ne k.lives l.lives
        (h.gh.strong.antisymm fwd c))
    filter_upwards [(l.cd.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds).eventually
      (h.gh.eventually_not_causal l.mem k.mem bad)] with z hz c
    exact hz (c.causal l.rg.toGoodOn)
  · have e : ∀ᶠ z in 𝓝 (t, x), 0 < z.1 :=
      continuous_fst.continuousAt.eventually (eventually_gt_nhds d)
    filter_upwards [l.ev, e] with z hz dz
    exact h.hz.achronal _ (hz.gen.good _ dz.le).2 _ (k.gen.good _ d'.le).2

variable [Lor.NormalAPI]

lemma support {Ω : Set M} {I : Set ℝ} (hn : g.Normal Ω) (sub : Ω ⊆ U)
    (hI : I.OrdConnected) (ha : I ⊆ Ici a)
    (hΩ : ∀ s ∈ I, S (s, x) ∈ Ω)
    {q : ℝ} (ht : t ∈ I) (hq : q ∈ I) (dir : q < t ∨ 0 < t ∧ 0 < q) :
    Support g S (t, x) (fun y => g.world Ω y (S (q, x))) (t - q) := by
  have l := h.live (ha ht)
  have geo := (l.rg.geoOn_flow (f x)).mono
    (show I ⊆ g.life U (f x) from fun _ hs => (h.live (ha hs)).lives)
  have log : g.log Ω (S (t, x)) (S (q, x)) = (q - t) • g.flow U (f x) t :=
    geo.log hn (fun {s} => hΩ s) (hI.uIcc_subset ht hq)
  have van : g.world Ω (S (t, x)) (S (q, x)) = 0 := by
    have n : g.normSq (g.flow U (f x) t) = 0 :=
      (l.lives.normSq_flow l.rg).trans l.gen.null
    unfold Lor.world
    rw [log]
    unfold Lor.normSq at *
    rw [Tangent.smul_base, Tangent.smul_vec, bil_smul_left, bil_smul_right, n]
    ring
  constructor
  · filter_upwards [l.ev, h.not_chron_other (ha ht) (ha hq) dir,
      l.cd.continuousAt.eventually (hn.isOpen.eventually_mem (hΩ t ht))] with z hz bad m
    exact van.le.trans (world_nonneg hn m (hΩ q hq) (fun c => bad (c.mono sub))
      (fun c => h.not_chron (ha hq) hz (c.mono sub)))
  · intro w
    rw [hn.world_jac (hΩ t ht) (hΩ q hq), log, Tangent.smul_vec, bil_smul_left, l.ray_eq]
    dsimp
    ring

lemma supported (ht : a < t) {s : ℝ} (hs : s = 1 ∨ (s = -1 ∧ 0 < t)) :
    Supported g S (t, x) s := by
  have l := h.live ht.le
  obtain ⟨Ω, hn, m, sub⟩ := l.rg.exists_normal l.mem univ_mem
  have su : Ω ⊆ U := sub.trans inter_subset_left
  have cont : Tendsto (fun r => S (r, x)) (𝓝 t) (𝓝 (S (t, x))) :=
    l.cd.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  obtain ⟨b, c, bc, hm⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ici_mem_nhds ht) (cont (hn.isOpen.mem_nhds m)))
  have ha : Ioo b c ⊆ Ici a := hm.trans inter_subset_left
  have hΩ : ∀ r ∈ Ioo b c, S (r, x) ∈ Ω := fun _ hr => (hm hr).2
  have cd (q) (hq : q ∈ Ioo b c) : CdAt M line 2 (fun y => g.world Ω y (S (q, x))) (S (t, x)) :=
    hn.world_smooth ((l.vac.toRegular.mono hn.isOpen su).of_le (by decide))
      (by decide) (by decide) m (hΩ _ hq)
  have ev : ∀ᶠ r in 𝓝 t, r ∈ Ioo b c := isOpen_Ioo.eventually_mem bc
  rcases hs with rfl | ⟨rfl, hpos⟩
  · obtain ⟨q, bq, qt⟩ := exists_between bc.1
    obtain ⟨d, qd, dt⟩ := exists_between qt
    have hq : q ∈ Ioo b c := ⟨bq, qt.trans bc.2⟩
    refine ⟨_, cd q hq, d - q, sub_pos.mpr qd, ?_⟩
    filter_upwards [ev, eventually_gt_nhds dt] with r hr dr
    refine ⟨r - q, sub_le_sub_right dr.le _, ?_⟩
    rw [mul_one]
    exact h.support hn su ordConnected_Ioo ha hΩ hr hq (.inl (qd.trans dr))
  · obtain ⟨q, tq, qc⟩ := exists_between bc.2
    obtain ⟨d, td, dq⟩ := exists_between tq
    have hq : q ∈ Ioo b c := ⟨bc.1.trans tq, qc⟩
    refine ⟨_, cd q hq, q - d, sub_pos.mpr dq, ?_⟩
    filter_upwards [ev, eventually_lt_nhds td, eventually_gt_nhds hpos] with r hr rd rp
    refine ⟨q - r, sub_le_sub_left rd.le _, ?_⟩
    rw [mul_neg_one, neg_sub]
    exact h.support hn su ordConnected_Ioo ha hΩ hr hq (.inr ⟨rp, hpos.trans tq⟩)

variable [ConnectAPI] [VariationAPI]

lemma rank (hp : 0 < (gram g S (0, x)).det) (ht : a < t) :
    0 < (gram g S (t, x)).det := by
  rcases le_total t 0 with neg | pos
  · exact nonfocal (τ := fun r => r) (U := U) neg (fun _ => hasDerivAt_id' _)
      (fun r hr => (h.live (ht.le.trans hr.1)).tube)
      (fun r hr => h.supported (ht.trans_le hr.1) (.inl rfl)) hp
  · rw [← neg_neg t]
    refine nonfocal (U := U) (τ := fun r => -r) (neg_nonpos.mpr pos)
      (fun _ => (hasDerivAt_id' _).neg) ?_ ?_ (by rwa [neg_zero])
    · intro r hr
      exact (h.live (h.nonpos.trans (neg_nonneg.mpr hr.2))).tube
    · intro r hr
      have p := neg_pos.mpr hr.2
      exact h.supported (h.nonpos.trans_lt p) (.inr ⟨rfl, p⟩)

public lemma compare [CurvatureAPI] (hp : 0 < (gram g S (0, x)).det) (ht : a ≤ t) :
    (gram g S (a, x)).det ≤ (gram g S (t, x)).det := by
  apply half ht h.start.tube
  intro r hr
  have l := h.live hr.le
  exact ⟨l.full (h.rank hp hr), l.affine⟩

end Segment

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
