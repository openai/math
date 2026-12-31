module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalVariationFiniteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Var
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Trapping versus a strict barrier by second variation

Provides the geometric argument in the trapped-surface step (also Ij2.2). First we witness trapping by
two curves on the surface, using paths straight in surface coordinates.
Then we treat a null geodesic joining trapped set to barrier:

* `Segment.vary` realizes variations with parallel variation field and
  prescribed acceleration field. Along the geodesic it controls
  the first and second variation of the energy density.
* `Segment.test` gives an index inequality for each test path.
  We choose the acceleration using an integral of curvature with
  small timelike perturbation. Then nearby paths lie in the causal
  future of the trapped set, so local minimality of the barrier
  function applies to their endpoints. This implies orthogonality
  and the index bound, by letting the perturbation vanish.
* Finally `Segment.index_bounds` takes a trace using vacuum. We also allow
  non-definite barrier Hessian bounds and variable final screen lifts, for
  reuse e.g. in VacuumCollapse. `Segment.outer_index` yields a contradiction
  in the case of an outer trap and a strict barrier. The variation also
  gives the initial support condition (`Segment.supports`) from one-sided
  paths, as needed when testing only with outward normals. We also include
  a variant starting at a point,
  with linear cutoff on the variation fields (`Segment.point`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

section

open Filter Set
open scoped Matrix ContDiff Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M : Mfd 4} {g : Lor M} {U : Set M}

private lemma Lor.Regular.eightTwo (hg : g.Regular 8 U) : g.Regular 2 U :=
  hg.of_le (by decide)

private lemma Lor.Lives.expSeven [Lor.GeoAPI] {p : Tangent M} (h : g.Lives U p 1)
    (hg : g.Regular 8 U) : CdAt (M.TM hg.reg₂) M 7 (g.exp U) p :=
  h.cdAt_exp hg (by decide) (by decide)

private lemma Lor.Lives.pathSeven [Lor.GeoAPI] {p : Tangent M} {t : ℝ} (h : g.Lives U p t)
    (hg : g.Regular 8 U) : CdAt line M 7 (g.pos U p) t :=
  h.cdAt_path hg (by decide) (by decide)

namespace Cau.Var

lemma accel_eq [ConnectAPI] (hr : g.Regular 8 U) {x : M} (hx : x ∈ U) {c : ℝ → M}
    (hc : CdAt line M 2 c 0) (hc0 : c 0 = x) :
    M.accel g.mat c 0 =
      deriv (deriv (M.chart x ∘ c)) 0 +
      M.pchrist g.mat x (deriv (M.chart x ∘ c) 0) (deriv (M.chart x ∘ c) 0) := by
  subst x
  have hm := (hr.of_le (show (1 : ℕ∞ω) ≤ 8 by decide)).isMetricAt hx
  simpa only [jac_chart, Matrix.one_mulVec, Mfd.pchrist] using
    hc.accel_chart hm (hr.reg₂.isChart _) (M.mem _)

section Surface

variable [ConnectAPI] [SecondAPI] {P : Mfd 2} {i : P → M}

/-- Curve obtained by taking a straight line in surface coordinates. -/
lemma surface_path (hr : g.Regular 8 U) (hw : g.WeakTrap U P i) (p : P) (v : V 2) :
    ∃ c, CdAt line M 2 c 0 ∧ c 0 = i p ∧ (∀ s, c s ∈ range i) ∧
      vel M c 0 = jac P M i p *ᵥ v ∧
      ∀ k, bil (g.second P i p k) v v = -bil (g.mat (i p)) k (M.accel g.mat c 0) := by
  let l := fun s : ℝ ↦ P.chart p p + s • v
  have hl : CdAt line (flat 2) 2 l 0 := by
    rw [cdAt_iff_contDiffAt]
    exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hl0 : l 0 = P.chart p p := by simp [l]
  let c := i ∘ (P.chart p).symm ∘ l
  have hc : CdAt line M 2 c 0 := by
    refine (hw.cd _).comp _ (CdAt.comp _ ?_ hl)
    rw [hl0]
    exact cdAt_chart_symm (hw.reg p) (P.mem _)
  have hc0 : c 0 = i p := by
    simp only [c, Function.comp_apply, hl0, (P.chart p).left_inv (P.mem p)]
  let f := inCharts P M i p (i p)
  have hf : ContDiffAt ℝ 2 f (P.chart p p) := (hw.cd p).contDiffAt (P.mem _) (M.mem _)
  have hf0 : f (P.chart p p) = M.chart (i p) (i p) := by
    simp only [f, inCharts, Function.comp_apply, (P.chart p).left_inv (P.mem p)]
  obtain ⟨h1, h2⟩ := line_jet v hf
  change deriv (M.chart (i p) ∘ c) 0 = _ at h1
  change deriv (deriv (M.chart (i p) ∘ c)) 0 = _ at h2
  refine ⟨c, hc, hc0, fun s ↦ ⟨_, rfl⟩, ?_, fun k ↦ ?_⟩
  · rw [vel_eq_deriv_chart, hc0, h1, jac, matCL_symm_mulVec]
  · rw [Lor.second, Coord.bil_second _ hf, hf0, M.inChart_center,
      accel_eq hr (hw.mem p) hc hc0, h2, h1, iteratedFDeriv_two_apply]
    rfl

lemma surface_traps (hr : g.Regular 8 U) (hw : g.WeakTrap U P i) :
    g.TrapSet U (range i) where
  compact := by simpa only [image_univ] using hw.compact.image hw.cd.continuous
  nonempty := by let := hw.nonempty; exact range_nonempty i
  subset := range_subset_iff.mpr hw.mem
  paths := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨e, orth, span, tr⟩ := exists_frame (hw.spacelike p)
    choose c hc h0 mem vel acc using fun j ↦ surface_path hr hw p (e j)
    refine ⟨c, hc, h0, fun j ↦ Eventually.of_forall (mem j), fun j l ↦ ?_, ?_⟩
    · rw [vel, vel, ← bil_pull]; exact orth j l
    intro k tk nz null hk
    simp only [vel] at hk
    have normal (v) : bil (g.mat (i p)) k (jac P M i p *ᵥ v) = 0 := by
      obtain ⟨_, rfl⟩ := span v
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, bil_sum_right, bil_smul_right,
        hk, mul_zero, Finset.sum_const_zero]
    have h := hw.trap p k tk nz null normal
    rw [← tr] at h
    simpa only [acc, Finset.sum_neg_distrib, neg_nonpos] using h

end Surface

section Exp

variable [ConnectAPI] [Lor.GeoAPI]

lemma parallel_vel (hg : g.Regular 2 U) (p : Tangent M) :
    M.ParallelOn g.mat (g.pos U p) (vel M (g.pos U p)) (g.life U p) := by
  intro t ht
  refine ⟨_, (hg.geoOn_flow p t ht).congr (fun _ _ ↦ rfl) (fun s hs ↦ ?_) ht⟩
  exact (Lor.Lives.hasVelAt_pos hs hg).vel

variable [ParallelAPI]

/-- The exponential realizes prescribed initial velocity and acceleration.
First compare straight lines to the geodesic equation, then add a quadratic
term (only the first derivative of exp acts on it). -/
lemma exp_jet (hg : g.Regular 8 U) {x : M} (hx : x ∈ U) (v a : V 4)
    (c : ℝ → M) (hc : CdAt line M 2 c 0)
    (he : c = fun s ↦ g.exp U ⟨x, quad v a s⟩) :
    c 0 = x ∧ vel M c 0 = v ∧ M.accel g.mat c 0 = a := by
  have h2 : (2 : ℕ∞ω) ≤ 7 := by decide
  let f := M.chart x ∘ g.exp U ∘ Tangent.mk x
  have hex := hg.eightTwo.exp_zero hx
  have hf : ContDiffAt ℝ 2 f 0 := by
    have h := ((g.lives_zero_vec hx 1).expSeven hg).of_le h2
    have hc' : CdAt M (flat 4) 2 (M.chart x) (g.exp U ⟨x, 0⟩) := by
      rw [hex]
      exact cdAt_chart (hg.reg₂ _) (M.mem _)
    exact (cdAt_iff_contDiffAt (flat 4) (flat 4)).mp
      (hc'.comp _ (h.comp _ (Tangent.cd_fiber _ _ _)))
  have line_geod (w) :
      fderiv ℝ f 0 w = w ∧
      iteratedFDeriv ℝ 2 f 0 (fun _ ↦ w) + M.pchrist g.mat x w w = 0 := by
    let p : Tangent M := ⟨x, w⟩
    have hl : g.Lives U p 0 := hg.eightTwo.lives_zero hx
    have h0 : g.pos U p 0 = x := g.pos_zero U p
    have eq : f ∘ quad w 0 =ᶠ[𝓝 0] M.chart x ∘ g.pos U p := by
      rw [quad_line]
      exact (hl.eventually_time hg.eightTwo).mono fun s hs ↦
        congrArg (M.chart x) (hs.exp_smul hg.eightTwo)
    have hv := (hl.hasVelAt_pos hg.eightTwo).vel
    rw [vel_eq_deriv_chart, h0, Lor.flow_zero] at hv
    have ha : M.accel g.mat (g.pos U p) 0 = 0 :=
      ((parallel_vel hg.eightTwo p).hasCovAt ((hg.eightTwo.isOpen_life p).mem_nhds hl)).eq_covAlong
    constructor
    · rw [← deriv_comp_quad w 0 hf, eq.deriv_eq, hv]
    · rw [accel_eq hg hx ((hl.pathSeven hg).of_le h2) h0, hv, ← eq.deriv.deriv_eq,
        second_comp_quad w 0 hf, map_zero, add_zero] at ha
      exact ha
  have hc0 : c 0 = x := by simp only [he, quad_zero, hex]
  have eq : M.chart x ∘ c = f ∘ quad v a := by rw [he]; rfl
  refine ⟨hc0, ?_, ?_⟩
  · rw [vel_eq_deriv_chart, hc0, eq, deriv_comp_quad v a hf, (line_geod _).1]
  · rw [accel_eq hg hx hc hc0, eq, second_comp_quad v a hf, deriv_comp_quad v a hf,
      (line_geod v).1, (line_geod a).1, add_right_comm, (line_geod v).2, zero_add]

end Exp

local notation "Plane" => line ×ᵐ line

variable {F : ℝ × ℝ → M}

lemma along_first {m : ℕ} {N : Mfd m} {k} {f : ℝ × ℝ → N} {s t : ℝ}
    (h : CdAt Plane N k f (s, t)) : CdAt line N k (fun r ↦ f (r, t)) s :=
  h.comp (M := line) (N := Plane) (P := N) (g := f) (f := fun r ↦ (r, t)) s
    ((reg_line s).prodMk cdAt_const)

def energy (g : Lor M) (F : ℝ × ℝ → M) (p : ℝ × ℝ) : ℝ :=
  bil (g.mat (F p)) (M.vel₂ F p) (M.vel₂ F p) / 2

section Energy

variable [ConnectAPI] [VariationAPI] (hg : g.Regular 8 U) {s t : ℝ}
include hg

lemma cov_torsion (h : CdAt Plane M 2 F (s, t)) (hu : F (s, t) ∈ U) :
    M.HasCovAt g.mat (fun r ↦ F (r, t)) (fun r ↦ M.vel₂ F (r, t))
      (M.vel₁ F (s, t)) (M.cov₂ g.mat F (M.vel₁ F) (s, t)) s := by
  have hm := (hg.of_le (show (1 : ℕ∞ω) ≤ 8 by decide)).isMetricAt hu
  rw [← h.torsion hg.reg₂ hm]
  exact (along_first (CdAt.cd_vel₂ (k := 1) h hg.reg₂)).hasCovAt _

lemma first_energy (h : CdAt Plane M 2 F (s, t)) (hu : F (s, t) ∈ U) :
    deriv (fun r ↦ energy g F (r, t)) s =
      bil (g.mat (F (s, t))) (M.vel₂ F (s, t)) (M.cov₂ g.mat F (M.vel₁ F) (s, t)) := by
  have hm := (hg.of_le (show (1 : ℕ∞ω) ≤ 8 by decide)).isMetricAt hu
  have hc := cov_torsion hg h hu
  have hd := ((hc.hasDeriv_bil hc hm).hasDerivAt Filter.univ_mem).div_const 2
  rw [bil_comm hm.isSymm (M.cov₂ _ _ _ _), add_self_div_two] at hd
  exact hd.deriv

/-- Second variation of energy density. -/
lemma second_energy (h : CdAt Plane M 3 F (s, t)) (hu : F (s, t) ∈ U) :
    deriv (deriv (fun r ↦ energy g F (r, t))) s =
      bil (g.mat (F (s, t))) (M.cov₂ g.mat F (M.vel₁ F) (s, t))
        (M.cov₂ g.mat F (M.vel₁ F) (s, t)) +
      bil (g.mat (F (s, t))) (M.vel₂ F (s, t))
        (M.riemannOp g.mat (F (s, t)) (M.vel₁ F (s, t)) (M.vel₁ F (s, t)) (M.vel₂ F (s, t))) +
      bil (g.mat (F (s, t))) (M.vel₂ F (s, t))
        (M.cov₂ g.mat F (M.cov₁ g.mat F (M.vel₁ F)) (s, t)) := by
  let Y := M.cov₂ g.mat F (M.vel₁ F)
  have h2 := h.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have mem := h.continuousAt.eventually (hg.isOpen.mem_nhds hu)
  have e : deriv (fun r ↦ energy g F (r, t)) =ᶠ[𝓝 s]
      fun r ↦ bil (g.mat (F (r, t))) (M.vel₂ F (r, t)) (Y (r, t)) := by
    have ev := h2.eventually (reg_line.prod reg_line) hg.reg₂ (by decide)
    exact ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (ev.and mem)).mono
      fun _ ⟨h', hm⟩ ↦ first_energy hg h' hm
  have hm := (hg.of_le (show (1 : ℕ∞ω) ≤ 8 by decide)).isMetricAt hu
  have met : ∀ᶠ q in 𝓝 (s, t), M.IsMetricAt 2 g.mat (F q) :=
    mem.mono fun _ ↦ hg.eightTwo.isMetricAt
  have hX := CdAt.cd_vel₁ (k := 2) (h.of_le (by decide)) hg.reg₂
  have hY := CdAt.cd_cov₂ (k := 1) hX met
  have hc : M.HasCovAt g.mat (fun r ↦ F (r, t)) (fun r ↦ Y (r, t))
      (M.vel₁ F (s, t)) (M.cov₁ g.mat F Y (s, t)) s :=
    (along_first hY).hasCovAt _
  have d := (((cov_torsion hg h2 hu).hasDeriv_bil hc hm).hasDerivAt Filter.univ_mem).deriv
  have hc' : M.cov₁ g.mat F Y (s, t) = _ :=
    sub_eq_iff_eq_add.mp (hX.cov_comm met)
  rw [e.deriv_eq, d, hc', bil_add_right, ← add_assoc]

lemma cd_energy (k : ℕ∞ω) (hk : k ≤ 8) (h : CdAt Plane M (k + 1) F (s, t)) (hu : F (s, t) ∈ U) :
    ContDiffAt ℝ k (energy g F) (s, t) := by
  have hK := CdAt.cd_vel₂ (k := k) h hg.reg₂
  have hB := ((hg.of_le hk).isMetricAt hu).cdAt_bil hK hK
  exact ((cdAt_iff_contDiffAt Plane line).mp hB).div_const _

end Energy

/-- Null geodesic segment on `[0,b]`, extended to an open interval. -/
public structure Segment (g : Lor M) (U : Set M) (γ : ℝ → M) (I : Set ℝ) (b : ℝ) : Prop where
  reg : g.Regular 8 U
  vac : ∃ Λ : ℝ, ∀ x ∈ U, M.ricci g.mat x = Λ • g.mat x
  openI : IsOpen I
  interval : I.OrdConnected
  z : 0 ∈ I
  end_mem : b ∈ I
  nonneg : 0 ≤ b
  mem : ∀ t ∈ I, γ t ∈ U
  cd : ∀ t ∈ I, CdAt line M 5 γ t
  par : M.ParallelOn g.mat γ (vel M γ) I
  causal : ∀ t ∈ I, g.causal (γ t) (vel M γ t)
  ne : ∀ t ∈ I, vel M γ t ≠ 0
  null : ∀ t ∈ I, bil (g.mat (γ t)) (vel M γ t) (vel M γ t) = 0

/-- Upper bounds on transverse Hessian entries of an endpoint test function.
Unlike `Lor.Barrier`, no definite sign and the bound can depend on screen
representative. The index estimate can use arbitrary lifts to optimize it. -/
public structure UpperTest (g : Lor M) (p : Tangent M) (u : M → ℝ) (r : ℝ)
    (B : V 4 → ℝ) : Prop where
  cd : CdAt M line 2 u p.base
  r_pos : 0 < r
  du : ∀ v, (jac M line u p.base *ᵥ v) 0 = -r * bil (g.mat p.base) p.vec v
  hess : ∀ c : ℝ → M, CdAt line M 2 c 0 → c 0 = p.base →
    bil (g.mat p.base) (vel M c 0) (vel M c 0) = 1 →
    bil (g.mat p.base) p.vec (vel M c 0) = 0 →
    deriv (deriv (u ∘ c)) 0 ≤ B (vel M c 0) - r * bil (g.mat p.base) p.vec (M.accel g.mat c 0)

/-- The integrand in the index form (`Y` is the covariant derivative of `X`). -/
def cost (g : Lor M) (γ : ℝ → M) (X Y : ℝ → V 4) (t : ℝ) :=
  bil (g.mat (γ t)) (Y t) (Y t) +
  bil (g.mat (γ t)) (vel M γ t) (M.riemannOp g.mat (γ t) (X t) (X t) (vel M γ t))

variable {γ : ℝ → M} {I : Set ℝ} {b : ℝ} {X Y A : ℝ → V 4}

namespace Segment

variable (H : Segment g U γ I b)
include H

lemma met (t) (ht : t ∈ I) : M.IsMetricAt 1 g.mat (γ t) :=
  (H.reg.of_le (show (1 : ℕ∞ω) ≤ 8 by decide)).isMetricAt (H.mem t ht)

variable [ParallelAPI]

lemma parallel (x : V 4) : ∃ X, M.ParallelOn g.mat γ X I ∧ X 0 = x :=
  ParallelAPI.exists_parallel H.reg.reg₂ H.met
    (fun t ht ↦ ((H.cd t ht).of_le (by decide)).cdWithinAt)
    H.interval.isPreconnected H.z x

lemma const (hx : M.ParallelOn g.mat γ X I) (ha : M.ParallelOn g.mat γ A I)
    {t} (ht : t ∈ I) :
    bil (g.mat (γ t)) (X t) (A t) = bil (g.mat (γ 0)) (X 0) (A 0) :=
  hx.bil_eq ha H.met H.interval.isPreconnected ht H.z

lemma cd_parallel (hx : M.ParallelOn g.mat γ X I) (t) (ht : t ∈ I) :
    CdAt line (M.TM H.reg.reg₂) 5 (fun r ↦ ⟨γ r, X r⟩) t :=
  hx.cdAt H.reg.reg₂ (fun r hr ↦ (H.reg.of_le (by decide)).isMetricAt (H.mem r hr)) (H.cd t ht)
    (H.openI.mem_nhds ht) (by decide) (by decide)

structure TestField (H : Segment g U γ I b) (X Y : ℝ → V 4) : Prop where
  cd : ∀ t ∈ I, CdAt line (M.TM H.reg.reg₂) 5 (fun r ↦ ⟨γ r, X r⟩) t
  cov : ∀ t ∈ I, M.HasCovAt g.mat γ X (vel M γ t) (Y t) t
  orth : ∀ t ∈ I, bil (g.mat (γ t)) (vel M γ t) (Y t) = 0

omit H in
structure Slice (m : ℕ∞ω) (g : Lor M) (γ : ℝ → M) (X Y A D : ℝ → V 4)
    (F : ℝ × ℝ → M) (t : ℝ) : Prop where
  cd : CdAt Plane M m F (0, t)
  base : F (0, t) = γ t
  vel₁ : M.vel₁ F (0, t) = X t
  vel₂ : M.vel₂ F (0, t) = vel M γ t
  acc : M.accel g.mat (fun s ↦ F (s, t)) 0 = A t
  first : deriv (fun s ↦ energy g F (s, t)) 0 = 0
  second : deriv (deriv (fun s ↦ energy g F (s, t))) 0 =
    cost g γ X Y t + bil (g.mat (γ t)) (vel M γ t) (D t)

variable [ConnectAPI] [Lor.GeoAPI] [VariationAPI] {D : ℝ → V 4}

/-- Realize prescribed velocity `X` and acceleration `A` by a variation.
Use the second variation formula to control its energy along the axis. -/
lemma vary (m : ℕ∞ω) (lo : 3 ≤ m) (hi : m ≤ 5) (hx : H.TestField X Y)
    (ha : ∀ t ∈ I, CdAt line (M.TM H.reg.reg₂) m (fun r ↦ ⟨γ r, A r⟩) t)
    (hd : ∀ t ∈ I, M.HasCovAt g.mat γ A (vel M γ t) (D t) t) :
    ∃ F, ∀ t ∈ I, Slice m g γ X Y A D F t := by
  let p : ℝ × ℝ → Tangent M := fun q ↦ ⟨γ q.2, quad (X q.2) (A q.2) q.1⟩
  let F := g.exp U ∘ p
  have cd (t) (ht : t ∈ I) : CdAt Plane M m F (0, t) := by
    have s₁ : CdAt Plane line m Prod.fst (0, t) := cd_fst reg_line _
    have s₂ : CdAt Plane line m (fun q ↦ q.1 ^ 2 / 2) (0, t) :=
      (cdAt_iff_contDiffAt Plane line).mpr ((contDiffAt_fst.pow 2).div_const 2)
    have cp : CdAt Plane (M.TM H.reg.reg₂) m p (0, t) := by
      refine CdAt.tangentAdd (N := Plane) (v := fun q ↦ q.1 • X q.2)
        (w := fun q ↦ (q.1 ^ 2 / 2) • A q.2) ?_ ?_
      · exact s₁.tangentSMul (((hx.cd t ht).of_le hi).comp_snd _)
      · exact s₂.tangentSMul ((ha t ht).comp_snd _)
    have life : g.Lives U (p (0, t)) 1 := by
      simp only [p, quad_zero]
      exact g.lives_zero_vec (H.mem t ht) _
    exact ((life.expSeven H.reg).of_le (hi.trans (by decide))).comp _ cp
  have h2 : 2 ≤ m := le_trans (by decide) lo
  have jet (t) (ht : t ∈ I) : F (0, t) = γ t ∧ M.vel₁ F (0, t) = X t ∧
      M.cov₁ g.mat F (M.vel₁ F) (0, t) = A t :=
    exp_jet H.reg (H.mem t ht) _ _ _ (along_first ((cd t ht).of_le h2)) rfl
  refine ⟨F, fun t ht ↦ ?_⟩
  have hi := H.openI.mem_nhds ht
  have hbase : EqOn (fun r ↦ F (0, r)) γ I := fun r hr ↦ (jet r hr).1
  have ax : M.HasCovAt g.mat (fun r ↦ F (0, r)) (fun r ↦ M.vel₁ F (0, r))
      (vel M γ t) (Y t) t :=
    ((hx.cov t ht).within.congr hbase (fun r hr ↦ (jet r hr).2.1) ht).hasCovAt hi
  have ad : M.HasCovAt g.mat (fun r ↦ F (0, r)) (fun r ↦ M.cov₁ g.mat F (M.vel₁ F) (0, r))
      (vel M γ t) (D t) t :=
    ((hd t ht).within.congr hbase (fun r hr ↦ (jet r hr).2.2) ht).hasCovAt hi
  have vx : M.vel₂ F (0, t) = vel M γ t := HasVelAt.vel ax.hasVel
  have ex : M.cov₂ g.mat F (M.vel₁ F) (0, t) = Y t := ax.eq_covAlong
  have ed : M.cov₂ g.mat F (M.cov₁ g.mat F (M.vel₁ F)) (0, t) = D t := ad.eq_covAlong
  obtain ⟨base, v, a⟩ := jet t ht
  have mem : F (0, t) ∈ U := base.symm ▸ H.mem t ht
  refine ⟨cd t ht, base, v, vx, a, ?_, ?_⟩
  · rw [first_energy H.reg ((cd t ht).of_le h2) mem, ex, base, vx, hx.orth t ht]
  · rw [second_energy H.reg ((cd t ht).of_le lo) mem, ex, ed, base, v, vx]
    rfl

/-- Regularity of the index integrand along the axis can be read off from
the second energy variation with zero acceleration field. -/
lemma cost_cd (hx : H.TestField X Y) :
    ContDiffOn ℝ 2 (cost g γ X Y) I := by
  obtain ⟨F, hF⟩ := H.vary 5 (by decide) le_rfl (A := fun _ ↦ 0) (D := fun _ ↦ 0) hx
    (fun t ht ↦ (H.cd t ht).tangentZero _)
    (fun t ht ↦ ConnectAPI.hasCov_zero _ (hx.cov t ht).hasVel)
  have hd : ContDiffOn ℝ 2 (fun t ↦ deriv (deriv (fun s ↦ energy g F (s, t))) 0) I := by
    intro t ht
    have hu : F (0, t) ∈ U := by rw [(hF t ht).base]; exact H.mem t ht
    have hd := cd_energy H.reg 4 (by decide) (hF t ht).cd hu
    have hs := cd_deriv (m := 2) (cd_deriv (m := 3) hd le_rfl) le_rfl
    exact (hs.comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  exact hd.congr fun t ht ↦ by rw [(hF t ht).second, bil_zero_right, add_zero]

end Segment

lemma orient (hg : g.Regular 8 U) {p : Tangent M} (hm : p.base ∈ U)
    (hc : g.causal p.base p.vec) (hn : p.vec ≠ 0) :
    ∀ᶠ q in 𝓝 p, bil (g.mat q.base) q.vec q.vec < 0 → g.causal q.base q.vec := by
  have he := hg.toGoodOn.isOpen_not_causal hg.isOpen
  have lim : Tendsto (fun q ↦ -q) (𝓝 p) (𝓝 (-p)) := continuous_neg.continuousAt
  refine (lim.eventually (he.eventually_mem ⟨hm, fun h ↦ hn ((hg.good _ hm).eq_zero hc h)⟩)).mono ?_
  rintro q ⟨hu, h⟩ lt
  exact ((hg.good q.base hu).causal_or_neg lt.le).resolve_right h

variable [Lor.PathTheory] [ConnectAPI]

/-- At the start of a variation, move to the future by a second-order
perturbation of the starting path. -/
lemma start (hg : g.Regular 8 U) {x : M} (hx : x ∈ U)
    {c d : ℝ → M} (hc : CdAt line M 2 c 0) (hd : CdAt line M 2 d 0)
    (c0 : c 0 = x) (d0 : d 0 = x)
    (v : vel M d 0 = vel M c 0)
    (a : g.time x (M.accel g.mat d 0 - M.accel g.mat c 0)) :
    ∀ᶠ s in 𝓝[≠] 0, g.Causal U (c s) (d s) := by
  rw [vel_eq_deriv_chart, vel_eq_deriv_chart, c0, d0] at v
  rw [accel_eq hg hx hd d0, accel_eq hg hx hc c0, v, add_sub_add_right_eq_sub] at a
  have tt := (hg.good x hx).time_smul (show 0 < (2 : ℝ)⁻¹ by norm_num) a
  obtain ⟨B, hb, D, hd', path⟩ :=
    hg.toGoodOn.chron_displacement' (hg.isOpen.mem_nhds hx) tt
  have chart (f : ℝ → M) (hf : CdAt line M 2 f 0) (f0 : f 0 = x) :
      ContDiffAt ℝ 2 (M.chart x ∘ f) 0 :=
    (cdAt_iff_contDiffAt line (flat 4)).mp
      ((cdAt_chart (hg.reg₂ _) (show f 0 ∈ (M.chart x).source by rw [f0]; exact M.mem _)).comp _ hf)
  have eq0 : (M.chart x ∘ d) 0 = (M.chart x ∘ c) 0 := by
    simp only [Function.comp_apply, c0, d0]
  have lim := tendsto_second_sub (chart d hd d0) (chart c hc c0) eq0 v
  filter_upwards [self_mem_nhdsWithin, lim.eventually hd',
    hc.continuousAt.continuousWithinAt.eventually (c0.symm ▸ hb),
    hd.continuousAt.continuousWithinAt.eventually (d0.symm ▸ hb)] with s hs hs' h1 h2
  exact (path _ h1 _ h2 _
    (inv_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))) hs').causal hg.toGoodOn

namespace Segment

variable [VariationAPI] {D : ℝ → V 4} (H : Segment g U γ I b)
include H

/-- A negative second variation along the axis ensures the nearby paths
are causal, by compactness along the segment. -/
lemma run (h : ∀ t ∈ I, Slice 3 g γ X Y A D F t)
    (hs : ∀ t ∈ I, cost g γ X Y t + bil (g.mat (γ t)) (vel M γ t) (D t) < 0) :
    ∀ᶠ s in 𝓝[≠] 0, g.Causal U (F (s, 0)) (F (s, b)) := by
  have sub : Icc 0 b ⊆ I := H.interval.out H.z H.end_mem
  have mem (t) (ht : t ∈ I) : F (0, t) ∈ U := (h t ht).base.symm ▸ H.mem t ht
  have ev : ∀ᶠ s in 𝓝 0, ∀ t ∈ Icc 0 b,
      CdAt Plane M 2 F (s, t) ∧ F (s, t) ∈ U ∧
      (bil (g.mat (F (s, t))) (M.vel₂ F (s, t)) (M.vel₂ F (s, t)) < 0 →
        g.causal (F (s, t)) (M.vel₂ F (s, t))) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht'
    have ht := sub ht'
    have hf := h t ht
    have hu := mem t ht
    have h2 := hf.cd.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
    have hv := CdAt.cd_vel₂ (k := 1) h2 H.reg.reg₂
    have hc : g.causal (F (0, t)) (M.vel₂ F (0, t)) := by
      rw [hf.base, hf.vel₂]
      exact H.causal t ht
    have hn : M.vel₂ F (0, t) ≠ 0 := by rw [hf.vel₂]; exact H.ne t ht
    exact (h2.eventually (reg_line.prod reg_line) H.reg.reg₂ (by decide)).and
      ((hf.cd.continuousAt.eventually (H.reg.isOpen.mem_nhds hu)).and
        (hv.continuousAt.eventually (orient H.reg hu hc hn)))
  have lt := uniform_max (F := energy g F) (x := 0) (K := Icc 0 b) isCompact_Icc
    (fun t ht ↦ cd_energy H.reg 2 (by decide) (h t (sub ht)).cd (mem t (sub ht)))
    (fun t ht ↦ (h t (sub ht)).first)
    (fun t ht ↦ by rw [(h t (sub ht)).second]; exact hs t (sub ht))
  filter_upwards [lt, ev.filter_mono nhdsWithin_le_nhds] with s lt' good
  refine Lor.Causal.of_vel (p := fun t ↦ F (s, t)) H.nonneg (fun t ht ↦ ?_)
    (fun t ht ↦ (good t ht).2.1) (fun t ht ↦ (good t ht).2.2 ?_)
  · exact ((good t ht).1.of_le (show 1 ≤ 2 by decide)).comp _ (cdAt_const.prodMk (reg_line t))
  · have hl := lt' t ht
    rw [energy, energy, (h t (sub ht)).base, (h t (sub ht)).vel₂, H.null t (sub ht)] at hl
    exact (div_lt_div_iff_of_pos_right (by norm_num)).mp hl

variable {S : Set M} {u : M → ℝ} {r : ℝ} {B : V 4 → ℝ}
  (bar : UpperTest g ⟨γ b, vel M γ b⟩ u r B)
  (minim : ∀ᶠ q in 𝓝 (γ b), (∃ s ∈ S, g.Causal U s q) → u (γ b) ≤ u q)

section Test

variable [ParallelAPI] {c : ℝ → M} (hc : CdAt line M 2 c 0)
  (hc0 : c 0 = γ 0) (hcS : ∀ᶠ s in 𝓝 0, c s ∈ S)
  (hx : H.TestField X Y) (hx0 : X 0 = vel M c 0)
  (norm : bil (g.mat (γ b)) (vel M γ b) (X b) = 0 →
    bil (g.mat (γ b)) (X b) (X b) = 1)

include minim hc hc0 hx hx0

omit [ParallelAPI] hx in
/-- Test the barrier with a variation satisfying this strict second variation
condition, starting just to the future of the test path `c`. -/
lemma finish (h : ∀ t ∈ I, Slice 3 g γ X Y A D F t)
    (hs : ∀ t ∈ I, cost g γ X Y t + bil (g.mat (γ t)) (vel M γ t) (D t) < 0)
    (ha : g.time (γ 0) (A 0 - M.accel g.mat c 0)) :
    ∃ d, CdAt line M 2 d 0 ∧ d 0 = γ b ∧ vel M d 0 = X b ∧
      bil (g.mat (γ b)) (vel M γ b) (M.accel g.mat d 0) =
        bil (g.mat (γ b)) (vel M γ b) (A b) ∧
      ∀ᶠ s in 𝓝 0, c s ∈ S → u (d 0) ≤ u (d s) := by
  have h2 : (2 : ℕ∞ω) ≤ 3 := by decide
  have hz := h 0 H.z
  have init := start H.reg (H.mem 0 H.z) hc (along_first (hz.cd.of_le h2))
    hc0 hz.base (hz.vel₁.trans hx0) (by rw [hz.acc]; exact ha)
  have hb := h b H.end_mem
  let d := fun s ↦ F (s, b)
  have hd : CdAt line M 2 d 0 := along_first (hb.cd.of_le h2)
  have d0 : d 0 = γ b := hb.base
  have dv : vel M d 0 = X b := hb.vel₁
  refine ⟨d, hd, d0, dv, by rw [hb.acc], ?_⟩
  have lim : Tendsto d (𝓝 0) (𝓝 (γ b)) := d0 ▸ hd.continuousAt.tendsto
  filter_upwards [eventually_nhdsWithin_iff.mp (init.and (H.run h hs)),
    lim.eventually minim] with s hs' ht hc'
  by_cases h0 : s = 0
  · exact h0 ▸ le_rfl
  rw [d0]
  exact ht ⟨c s, hc', (hs' h0).1.trans (hs' h0).2⟩

variable [Lor.GeoAPI] {T : ℝ → V 4} (hT : M.ParallelOn g.mat γ T I)
    (time : g.time (γ 0) (T 0))
    (normT : ∀ t ∈ I, bil (g.mat (γ t)) (vel M γ t) (T t) = -1)
include hT time normT

/-- Apply to the acceleration field parallel from `c`'s initial acceleration
plus the shift `ε * (1+t) + ∫ cost` times a future transverse parallel vector
field `T` with pairing -1. This starts to the future and gives second energy
variation `-ε`. -/
lemma shift_endpoint {ε : ℝ} (hε : 0 < ε) :
    ∃ d, CdAt line M 2 d 0 ∧ d 0 = γ b ∧ vel M d 0 = X b ∧
      bil (g.mat (γ b)) (vel M γ b) (M.accel g.mat d 0) =
        bil (g.mat (γ 0)) (vel M γ 0) (M.accel g.mat c 0) - shift (cost g γ X Y) 0 ε b ∧
      ∀ᶠ s in 𝓝 0, c s ∈ S → u (d 0) ≤ u (d s) := by
  obtain ⟨W, hW, W0⟩ := H.parallel (M.accel g.mat c 0)
  obtain ⟨hc', hd⟩ := shift_spec H.openI H.interval (H.cost_cd hx) H.z ε
  let A := fun t ↦ W t + shift (cost g γ X Y) 0 ε t • T t
  let D := fun t ↦ (ε + cost g γ X Y t) • T t
  have hi : (3 : ℕ∞ω) ≤ 5 := by decide
  obtain ⟨F, hF⟩ := H.vary 3 le_rfl hi (A := A) (D := D) hx
    (fun t ht ↦ ((H.cd_parallel hW t ht).of_le hi).tangentAdd
      (((cdAt_iff_contDiffAt line line).mpr
        (hc'.contDiffAt (H.openI.mem_nhds ht))).tangentSMul ((H.cd_parallel hT t ht).of_le hi)))
    (fun t ht ↦ by
      have hi := H.openI.mem_nhds ht
      simpa only [smul_zero, add_zero, zero_add] using
        (hW.hasCovAt hi).add ((hT.hasCovAt hi).smul (hd t ht).hasDerivWithinAt))
  have h := H.finish minim hc hc0 hx0 hF
    (fun t ht ↦ by
      simp only [D, bil_smul_right, normT t ht, mul_neg_one, neg_add_rev,
        ← add_assoc, add_neg_cancel, zero_add, neg_lt_zero, hε])
    (by
      simp only [A, W0, shift_start, add_sub_cancel_left]
      exact (H.reg.good _ (H.mem 0 H.z)).time_smul hε time)
  simpa only [A, bil_add_right, H.const H.par hW H.end_mem, W0, bil_smul_right,
    normT b H.end_mem, mul_neg_one, ← sub_eq_add_neg] using h

include bar

omit H [Lor.PathTheory] [ConnectAPI] [ParallelAPI] [VariationAPI] [Lor.GeoAPI]
  minim hc hc0 hx hx0 hT time normT in
lemma deriv_end {d : ℝ → M} (hd : CdAt line M 2 d 0) (d0 : d 0 = γ b) :
    HasDerivAt (u ∘ d) (-r * bil (g.mat (γ b)) (vel M γ b) (vel M d 0)) 0 := by
  have hu : CdAt M line 2 u (d 0) := d0.symm ▸ bar.cd
  have h := hasVelAt_line_iff.mp
    ((hu.hasJacAt (by decide)).comp_hasVelAt _ (hd.hasVelAt (by decide)))
  rw [d0, bar.du] at h
  exact h

lemma support_end (hcs : ∀ᶠ s in 𝓝[>] 0, c s ∈ S) :
    bil (g.mat (γ b)) (vel M γ b) (X b) ≤ 0 := by
  obtain ⟨d, hd, d0, dv, -, hm⟩ := H.shift_endpoint minim hc hc0 hx hx0 hT time normT one_pos
  have h : 0 ≤ -r * bil (g.mat (γ b)) (vel M γ b) (vel M d 0) := by
    apply ge_of_tendsto ((deriv_end bar hd d0).tendsto_slope.mono_left
      (nhdsGT_le_nhdsNE _))
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds, hcs, self_mem_nhdsWithin]
      with s h hs hs'
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (h hs)) (le_of_lt hs')
  rw [dv] at h
  exact not_lt.mp fun h' ↦ (mul_neg_of_neg_of_pos (neg_neg_of_pos bar.r_pos) h').not_ge h

include hcS norm

lemma eps {ε : ℝ} (hε : 0 < ε) :
    bil (g.mat (γ b)) (vel M γ b) (X b) = 0 ∧
      r * (bil (g.mat (γ 0)) (vel M γ 0) (M.accel g.mat c 0) -
        shift (cost g γ X Y) 0 ε b) ≤ B (X b) := by
  obtain ⟨d, hd, d0, dv, de, hm⟩ := H.shift_endpoint minim hc hc0 hx hx0 hT time normT hε
  have hu : CdAt M line 2 u (d 0) := d0.symm ▸ bar.cd
  have min : IsLocalMin (u ∘ d) 0 := (hm.and hcS).mono fun _ h ↦ h.1 h.2
  have orth : bil (g.mat (γ b)) (vel M γ b) (X b) = 0 := by
    have e := min.hasDerivAt_eq_zero (deriv_end bar hd d0)
    rw [dv] at e
    exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr bar.r_pos.ne')
  have unit : bil (g.mat (γ b)) (vel M d 0) (vel M d 0) = 1 := by
    rw [dv, norm orth]
  have hess := bar.hess d hd d0 unit (dv.symm ▸ orth)
  have nn := second_nonneg ((cdAt_iff_contDiffAt line line).mp (hu.comp _ hd)) min
  rw [de, dv] at hess
  exact ⟨orth, sub_nonneg.mp (nn.trans hess)⟩

/-- One test curve forces orthogonality and an index inequality. -/
lemma test :
    bil (g.mat (γ b)) (vel M γ b) (X b) = 0 ∧
      r * (bil (g.mat (γ 0)) (vel M γ 0) (M.accel g.mat c 0) -
        ∫ t in 0..b, cost g γ X Y t) ≤ B (X b) := by
  have h {ε} := H.eps bar minim hc hc0 hcS hx hx0 norm hT time normT (ε := ε)
  refine ⟨(h one_pos).1, ?_⟩
  exact le_of_tendsto
    (((shift_limit _ 0 b).const_sub _).const_mul r)
    (mem_of_superset self_mem_nhdsWithin (fun _ hε ↦ (h hε).2))

end Test
end Segment

variable [CurvatureAPI]

attribute [local irreducible] Coord.riemannOp Coord.riemannApply

omit [Lor.PathTheory] [ConnectAPI] in
lemma trace_vacuum {G : V 4 → Mat 4 4} {a : Mat 4 4} {x k T : V 4} {e : Fin 2 → V 4}
    (hg : Coord.IsMetricAt 2 G x) {Λ : ℝ} (vac : Coord.ricci G x = Λ • a) (ha : G x = a)
    (hk : k ≠ 0) (hn : bil a k k = 0) (hT : bil a k T = -1)
    (ho : ∀ i j, bil a (e i) (e j) = if i = j then 1 else 0)
    (he : ∀ i, bil a k (e i) = 0) :
    ∑ i, bil a k (Coord.riemannOp G x (e i) (e i) k) = 0 := by
  subst a
  obtain ⟨R, rv⟩ : ∃ R : Mat 4 4, ∀ v, R *ᵥ v = Coord.riemannOp G x k v k := by
    let L := Coord.riemannOp_linear2.mk' (fun v ↦ Coord.riemannOp G x k v k)
    exact ⟨LinearMap.toMatrix' L, LinearMap.toMatrix'_mulVec L⟩
  have rk : R *ᵥ k = 0 := by
    refine ext_bil_right hg.det_ne fun u ↦ ?_
    rw [rv, bil_zero_right, Coord.bil_riemannOp]
    exact neg_eq_self.mp (hg.riemannApply_skew_right ..).symm
  have ortho (v) : bil (G x) k (R *ᵥ v) = 0 := by
    rw [rv, Coord.bil_riemannOp]
    exact neg_eq_self.mp (hg.riemannApply_skew_left ..).symm
  have tr : R.trace = 0 := by
    have ht := Coord.bil_ricci G x k k
    simp only [vac, smul_bil, hn, mul_zero, ← rv, Matrix.mulVec_single_one] at ht
    exact ht.symm
  have pair (v) : bil (G x) k (Coord.riemannOp G x v v k) = -bil (G x) v (R *ᵥ v) := by
    rw [rv, Coord.bil_riemannOp, Coord.bil_riemannOp]
    exact hg.riemannApply_skew_left ..
  have s := screen_trace (n := 2) hk hn hT ho he
    (fun i ↦ (bil_comm hg.isSymm ..).trans (he i)) rk ortho
  simp only [pair, Finset.sum_neg_distrib, s, tr, neg_zero]

variable [ParallelAPI]

omit [Lor.PathTheory] [ConnectAPI] [CurvatureAPI] in
lemma Segment.transversal (H : Segment g U γ I b) :
    ∃ T, M.ParallelOn g.mat γ T I ∧ g.time (γ 0) (T 0) ∧
      ∀ t ∈ I, bil (g.mat (γ t)) (vel M γ t) (T t) = -1 := by
  have hg := H.reg.good _ (H.mem 0 H.z)
  obtain ⟨w, hw, -⟩ := hg.exists_time_unit
  have h : bil (g.mat (γ 0)) (vel M γ 0) w < 0 :=
    hg.bil_causal_time (H.causal 0 H.z) hw (H.ne 0 H.z)
  obtain ⟨T, hT, h0⟩ := H.parallel ((-(bil (g.mat (γ 0)) (vel M γ 0) w)⁻¹) • w)
  refine ⟨T, hT, ?_, fun t ht ↦ ?_⟩
  · rw [h0]; exact hg.time_smul (neg_pos.mpr (inv_neg''.mpr h)) hw
  · rw [H.const H.par hT ht, h0, bil_smul_right, neg_mul, inv_mul_cancel₀ h.ne]

variable [Lor.GeoAPI] [VariationAPI]

/-- Trace the index inequality with an orthonormal pair times a common
affine factor `f`. The curvature sum is a screen trace and hence zero.

Start with two test curves in `S` through the segment's start (segments of
curves sufficing). Their velocities are `f 0` times an orthonormal pair `v`;
for nonconstant `f` require the pair screen. Always `f b = 1`.
Assume `u` attains its minimum on the nearby reachable endpoints at the
final point and has differential `-r g(k,·)` and unit screen Hessian upper
bounds `B` there, for final velocity `k` and positive `r`. We conclude `v`
is screen and there is a final orthonormal screen pair `e` with the sum of
`B`s on chosen lifts at least `r` times the (summed initial acceleration
pairings less the affine cutoff cost). For positive length, arbitrary lift
by specifying `shift` (endpoint vector `w` lifts to `w+b*(shift w)*k`). -/
public lemma Segment.index_bounds (H : Segment g U γ I b)
    {S : Set M} {u : M → ℝ} {r : ℝ} {B : V 4 → ℝ} {c : Fin 2 → ℝ → M}
    (bar : UpperTest g ⟨γ b, vel M γ b⟩ u r B)
    (minim : ∀ᶠ q in 𝓝 (γ b), (∃ s ∈ S, g.Causal U s q) → u (γ b) ≤ u q)
    (hcd : ∀ i, CdAt line M 2 (c i) 0)
    (base : ∀ i, c i 0 = γ 0)
    (mem : ∀ i, ∀ᶠ s in 𝓝 0, c i s ∈ S)
    {v : Fin 2 → V 4} {f : ℝ → ℝ} {a : ℝ}
    (orth₀ : ∀ i j, bil (g.mat (γ 0)) (v i) (v j) = if i = j then 1 else 0)
    (vel₀ : ∀ i, f 0 • v i = vel M (c i) 0)
    (trans : ∀ i, a * bil (g.mat (γ 0)) (vel M γ 0) (v i) = 0)
    (hf : ContDiff ℝ 5 f) (hf' : ∀ t, HasDerivAt f a t) (hb : f b = 1)
    (shift : V 4 → ℝ) :
    (∀ i, bil (g.mat (γ 0)) (vel M γ 0) (v i) = 0) ∧
    ∃ e : Fin 2 → V 4,
      (∀ i j, bil (g.mat (γ b)) (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, bil (g.mat (γ b)) (vel M γ b) (e i) = 0) ∧
      r * ((∑ i, bil (g.mat (γ 0)) (vel M γ 0) (M.accel g.mat (c i) 0)) - b * (2 * a ^ 2))
        ≤ ∑ i, B (e i + (b * shift (e i)) • vel M γ b) := by
  obtain ⟨T, hT, time, nt⟩ := H.transversal
  choose e he e0 using fun i ↦ H.parallel (v i)
  have orth (t) (ht : t ∈ I) (i j) :
      bil (g.mat (γ t)) (e i t) (e j t) = if i = j then 1 else 0 := by
    rw [H.const (he i) (he j) ht, e0, e0]
    exact orth₀ i j
  -- Add generator multiples to the parallel frame, interpolating between
  -- zero correction at the start and the requested representatives.
  let k i := shift (e i b)
  let E := fun i t ↦ e i t + (t * k i) • vel M γ t
  have eq (i t) : E i t = e i t + (t * k i) • vel M γ t := rfl
  have Ek (t) (ht : t ∈ I) (i) :
      bil (g.mat (γ t)) (vel M γ t) (E i t) =
        bil (g.mat (γ 0)) (vel M γ 0) (v i) := by
    rw [eq, bil_add_right, bil_smul_right, H.null t ht, mul_zero,
      add_zero, H.const H.par (he i) ht, e0]
  have EE (t) (ht : t ∈ I) (i j)
      (hi : bil (g.mat (γ 0)) (vel M γ 0) (v i) = 0)
      (hj : bil (g.mat (γ 0)) (vel M γ 0) (v j) = 0) :
      bil (g.mat (γ t)) (E i t) (E j t) = if i = j then 1 else 0 := by
    rw [eq, bil_add_left, bil_smul_left, Ek t ht, hj, mul_zero,
      add_zero, eq, bil_add_right, orth t ht, bil_smul_right,
      bil_comm (H.met t ht).isSymm, H.const H.par (he i) ht, e0, hi, mul_zero, add_zero]
  let X := fun i t ↦ f t • E i t
  let Y := fun i t ↦ a • E i t + f t • (k i • vel M γ t)
  have endv (i) : X i b = E i b := by unfold X; rw [hb, one_smul]
  have hx (i) : H.TestField (X i) (Y i) := by
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h : ContDiff ℝ 5 (fun t : ℝ ↦ t * k i) := contDiff_id.mul contDiff_const
      exact ((cdAt_iff_contDiffAt line line).mpr hf.contDiffAt).tangentSMul
        ((H.cd_parallel (he i) t ht).tangentAdd
          (((cdAt_iff_contDiffAt line line).mpr h.contDiffAt).tangentSMul
            (H.cd_parallel H.par t ht)))
    · have ho := H.openI.mem_nhds ht
      simpa only [one_mul, smul_zero, add_zero, zero_add] using
        (((he i).hasCovAt ho).add
          ((H.par.hasCovAt ho).smul ((hasDerivAt_id' t).mul_const (k i)).hasDerivWithinAt)).smul
            (hf' t).hasDerivWithinAt
    · unfold Y
      rw [bil_add_right, bil_smul_right, Ek t ht, trans, zero_add, bil_smul_right,
        bil_smul_right, H.null t ht, mul_zero, mul_zero]
  have test (i) := H.test bar minim (hcd i) (base i) (mem i) (hx i)
    (by unfold X E; rw [e0, zero_mul, zero_smul, add_zero, vel₀]) (by
      rw [endv, Ek b H.end_mem]
      intro h
      rw [EE b H.end_mem i i h h, ite_eq_left rfl]) hT time nt
  have screen (i) := (test i).1
  simp only [endv, Ek b H.end_mem] at screen
  refine ⟨screen, fun i ↦ e i b, orth b H.end_mem, fun i ↦ ?_, ?_⟩
  · rw [H.const H.par (he i) H.end_mem, e0, screen]
  have sub := H.interval.uIcc_subset H.z H.end_mem
  have cost_sum : EqOn (fun t ↦ ∑ i, cost g γ (X i) (Y i) t)
      (fun _ ↦ 2 * a ^ 2) (uIcc 0 b) := by
    intro t ht'
    have ht := sub ht'
    have hu := H.mem t ht
    obtain ⟨Λ, vac⟩ := H.vac
    have kE (i) := (Ek t ht i).trans (screen i)
    have Ek' (i) := (bil_comm (H.met t ht).isSymm ..).trans (kE i)
    have E' (i j) := EE t ht i j (screen i) (screen j)
    have z := trace_vacuum (e := fun i ↦ E i t)
      (H.reg.eightTwo.isMetricAt hu).coord (vac _ hu) (M.inChart_center ..)
      (H.ne t ht) (H.null t ht) (nt t ht) E' kE
    simp only [cost, Y, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, E', kE, Ek',
      H.null t ht, ↓reduceIte, mul_one, add_zero,
      X, Mfd.riemannOp, Coord.riemannOp_linear1.map_smul, Coord.riemannOp_linear2.map_smul,
      Finset.sum_add_distrib, ← Finset.mul_sum, z, mul_zero]
    simp [pow_two]
    exact mul_left_comm ..
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (test i).2
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← intervalIntegral.integral_finsetSum,
    intervalIntegral.integral_congr cost_sum, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at h
  · simp only [endv] at h; exact h
  · exact fun i _ ↦ ((H.cost_cd (hx i)).continuousOn.mono sub).intervalIntegrable

omit [CurvatureAPI] in
lemma Segment.supports (H : Segment g U γ I b) {S : Set M}
    {u : M → ℝ} {r : ℝ} {B : V 4 → ℝ}
    (bar : UpperTest g ⟨γ b, vel M γ b⟩ u r B)
    (minim : ∀ᶠ q in 𝓝 (γ b), (∃ s ∈ S, g.Causal U s q) → u (γ b) ≤ u q) :
    g.Supports S (γ 0) (vel M γ 0) := by
  obtain ⟨T, hT, time, nt⟩ := H.transversal
  intro c hc hc0 hcS
  obtain ⟨X, hX, hx⟩ := H.parallel (vel M c 0)
  have hx' : H.TestField X (fun _ => 0) :=
    ⟨H.cd_parallel hX, fun _ ht => hX.hasCovAt (H.openI.mem_nhds ht),
      fun _ _ => bil_zero_right ..⟩
  rw [← hx, ← H.const H.par hX H.end_mem]
  exact H.support_end bar minim hc hc0 hx' hx hT time nt hcS

/-- Starting at an outer trap: the endpoint screen sum can be taken nonnegative. -/
public lemma Segment.outer_index (H : Segment g U γ I b)
    {S : Set M} {u : M → ℝ} {r : ℝ} {B : V 4 → ℝ}
    (trap : g.OuterTrapSet U S) (h0 : γ 0 ∈ S)
    (bar : UpperTest g ⟨γ b, vel M γ b⟩ u r B)
    (minim : ∀ᶠ q in 𝓝 (γ b), (∃ s ∈ S, g.Causal U s q) → u (γ b) ≤ u q)
    (shift : V 4 → ℝ) :
    ∃ e : Fin 2 → V 4,
      (∀ i j, bil (g.mat (γ b)) (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i, bil (g.mat (γ b)) (vel M γ b) (e i) = 0) ∧
      0 ≤ ∑ i, B (e i + (b * shift (e i)) • vel M γ b) := by
  obtain ⟨_, t⟩ := trap.paths _ h0
  obtain ⟨screen, e, orth, he, h⟩ := H.index_bounds bar minim t.cd t.base t.mem t.orth
    (fun i ↦ one_smul ℝ _) (fun _ ↦ zero_mul _) (contDiff_const (c := (1 : ℝ)))
    (fun t ↦ hasDerivAt_const ..) rfl shift
  have ht := t.trap _ (H.causal 0 H.z) (H.ne 0 H.z) (H.null 0 H.z) (H.supports bar minim) screen
  rw [sq, mul_zero, mul_zero, mul_zero, sub_zero] at h
  exact ⟨e, orth, he, (mul_nonneg bar.r_pos.le ht).trans h⟩

omit [Lor.PathTheory] [CurvatureAPI] [ParallelAPI] [VariationAPI] in
public lemma segment (hv : g.Regular 8 U) {p : Tangent M} {Λ : ℝ}
    (vac : ∀ x ∈ U, M.ricci g.mat x = Λ • g.mat x) (hp : p.base ∈ U)
    (hc : g.causal p.base p.vec) (hn : p.vec ≠ 0) (hz : bil (g.mat p.base) p.vec p.vec = 0)
    (hb : 0 ≤ b) (lives : g.Lives U p b) :
    Segment g U (g.pos U p) (g.life U p) b ∧
      (⟨g.pos U p b, vel M (g.pos U p) b⟩ : Tangent M) = g.flow U p b := by
  have hg := hv.eightTwo
  have eq (t) (ht : g.Lives U p t) := (ht.hasVelAt_pos hg).vel
  have H : Segment g U (g.pos U p) (g.life U p) b :=
    { reg := hv
      vac := ⟨_, vac⟩
      openI := hg.isOpen_life p
      interval := g.life_ordConnected U p
      z := hg.lives_zero hp
      end_mem := lives
      nonneg := hb
      mem := fun _ ht ↦ Lor.Lives.pos_mem ht
      cd := fun _ ht ↦ (Lor.Lives.pathSeven ht hv).of_le (by decide)
      par := parallel_vel hg p
      causal := fun t ht ↦ by rw [eq t ht]; exact (Lor.Lives.flow_causal_iff ht hg).mpr hc
      ne := fun t ht ↦ by rw [eq t ht]; exact Lor.Lives.flow_vec_ne_zero ht hg hn
      null := fun t ht ↦ by rw [eq t ht]; exact (Lor.Lives.normSq_flow ht hg).trans hz }
  exact ⟨H, by rw [eq b lives]⟩

/-- Estimate from a point instead of a trapped set. Here the test fields
are parallel screen vectors times `t/b`. -/
lemma Segment.point (H : Segment g U γ I b)
    (hb : 0 < b) {u : M → ℝ} {r δ : ℝ}
    (bar : g.Barrier ⟨γ b, vel M γ b⟩ u r δ)
    (minim : ∀ᶠ q in 𝓝 (γ b), g.Causal U (γ 0) q → u (γ b) ≤ u q) :
    δ * b ≤ r := by
  obtain ⟨B, -, hB, hk⟩ := (H.reg.good _ (H.mem 0 H.z)).exists_minkowski_null_cols
    (m := 2) (H.causal 0 H.z) (H.ne 0 H.z) (H.null 0 H.z)
  have eta' : pull (g.mat (γ 0)) B = eta 4 := congrArg Cone.g hB
  have acc : M.accel g.mat (fun _ ↦ γ 0) 0 = 0 := by
    have hv : vel M (fun _ ↦ γ 0) = fun _ ↦ 0 := funext fun _ ↦ hasVelAt_const.vel
    rw [Mfd.accel, hv]
    exact ConnectAPI.eq_covAlong (ConnectAPI.hasCov_zero g.mat hasVelAt_const)
  rw [← le_div_iff₀ hb, div_eq_mul_inv, ← mul_inv_cancel_left₀ hb.ne' b⁻¹, ← sq]
  have test : UpperTest g ⟨γ b, vel M γ b⟩ u r (fun _ ↦ -δ) :=
    ⟨bar.cd, bar.r_pos, bar.du, bar.hess⟩
  obtain ⟨_, _, -, -, h⟩ := H.index_bounds (a := b⁻¹) (S := {γ 0})
    (v := fun i ↦ B.col i.succ.succ)
    (f := fun t ↦ t * b⁻¹) (c := fun _ _ ↦ γ 0) test (by simpa using minim)
    (fun _ ↦ cdAt_const) (fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (fun i j ↦ by rw [← pull_apply, eta', eta_apply]; simp)
    (fun _ ↦ by rw [zero_mul, zero_smul, hasVelAt_const.vel])
    (fun i ↦ by
      rw [← hk, bil_sub_left, ← pull_apply, ← pull_apply, eta', eta_apply, eta_apply]
      rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero _)), ite_eq_right (show (1 : Fin 4) ≠ i.succ.succ
        from fun e ↦ Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)), sub_self, mul_zero])
    (contDiff_id.mul contDiff_const)
    (fun t ↦ by simpa only [one_mul] using (hasDerivAt_id' t).mul_const b⁻¹)
    (mul_inv_cancel₀ hb.ne') (fun _ ↦ 0)
  simp only [acc, bil_zero_right, Fin.sum_univ_two, add_zero] at h
  linarith only [h]

end Cau.Var

open Cau.Var

public theorem makeVarFiniteAPI [CurvatureAPI] [SecondAPI] [ConnectAPI] [ParallelAPI]
    [VariationAPI] [Lor.GeoAPI] [Lor.PathTheory] : Cau.VarFiniteAPI where
  surface_traps := surface_traps
  noWeakTrap hv h := by
    rintro ⟨_, _, hw⟩
    exact h ⟨_, surface_traps hv hw⟩
  trap_barrier_false {M g U S p b u r δ Λ} hv vac h hp hc hn hz hb lives bar minim := by
    obtain ⟨H, eq⟩ := segment (p := p) hv vac (h.subset hp) hc hn hz hb lives
    rw [← eq] at bar
    have test : UpperTest g ⟨g.pos U p b, _⟩ u r (fun _ ↦ -δ) :=
      ⟨bar.cd, bar.r_pos, bar.du, bar.hess⟩
    obtain ⟨_, -, -, bad⟩ := H.outer_index h (by rw [Lor.pos_zero]; exact hp) test minim (fun _ ↦ 0)
    rw [Fin.sum_univ_two] at bad
    exact (add_neg (neg_neg_of_pos bar.δ_pos) (neg_neg_of_pos bar.δ_pos)).not_ge bad
  point_barrier {M g U p b u r δ Λ} hv vac hp hc hn hz hb lives bar minim := by
    obtain ⟨H, eq⟩ := segment (p := p) hv vac hp hc hn hz hb.le lives
    rw [← eq] at bar
    apply H.point hb bar
    rw [Lor.pos_zero]
    exact minim

public theorem makeVarEinAPI [Cau.VarFiniteAPI] : Cau.VarEinAPI where
  surface_traps h := Cau.VarFiniteAPI.surface_traps (h.of_le (by decide))
  noWeakTrap h := Cau.VarFiniteAPI.noWeakTrap (h.of_le (by decide))
  trap_barrier_false h vac ht :=
    Cau.VarFiniteAPI.trap_barrier_false (h.of_le (by decide)) vac ht.outer
  point_barrier h := Cau.VarFiniteAPI.point_barrier (h.of_le (by decide))

public theorem makeVarAPI [Cau.VarFiniteAPI] : Cau.VarAPI where
  noWeakTrap h := Cau.VarFiniteAPI.noWeakTrap (h.toRegular.of_le (by decide))
  trap_barrier_false h := Cau.VarFiniteAPI.trap_barrier_false (Λ := 0)
    (h.toRegular.of_le (by decide)) <|
    fun x hx ↦ by rw [h.ricci x hx, zero_smul]

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeVarFiniteAPI SmoothBranching.makeVarEinAPI SmoothBranching.makeVarAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
