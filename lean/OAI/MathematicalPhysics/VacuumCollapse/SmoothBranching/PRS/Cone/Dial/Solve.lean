module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight.CenterRamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.Profiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderTameMix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Iteration for replacing an ancient end

The goal is to correct an approximate metric on the punctured cylinder,
vacuum off an optional annulus up to a small defect. Nearby should be a
metric vacuum off that annulus, with a specified weight and end behavior.
We phrase quantitative estimates at one ultrafilter; thus for example
bounds are O or little-o in the standard asymptotic sense.

The step `Draft.step` combines the principal-updated parametrix and a localized
divergence correction. One use is where there is no divergence correction at
all (in raising the regularity of a core). The estimates are uniform for
backgrounds ranging up and down the cylinder over a family of periodic or
capped profiles; this aspect is handled through `Engine` and a kernel test.

The iteration is here analyzed at a pair of regularity scales with a
discount. We run these estimates simultaneously with two choices of pair,
yielding different derivative ranges.

File:

* The input (`Ready`).
* Nonlinear estimates with weights and discounts.
* An abstract fixed point lemma (`Cycle`).
* The iteration and its estimates:
  * `Deck` describes a pair; `Deck.estimates` carries out all the analytic
    estimates for a Cycle contraction. Here "low" level is always very
    high (slightly above `baseLevel` for the strong pair, which bounds the
    iterates; on the weak pair used to see the contraction, both low and high
    levels can be `baseLevel` itself).
  * `Draft.exact_support` is where we turn the solution into a vacuum solution
    off the annulus. The correction fades on the chosen end by one-sided
    compactness of support for all the iterates (`fades_run`).
* `Ready.solve` below is the solver theorem.

Cf. the principal-updated C-method iteration in `Render.PicardImpl`.
Here we need radial weights, endpoints, localized divergence, but not
smooth dependence. For PRS VI.C (stopping) and VI.G (resolution)
as used for independent radiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

/-! ## Input for the nonlinear solve -/

section

open Cyl Render Ultra Engine Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

@[expose] public section

/-- Uniformly controlled radial weights, at most one. -/
structure Light (Ω : Hy Weight) : Prop where
  cap : Ev (∀ x, Ω.val x ≤ 1)
  control (k : ℕ) : ∃ C : ℝ, Ev (Ω.Control k C)

/-- Local divergence solver on an annulus. -/
structure Pump where
  zone : Set (V 4)
  A : Tensor
  B : VField →ₗ[ℝ] Tensor

def Pump.Here (p : Pump) {α : Type*} [Zero α] (f : V 4 → α) : Prop :=
  Function.support f ⊆ p.zone

structure Pump.Law (p : Pump) (k : ℕ) : Prop where
  closed : IsClosed p.zone
  away (e : End) : ∀ᶠ x in e.tail, x ∉ p.zone
  solve : ∃ C : ℝ, ∀ n : ℕ, n ∈ Icc 5 k →
    ∀ f r, p.Here f → hLoc n f r →
      p.Here (p.B f) ∧ hLoc n (p.B f) (C*r) ∧ divert p.A (p.B f) = f

/-- A trial system for the dial. `S` is an initial localized stress,
`d` is a localized offset to the reference metric on the annulus. -/
structure Draft where
  P : Pattern
  S : Tensor
  d : Tensor

namespace Draft

variable (D : Draft)

/-- Weighted defect. -/
def R : Tensor := D.P.Ω.val⁻¹ • (grav D.P.g - D.S)

/-- Divergence defect. -/
def q : VField := divert D.P.g D.S

/-- Compatibility of trial, annulus and end. -/
structure Alignment (D : Draft) (p : Pump) (e : End) : Prop where
  gas (u) : D.P.gas u = 0
  reference (t) (ht : t ∈ p.zone) : D.P.g + D.d =ᶠ[𝓝 t] p.A
  unit (t) (ht : t ∈ p.zone) : D.P.Ω.val t = 1
  end_eq : D.R =ᶠ[e.tail] 0

end Draft

/-- Weighted gauge kernel test at a metric perturbation. -/
def KernelOK (P : Pattern) (j : Tensor) : Prop :=
  ∀ u, Cb 3 u → divert (P.g+j) (gaugeZ P.b (P.Ω.val • u)) = 0 → u = 0

/-- Kernel test: also for changed metric (but fixed gauge block). -/
def Test (P : Hy Pattern) : Prop :=
  ∀ j : Hy Tensor, Tiny 50 j → Ev (KernelOK P j)

/-- Solver input.

`k` measures available high regularity and `m` the (possibly lower)
regularity through which the system and defects are in control. The
`Stock` condition includes the profile hypotheses used to obtain good
meter estimates; `Test` guards against gauge kernels, also obtained
later by profiles. All analytic questions about handling very different
scales of bounds in the iteration are internal.

`η` is an optional target size (can set it to one): the defects must be
negligible compared to it. The output correction will be negligible too
(at somewhat reduced regularity). -/
structure Ready (p : Pump) (e : End) (m k : ℕ) (D : Hy Draft) (η : Hy ℝ) : Prop where
  low : coreLevel ≤ m
  high : m ≤ k
  target : η ≲ 1
  positive : Ev (0 < η)
  pump : p.Law k
  alignment : Ev (D.Alignment p e)
  zone : Ev (p.Here D.S)
  safe : Safe D.P.g
  light : Light D.P.Ω
  stock : ∃ (n : ℕ) (i : Hy ℤ), Stock (vacMode 2) n k i D.P
  test : Test D.P
  body : D.P.body ≲g[bodyC (m+20)] 1
  body_high : Ev ((bodyC (k+20)).mem D.P.body)
  stress : Tiny (m+20) D.S
  stress_high : Ev (Cb (k+20) D.S)
  offset : Tiny (m+20) D.d
  offset_high : Ev (Cb (k+20) D.d)
  defect : D.R ≺₀g[cdGauge (m+20)] η
  defect_high : Ev (Cb (k+20) D.R)
  div : D.q ≺₀g[cdGauge (m+20)] η
  div_high : Ev (Cb (k+20) D.q)

end

end

/-!
## Weighted two-level estimates for the dial

Nonlinear estimates for the ancient-end solver in spacetime.
In particular:

* The nonlinear error, after updating the principal part of the
  linearization of the Einstein tensor, is small-Lipschitz in the
  weighted spaces (Sobolev at two levels; control one derivative higher).
* The Einstein tensor is Lipschitz (same spaces) losing two derivatives.
* For annular stress adjustments, changing the metric in the divergence
  operator acts at order zero in the stress.
-/

section

open Cyl Render Ultra Filter Set EAlg
open scoped ContDiff FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

variable {δ r : Hy ℝ} {a s : ℝ} {R : Hy ℝ → Hy ℝ → Prop}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {x y : Hy (V 4 → E)}

attribute [local irreducible] GBound

section Secant
variable {Ω : Hy (V 4 → ℝ)}

/-!
Weighted version of secant estimates. It's important
that the very same secant coefficient works after division by the
weight; differentiated expressions go through a separate lemma.

For the secant we extend smoothly from closed subdomains of the
open set of allowed metric values. No convexity condition.
-/

variable [DilationAPI] [Micro.MoserAPI] [Micro.TorBoxAPI]
variable {K U : Set E} {P : E → F}

/-- Eventually all values (away from puncture) land in `K`. -/
def Ranges (K : Set E) (x : Hy (V 4 → E)) : Prop :=
  Ev (∀ t, t ≠ 0 → x t ∈ K)

omit [DilationAPI] [Micro.MoserAPI] [Micro.TorBoxAPI] in
theorem secant (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hP : ∀ v ∈ U, ContDiffAt ℝ ∞ P v) :
    ∃ S : E × E → E →L[ℝ] F, ContDiff ℝ ∞ S ∧
      (∀ u ∈ K, ∀ v ∈ K, P u - P v = S (u, v) (u-v)) ∧
      (∀ u ∈ K, S (u, u) = fderiv ℝ P u) :=
  PDE.exists_secant_on hK hU hKU fun v hv => (hP v hv).contDiffWithinAt

theorem weighted_diff [GRel R Budget.base] (h : Mixing δ a s)
    (hx : x ≲g[hMix δ a s] 1) (hy : y ≲g[hMix δ a s] 1)
    (hd : GBound R (hMix δ a s) (Ω⁻¹ • (x-y)) r)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hP : ∀ v ∈ U, ContDiffAt ℝ ∞ P v) (hkx : Ranges K x) (hky : Ranges K y) :
    GBound R (hMix δ a s)
      (Ω⁻¹ • (puncture (P ∘ x) - puncture (P ∘ y))) r := by
  obtain ⟨S, hS, he, _⟩ := secant hK hU hKU hP
  have hb := (hx.mix_prod hy).mix_comp (P := S) h isClosed_univ
    (fun _ _ => hS.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (.of_forall fun _ _ => trivial)
  have hh := hd.mix_bilin hb (.apply ℝ F) h
  simp only [mul_one] at hh
  refine hh.congr ?_
  filter_upwards [hkx, hky] with _ hkx hky
  funext t
  change puncture (fun v => S (x v, y v)) t ((Ω t)⁻¹ • (x t - y t)) =
    (Ω t)⁻¹ • (puncture (P ∘ x) t - puncture (P ∘ y) t)
  by_cases ht : t = 0
  · simp [ht]
  rw [puncture_eq _ ht, puncture_eq _ ht, puncture_eq _ ht, Function.comp_apply,
    Function.comp_apply, he _ (hkx t ht) _ (hky t ht), map_smul]

/-- Small-Lipschitz estimate thanks to derivative cancellation at a
nearby state. Used with `x = (rj2 g, rj1 j)`, `y = (rj2 g, rj1 j')`,
nearby `z = (rj2 g, 0)`. -/
theorem weighted_cancel {z : Hy (V 4 → E)} (h : Mixing δ a s)
    (hz : z ≲g[hMix δ a s] 1)
    (hx : x - z ≺₀g[hMix δ a s] 1) (hy : y - z ≺₀g[hMix δ a s] 1)
    (hd : Ω⁻¹ • (x-y) ≲g[hMix δ a s] r)
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hP : ∀ v ∈ U, ContDiffAt ℝ ∞ P v)
    (hkz : Ranges K z) (hkx : Ranges K x) (hky : Ranges K y)
    (hc : Ev (∀ t, t ≠ 0 → fderiv ℝ P (z t) (x t - y t) = 0)) :
    Ω⁻¹ • (puncture (P ∘ x) - puncture (P ∘ y)) ≺₀g[hMix δ a s] r := by
  obtain ⟨S, hS, he, hf⟩ := secant hK hU hKU hP
  have hx' : x ≲g[hMix δ a s] 1 := by
    simpa only [sub_add_cancel] using (hMix_ev _ _ _).add hx.bound hz
  have hy' : y ≲g[hMix δ a s] 1 := by
    simpa only [sub_add_cancel] using (hMix_ev _ _ _).add hy.bound hz
  have hb := (hx'.mix_prod hy').mix_comp_diff (P := S) (hz.mix_prod hz)
    (hx.mix_prod hy) h isClosed_univ
    (fun _ _ => hS.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (.of_forall fun _ _ => trivial) (.of_forall fun _ _ => trivial)
  have hh := hb.mix_bilin hd (ContinuousLinearMap.apply ℝ F).flip h
  simp only [one_mul] at hh
  refine hh.congr ?_
  filter_upwards [hkz, hkx, hky, hc, hx'.mix_low.loc_at_zero, hy'.mix_low.loc_at_zero]
    with _ hkz hkx hky hc hx0 hy0
  funext t
  change (S (x t, y t) - S (z t, z t)) ((Ω t)⁻¹ • (x t - y t)) =
    (Ω t)⁻¹ • (puncture (P ∘ x) t - puncture (P ∘ y) t)
  by_cases ht : t = 0
  · simp [ht, hx0, hy0]
  rw [map_smul, puncture_eq _ ht, puncture_eq _ ht, Function.comp_apply, Function.comp_apply,
    hf _ (hkz t ht), sub_apply, hc t ht, sub_zero,
    he _ (hkx t ht) _ (hky t ht)]

end Secant

/-! ### Weighted fields and their jets -/

variable {w : Weight} {Ω : Hy Weight}

public theorem light_of (h : w.Proper) (hcap : ∀ x, w x ≤ 1) : Light w where
  cap := .of_forall hcap
  control k := (h.control k).imp fun _ hx => Ev.of_forall hx

namespace Light
variable (h : Light Ω)
include h

public theorem proper : Ev Ω.Proper :=
  let ⟨_, hc⟩ := h.control 0
  hc.mono fun h => h.proper

public theorem roll (i : Hy ℤ) : Light (Ω.roll i) where
  cap := by
    filter_upwards [h.proper, h.cap] with _ hp hc x
    rw [hp.roll_val]
    exact hc _
  control k := (h.control k).imp fun _ hc => hc.mono fun h => h.roll _

public theorem size (k : ℕ) : Bounded k (puncture Ω.val) :=
  let ⟨_, hc⟩ := h.control k
  .of_ball (filter_all _ => (¡hc).capped ¡h.cap)

public theorem omega (k : ℕ) : Bounded k Ω.omega :=
  let ⟨_, hc⟩ := h.control k
  .of_ball (hc.mono fun h => h.cd_omega)

omit h in
public theorem unit : Light (Weight.ofPerm 0) :=
  light_of (Weight.proper_ofPerm le_rfl) (by simp)

end Light

omit [FiniteDimensional ℝ E] in
theorem cd_mix [GRel R Budget.base] (h : Mixing δ a s) {k : ℕ}
    (hx : GBound R (cdGauge k) x r) (hk : s ≤ k) : GBound R (hMix δ a s) x r :=
  (hx.cd_loc.loc_of_le hk).mix_of_high h.high (Budget.base.of_bound h.small)

theorem dir_mix (h : Mixing δ a s) : dir ≲g[hMix δ a s] 1 := by
  have he : Echo 1 (dir (n := 4)) := fun x => dir_smul (by positivity) x
  exact cd_mix h ((cdGauge_valid _).bound_const
    (he.cd_mem zero_lt_one ⟨dir_zero, contDiffAt_dir⟩)) (Nat.le_ceil s)

theorem mixing_shift (h : Mixing δ a s) {u : ℝ} (hu : 0 ≤ u) :
    Mixing δ (a+u) (s+u) :=
  ⟨h.low.trans (le_add_of_nonneg_right hu), by gcongr; exact h.high, h.small⟩

theorem mix_one (h : Mixing δ a s) : Mixing δ (a+1) (s+1) :=
  mixing_shift h zero_le_one

theorem mix_two (h : Mixing δ a s) : Mixing δ (a+2) (s+2) :=
  mixing_shift h (by norm_num)

section Jets

theorem mix_isCd (h : Mixing δ a s) (hx : GBound R (hMix δ a s) x r) :
    Ev (IsCd 1 x) := by exact_mod_cast hx.mix_low.loc_isCd (k := 1) (by linarith [h.low])

theorem mix_isCd₂ (h : Mixing δ a s) (hx : GBound R (hMix δ (a+1) (s+1)) x r) :
    Ev (IsCd 2 x) := by
  exact_mod_cast hx.mix_low.loc_isCd (k := 2) (by linarith [h.low])

variable [GRel R Budget.base] [DilationAPI] [Micro.TorBoxAPI]

theorem mix_times (h : Mixing δ a s)
    {u : Hy (V 4 → ℝ)} (hu : u ≲g[hMix δ a s] 1)
    (hx : GBound R (hMix δ a s) x r) :
    GBound R (hMix δ a s) (u • x) r := by
  simpa only [mul_one] using! hx.mix_bilin hu (ContinuousLinearMap.lsmul ℝ ℝ).flip h

theorem Light.put_mix (w : Light Ω) (h : Mixing δ a s)
    (hx : GBound R (hMix δ a s) x r) :
    GBound R (hMix δ a s) (Ω.val • x) r := by
  refine (mix_times h (cd_mix h (w.size _) (Nat.le_ceil _)) hx).congr ?_
  filter_upwards [hx.mix_low.loc_at_zero] with _ hx
  funext t
  change puncture Ω.val t • x t = Ω.val t • x t
  by_cases ht : t = 0
  · simp [ht, hx]
  rw [puncture_eq _ ht]

omit [GRel R Budget.base] [DilationAPI] [Micro.TorBoxAPI] [FiniteDimensional ℝ E] in
theorem rpd_conjugate (hw : w.Proper) {v : V 4 → E}
    (hv : IsCd 1 (w.val⁻¹ • v)) (i : Fin 4) :
    w.val⁻¹ • rpd i v =
      (fun t => w.omega t i) • (w.val⁻¹ • v) + rpd i (w.val⁻¹ • v) := by
  let f := w.val⁻¹ • v
  change _ = _ • f + rpd i f
  rw [show v = w.val • f from (w.val_inv_smul _).symm]
  funext t
  change (w t)⁻¹ • rpd i (w.val • f) t = w.omega t i • f t + rpd i f t
  by_cases ht : t = 0
  · simp [ht, rpd]
  have hf : DifferentiableAt ℝ f t :=
    (hv.contDiffAt ht).differentiableAt one_ne_zero
  have hd := (hw.smooth_val ht).differentiableAt (by simp)
  rw [rpd, rpd, pd_smul hd hf, smul_add, smul_add, smul_comm (rad t) (w t),
    inv_smul_smul₀ (w.pos _).ne', ← smul_assoc (rad t), ← rpd, hw.rpd_val i ht,
    mul_smul, inv_smul_smul₀ (w.pos _).ne']

/-- Differentiation in weighted spaces by conjugation. -/
theorem Light.partial_bound (w : Light Ω) (h : Mixing δ a s)
    (hx : GBound R (hMix δ (a+1) (s+1)) (Ω.val⁻¹ • x) r) (i : Fin 4) :
    GBound R (hMix δ a s) (Ω.val⁻¹ • rpd i x) r := by
  have hc := mix_isCd (mix_one h) hx
  have h1 := hx.mix_rpd hc i
  rw [add_sub_cancel_right, add_sub_cancel_right] at h1
  have homega := (cd_mix h (w.omega _) (Nat.le_ceil _)).mix_clm (.proj i)
  have h2 := mix_times h homega (hx.mix_of_le (by linarith) (by linarith))
  exact ((hMix_ev ..).add h2 h1).congr (filter_all _ =>
    (rpd_conjugate ¡w.proper ¡hc i).symm)

theorem Light.jet (w : Light Ω) (h : Mixing δ a s)
    (hx : GBound R (hMix δ (a+1) (s+1)) (Ω.val⁻¹ • x) r) :
    GBound R (hMix δ a s) (Ω.val⁻¹ • rj1 x) r :=
  (hx.mix_of_le (by linarith) (by linarith)).mix_prod
    (.mix_pi fun i => w.partial_bound h hx i)

theorem Light.jet2 (w : Light Ω) (h : Mixing δ a s)
    (hx : GBound R (hMix δ (a+2) (s+2)) (Ω.val⁻¹ • x) r) :
    GBound R (hMix δ a s) (Ω.val⁻¹ • rj2 x) r := by
  have hx' : GBound R (hMix δ (a+2) (s+2)) x r := by
    simpa only [Weight.val_inv_smul] using w.put_mix (mix_two h) hx
  have hc := mix_isCd₂ h (hx'.mix_of_le (by linarith) (by linarith))
  have h₁ j := w.partial_bound (mix_one h)
    (hx.mix_of_le (by linarith) (by linarith)) j
  have h₂ i j : GBound R (hMix δ a s)
      (fun t => (Ω.val t)⁻¹ • rpd i (rpd j x) t -
        dir t i • ((Ω.val t)⁻¹ • rpd j x t)) r :=
    (hMix_ev ..).sub (w.partial_bound h (h₁ j) i)
      (mix_times h ((dir_mix h).mix_clm (.proj i))
        ((h₁ j).mix_of_le (by linarith) (by linarith)))
  have h₃ : GBound R (hMix δ a s)
      (fun t i j => (Ω.val t)⁻¹ • rpd i (rpd j x) t -
        dir t i • ((Ω.val t)⁻¹ • rpd j x t)) r :=
    .mix_pi fun i => .mix_pi (h₂ i)
  refine ((w.jet h (hx.mix_of_le (by linarith) (by linarith))).mix_prod h₃).congr ?_
  filter_upwards [hc] with _ hc
  funext t
  change _ = (Ω.val t)⁻¹ • rj2 x t
  rw [rj2_eq hc]
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  change (Ω.val t)⁻¹ • rpd i (rpd j x) t - _ = (Ω.val t)⁻¹ • (rpd i (rpd j x) t - _)
  rw [smul_sub, smul_comm (dir t i)]

theorem jet_mix (h : Mixing δ a s)
    (hx : GBound R (hMix δ (a+1) (s+1)) x r) :
    GBound R (hMix δ a s) (rj1 x) r := by
  simpa using Light.unit.jet h (x := x) (by simpa)

theorem jet2_mix (h : Mixing δ a s)
    (hx : GBound R (hMix δ (a+2) (s+2)) x r) :
    GBound R (hMix δ a s) (rj2 x) r := by
  simpa using Light.unit.jet2 h (x := x) (by simpa)

end Jets

/-! ### Gravity -/

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

local notation "G" => Ten ℝ
local notation "J" => WJ.Jet1 G
local notation "J2" => WJ.Jet2 G
variable {g g' j j' : Hy Tensor}

def valid : Set G := {v | (mat v).det ≠ 0}

theorem valid_open : IsOpen valid :=
  isOpen_ne_fun mat.continuous.matrix_det continuous_const

theorem cell (h : Safe g) :
    ∃ K, IsClosed K ∧ K ⊆ valid ∧ Ranges K g := by
  obtain ⟨c, _, hc⟩ := h.margin
  refine ⟨{v | 1 ≤ c * |(mat v).det|}, isClosed_le continuous_const
    (continuous_const.mul mat.continuous.matrix_det.abs), ?_, hc⟩
  intro v hv hd
  norm_num [hd] at hv

theorem cells (h : Safe g) (h' : Safe g') :
    ∃ K, IsClosed K ∧ K ⊆ valid ∧ Ranges K g ∧ Ranges K g' := by
  obtain ⟨K, c, s, r⟩ := cell h
  obtain ⟨L, d, t, r'⟩ := cell h'
  refine ⟨_, c.union d, union_subset s t, ?_, ?_⟩
  · exact filter_all _ => fun t ht => Or.inl ((¡r) t ht)
  · exact filter_all _ => fun t ht => Or.inr ((¡r') t ht)

section Grav

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]

/-- Lipschitz with the direct loss of two derivatives (used to
estimate the defect for the weighted core upgrade). -/
theorem Light.grav_diff [GRel R Budget.base]
    (w : Light Ω) (h : Mixing δ a s)
    (hg : g ≲g[hMix δ (a+2) (s+2)] 1) (hg' : g' ≲g[hMix δ (a+2) (s+2)] 1)
    (hd : GBound R (hMix δ (a+2) (s+2)) (Ω.val⁻¹ • (g-g')) r)
    (hs : Safe g) (hs' : Safe g') :
    GBound R (hMix δ a s) (Ω.val⁻¹ • (grav g - grav g')) r := by
  obtain ⟨K, c, v, hgk, hgk'⟩ := cells hs hs'
  have cp : Continuous (fun z : J2 => z.1.1) := continuous_fst.fst
  unfold grav
  refine weighted_diff (P := ein 0) h (jet2_mix h hg) (jet2_mix h hg') ?_
    (c.preimage cp) (valid_open.preimage cp) (preimage_mono v)
    (fun _ hn => ein_cd contDiffAt_const contDiffAt_id hn) hgk hgk'
  have hc := mix_isCd₂ h (hg.mix_of_le (by linarith) (by linarith))
  have hc' := mix_isCd₂ h (hg'.mix_of_le (by linarith) (by linarith))
  refine (w.jet2 h hd).congr ?_
  filter_upwards [hc, hc'] with _ hc hc'
  rw [rj2_linear.sub hc hc']

end Grav

section Error

/-- The remainder after updating the principal part; see `Render.grav_split`. -/
def leftover (g j : Tensor) : Tensor :=
  puncture (fun t => Gravity.error (rj2 g t) (rj1 j t))

def remMap : J2 × J → G :=
  fun z => Gravity.error z.1 z.2

def alcove (K : Set G) : Set (J2 × J) :=
  {z | z.1.1.1 ∈ K ∧ z.1.1.1 + z.2.1 ∈ K}

theorem alcove_open : IsOpen (alcove valid) :=
  (valid_open.preimage continuous_fst.fst.fst).inter
    (valid_open.preimage (continuous_fst.fst.fst.add continuous_snd.fst))

theorem alcove_closed {K : Set G} (h : IsClosed K) : IsClosed (alcove K) :=
  (h.preimage continuous_fst.fst.fst).inter
    (h.preimage (continuous_fst.fst.fst.add continuous_snd.fst))

theorem rem_cd (z : J2 × J) (hz : z ∈ alcove valid) :
    ContDiffAt ℝ ∞ remMap z :=
  Gravity.error_cd contDiffAt_id.fst contDiffAt_id.snd hz.1 hz.2

theorem rem_deriv (p : J2) (hp : p.1.1 ∈ valid) (q : J) :
    fderiv ℝ remMap (p, 0) (0, q) = 0 := by
  have ha : (p, (0:J)) ∈ alcove valid := ⟨hp, by simpa⟩
  have hc := (rem_cd _ ha).differentiableAt (by simp)
  have hd := (hc.hasFDerivAt.comp 0
    ((hasFDerivAt_const p (0:J)).prodMk (hasFDerivAt_id _))).fderiv
  change fderiv ℝ (Gravity.error p) 0 = _ at hd
  rw [Gravity.fderiv_error hp] at hd
  exact DFunLike.congr_fun hd.symm q

@[simp] theorem leftover_zero (g : Tensor) : leftover g 0 = 0 := by
  simp [leftover, rj1_linear.zero, Gravity.error_zero, puncture]
  rfl

theorem Safe.add_mix (hs : Safe g) (h : Mixing δ a s)
    (hj : j ≺₀g[hMix δ a s] 1) : Safe (g+j) := by
  apply hs.perturb (k := 0)
  simp only [add_sub_cancel_left]
  exact hj.mix_low.loc_cd (by linarith [h.low])

theorem triple {g₀ : Hy Tensor} (h : Safe g₀) (h₁ : Safe g) (h₂ : Safe g') :
    ∃ K, IsClosed K ∧ K ⊆ valid ∧ Ranges K g₀ ∧ Ranges K g ∧ Ranges K g' := by
  obtain ⟨K, c, s, r⟩ := cell h
  obtain ⟨L, d, v, r₁, r₂⟩ := cells h₁ h₂
  refine ⟨_, c.union d, union_subset s v, ?_, ?_, ?_⟩
  · exact filter_all _ => fun t ht => Or.inl ((¡r) t ht)
  · exact filter_all _ => fun t ht => Or.inr ((¡r₁) t ht)
  · exact filter_all _ => fun t ht => Or.inr ((¡r₂) t ht)

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]

/-- Small Lipschitz constant for the post-principal remainder on small balls. -/
theorem Light.leftover_lip (w : Light Ω) (h : Mixing δ a s)
    (hg : g ≲g[hMix δ (a+2) (s+2)] 1) (hs : Safe g)
    (hj : j ≺₀g[hMix δ (a+1) (s+1)] 1) (hj' : j' ≺₀g[hMix δ (a+1) (s+1)] 1)
    (hd : Ω.val⁻¹ • (j-j') ≲g[hMix δ (a+1) (s+1)] r) :
    (Ω.val⁻¹ • leftover g j) - (Ω.val⁻¹ • leftover g j') ≺₀g[hMix δ a s] r := by
  obtain ⟨K, hK, v, p, q, q'⟩ := triple hs (hs.add_mix (mix_one h) hj) (hs.add_mix (mix_one h) hj')
  simp only [← smul_sub]
  refine weighted_cancel (z := fun t => (rj2 g t, (0:J)))
    (x := fun t => (rj2 g t, rj1 j t)) (y := fun t => (rj2 g t, rj1 j' t)) h
    ((jet2_mix h hg).mix_prod (hMix_ev ..).zero) ?_ ?_ ?_
    (alcove_closed hK) alcove_open (fun _ hz => ⟨v hz.1, v hz.2⟩) rem_cd ?_ ?_ ?_ ?_
  · refine (GBound.mix_prod (hMix_ev (E := J2) δ a s).zero (jet_mix h hj)).congr ?_
    exact Ev.of_forall <| funext fun t => Prod.ext (sub_self _).symm (sub_zero _).symm
  · refine (GBound.mix_prod (hMix_ev (E := J2) δ a s).zero (jet_mix h hj')).congr ?_
    exact Ev.of_forall <| funext fun t => Prod.ext (sub_self _).symm (sub_zero _).symm
  · refine (GBound.mix_prod (hMix_ev (E := J2) δ a s).zero (w.jet h hd)).congr ?_
    filter_upwards [mix_isCd (mix_one h) hj, mix_isCd (mix_one h) hj'] with _ hc hc'
    rw [rj1_linear.sub hc hc']
    funext t
    refine Prod.ext ?_ rfl
    change 0 = (Ω.val t)⁻¹ • (rj2 g t - rj2 g t)
    rw [sub_self, smul_zero]
  · filter_upwards [p] with _ p t ht
    refine ⟨p t ht, ?_⟩
    change g t + 0 ∈ K
    simpa using p t ht
  · exact filter_all _ => fun t ht => ⟨(¡p) t ht, (¡q) t ht⟩
  · exact filter_all _ => fun t ht => ⟨(¡p) t ht, (¡q') t ht⟩
  · filter_upwards [p] with _ p t ht
    simpa using rem_deriv (rj2 g t) (v (p t ht)) (rj1 j t - rj1 j' t)

end Error

/-! ### Divergence mismatch and the annulus -/

section Divergence

open Matrix

/-- Order-zero difference in divergence. -/
def mismatch (g f S : Tensor) : VField :=
  divert g S - divert f S

def inn (g : Tensor) := puncture (chr ∘ rj1 g)

theorem mismatch_eq (g f S : Tensor) (t : V 4) :
    mismatch g f S t = (inn g t - inn f t) *ᵥ S t := by
  unfold mismatch inn
  rw [Pi.sub_apply]
  by_cases ht : t = 0
  · simp [ht]
  rw [divert, divert, puncture_eq _ ht, puncture_eq _ ht,
    puncture_eq _ ht, puncture_eq _ ht, Gravity.dJet_eq, Gravity.dJet_eq,
    add_sub_add_right_eq_sub, sub_mulVec]
  rfl

theorem mismatch_zero_at (g f S : Tensor) (t : V 4) (h : S t = 0) :
    mismatch g f S t = 0 := by simp [mismatch_eq, h]

theorem mismatch_sub (g f S T : Tensor) :
    mismatch g f (S-T) = mismatch g f S - mismatch g f T := by
  funext t
  simp [mismatch_eq, mulVec_sub]

/-- Divergence feedback from initial stress `S`, current stress adjustment `T`,
and metric correction `j`. Here `g + d` is an auxiliary metric equal
to a fixed reference on the annulus but close to the profile globally. -/
def feedback (g d S T j : Tensor) : VField :=
  mismatch g (g+j) S + mismatch (g+d) (g+j) T

theorem feedback_rest (g d S : Tensor) : feedback g d S 0 0 = 0 := by
  funext t
  simp [feedback, mismatch_eq]

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]

theorem inn_diff [GRel R Budget.base]
    (h : Mixing δ a s)
    (hg : g ≲g[hMix δ (a+1) (s+1)] 1) (hs : Safe g)
    (hj : j ≺₀g[hMix δ (a+1) (s+1)] 1) (hj' : j' ≺₀g[hMix δ (a+1) (s+1)] 1)
    (hd : GBound R (hMix δ (a+1) (s+1)) (j-j') r) :
    GBound R (hMix δ a s) (inn (g+j) - inn (g+j')) r := by
  obtain ⟨K, c, v, p, q⟩ := cells (hs.add_mix (mix_one h) hj) (hs.add_mix (mix_one h) hj')
  have h₁ := (hMix_ev ..).add hg hj.bound
  have h₂ := (hMix_ev ..).add hg hj'.bound
  have hz : GBound R (hMix δ a s)
      ((1 : V 4 → ℝ)⁻¹ • (rj1 (g+j) - rj1 (g+j'))) r := by
    refine (jet_mix h hd).congr ?_
    filter_upwards [mix_isCd (mix_one h) h₁, mix_isCd (mix_one h) h₂] with _ c₁ c₂
    rw [← rj1_linear.sub c₁ c₂, add_sub_add_left_eq_sub, inv_one, one_smul]
  unfold inn
  simpa using weighted_diff (P := chr) h (jet_mix h h₁) (jet_mix h h₂) hz
    (c.preimage continuous_fst) (valid_open.preimage continuous_fst) (preimage_mono v)
    (fun _ hn => chr_cd contDiffAt_id hn) p q

theorem feedback_lip {d S T T' : Hy Tensor} (h : Mixing δ a s)
    (hg : g ≲g[hMix δ (a+1) (s+1)] 1) (hs : Safe g)
    (hd : d ≺₀g[hMix δ (a+1) (s+1)] 1)
    (hS : S ≺₀g[hMix δ a s] 1)
    (hT : T ≺₀g[hMix δ a s] 1)
    (hj : j ≺₀g[hMix δ (a+1) (s+1)] 1) (hj' : j' ≺₀g[hMix δ (a+1) (s+1)] 1)
    (hu : T - T' ≲g[hMix δ a s] r) (hv : j - j' ≲g[hMix δ (a+1) (s+1)] r) :
    feedback g d S T j - feedback g d S T' j' ≺₀g[hMix δ a s] r := by
  have A {U : Hy Tensor} (hU : U ≺₀g[hMix δ a s] 1) :
      mismatch (g+j) (g+j') U ≺₀g[hMix δ a s] r := by
    have := hU.mix_bilin (inn_diff h hg hs hj hj' hv) mulVecB.flip h
    simp only [one_mul] at this
    exact this.congr (.of_forall (funext fun _ => by rw [mismatch_eq]; rfl))
  have B : mismatch (g+d) (g+j') (T-T') ≺₀g[hMix δ a s] r := by
    have hm := inn_diff h hg hs hd hj' ((hMix_ev ..).sub hd hj')
    have := hm.mix_bilin hu mulVecB h
    simp only [one_mul] at this
    exact this.congr (.of_forall (funext fun _ => by rw [mismatch_eq]; rfl))
  refine ((hMix_ev ..).sub ((hMix_ev ..).sub B (A hT)) (A hS)).congr ?_
  refine Ev.of_forall ?_
  intro
  rw [mismatch_sub]
  unfold feedback mismatch
  abel

end Divergence

/-- Weighted regularity for testing the kernel. -/
theorem Light.driver [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]
    (w : Light Ω) (h : Mixing δ a s) {b : Hy BlockField}
    (hb : b ≲g[hMix δ (a+1) (s+1)] 1)
    (hj : Ω.val⁻¹ • j ≲g[hMix δ (a+1) (s+1)] 1) :
    Ω.val⁻¹ • gaugeC b j ≲g[hMix δ a s] 1 := by
  have hp := (jet_mix h hb).mix_prod (w.jet h hj)
  refine (hp.mix_comp (P := fun z : WJ.Jet1 Block × J => Gravity.cJet z.1 z.2) h isClosed_univ
    (fun _ _ => Gravity.cJet_cd contDiffAt_id.fst contDiffAt_id.snd)
    (.of_forall fun _ _ => trivial)).congr ?_
  refine Ev.of_forall (funext fun t => ?_)
  change _ = (Ω.val t)⁻¹ • gaugeC b j t
  by_cases ht : t = 0
  · simp [ht]
  rw [gaugeC, puncture_eq _ ht, puncture_eq _ ht]
  exact (Gravity.cJet_linear _).map_smul _ _

/-! ### Tools for using the two-level estimates -/

section Discounts

/-- Allowing a high gauge bound to be arbitrarily bad: we shrink it by
a *discount* δ. Often the argument works for any sufficiently small
positive hyperreal δ. Here is a convenient filter to express that.
The representative family has all coordinates positive, and eventually
lies (in ultralimit) below any given positive hyperreal. -/
def discounts : Filter (Hy ℝ) :=
  (atTop (α := UIdx → ℝ)).map (fun f => (fun [i : UIdx] => 1 / (|f i| + 1)))

local instance discounts_neBot : NeBot discounts := by unfold discounts; infer_instance

theorem discounts_small (hr : Ev (0 < r)) :
    ∀ᶠ δ : Hy ℝ in discounts, Ev (0 < δ ∧ δ ≤ r) := by
  unfold discounts
  refine eventually_map.mpr ((eventually_ge_atTop (fun i => (@r i)⁻¹)).mono fun f hf => ?_)
  filter_upwards [hr] with i hr
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have h : r⁻¹ ≤ |f i| + 1 :=
    (hf i).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  simpa [hr.ne'] using mul_le_mul_of_nonneg_left h hr.le

theorem discounts_pos : ∀ᶠ δ : Hy ℝ in discounts, Ev (0 < δ) :=
  (discounts_small (r := 1) (.of_forall zero_lt_one)).mono fun _ h => h.mono And.left

public theorem exists_tiny : ∃ μ : Hy ℝ, μ ≺₀ 1 ∧ Ev (0 < μ) := by
  obtain ⟨μ, h, hp, _⟩ := (Budget.little_base.mpr (show 0 ≺₀ 1 from .zero)).out
  exact ⟨μ, Budget.little_base.mp (.inr h), hp⟩

theorem discounts_tiny :
    ∀ᶠ δ : Hy ℝ in discounts, δ ≺₀ 1 := by
  obtain ⟨μ, h, hp⟩ := exists_tiny
  filter_upwards [discounts_small hp] with δ hδ
  obtain ⟨h₁, h₂⟩ := ev_and.mp hδ
  ugrow [h₁, h₂, h]

theorem discount {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {z : Hy Z}
    {p : Hy (Gauge Z)} (hp : EvValid p) (hz : Ev (p.mem z)) (hr : Ev (0 < r)) :
    ∀ᶠ δ : Hy ℝ in discounts, δ • z ≺₀g[p] r := by
  obtain ⟨b, hb⟩ := ev_exists.mp hz
  obtain ⟨μ, h, hp'⟩ := exists_tiny
  have hs : Ev (0 < μ * r / (1+|b|)) := by
    filter_upwards [hr, hp'] with _ hr hp'
    positivity
  filter_upwards [discounts_small hs] with δ hδ
  have hmul : |δ| * b ≺₀ r := by
    obtain ⟨h₁, h₂⟩ := ev_and.mp hδ
    ugrow [h₁, h₂, h, hr]
  unfold GBound
  exact ⟨_, filter_all _ => (¡hp).smul _ ¡hb, Budget.little_base.mpr hmul⟩

variable {k l : ℕ}

omit [FiniteDimensional ℝ E] in
theorem discountMix (hx : Bounded k x) (hx' : Ev (Cb l x))
    (hk : a ≤ k) (hl : s ≤ l) :
    ∀ᶠ δ : Hy ℝ in discounts, x ≲g[hMix δ a s] 1 :=
  (discount (cdGauge_evValid _) hx' (r := 1) (.of_forall zero_lt_one)).mono fun _ h =>
    hMix_iff.mpr ⟨hx.cd_loc.loc_of_le hk, h.bound.cd_loc.loc_of_le hl⟩

theorem mix_high_cd [GRel R Budget.base] (hx : GBound R (hMix δ a s) x r)
    (hk : (k : ℝ) + 3 ≤ s) (hd : Ev (0 < δ)) :
    GBound R (cdGauge k) x (δ⁻¹ * r) :=
  (((loc_evValid _).smul_inv_iff (hd.mono fun h => h.ne')).mp hx.mix_high).loc_cd
    (by linarith)

end Discounts

attribute [local instance] discounts_neBot

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI] {k : ℕ}

/-- A low-regularity pair exchanged in the core upgrade. -/
public theorem Light.grav_tiny (w : Light Ω)
    (hg : Bounded (k+6) g) (hg' : Bounded (k+6) g')
    (hd : Tiny (k+6) (Ω.val⁻¹ • (g-g'))) (hs : Safe g) (hs' : Safe g') :
    Tiny k (Ω.val⁻¹ • (grav g - grav g')) := by
  let t : ℝ := (k : ℝ) + 4
  have h : Mixing 1 t t := ⟨by dsimp [t]; linarith, le_rfl, .refl _⟩
  have hk : t+2 ≤ (↑(k+6):ℝ) := by dsimp [t]; push_cast; linarith
  exact (w.grav_diff h (cd_mix (mix_two h) hg hk)
    (cd_mix (mix_two h) hg' hk) (cd_mix (mix_two h) hd hk) hs hs').mix_low.loc_cd
      (by dsimp [t]; linarith)

/-- The corresponding top-regularity guarantee. -/
public theorem Light.grav_cb (w : Light Ω)
    (hg : Bounded 6 g) (hg' : Bounded 6 g') (hd : Bounded 6 (Ω.val⁻¹ • (g-g')))
    (hs : Safe g) (hs' : Safe g')
    (hh : Ev (Cb (k+6) g)) (hh' : Ev (Cb (k+6) g'))
    (hm : Ev (Cb (k+6) (Ω.val⁻¹ • (g-g')))) :
    Ev (Cb k (Ω.val⁻¹ • (grav g - grav g'))) := by
  let t : ℝ := (k : ℝ) + 4
  have hk : t+2 ≤ (↑(k+6):ℝ) := by dsimp [t]; push_cast; linarith
  have hl : 4+2 ≤ ((6:ℕ):ℝ) := by norm_num
  obtain ⟨δ, hp, ht, h1, h2, h3⟩ := (discounts_pos.and (discounts_tiny.and
    ((discountMix hg hh hl hk).and ((discountMix hg' hh' hl hk).and
      (discountMix hd hm hl hk))))).exists
  have h : Mixing δ 4 t := ⟨le_rfl, by dsimp [t]; linarith, ht.bound⟩
  exact (mix_high_cd (w.grav_diff h h1 h2 h3 hs hs')
    (by dsimp [t]; linarith) hp).mem

end

/-!
## A two-component extrinsic fixed point lemma

For the ancient-end solver, we keep unknowns in a rectangle in strong gauges.
The step is contracting in weak gauges. Its leading part acts through
just the second component; the reaction on that component has small norm,
though the effect on the first component may be large. We rebalance with
a fixed factor M to preserve the strong rectangle and obtain contraction
in the weak rectangle. This section abstracts the logic of this scheme.

See `Cycle.Estimates.solve`.
-/

section
namespace Cycle

open Render Filter Ultra
open scoped Topology Render.ModuleShortcut

variable {X Y : Type*}

/-- The rectangle geometry and gauge levels. -/
structure Scale (X Y : Type*) where
  p : Gauge X -- strong
  q : Gauge Y
  u : Gauge X -- weak
  v : Gauge Y
  domain : X × Y → Prop

def Box (s : Scale X Y) (M ρ : ℝ) (z : X × Y) : Prop :=
  s.domain z ∧ s.p z.1 (M * ρ) ∧ s.q z.2 ρ

/-- Weak rectangle (used for differences). -/
def WeakBound (s : Scale X Y) (M : ℝ) (z : X × Y) (r : ℝ) : Prop :=
  s.u z.1 (M * r) ∧ s.v z.2 r

variable [AddCommGroup X] [AddCommGroup Y]
variable [Module ℝ X] [Module ℝ Y] [Dilate X] [Dilate Y]
variable [TopologicalSpace X] [TopologicalSpace Y]

structure Laws (s : Scale X Y) : Prop where
  left : Gate s.p s.u
  right : Gate s.q s.v
  weakX : Solid s.u
  weakY : Solid s.v
  zero : s.domain 0
  closed : IsClosed {z | s.domain z}

section Ordinary

def run (F : X × Y → X × Y) (i : ℕ) : X × Y := F^[i] 0

/-- The limit in the underlying topology. Identifies the solutions from
different runs of the estimates (with different gauges). -/
def solve (F : X × Y → X × Y) : X × Y := limUnder atTop (run F)

structure Solved (s : Scale X Y) (F : X × Y → X × Y) (M ρ : ℝ) : Prop where
  iter : ∀ i, Box s M ρ (run F i)
  box : Box s M ρ (solve F)
  tendsto : (s.u.prod s.v).Tendsto (run F) atTop (solve F)
  fixed : F (solve F) = solve F

variable [T2Space X] [T2Space Y]

theorem iterate {s : Scale X Y} {M ρ : ℝ} {F : X × Y → X × Y}
    (hs : Laws s) (hM : 1 ≤ M) (hρ : 0 ≤ ρ)
    (hF : ∀ z, Box s M ρ z → Box s M ρ (F z))
    (hC : ∀ z w r, Box s M ρ z → Box s M ρ w → WeakBound s M (z-w) r →
      WeakBound s M (F z - F w) (1/2 * r)) :
    Solved s F M ρ := by
  have hrun (i : ℕ) : run F (i+1) = F (run F i) := Function.iterate_succ_apply' ..
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hb (i) : Box s M ρ (run F i) := by
    induction i with
    | zero =>
      exact ⟨hs.zero, hs.left.src.zero_of_nonneg (mul_nonneg hM'.le hρ),
        hs.right.src.zero_of_nonneg hρ⟩
    | succ i hi => rw [hrun]; exact hF _ hi
  have hw (i) : WeakBound s M (run F i) ρ :=
    ⟨hs.left.ball (hb i).2.1, hs.right.ball (hb i).2.2⟩
  have weaken {z r} (h : WeakBound s M z r) : s.u.prod s.v z (M * r) :=
    ⟨h.1, hs.right.tgt.mono h.2 (le_mul_of_one_le_left (hs.right.tgt.nonneg h.2) hM)⟩
  have hd (k i j : ℕ) : WeakBound s M (run F (i+k) - run F (j+k)) ((1/2)^k * (ρ + ρ)) := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact ⟨mul_add M ρ ρ ▸ hs.left.tgt.sub (hw i).1 (hw j).1,
        hs.right.tgt.sub (hw i).2 (hw j).2⟩
    | succ k ih =>
      rw [← add_assoc, ← add_assoc, hrun, hrun, pow_succ', mul_assoc]
      exact hC _ _ _ (hb _) (hb _) ih
  have solid := hs.weakX.prod hs.weakY
  obtain ⟨z, _, hz⟩ := solid.complete (run F) (fun i => ⟨_, weaken (hw i)⟩) fun ε hε => by
    have : Tendsto (fun k : ℕ => M * ((1/2)^k * (ρ+ρ))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)).mul_const (ρ+ρ)).const_mul M
    obtain ⟨k, hk⟩ := (this.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun i hi j hj => solid.valid.mono (weaken ?_) hk.le⟩
    simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using hd k (i-k) (j-k)
  obtain rfl : solve F = z := (solid.tendsto hz).limUnder_eq
  have hk : Box s M ρ (solve F) :=
    ⟨hs.closed.mem_of_tendsto (solid.tendsto hz) (.of_forall fun i => (hb i).1),
     hs.left.closed (Gauge.tendsto_prod.mp hz).1 (.of_forall fun i => (hb i).2.1),
     hs.right.closed (Gauge.tendsto_prod.mp hz).2 (.of_forall fun i => (hb i).2.2)⟩
  refine ⟨hb, hk, hz, tendsto_nhds_unique ?_ ((solid.tendsto hz).comp
    (tendsto_add_atTop_nat 1))⟩
  refine solid.tendsto fun ε hε => ?_
  filter_upwards [hz _ (div_pos hε hM')] with i hi
  rw [Function.comp_apply, hrun]
  refine solid.valid.mono (weaken <| hC _ _ (ε/M) (hb _) hk ?_) ?_
  · exact ⟨hs.left.tgt.mono hi.1 (le_mul_of_one_le_left (by positivity) hM), hi.2⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ hM'.ne']
    exact mul_le_of_le_one_left hε.le (by norm_num)

end Ordinary

/-!
### Infinitesimal criterion

`L x` is the leading return operator, mapping the second (load)
component into both components. No linearity is required of `L`;
it must only be bounded into X with small norm into Y. The actual
step can have higher-order terms, small relative to radius `ρ`.
And the change of step between two states should be `L x` applied
to the change in load, to leading order in the weak gauges.
-/

section Criterion

/-- The two strong norms are O(ρ), possibly different constants. -/
structure AtRadius (s : Hy (Scale X Y)) (ρ : Hy ℝ) (z : Hy (X × Y)) : Prop where
  domain : Ev (s.domain z)
  x : z.1 ≲g[s.p] ρ
  y : z.2 ≲g[s.q] ρ

/-- Single-level test of the return operator. -/
def Returns (p : Hy (Gauge X)) (q : Hy (Gauge Y)) (K : Hy (Y → X × Y)) : Prop :=
  ∀ (y : Hy Y) (r : Hy ℝ), Ev (q y r) →
    (K y).1 ≲g[p] r ∧ Ev (q (K y).2 (1/4 * r))

structure Estimates (s : Hy (Scale X Y)) (F : Hy (X × Y → X × Y))
    (L : Hy (X → Y → X × Y)) (ρ : Hy ℝ) : Prop where
  laws : Ev (Laws s)
  radius : Ev (0 < ρ)
  tiny : ρ ≺₀ 1
  returns (x : Hy X) (hx : x ≺₀g[s.p] 1) :
    Returns s.p s.q (L x) ∧ Returns s.u s.v (L x)
  step (z : Hy (X × Y)) (hz : AtRadius s ρ z) :
    Ev (s.domain (F z)) ∧
    (F z).1 - (L z.1 z.2).1 ≺₀g[s.p] ρ ∧
    (F z).2 - (L z.1 z.2).2 ≺₀g[s.q] ρ
  difference (z w : Hy (X × Y)) (hz : AtRadius s ρ z) (hw : AtRadius s ρ w)
      (t : Hy ℝ) (hx : z.1 - w.1 ≲g[s.u] t) (hy : z.2 - w.2 ≲g[s.v] t) :
    (F z).1 - (F w).1 - (L z.1 (z.2 - w.2)).1 ≺₀g[s.u] t ∧
    (F z).2 - (F w).2 - (L z.1 (z.2 - w.2)).2 ≺₀g[s.v] t

variable {s : Hy (Scale X Y)} {F : Hy (X × Y → X × Y)}
  {L : Hy (X → Y → X × Y)} {ρ : Hy ℝ}

omit [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
  [Dilate X] [Dilate Y] [TopologicalSpace X] [TopologicalSpace Y] in
theorem AtRadius.of_box {M : ℝ} {z : Hy (X × Y)}
    (h : Ev (Box s M ρ z)) : AtRadius s ρ z :=
  ⟨h.mono fun h => h.1,
   ⟨M * ρ, h.mono fun h => h.2.1, Budget.bound_base.mpr <| .const_mul M (.refl _)⟩,
   .of_ball (h.mono fun h => h.2.2)⟩

omit [Dilate X] [Dilate Y] [TopologicalSpace X] [TopologicalSpace Y] in
/-- Uniformize the X-reaction bound on a rectangle larger than ours (we
take √ρ). Then some real M works: as long as x stays within O(ρ), `L x`
even perturbed by any lower-order terms maps a ball (in Y) of radius r
into the half-sized rectangle (Y-radius r/2, X-radius Mr/2). -/
theorem uniform {p P : Hy (Gauge X)} {q : Hy (Gauge Y)}
    (hp : EvValid p) (hP : EvValid P) (hq : EvValid q)
    (hpos : Ev (0 < ρ)) (htiny : ρ ≺₀ 1)
    (h : ∀ x : Hy X, x ≺₀g[P] 1 → Returns p q (L x)) :
    ∃ K : ℝ, ∀ (M : ℝ), K ≤ M →
      ∀ (x : Hy X), x ≲g[P] ρ →
      ∀ (y : Hy Y) (r : Hy ℝ), Ev (q y r) →
      ∀ (z : Hy (X × Y)), z.1 - (L x y).1 ≺₀g[p] r → z.2 - (L x y).2 ≺₀g[q] r →
        Ev (p z.1 (M * (1/2 * r)) ∧ q z.2 (1/2 * r)) := by
  have ht : √ρ ≺₀ 1 := by ugrow [hpos, htiny]
  obtain ⟨C, hC, _, hc⟩ := hp.uniform (R := Budget.base.Bound)
    (fun i : X × Y × ℝ => P i.1 √ρ ∧ q i.2.1 i.2.2)
    (fun i => (L i.1 i.2.1).1) (fun i => i.2.2) (fun i hi =>
      (h i.1 ⟨_, (ev_and.mp hi).1, Budget.little_base.mpr ht⟩ _ _ (ev_and.mp hi).2).1)
  obtain ⟨D, hD⟩ := bound_one_iff.mp (Budget.bound_base.mp hC)
  refine ⟨2*D+1, fun M hM x hx y r hy z hx' hy' => ?_⟩
  have hx₁ : x ≺₀g[P] 1 := hx.trans_rel (Budget.little_base.mpr htiny)
  have hx₂ : x ≺₀g[P] √ρ := hx.trans_rel (by ugrow [hpos, htiny])
  have hx₃ : Ev (P x √ρ) := by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hP.little_iff.mp hx₂ 1 zero_lt_one
  have h1 := (h x hx₁ y r hy).2
  have h2 := hp.little_iff.mp hx' (1/2) (by norm_num)
  have h3 := hq.little_iff.mp hy' (1/4) (by norm_num)
  filter_upwards [hp.ev, hq.ev, hx₃, hc, hD, hy, h1, h2, h3] with i vp vq hx₃ hc hD hy h1 h2 h3
  have hr := vq.nonneg hy
  have h4 : p (L x y).1 (C * |r|) := hc (x, y, r) ⟨hx₃, hy⟩
  rw [abs_of_nonneg hr] at h2 h3 h4
  constructor
  · have he : 1/2 + C ≤ M * (1/2) := by linarith [le_abs_self C]
    have := vp.add h2 h4
    rw [sub_add_cancel, ← add_mul] at this
    rw [← mul_assoc]
    exact vp.mono this (mul_le_mul_of_nonneg_right he hr)
  · convert vq.add h3 h1 using 1 <;> [abel; ring]

variable [T2Space X] [T2Space Y]

/-- Existence of a fixed point as controlled limit of iterates from zero. -/
theorem Estimates.solve (h : Estimates s F L ρ) :
    ∃ M : ℝ, Ev (Solved s F M ρ) := by
  have vp : EvValid s.p := h.laws.mono fun h => h.left.src
  have vq : EvValid s.q := h.laws.mono fun h => h.right.src
  have vu : EvValid s.u := h.laws.mono fun h => h.left.tgt
  have vv : EvValid s.v := h.laws.mono fun h => h.right.tgt
  obtain ⟨C, hC⟩ := uniform vp vp vq h.radius h.tiny fun x hx => (h.returns x hx).1
  obtain ⟨D, hD⟩ := uniform vu vp vv h.radius h.tiny fun x hx => (h.returns x hx).2
  let M := max 1 (max C D)
  have hM : 1 ≤ M := le_max_left ..
  specialize hC M ((le_max_left ..).trans (le_max_right ..))
  specialize hD M ((le_max_right ..).trans (le_max_right ..))
  refine ⟨M, ?_⟩
  have stable : Ev (∀ z, Box s M ρ z → Box s M ρ (F z)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => by
      have a := AtRadius.of_box hz
      obtain ⟨h0, h1, h2⟩ := h.step z a
      have b := hC z.1 a.x z.2 ρ (hz.mono fun h => h.2.2) (F z) h1 h2
      filter_upwards [vp.ev, vq.ev, h.radius, h0, b] with i vp vq hp h0 b
      have le : 1/2*ρ ≤ ρ := mul_le_of_le_one_left hp.le (by norm_num)
      exact ⟨h0, vp.mono b.1 (mul_le_mul_of_nonneg_left le (zero_le_one.trans hM)),
        vq.mono b.2 le⟩
  have contract : Ev (∀ z w r, Box s M ρ z → Box s M ρ w → WeakBound s M (z-w) r →
      WeakBound s M (F z - F w) (1/2 * r)) :=
    ev_forall.mpr fun z => ev_forall.mpr fun w => ev_forall.mpr fun r =>
    ev_imp.mpr fun hz => ev_imp.mpr fun hw => ev_imp.mpr fun d => by
      have a := AtRadius.of_box hz
      have hx : z.1 - w.1 ≲g[s.u] r :=
        ⟨M*r, d.mono fun h => h.1, Budget.bound_base.mpr <| .const_mul M (.refl _)⟩
      have hy : Ev (s.v (z.2 - w.2) r) := d.mono fun h => h.2
      have b := h.difference z w a (AtRadius.of_box hw) r hx (.of_ball hy)
      exact hD z.1 a.x _ _ hy (F z - F w) b.1 b.2
  exact filter_all _i => iterate ¡h.laws hM (¡h.radius).le ¡stable ¡contract

end Criterion

end Cycle
end

/-! ## The iteration -/

open Cyl Render Ultra Engine Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

namespace Pump

variable {p : Pump} {a s k : ℕ}
variable {E : Type*}

public theorem here_iff [Zero E] {f : V 4 → E} :
    p.Here f ↔ ∀ x ∉ p.zone, f x = 0 :=
  Function.support_subset_iff'

public theorem Here.zero [Zero E] : p.Here (0 : V 4 → E) :=
  here_iff.mpr fun _ _ => rfl

theorem Here.sub [AddGroup E] {f g : V 4 → E}
    (hf : p.Here f) (hg : p.Here g) : p.Here (f-g) :=
  here_iff.mpr fun x hx => by simp [here_iff.mp hf x hx, here_iff.mp hg x hx]

theorem here_closed [Zero E] [TopologicalSpace E] [T1Space E] :
    IsClosed {f : V 4 → E | p.Here f} := by
  simp only [here_iff, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_apply x)

@[expose] public def empty : Pump := ⟨∅, 0, 0⟩

public theorem empty_law : empty.Law k where
  closed := isClosed_empty
  away _ := .of_forall fun _ => id
  solve := by
    refine ⟨0, fun _ _ f r hf _ => ?_⟩
    obtain rfl : f = 0 := funext fun x => here_iff.mp hf x (notMem_empty x)
    rw [map_zero, zero_mul]
    exact ⟨.zero, hLoc_valid.zero, (divert_linear _).zero⟩

theorem Law.mix {δ r : Hy ℝ} {f : Hy VField}
    (h : p.Law k) (ha : a ∈ Icc 5 k) (hs : s ∈ Icc 5 k)
    (hw : Ev (p.Here f)) (hf : f ≺₀g[hMix δ a s] r) :
    Ev (p.Here (p.B f)) ∧ p.B f ≺₀g[hMix δ a s] r ∧
      Ev (divert p.A (p.B f) = f) := by
  obtain ⟨C, hC⟩ := h.solve
  obtain ⟨r', hf, hf'⟩ := hf
  refine ⟨filter_all _ => (hC a ha _ _ ¡hw (¡hf).1).1, ⟨C*r', ?_, ?_⟩,
    filter_all _ => (hC a ha _ _ ¡hw (¡hf).1).2.2⟩
  · filter_upwards [hw, hf] with _ hw hf
    refine ⟨(hC a ha _ _ hw hf.1).2.1, ?_⟩
    have : p.Here (δ • f) := here_iff.mpr fun x hx => by simp [here_iff.mp hw x hx]
    change hLoc ↑s (δ • p.B f) _
    exact map_smul p.B δ f ▸ (hC s hs _ _ this hf.2).2.1
  · simpa only [one_mul] using GRel.mul_right (Budget.bound_base.mpr (.const C)) hf'

end Pump

attribute [local irreducible] GBound

/-! ### The step -/

abbrev Load := Force × Tensor
abbrev State := Ctrl × Load

namespace Draft

variable (D : Draft) (p : Pump) (Q : Meter)

/-- Physical metric correction (also used to update the principal part). -/
def j (x : Ctrl) : Tensor := D.P.Ω.val • x.1.1

/-- Annulus source and next annulus adjustment. -/
def src (z : State) : VField :=
  -D.q + feedback D.P.g D.d D.S z.2.2 (D.j z.1)

def T (z : State) : Tensor :=
  p.B (D.src z)

/-- Weighted nonlinear error beyond the updated linearization. -/
def remd (x : Ctrl) : Tensor :=
  D.P.Ω.val⁻¹ • leftover D.P.g (D.j x)

def extra (z : State) : Load :=
  ((-D.R - D.remd z.1 + D.T p z, 0), D.T p z)

/-- Leading return of the iteration at frozen coefficient offset. -/
def ret (x : Ctrl) (y : Load) : State :=
  (Q (D.j x) y.1, Q.err D.P (D.j x) y.1, 0)

/-- State coordinates:

* Control `x`, notably metric correction and gauge command.
* Load: force `f` and extra stress `J`.

Coordinates are after dividing by weight; no difference for `J`, which
lives where the weight is one. At the fixed point,

* x = Q f,  f = f − M(Q f) + (−R − remd + T, 0),  J = T,
* so M x = (−R − remd + J, 0),

with M the system operator and principal offset `j x` in M, Q.
This gives the desired equation, up to a gauge term.
The stress adjustment J is such that
S + J is conserved for the new metric (via `feedback`).
-/
def step (z : State) : State :=
  ((D.ret Q z.1 z.2).1, (D.ret Q z.1 z.2).2 + D.extra p z)

theorem step_T (z : State) : (D.step p Q z).2.2 = D.T p z :=
  zero_add _

theorem j_zero : D.j 0 = 0 := smul_zero _

theorem j_sub (x y : Ctrl) : D.j (x-y) = D.j x - D.j y :=
  smul_sub _ _ _

theorem src_zero : D.src 0 = -D.q := by
  change -D.q + feedback _ _ _ 0 (D.j 0) = _
  rw [j_zero, feedback_rest, add_zero]

theorem remd_zero : D.remd 0 = 0 := by simp [remd, j_zero]

theorem src_here {D : Draft} {p : Pump} {z : State}
    (hc : IsClosed p.zone) (hS : p.Here D.S) (hz : p.Here z.2.2) :
    p.Here (D.src z) := by
  refine Pump.here_iff.mpr fun t ht => ?_
  have hd : D.q t = 0 := by
    have hs : D.S =ᶠ[𝓝 t] 0 := (hc.isOpen_compl.eventually_mem ht).mono
      fun x hx => Pump.here_iff.mp hS x hx
    rw [q, divert_congr (.refl ..) hs, (divert_linear _).zero, Pi.zero_apply]
  simp [src, hd, feedback,
    mismatch_zero_at _ _ _ t (Pump.here_iff.mp hS t ht),
    mismatch_zero_at _ _ _ t (Pump.here_iff.mp hz t ht)]

end Draft

/-! ### Gauges

Use engine control and force gauges plus a plain Sobolev gauge for stress
(forces only have the first component active). `scale` records strong
and weak pairs of gauges for the Cycle iteration. First, helper lemmas
to take apart bounds and build estimates, and `scale_laws` for completeness
and closedness.
-/

open Render.High

local notation "c" => vacMode 2
local notation "l" => (baseLevel : ℝ)

abbrev xG (k : ℕ) (δ a s : ℝ) := ctrlMix c (30+k) δ a s
def yG (δ a s : ℝ) : Gauge Load := (forceMix c δ a s).prod (hMix δ a s)

def scale (p : Pump) (k : ℕ) (δ a s : ℝ) : Cycle.Scale Ctrl Load :=
  ⟨xG k δ a s, yG δ a s, xG k δ l l, yG δ l l, fun z => p.Here z.2.2⟩

variable {δ ρ r : Hy ℝ} {k : ℕ} {p : Pump}
variable {R : Hy ℝ → Hy ℝ → Prop} {x : Hy Ctrl} {y : Hy Load}

theorem l₄ : 4 ≤ l := by norm_num [baseLevel_eq]
theorem l₅ : 5 ≤ l := by norm_num [baseLevel_eq]
theorem l₂₀ : 20 ≤ l := by norm_num [baseLevel_eq]

section Gauges

variable {a s : ℝ}

theorem xG_bound (hx : GBound R (xG k δ a s) x r) :
    GBound R (hMix δ (a+1) (s+1)) x.1.1 r :=
  hx.map (.of_forall fun _ h => ⟨h.1.1.1, h.2.1.1⟩)

theorem cmd_bound (hx : GBound R (xG k δ a s) x r) :
    GBound R (hMix δ (a+1) (s+1)) x.2.2 r :=
  hx.map (.of_forall fun _ h => ⟨h.1.2.2, h.2.2.2⟩)

theorem yG_force (hy : GBound R (yG δ a s) y r) :
    GBound R (forceMix c δ a s) y.1 r :=
  hy.map (.of_forall fun _ h => h.1)

theorem yG_stress (hy : GBound R (yG δ a s) y r) :
    GBound R (hMix δ a s) y.2 r :=
  hy.map (.of_forall fun _ h => h.2)

theorem force_single {u : Hy Tensor} (hu : GBound R (hMix δ a s) u r) :
    GBound R (forceMix c δ a s) (u, 0) r := by
  refine hu.map (.of_forall fun r' h => ?_)
  have hr := hLoc_valid.nonneg h.1
  refine ⟨⟨h.1, (capG_valid hLoc_valid).zero_of_nonneg hr⟩, ⟨h.2, ?_⟩⟩
  change capG _ _ (δ • (0 : VField)) _
  rw [smul_zero]
  exact (capG_valid hLoc_valid).zero_of_nonneg hr

theorem vx : EvValid (xG k δ a s) :=
  Ev.of_forall <| mixG_valid ctrlH_valid ctrlH_valid

theorem vf : EvValid (forceMix c δ a s) :=
  Ev.of_forall <| mixG_valid forceH_valid forceH_valid

theorem vy : EvValid (yG δ a s) :=
  Ev.of_forall <| (mixG_valid forceH_valid forceH_valid).prod (mixG_valid hLoc_valid hLoc_valid)

theorem yG_of [GRel R Budget.base] {f : Hy Force} {u : Hy Tensor}
    (hf : GBound R (forceMix c δ a s) f r) (hu : GBound R (hMix δ a s) u r) :
    GBound R (yG δ a s) (f, u) r :=
  (vf.prod_iff (hMix_ev ..)).mpr ⟨hf, hu⟩

open Render.SpaceHAPI

variable [SpaceHAPI]

theorem xGate (δ : ℝ) (ha : l ≤ a) (hs : l ≤ s) :
    Gate (xG k δ a s) (xG k δ l l) :=
  (ctrlH_gate l₄ ha).mixG (ctrlH_gate l₄ hs) _

theorem yGate (δ : ℝ) (ha : l ≤ a) (hs : l ≤ s) :
    Gate (yG δ a s) (yG δ l l) :=
  ((forceH_gate l₅ ha).mixG (forceH_gate l₅ hs) _).prod
    ((hLoc_gate l₄ ha).mixG (hLoc_gate l₄ hs) _)

theorem scale_laws (δ : ℝ) (ha : l ≤ a) (hs : l ≤ s) :
    Cycle.Laws (scale p k δ a s) where
  left := xGate _ ha hs
  right := yGate _ ha hs
  weakX := (ctrlH_solid l₄).mixG (ctrlH_solid l₄) _
  weakY := ((forceH_solid l₅).mixG (forceH_solid l₅) _).prod
    ((hLoc_solid l₄).mixG (hLoc_solid l₄) _)
  zero := Pump.Here.zero
  closed := Pump.here_closed.preimage continuous_snd.snd

end Gauges

/-! ### Estimates at one deck -/

/-- One deck of estimates. Controls are at low level `a` and high
level `s`, with discount `δ`. The same meter is to work for multiple
decks. For convenience only natural-number levels (even at low end). -/
structure Deck (p : Pump) (k : ℕ) (D : Hy Draft) (Q : Hy Meter)
    (ρ δ : Hy ℝ) (a s : ℕ) : Prop where
  pump : p.Law k
  stock : ∃ (n : ℕ) (i : Hy ℤ), Stock c n k i D.P
  meter : ∃ S : Finset ℝ, l ∈ S ∧ (a : ℝ) ∈ S ∧ (s : ℝ) ∈ S ∧ MeterLaw c k D.P S (1/4) Q
  pair : Pair k D.P δ a s
  light : Light D.P.Ω
  safe : Safe D.P.g
  pos : Ev (0 < ρ)
  tiny : ρ ≺₀ 1
  g : D.P.g ≲g[hMix δ (a+2) (s+2)] 1
  b : D.P.b ≲g[hMix δ (a+1) (s+1)] 1
  d : D.d ≺₀g[hMix δ (a+1) (s+1)] 1
  stress : D.S ≺₀g[hMix δ a s] 1
  zone : Ev (p.Here D.S)
  defect : D.R ≺₀g[hMix δ a s] ρ
  div : D.q ≺₀g[hMix δ a s] ρ

variable {D : Hy Draft} {Q : Hy Meter} {a s : ℕ} {z w : Hy State}

structure Small (p : Pump) (k : ℕ) (δ : Hy ℝ) (a s : ℕ) (z : Hy State) : Prop where
  here : Ev (p.Here z.2.2)
  ctrl : z.1 ≺₀g[xG k δ a s] 1
  load : z.2 ≺₀g[yG δ a s] 1

theorem Small.zero : Small p k δ a s 0 :=
  ⟨.of_forall (fun [_] => Pump.Here.zero), vx.zero, vy.zero⟩

theorem body_drop {m : ℕ} (h : m ≤ k) : Drop (bodyC k) (bodyC m) :=
  (cdGauge_drop h).prod ((cdGauge_drop h).prod (cdGauge_drop h))

namespace Deck

variable (h : Deck p k D Q ρ δ a s)
include h

theorem ha : l ≤ a := h.pair.low.1

theorem hs : l ≤ s := h.ha.trans h.pair.high.1

theorem mix : Mixing δ a s :=
  ⟨l₄.trans h.ha, h.pair.high.1, h.pair.tiny.bound⟩

theorem a_range : a ∈ Icc 5 k :=
  ⟨by exact_mod_cast l₅.trans h.ha, by exact_mod_cast h.pair.high.1.trans h.pair.high.2⟩

theorem s_range : s ∈ Icc 5 k :=
  ⟨by exact_mod_cast l₅.trans h.hs, by exact_mod_cast h.pair.high.2⟩

theorem weak : Deck p k D Q ρ δ baseLevel baseLevel := by
  refine { h with
    meter := ?_, pair := ?_, g := ?_, b := ?_, d := ?_,
    stress := h.stress.mix_of_le h.ha h.hs, defect := h.defect.mix_of_le h.ha h.hs,
    div := h.div.mix_of_le h.ha h.hs }
  · obtain ⟨S, hl, _, _, hm⟩ := h.meter
    exact ⟨S, hl, hl, hl, hm⟩
  · exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, h.hs.trans h.pair.high.2⟩,
      h.pair.pos, h.pair.tiny,
      (body_drop (Nat.add_le_add_left (Nat.ceil_mono h.hs) _)).gbound h.pair.top⟩
  · exact h.g.mix_of_le (by linarith [h.ha]) (by linarith [h.hs])
  · exact h.b.mix_of_le (by linarith [h.ha]) (by linarith [h.hs])
  · exact h.d.mix_of_le (by linarith [h.ha]) (by linarith [h.hs])

theorem x_weak [SpaceHAPI] (hx : GBound R (xG k δ a s) x r) :
    GBound R (xG k δ l l) x r :=
  hx.map (.of_forall fun _ => (xGate _ h.ha h.hs).ball)

theorem small (hz : Cycle.AtRadius (scale p k δ a s) ρ z) : Small p k δ a s z :=
  ⟨hz.domain, hz.x.trans_rel (Budget.little_base.mpr h.tiny),
    hz.y.trans_rel (Budget.little_base.mpr h.tiny)⟩

theorem weak_small [SpaceHAPI] (hz : Small p k δ a s z) :
    Small p k δ baseLevel baseLevel z :=
  ⟨hz.here, h.x_weak hz.ctrl, hz.load.map (.of_forall fun _ => (yGate _ h.ha h.hs).ball)⟩

omit h in
theorem j_weighted (hx : GBound R (xG k δ a s) x r) :
    GBound R (hMix δ (a+1) (s+1)) (D.P.Ω.val⁻¹ • D.j x) r :=
  by simpa only [Draft.j, Weight.inv_val_smul] using xG_bound hx

theorem src_here (hz : Small p k δ a s z) :
    Ev (p.Here (D.src z)) := by
  filter_upwards [h.zone, hz.here] with _ hS hz'
  exact Draft.src_here h.pump.closed hS hz'

variable [DilationAPI] [Micro.TorBoxAPI]

theorem principal [GRel R Budget.base] (hx : GBound R (xG k δ a s) x r) :
    GBound R (hMix δ (a+1) (s+1)) (D.j x) r :=
  h.light.put_mix (mix_one h.mix) (xG_bound hx)

theorem principal_low [GRel R Budget.base] (hx : GBound R (xG k δ a s) x r) :
    GBound R (metricH l) (D.j x) r :=
  (h.principal hx).mix_low.loc_of_le (by linarith [h.ha])

/-! #### Leading response -/

theorem core_bound {f : Hy Force}
    (hx : x ≺₀g[xG k δ a s] 1) (hf : f ≲g[forceMix c δ a s] r) :
    Q (D.j x) f ≲g[xG k δ a s] r := by
  obtain ⟨_, _, _, _, m⟩ := h.meter
  obtain ⟨hl, hu⟩ := (gbound_mixG forceH_valid.evValid forceH_valid.evValid).mp hf
  have hj := h.principal_low hx
  apply (gbound_mixG ctrlH_valid.evValid ctrlH_valid.evValid).mpr
  exact ⟨m.bound hj _ (l₂₀.trans h.ha) hl,
    (m.bound hj _ (l₂₀.trans h.hs) hu).congr (.of_forall (map_smul _ _ _))⟩

theorem returns (hx : x ≺₀g[xG k δ a s] 1) :
    Cycle.Returns (xG k δ a s) (yG δ a s) (D.ret Q x) := by
  intro y t hy
  have hf := yG_force (GBound.of_ball (b := Budget.base) hy)
  refine ⟨h.core_bound hx hf, ?_⟩
  obtain ⟨_, _, ha, hs, m⟩ := h.meter
  filter_upwards [hy, m.contract h.pair ha hs (h.principal hx)] with _ hy hk
  have v : (hMix δ a s : Gauge Tensor).Valid := mixG_valid hLoc_valid hLoc_valid
  exact ⟨hk hy.1, v.zero_of_nonneg (mul_nonneg (by norm_num) (v.nonneg hy.2))⟩

/-! #### All other terms are small-Lipschitz -/

section Nonlinear

variable [Micro.MoserAPI]

theorem src_lip
    (hz : Small p k δ a s z) (hw : Small p k δ a s w)
    (hx : z.1 - w.1 ≲g[xG k δ a s] r) (hy : z.2 - w.2 ≲g[yG δ a s] r) :
    D.src z - D.src w ≺₀g[hMix δ a s] r := by
  simp only [Draft.src, add_sub_add_left_eq_sub]
  refine feedback_lip h.mix
    (h.g.mix_of_le (by linarith) (by linarith)) h.safe h.d h.stress
    (yG_stress hz.load) (h.principal hz.ctrl) (h.principal hw.ctrl) (yG_stress hy) ?_
  simpa only [Draft.j_sub] using h.principal hx

theorem remd_lip
    (hz : Small p k δ a s z) (hw : Small p k δ a s w)
    (hx : z.1 - w.1 ≲g[xG k δ a s] r) :
    D.remd z.1 - D.remd w.1 ≺₀g[hMix δ a s] r := by
  refine h.light.leftover_lip h.mix h.g h.safe
    (h.principal hz.ctrl) (h.principal hw.ctrl) ?_
  simpa only [Draft.j_sub] using (j_weighted (D := D) hx)

theorem extra_lip
    (hz : Small p k δ a s z) (hw : Small p k δ a s w)
    (hx : z.1 - w.1 ≲g[xG k δ a s] r) (hy : z.2 - w.2 ≲g[yG δ a s] r) :
    D.extra p z - D.extra p w ≺₀g[yG δ a s] r := by
  have hT : D.T p z - D.T p w ≺₀g[hMix δ a s] r := by
    have hd : Ev (p.Here (D.src z - D.src w)) := by
      filter_upwards [h.src_here hz, h.src_here hw] with _ hz' hw'
      exact hz'.sub hw'
    exact (h.pump.mix h.a_range h.s_range hd (h.src_lip hz hw hx hy)).2.1.congr
      (.of_forall (map_sub _ _ _))
  refine (yG_of (force_single ((hMix_ev ..).sub hT (h.remd_lip hz hw hx))) hT).congr ?_
  refine Ev.of_forall (Prod.ext (Prod.ext ?_ (sub_self _).symm) rfl)
  simp only [Prod.fst_sub, Draft.extra]
  abel

theorem step (hz : Cycle.AtRadius (scale p k δ a s) ρ z) :
    Ev (p.Here (D.step p Q z).2.2) ∧
    D.extra p z ≺₀g[yG δ a s] ρ ∧
    Ev (divert p.A (D.T p z) = D.src z) := by
  have hx : z.1 - 0 ≲g[xG k δ a s] ρ := by simpa using! hz.x
  have hy : z.2 - 0 ≲g[yG δ a s] ρ := by simpa using! hz.y
  have hr : D.remd z.1 ≺₀g[hMix δ a s] ρ := by
    simpa [Draft.remd_zero] using h.remd_lip (h.small hz) .zero hx
  have hs : D.src z ≺₀g[hMix δ a s] ρ := by
    refine ((hMix_ev ..).sub (h.src_lip (h.small hz) .zero hx hy) h.div).congr ?_
    exact .of_forall fun [_] => by simp [Draft.src_zero]
  obtain ⟨hT, hb, he⟩ := h.pump.mix h.a_range h.s_range (h.src_here (h.small hz)) hs
  simp only [Draft.step_T]
  exact ⟨hT, yG_of (force_single ((hMix_ev ..).add
    ((hMix_ev ..).sub ((hMix_ev ..).neg h.defect) hr) hb)) hb, he⟩

end Nonlinear

end Deck

/-! #### Comparison of the returns on the weak deck

In contracting the difference, the return for the difference of loads
is taken at a fixed principal part. Thus we need to estimate the return's
dependence on principal part at an undifferenced load (which has
strong-deck regularity). One derivative here pays to estimate the
composition of solve operator followed by system operator; another
pays to difference the solve operator itself.
-/

namespace Deck

theorem promote {t : ℝ}
    (hd : δ ≲ 1)
    (hx : x ≲g[ctrlH c (30+k) t] r) :
    x ≲g[xG k δ t t] r := by
  refine (gbound_mixG ctrlH_valid.evValid ctrlH_valid.evValid).mpr ⟨hx, ?_⟩
  simpa only [one_mul] using ctrlH_valid.evValid.smul (Budget.bound_base.mpr hd) hx

theorem upper (ha : l + 2 ≤ a) (hy : y ≲g[yG δ a s] ρ) :
    y.1 ≲g[forceH c (l+1+1)] ρ :=
  hy.map (.of_forall fun _ h => forceH_mono (by linarith) h.1.1)

variable [SpaceHAPI] [MeterAPI]

theorem compare (h : Deck p k D Q ρ δ baseLevel baseLevel)
    {j j' : Hy Tensor} (hj : j ≺₀g[hMix δ (l+1) (l+1)] 1)
    (hj' : j' ≺₀g[hMix δ (l+1) (l+1)] 1)
    (hd : j - j' ≲g[hMix δ (l+1) (l+1)] r)
    {f g : Hy Force} (hf : f ≲g[forceH c (l+1+1)] ρ) (hg : g ≲g[forceH c (l+1+1)] ρ) :
    Q j f - Q j' g - Q j (f-g) ≺₀g[xG k δ l l] r ∧
    Q.err D.P j f - Q.err D.P j' g - Q.err D.P j (f-g) ≺₀g[forceMix c δ l l] r := by
  obtain ⟨_, _, stock⟩ := h.stock
  obtain ⟨_, _, _, _, m⟩ := h.meter
  have hs : 20 ≤ l+1 := by linarith [l₂₀]
  have ht : l ≤ l+1 := by linarith
  have hq := m.lip hj.mix_low hj'.mix_low hd.mix_low (30+k) hs hg
  have htiny : r * ρ ≺₀[Budget.base] r := by
    simpa only [mul_one] using GRel.mul_right (x := r) (.refl _) (Budget.little_base.mpr h.tiny)
  constructor
  · have h1 := promote h.pair.tiny.bound ((ctrlH_drop ht).gbound hq)
    exact (h1.trans_rel htiny).congr (.of_forall (by intro; rw [map_sub]; abel))
  have down : l+1 ≤ l+1+1 := by linarith
  have q1 := m.bound hj.mix_low (30+k) hs ((forceH_drop down).gbound hf)
  have q2 := m.bound hj.mix_low (30+k) hs ((forceH_drop down).gbound hg)
  have q3 := m.bound hj'.mix_low (30+k) hs ((forceH_drop down).gbound hg)
  have dp : Drop (ctrlH c (30+k) (l+1)) (ctrlC c 8) :=
    drop_ctrlH_C (by norm_num [baseLevel_eq]) (by omega)
  have e1 := MeterAPI.op_bound stock h.pair hj (promote h.pair.tiny.bound hq)
  have e2 := MeterAPI.op_lip stock h.pair hj hj' hd (promote h.pair.tiny.bound q3)
  refine ((vf.neg (vf.add e1 e2)).trans_rel htiny).congr ?_
  filter_upwards [MeterAPI.op_linear stock, (dp.gbound q1).mem, (dp.gbound q2).mem,
    (dp.gbound q3).mem] with _ lin q1 q2 q3
  unfold Engine.Meter.err
  rw [map_sub, (lin _).sub q2 q3, (lin _).sub q1 q2]
  abel

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]

theorem estimates (h : Deck p k D Q ρ δ a s) (ha : l+2 ≤ a) :
    Cycle.Estimates (scale p k δ a s) (D.step p Q) (D.ret Q) ρ where
  laws := .of_forall (scale_laws _ h.ha h.hs)
  radius := h.pos
  tiny := h.tiny
  returns _ hx := ⟨h.returns hx, h.weak.returns (h.x_weak hx)⟩
  step z hz := by
    refine ⟨(h.step hz).1, ?_, ?_⟩
    · simp only [Draft.step, sub_self]
      exact vx.zero
    · simp only [Draft.step, add_sub_cancel_left]
      exact (h.step hz).2.1
  difference z w hz hw t hx hy := by
    have hz₀ := h.weak_small (h.small hz)
    have hw₀ := h.weak_small (h.small hw)
    have hj := h.weak.principal hx
    simp only [Draft.j_sub] at hj
    obtain ⟨h1, h2⟩ := h.weak.compare (h.weak.principal hz₀.ctrl) (h.weak.principal hw₀.ctrl)
      hj (upper ha hz.y) (upper ha hw.y)
    have h3 :
        (D.ret Q z.1 z.2).2 - (D.ret Q w.1 w.2).2 - (D.ret Q z.1 (z.2-w.2)).2 ≺₀g[yG δ l l] t := by
      apply yG_of h2
      simp only [Draft.ret, Prod.snd_sub, sub_self]
      exact (hMix_ev ..).zero
    refine ⟨h1, (vy.add h3 (h.weak.extra_lip hz₀ hw₀ hx hy)).congr (.of_forall ?_)⟩
    intro
    simp only [Draft.step]
    abel

end Deck

/-! ### Decay of the correction

However far out a particular iterate has support, it eventually vanishes
towards the chosen end (local operators and meter preserve this). The limit
doesn’t have to, but it does decay there since convergence in the weak
rectangle implies convergence of metric corrections in sup norm.
-/

section Tails

namespace End

theorem low_rad {b : ℝ} (hb : 0 < b) : ∀ᶠ t in low.tail, rad t ≤ b := by
  filter_upwards [low.tail_ne, low.deep (-Real.log b)] with t ht ht'
  have := Real.exp_le_exp.mpr (neg_le_neg_iff.mp ht')
  simpa [exp_ell ht, Real.exp_log hb] using this

theorem high_rad (b : ℝ) : ∀ᶠ t in high.tail, b ≤ rad t := by
  filter_upwards [high.tail_ne, high.deep b] with t ht ht'
  rw [← exp_ell ht]
  change b ≤ ell t at ht'
  linarith [Real.add_one_le_exp (ell t)]

variable {E : Type*} [Zero E] {f : V 4 → E}

theorem low_iff :
    Hush f ↔ f 0 = 0 ∧ f =ᶠ[low.tail] 0 := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨h 0 (by simpa using hb.le), (low_rad hb).mono h⟩
  · rintro ⟨h0, h⟩
    obtain ⟨b, hb⟩ := low.beyond h
    refine ⟨Real.exp (-b), Real.exp_pos _, fun t ht => ?_⟩
    by_cases hz : t = 0
    · exact hz ▸ h0
    rw [← exp_ell hz, Real.exp_le_exp] at ht
    exact hb (show b ≤ -ell t by linarith)

theorem high_iff :
    Silent f ↔ f =ᶠ[high.tail] 0 := by
  constructor
  · rintro ⟨b, h⟩
    exact (high_rad b).mono h
  · intro h
    obtain ⟨b, hb⟩ := high.beyond h
    refine ⟨Real.exp b, fun t ht => ?_⟩
    have hz : t ≠ 0 := by rintro rfl; simp at ht; linarith [Real.exp_pos b]
    rw [← exp_ell hz, Real.exp_le_exp] at ht
    exact hb ht

end End

variable {e : End}

theorem M_tail {P : Pattern} (hp : ∀ u, P.gas u = 0)
    (j : Tensor) {x : Ctrl} (hx : x.1.1 =ᶠ[e.tail] 0) (hu : x.2.2 =ᶠ[e.tail] 0) :
    (P.M j x).1 =ᶠ[e.tail] 0 := by
  have hj : P.Ω.val • x.1.1 =ᶠ[e.tail] 0 := by
    filter_upwards [hx] with t ht
    simp [ht]
  have hz : gaugeC P.b (P.Ω.val • x.1.1) - P.Ω.val • x.2.2 =ᶠ[e.tail] 0 := by
    filter_upwards [e.locally hj, hu] with t h t'
    simp [gaugeC_congr (.refl ..) h, t', (gaugeC_linear _).zero]
  filter_upwards [e.locally hj, e.locally hz] with t hj hz
  simp [Pattern.M, Pattern.L, hp, gravLin_congr (.refl ..) hj, gravPrin_congr (.refl ..) hj,
    gaugeZ_congr (.refl ..) hz, (gravLin_linear _).zero,
    (gravPrin_linear _).zero, (gaugeZ_linear _).zero]

theorem remd_tail (D : Draft) {x : Ctrl} (hx : x.1.1 =ᶠ[e.tail] 0) :
    D.remd x =ᶠ[e.tail] 0 := by
  have hj : D.j x =ᶠ[e.tail] 0 := by
    filter_upwards [hx] with t ht
    simp [Draft.j, ht]
  filter_upwards [e.locally hj, e.tail_ne] with t hj ht
  simp [Draft.remd, leftover, puncture_eq _ ht, rj1_congr hj, rj1_linear.zero, Gravity.error_zero]

structure Blank (e : End) (z : State) : Prop where
  ctrl : z.1.1.1 =ᶠ[e.tail] 0
  stress : z.2.1.1 =ᶠ[e.tail] 0
  no_div : z.2.1.2 = 0

theorem blank_step {D : Draft} {Q : Meter} {z : State}
    (hp : ∀ u, D.P.gas u = 0) (hr : D.R =ᶠ[e.tail] 0)
    (hlo : ∀ j f, HushForce f → HushCtrl (Q j f))
    (hhi : ∀ j f, SilentForce f → SilentCtrl (Q j f))
    (hz : Blank e z) (h0 : z.2.1.1 0 = 0)
    (ht : D.T p z =ᶠ[e.tail] 0) :
    Blank e (D.step p Q z) := by
  let x := Q (D.j z.1) z.2.1
  obtain ⟨hx, hu⟩ : x.1.1 =ᶠ[e.tail] 0 ∧ x.2.2 =ᶠ[e.tail] 0 := by
    cases e with
    | low =>
      have hs : HushCtrl x :=
        hlo _ _ ⟨End.low_iff.mpr ⟨h0, hz.stress⟩, hz.no_div.symm ▸ Hush.zero⟩
      exact ⟨(End.low_iff.mp hs.h).2, (End.low_iff.mp hs.gauge).2⟩
    | high =>
      have hs : SilentCtrl x :=
        hhi _ _ ⟨End.high_iff.mpr hz.stress, hz.no_div.symm ▸ Silent.zero⟩
      exact ⟨End.high_iff.mp hs.h, End.high_iff.mp hs.gauge⟩
  have hm := M_tail hp (D.j z.1) hx hu
  refine ⟨hx, ?_, ?_⟩
  · filter_upwards [hz.stress, hm, hr, remd_tail D hz.ctrl, ht] with t hs hm hr hn ht
    change z.2.1.1 t - (D.P.M (D.j z.1) x).1 t + (-D.R t - D.remd z.1 t + D.T p z t) = _
    simp [hs, hm, hr, hn, ht]
  · change z.2.1.2 - (D.P.M (D.j z.1) x).2 + 0 = _
    simp [hz.no_div, Pattern.M, Pattern.L]

theorem fades_run [SpaceHAPI] {D : Draft} {Q : Meter}
    (hp : ∀ u, D.P.gas u = 0) (hr : D.R =ᶠ[e.tail] 0)
    (hlo : ∀ j f, HushForce f → HushCtrl (Q j f))
    (hhi : ∀ j f, SilentForce f → SilentCtrl (Q j f))
    (hw : p.Law k) {a s δ M ρ : ℝ}
    (h : Cycle.Solved (scale p k δ a s) (D.step p Q) M ρ) :
    Fades e (Cycle.solve (D.step p Q)).1.1.1 := by
  let g := Cycle.run (D.step p Q)
  let f := (Cycle.solve (D.step p Q)).1.1.1
  have b (i : ℕ) : Blank e (g i) := by
    induction i with
    | zero => exact ⟨.refl .., .refl .., rfl⟩
    | succ i hi =>
      have he : g (i+1) = D.step p Q (g i) := Function.iterate_succ_apply' ..
      rw [he]
      apply blank_step hp hr hlo hhi hi
      · exact LocBall.at_zero (h.iter i).2.2.1.1.1
      · rw [← D.step_T p Q, ← he]
        have hn : p.Here (g (i+1)).2.2 := (h.iter (i+1)).1
        exact (hw.away e).mono (Pump.here_iff.mp hn)
  have ht : (cdGauge 0).Tendsto (fun i => (g i).1.1.1) atTop f :=
    (SpaceHAPI.drop_hLoc_cd (s := l+1) (by norm_num [baseLevel_eq])).tendsto fun ε hε =>
      (h.tendsto ε hε).mono fun _ hi => hi.1.1.1.1
  refine fades_iff.mpr fun ε hε => ?_
  obtain ⟨i, hi⟩ := (ht ε hε).exists
  filter_upwards [(b i).ctrl, e.tail_ne] with t hb ht
  simpa [hb] using (norm_le_cnorm 0 _ _).trans (CdBall.bound hi ht)

end Tails

/-! ### Exactness

Derive two exact equations (metric up to gauge, divergence) at the
fixed point. Thus the gauge term is divergence free; by the kernel
test the gauge term vanishes and we have vacuum off the annulus.
-/

namespace Draft

def driver (D : Draft) (x : Ctrl) : VField :=
  gaugeC D.P.b (D.j x) - D.P.Ω.val • x.2.2

theorem fixed_M {D : Draft} {Q : Meter} {z : State}
    (hf : D.step p Q z = z) :
    (D.P.M (D.j z.1) z.1).1 = -D.R - D.remd z.1 + z.2.2 := by
  have hx : Q (D.j z.1) z.2.1 = z.1 := congrArg Prod.fst hf
  have hT : D.T p z = z.2.2 := by rw [← D.step_T p Q, hf]
  have he := congrArg (fun z => z.2.1.1) hf
  simp only [step, ret, extra, Engine.Meter.err, hx, hT, Prod.fst_add, Prod.fst_sub] at he
  exact add_left_cancel ((sub_add_cancel _ _).trans he.symm)

theorem fixed_gravity {D : Draft} {Q : Meter} {z : State} {e : End}
    (ha : Alignment D p e)
    (hf : D.step p Q z = z) (hz : p.Here z.2.2)
    (hg : Good D.P.g)
    (cg : IsCd 2 D.P.g) (cj : IsCd 2 (D.j z.1)) :
    gaugeZ D.P.b (D.driver z.1) = (D.S + z.2.2) - grav (D.P.g + D.j z.1) := by
  have hu : D.P.Ω.val • z.2.2 = z.2.2 := by
    funext t
    by_cases ht : t ∈ p.zone
    · simp [ha.unit t ht]
    · simp [Pump.here_iff.mp hz t ht]
  have he := congrArg (D.P.Ω.val • ·) (fixed_M hf)
  simp only [Pattern.M, Pattern.L, Prod.fst_add, remd, Draft.R, ha.gas, sub_zero] at he
  rw [smul_add, Weight.val_inv_smul, Weight.val_inv_smul, smul_add, hu, smul_sub,
    smul_neg, Weight.val_inv_smul, Weight.val_inv_smul] at he
  rw [grav_split hg cg cj]
  unfold driver j
  unfold j leftover at he
  linear_combination (norm := abel) he

theorem fixed_div {D : Draft} {Q : Meter} {z : State} {e : End}
    (ha : Alignment D p e)
    (hf : D.step p Q z = z) (hz : p.Here z.2.2)
    (cS : IsCd 1 D.S) (cT : IsCd 1 z.2.2)
    (hB : divert p.A (D.T p z) = D.src z) :
    divert (D.P.g + D.j z.1) (D.S + z.2.2) = 0 := by
  have he : divert (D.P.g + D.d) z.2.2 = divert p.A z.2.2 := by
    funext t
    by_cases ht : t ∈ p.zone
    · exact divert_congr (ha.reference t ht) (.refl ..)
    · exact sub_eq_zero.mp (mismatch_zero_at _ _ _ t (Pump.here_iff.mp hz t ht))
  rw [← D.step_T p Q, hf] at hB
  unfold src q feedback mismatch at hB
  rw [he] at hB
  rw [(divert_linear _).add cS cT]
  linear_combination (norm := abel) hB

theorem exact_support [Gravity.API] {D : Draft} {Q : Meter} {z : State} {e : End}
    (ha : Alignment D p e)
    (hf : D.step p Q z = z) (hz : p.Here z.2.2)
    (hg : Good D.P.g) (hg' : Good (D.P.g + D.j z.1))
    (cg : IsCd 3 D.P.g) (cj : IsCd 3 (D.j z.1))
    (cS : IsCd 1 D.S) (cT : IsCd 1 z.2.2)
    (hS : p.Here D.S) (hB : divert p.A (D.T p z) = D.src z)
    (hk : KernelOK D.P (D.j z.1))
    (cu : Cb 3 (D.P.Ω.val⁻¹ • D.driver z.1)) :
    p.Here (grav (D.P.g + D.j z.1)) := by
  have he := fixed_gravity ha hf hz hg (cg.of_le (by decide)) (cj.of_le (by decide))
  have cd : IsCd 1 (grav (D.P.g + D.j z.1)) := grav_isCd hg' (cg.add cj)
  have ht := Weight.val_inv_smul D.P.Ω (D.driver z.1)
  have hu : D.P.Ω.val⁻¹ • D.driver z.1 = 0 := hk _ cu (by
    rw [ht, he, (divert_linear _).sub (cS.add cT) cd,
      fixed_div ha hf hz cS cT hB, Gravity.API.bianchi hg' (cg.add cj), sub_self])
  rw [hu, smul_zero] at ht
  rw [← ht, (gaugeZ_linear _).zero] at he
  rw [← sub_eq_zero.mp he.symm]
  exact Pump.here_iff.mpr fun t ht => by simp [Pump.here_iff.mp hS t ht, Pump.here_iff.mp hz t ht]

end Draft

def correction (D : Draft) (p : Pump) (Q : Meter) : Tensor :=
  (Cycle.solve (D.step p Q)).1.1.1

def Effective (D : Draft) (p : Pump) (e : End) (v : Tensor) : Prop :=
  Fades e v ∧ p.Here (grav (D.P.g + D.P.Ω.val • v))

variable {e : End}

namespace Deck

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI] (h : Deck p k D Q ρ δ a s)
include h

theorem driver (hx : x ≺₀g[xG k δ a s] 1) :
    Ev (Cb 3 (D.P.Ω.val⁻¹ • D.driver x)) := by
  have ha := h.light.driver h.mix h.b (j_weighted hx.bound)
  have hb : x.2.2 ≲g[hMix δ a s] 1 :=
    (cmd_bound hx.bound).mix_of_le (by linarith) (by linarith)
  have hc : D.P.Ω.val⁻¹ • D.driver x ≲g[hMix δ a s] 1 := by
    simpa only [Draft.driver, smul_sub, Weight.inv_val_smul] using (hMix_ev ..).sub ha hb
  exact (hc.mix_low.loc_cd (by push_cast; linarith [l₂₀.trans h.ha])).mem

theorem exact_support [Gravity.API]
    (ha : Ev (D.Alignment p e)) (hk : Test D.P)
    (hz : Cycle.AtRadius (scale p k δ a s) ρ z) (hf : Ev (D.step p Q z = z)) :
    Ev (p.Here (grav (D.P.g + D.j z.1))) := by
  have hl : (100:ℝ) ≤ a := le_trans (by norm_num [baseLevel_eq]) h.ha
  have hz₀ := h.small hz
  have hj := h.principal hz₀.ctrl
  have hg' := (h.safe.add_mix (mix_one h.mix) hj).good
  have cg : Ev (IsCd 3 D.P.g) := by
    exact_mod_cast h.g.mix_low.loc_isCd (k := 3) (by push_cast; linarith)
  have cj : Ev (IsCd 3 (D.j z.1)) := by
    exact_mod_cast hj.mix_low.loc_isCd (k := 3) (by push_cast; linarith)
  have ht := hk _ (hj.mix_low.loc_cd (by push_cast; linarith))
  have cT := mix_isCd h.mix (yG_stress hz₀.load)
  have cS := mix_isCd h.mix h.stress
  have hB := (h.step hz).2.2
  filter_upwards [ha, hf, hz₀.here, h.safe.good, hg', cg, cj, cS, cT, h.zone,
    hB, ht, h.driver hz₀.ctrl] with _ ha hf hz' hg hg' cg cj cS cT hS hB ht cu
  exact Draft.exact_support ha hf hz' hg hg' cg cj cS cT hS hB ht cu

variable [Gravity.API] [SpaceHAPI] [MeterAPI]

theorem correction_spec (ha : Ev (D.Alignment p e)) (hk : Test D.P) (hl : l+2 ≤ a) :
    correction D p Q ≲g[cdGauge (s-4)] (δ⁻¹ * ρ) ∧
    Ev (Effective D p e (correction D p Q)) := by
  obtain ⟨M, m⟩ := (h.estimates hl).solve
  have hz := Cycle.AtRadius.of_box (m.mono fun h => h.box)
  constructor
  · have hx := xG_bound (k := k) (a := a) (s := s) (δ := δ) hz.x
    have hs4 := show 4 ≤ s by exact_mod_cast l₄.trans h.hs
    exact mix_high_cd hx (by rw [Nat.cast_sub hs4]; push_cast; linarith) h.pair.pos
  · have hg := h.exact_support ha hk hz (m.mono fun h => h.fixed)
    obtain ⟨_, _, _, _, meter⟩ := h.meter
    filter_upwards [hg, ha, m, meter.hush, meter.silent] with _ hg ha m hlo hhi
    exact ⟨fades_run ha.gas ha.end_eq hlo hhi h.pump m, hg⟩

end Deck

/-! ## Solver and recovery of regularity

Use `Deck.correction_spec` for two decks. At controlled level `m`, use
an infinitesimal discount still big enough to see smallness at absolute
scale (since all inputs are in control through `m+20`). At top level `k`,
get finiteness using an arbitrarily tiny discount. These deductions are
about the same object: both decks use the same meter and iteration.
-/

variable {m : ℕ} {η : Hy ℝ}

attribute [local instance] discounts_neBot

theorem body_valid : (bodyC m).Valid :=
  (cdGauge_valid _).prod ((cdGauge_valid _).prod (cdGauge_valid _))

namespace Ready

variable (h : Ready p e m k D η)

include h in
/-- Radius of the rectangle and initial discount. The correction can cost
an inverse discount to estimate in absolute norms. -/
theorem radius : ∃ (ρ δ : Hy ℝ),
    Ev (0 < ρ) ∧ ρ ≺₀ 1 ∧ Ev (0 < δ) ∧ δ ≺₀ 1 ∧ δ⁻¹ * ρ ≺₀ η ∧
    D.R ≺₀g[cdGauge (m+20)] ρ ∧ D.q ≺₀g[cdGauge (m+20)] ρ := by
  obtain ⟨C, hC, hpos, hb⟩ := ((cdGauge_valid _).prod (cdGauge_valid _)).evValid.out
    (((cdGauge_evValid _).prod_iff (cdGauge_evValid _) (z := (D.R, D.q))).mpr
      ⟨h.defect, h.div⟩)
  refine ⟨√C * η, √(√C), filter_all _ => mul_pos (Real.sqrt_pos.mpr ¡hpos) ¡h.positive,
    ?_, hpos.mono fun _ => by positivity, ?_, ?_, ?_⟩
  · ugrow [hC, hpos, h.target]
  · ugrow [hC, hpos]
  · ugrow [hC, hpos, h.positive]
  · exact ((cdGauge_evValid _).prod_iff (cdGauge_evValid _) (z := (D.R, D.q))).mp
      ((GBound.of_ball hb).trans_rel (by ugrow [hC, hpos, h.positive]))

local notation "L" => (baseLevel + 2 : ℕ)

include h in
theorem make_deck (hs : s ∈ Icc m k)
    {S : Finset ℝ} (hQ : MeterLaw c k D.P S (1/4) Q)
    (hS : l ∈ S ∧ ((L : ℕ) : ℝ) ∈ S ∧ (s : ℝ) ∈ S)
    (hp : Ev (0 < ρ)) (ht : ρ ≺₀ 1)
    (hR : D.R ≺₀g[cdGauge (m+20)] ρ)
    (hq : D.q ≺₀g[cdGauge (m+20)] ρ)
    (hd : Ev (0 < δ)) (hd' : δ ≺₀ 1)
    (hb : δ • D.P.body ≺₀g[bodyC (s+20)] 1)
    (hdS : Tiny (s+20) (δ • D.S))
    (hdd : Tiny (s+20) (δ • D.d))
    (hdR : δ • D.R ≺₀g[cdGauge (s+20)] ρ)
    (hdq : δ • D.q ≺₀g[cdGauge (s+20)] ρ) :
    Deck p k D Q ρ δ L s := by
  have hl : L ≤ m := le_trans (by norm_num [coreLevel_eq, baseLevel_eq]) h.low
  have hm : l + 2 ≤ m := by exact_mod_cast hl
  have pair : Pair k D.P δ ((L : ℕ) : ℝ) s :=
    ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
     ⟨by exact_mod_cast hl.trans hs.1, by exact_mod_cast hs.2⟩,
     hd, hd'.strict (.of_forall one_ne_zero), (body_drop (by rw [Nat.ceil_natCast]; omega)).gbound hb⟩
  have g : Bounded (m+20) D.P.g := h.body.map (.of_forall fun _ h => h.1)
  have b : Bounded (m+20) D.P.b := h.body.map (.of_forall fun _ h => h.2.1)
  have g' : Bounded (s+20) (δ • D.P.g) := hb.bound.map (.of_forall fun _ h => h.1)
  have b' : Bounded (s+20) (δ • D.P.b) := hb.bound.map (.of_forall fun _ h => h.2.1)
  refine ⟨h.pump, h.stock, ⟨S, hS.1, hS.2.1, hS.2.2, hQ⟩, pair, h.light, h.safe, hp, ht,
    hMix_iff.mpr ⟨g.cd_loc.loc_of_le ?_, g'.cd_loc.loc_of_le ?_⟩,
    hMix_iff.mpr ⟨b.cd_loc.loc_of_le ?_, b'.cd_loc.loc_of_le ?_⟩,
    hMix_iff.mpr ⟨h.offset.cd_loc.loc_of_le ?_, hdd.cd_loc.loc_of_le ?_⟩,
    hMix_iff.mpr ⟨h.stress.cd_loc.loc_of_le ?_, hdS.cd_loc.loc_of_le ?_⟩, h.zone,
    hMix_iff.mpr ⟨hR.cd_loc.loc_of_le ?_, hdR.cd_loc.loc_of_le ?_⟩,
    hMix_iff.mpr ⟨hq.cd_loc.loc_of_le ?_, hdq.cd_loc.loc_of_le ?_⟩⟩
  all_goals push_cast; linarith only [hm]

theorem shrink {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : Hy (Gauge E)} {u : Hy E} (hd : δ ≺₀ 1)
    (hg : EvValid g) (hu : u ≲g[g] r) :
    δ • u ≺₀g[g] r := by
  simpa only [one_mul] using hg.smul_left (Budget.little_base.mpr hd) hu

variable [DilationAPI] [Micro.TorBoxAPI] [Micro.MoserAPI]
  [Gravity.API] [SpaceHAPI] [MeterAPI]

include h

/-- The dial solver. Simultaneous high regularity, smallness,
and end-asymptotics despite different levels on the input side. -/
public theorem solve :
    ∃ v : Hy Tensor, v ≺₀g[cdGauge (m-4)] η ∧ Ev (Cb (k-4) v) ∧
      Ev (Fades e v) ∧ Ev (p.Here (grav (D.P.g + D.P.Ω.val • v))) := by
  obtain ⟨ρ, δ, hp, ht, hd, hd', hr, hR, hq⟩ := h.radius
  obtain ⟨_, _, stock⟩ := h.stock
  classical
  obtain ⟨Q, hQ⟩ := MeterAPI.meter stock {l, (L:ℝ), (m:ℝ), (k:ℝ)} (ε := 1/4) (by norm_num)
  have hl : l+2 ≤ L := by push_cast; exact le_rfl
  have dm : Deck p k D Q ρ δ L m :=
    h.make_deck ⟨le_rfl, h.high⟩ hQ (by simp) hp ht hR hq hd hd'
      (shrink hd' body_valid.evValid h.body)
      (shrink hd' (cdGauge_evValid _) h.stress.bound)
      (shrink hd' (cdGauge_evValid _) h.offset.bound)
      (shrink hd' (cdGauge_evValid _) hR.bound)
      (shrink hd' (cdGauge_evValid _) hq.bound)
  have one : Ev (0 < (1:ℝ)) := .of_forall zero_lt_one
  have dk : ∀ᶠ d : Hy ℝ in discounts, Deck p k D Q ρ d L k := by
    filter_upwards [discounts_pos, discounts_tiny,
      discount body_valid.evValid h.body_high one,
      discount (cdGauge_evValid _) h.stress_high one,
      discount (cdGauge_evValid _) h.offset_high one,
      discount (cdGauge_evValid _) h.defect_high hp,
      discount (cdGauge_evValid _) h.div_high hp] with d
    exact h.make_deck ⟨h.high, le_rfl⟩ hQ (by simp) hp ht hR hq
  obtain ⟨_, dk⟩ := dk.exists
  obtain ⟨hb, he⟩ := dm.correction_spec h.alignment h.test hl
  exact ⟨correction D p Q, hb.trans_rel (Budget.little_base.mpr hr),
    (dk.correction_spec h.alignment h.test hl).1.mem, he.mono And.left, he.mono And.right⟩

end Ready

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial
