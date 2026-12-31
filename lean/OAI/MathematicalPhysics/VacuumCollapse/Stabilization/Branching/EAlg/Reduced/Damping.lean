module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# The damping certificate

Here we prove the part of Ha2.2–3 concerning the *setup* of damping, i.e. obtaining
open pointwise inequalities by amplifying an auxiliary timelike field. We will later
prove that the inequalities ensure the desired behavior of transport on rays, with
the exact weight including the scale. We use a common energy in all directions. The
inequalities on both auxiliary systems, after weighting, involve metric derivatives
only through the value of the constraint. This matters e.g. in passing from a smooth
setup to a rough configuration.

Main results:

* `isOpen_damped`
* `damped_smul` (conformal invariance)
* `damped_congr` (changing the target)
* `eventually_damped` (amplification)
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.EAlg

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.SmoothAt

open _root_.Matrix _root_.Set _root_.Filter SmoothBranching.WJ
open SmoothBranching.PDE.Ein (Settings gaugeBase feed)
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

section Regular

variable {s : E → Settings} {g : E → G} {ζ b v : E → X}

theorem rayVec_cd
    (hg : ContDiffAt ℝ n g x) (hζ : ContDiffAt ℝ n ζ x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => rayVec (g y) (ζ y)) x := by
  unfold rayVec
  smooth_at
  exact h

theorem rayVel_cd
    (hg : ContDiffAt ℝ n g x) (hζ : ContDiffAt ℝ n ζ x)
    (h : (mat (g x)).det ≠ 0) (hq : rayVec (g x) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rayVel (g y) (ζ y)) x := by
  unfold rayVel
  smooth_at [rayVec_cd] <;> assumption

theorem rateC_cd (hs : ContDiffAt ℝ n s x) (hg : ContDiffAt ℝ n g x)
    (hb : ContDiffAt ℝ n b x) (hζ : ContDiffAt ℝ n ζ x) (hv : ContDiffAt ℝ n v x)
    (h : (mat (g x)).det ≠ 0) (hq : rayVec (g x) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rateC (s y) (g y) (b y) (ζ y) (v y)) x := by
  have hn := mul_ne_zero two_ne_zero hq
  unfold rateC
  smooth_at [rayVec_cd, lorenz_cd, PDE.Ein.feed_cd] <;> assumption

theorem rateX_cd (hs : ContDiffAt ℝ n s x) (hg : ContDiffAt ℝ n g x)
    (hb : ContDiffAt ℝ n b x) (hζ : ContDiffAt ℝ n ζ x) (hv : ContDiffAt ℝ n v x)
    (h : (mat (g x)).det ≠ 0) (hq : rayVec (g x) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y => rateX (s y) (g y) (b y) (ζ y) (v y)) x := by
  have hn := mul_ne_zero two_ne_zero hq
  unfold rateX
  smooth_at [rayVec_cd, gBase_cd, symGauge_cd] <;> assumption

theorem energyDrift_cd {e : E → Jet1 Energies}
    (he : ContDiffAt ℝ n e x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => energyDrift (e y) (v y)) x := by
  unfold energyDrift
  smooth_at

private theorem vvt_cd (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => vecMulVec (v y) (v y)) x := by
  unfold vecMulVec
  smooth_at

theorem flipped_cd (hg : ContDiffAt ℝ n g x) (hv : ContDiffAt ℝ n v x)
    (h : (mat (g x)).det ≠ 0) (ht : bil (mat (g x)) (v x) (v x) ≠ 0) :
    ContDiffAt ℝ n (fun y => flipped (g y) (v y)) x := by
  unfold flipped
  smooth_at [vvt_cd] <;> assumption

end Regular

variable {g : G} {ζ : X}

theorem mat_rayVec (h : (mat g).det ≠ 0) (ζ) :
    mat g *ᵥ rayVec g ζ = ζ :=
  mv_inv h ζ

theorem bil_rayVec (h : (mat g).det ≠ 0) (ζ) :
    bil (mat g) (rayVec g ζ) (rayVec g ζ) = quadChar g ζ := by
  rw [bil, mat_rayVec h, dotProduct_comm]
  rfl

theorem rayVec_ne (h : Sliced (mat g)) (hζ : ζ ≠ 0) (hp : quadChar g ζ = 0) :
    rayVec g ζ 0 ≠ 0 := by
  intro h0
  have he := h.spacelikeTime _ ((bil_rayVec h.det_ne _).trans hp).le h0
  exact hζ (by rw [← mat_rayVec h.det_ne ζ, he, mulVec_zero])

theorem rayVel_zero (h : rayVec g ζ 0 ≠ 0) :
    rayVel g ζ 0 = 1 :=
  inv_mul_cancel₀ h

theorem rayVel_null (h : (mat g).det ≠ 0) (hp : quadChar g ζ = 0) :
    bil (mat g) (rayVel g ζ) (rayVel g ζ) = 0 := by
  rw [rayVel, bil_smul_left, bil_smul_right, bil_rayVec h, hp, mul_zero, mul_zero]

section Conformal

variable {r : ℝ}

theorem rayVec_smul_left (r : ℝ) (g ζ) :
    rayVec (r • g) ζ = r⁻¹ • rayVec g ζ := by
  rw [rayVec, rayVec, map_smul, mat_inv_real_smul, smul_mulVec]

theorem rayVel_smul_left (hr : r ≠ 0) (g ζ) :
    rayVel (r • g) ζ = rayVel g ζ := by
  rw [rayVel, rayVel, rayVec_smul_left, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev,
    inv_inv, mul_smul, smul_inv_smul₀ hr]

theorem rateC_conformal (hr : 0 < r) (s g b ζ c) :
    rateC s (r • g) b ζ c = rateC s g b ζ c := by
  rw [rateC, rateC, rayVec_smul_left, rayVec_smul_left, Pi.smul_apply, map_smul,
    lorenz_smul_left hr.ne', PDE.Ein.feed_smul hr, smul_mulVec, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, mul_smul, smul_comm (2 : ℝ) r⁻¹, ← smul_add,
    mul_left_comm (2 : ℝ), _root_.mul_inv_rev, inv_inv, mul_smul, smul_inv_smul₀ hr.ne']

theorem gBase_conformal (hr : 0 < r) (s g k) :
    gBase s (r • g) (r • k) = gBase s g k := by
  let L : G ≃L[ℝ] G := Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl ℝ _
  let f : G → X := fun h => gaugeBase s (mat h)
  have he : f ∘ L = f :=
    funext fun h => by
      change gaugeBase s (mat (r • h)) = _
      rw [map_smul, PDE.Ein.gaugeBase_smul hr]
  have hd := L.comp_right_fderiv (f := f) (x := g)
  rw [he] at hd
  exact DFunLike.congr_fun hd.symm k

theorem rateX_conformal (hr : 0 < r) (s g b ζ v) :
    rateX s (r • g) b ζ v = rateX s g b ζ v := by
  rw [rateX, rateX, rayVec_smul_left, Pi.smul_apply, map_smul, smul_mulVec, mulVec_smul,
    gBase_conformal hr, mat_inv_real_smul, smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_smul, ← smul_neg, ← smul_sub, mul_left_comm (2 : ℝ),
    _root_.mul_inv_rev, inv_inv, mul_smul, smul_inv_smul₀ hr.ne']

theorem Damped.smul {s c e} (h : Damped s g c e) (hr : 0 < r) :
    Damped s (r • g) c e := by
  have null {ζ} (hp : quadChar (r • g) ζ = 0) : quadChar g ζ = 0 := by
    rw [quadChar_smul_left] at hp
    exact (mul_eq_zero.mp hp).resolve_left (inv_ne_zero hr.ne')
  refine ⟨?_, h.posC, h.posX, ?_, ?_, ?_⟩
  · rw [map_smul, sliced_smul_iff hr]; exact h.sliced
  · intro ζ hζ hp v hv
    rw [rayVel_smul_left hr.ne', map_smul, PDE.Ein.gaugeBase_smul hr,
      rateC_conformal hr]
    exact h.decayC ζ hζ (null hp) v hv
  · intro ζ hζ hp v hv
    rw [rayVel_smul_left hr.ne', map_smul, PDE.Ein.gaugeBase_smul hr,
      rateX_conformal hr]
    exact h.decayX ζ hζ (null hp) v hv
  · rw [map_smul, Cone.ofSlice_smul hr]; exact h.timelike

theorem damped_smul (hr : 0 < r) (s g c e) :
    Damped s (r • g) c e ↔ Damped s g c e :=
  ⟨fun h => inv_smul_smul₀ hr.ne' g ▸ h.smul (inv_pos.mpr hr),
   fun h => h.smul hr⟩

end Conformal

section Target

variable {s s' : Settings}

theorem gBase_congr (hs : s.2 = s'.2) (g) : gBase s g = gBase s' g := by
  unfold gBase gaugeBase PDE.Ein.background PDE.Ein.damping
  simp only [sub_eq_add_neg, fderiv_const_add, hs]

theorem rateC_congr (hs : s.2 = s'.2) (g) : rateC s g = rateC s' g := by
  unfold rateC feed PDE.Ein.feedCol PDE.Ein.background PDE.Ein.damping
  rw [hs]

theorem rateX_congr (hs : s.2 = s'.2) (g) : rateX s g = rateX s' g := by
  unfold rateX
  rw [gBase_congr hs]

theorem Damped.congr {c c' e} (h : Damped s g c e) (hs : s.2 = s'.2)
    (hc : c - gaugeBase s (mat g) = c' - gaugeBase s' (mat g)) :
    Damped s' g c' e := by
  refine ⟨h.sliced, h.posC, h.posX, ?_, ?_, ?_⟩
  · rw [← hc, ← rateC_congr hs]; exact h.decayC
  · rw [← hc, ← rateX_congr hs]; exact h.decayX
  · rw [← hs]; exact h.timelike

theorem damped_congr {c c'} (hs : s.2 = s'.2)
    (hc : c - gaugeBase s (mat g) = c' - gaugeBase s' (mat g)) (e) :
    Damped s g c e ↔ Damped s' g c' e :=
  ⟨fun h => h.congr hs hc, fun h => h.congr hs.symm hc.symm⟩

end Target

section Homogeneity

variable {r : ℝ}

theorem rayVec_smul (g) (r : ℝ) (ζ) : rayVec g (r • ζ) = r • rayVec g ζ :=
  mulVec_smul ..

theorem rayVel_smul (g) (hr : r ≠ 0) (ζ) : rayVel g (r • ζ) = rayVel g ζ := by
  rw [rayVel, rayVel, rayVec_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev,
    mul_smul, inv_smul_smul₀ hr]

theorem quadChar_smul (g) (r : ℝ) (ζ) :
    quadChar g (r • ζ) = r ^ 2 * quadChar g ζ := by
  rw [quadChar, quadChar, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

theorem rateC_freq (hr : r ≠ 0) (s g b ζ c) :
    rateC s g b (r • ζ) c = rateC s g b ζ c := by
  rw [rateC, rateC, rayVec_smul, Pi.smul_apply, lorenz_smul, smul_mulVec,
    smul_comm _ r, smul_comm _ r, ← smul_add, smul_eq_mul,
    mul_left_comm (2 : ℝ), _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ hr]

theorem rateX_freq (hr : r ≠ 0) (s g b ζ v) :
    rateX s g b (r • ζ) v = rateX s g b ζ v := by
  rw [rateX, rateX, rayVec_smul, Pi.smul_apply, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_smul, symGauge_smul, smul_mulVec, map_smul, smul_comm _ r, ← smul_add,
    mulVec_smul, ← smul_neg, ← smul_sub, mul_left_comm (2 : ℝ), _root_.mul_inv_rev,
    mul_smul, inv_smul_smul₀ hr]

theorem rateC_smul (s g b ζ) (r : ℝ) (c) :
    rateC s g b ζ (r • c) = r • rateC s g b ζ c := by
  rw [rateC, rateC, rayVec_smul, dotProduct_smul, (PDE.Ein.feed_linear ..).map_smul,
    map_smul, mulVec_smul, smul_eq_mul, mul_smul, smul_comm (2 : ℝ) r, ← smul_add,
    smul_comm _ r]

theorem rateX_smul (s g b ζ) (r : ℝ) (v) :
    rateX s g b ζ (r • v) = r • rateX s g b ζ v := by
  rw [rateX, rateX, dotProduct_smul, smul_eq_mul, mul_smul, mulVec_smul, mulVec_smul,
    map_smul, ← smul_add, mulVec_smul, smul_comm _ r, ← smul_neg, ← smul_sub,
    smul_comm _ r]

open SmoothBranching.PDE.Ein (contractGamma background damping feedCol)

theorem gaugeBase_add (s t : Settings) (m) :
    gaugeBase (s + t) m = gaugeBase s m + gaugeBase t m := by
  have hd : damping (s + t) m = damping s m + damping t m := smul_add ..
  have hb : contractGamma m (background (s + t)) =
      contractGamma m (background s) + contractGamma m (background t) := by
    funext i
    simp only [contractGamma, background, Prod.snd_add, Pi.add_apply, map_add,
      Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [gaugeBase, gaugeBase, gaugeBase, hb, hd, add_add_add_comm _ _ (damping s m),
    mulVec_add, Prod.fst_add, add_sub_add_comm]

private theorem damping_coeff (r : ℝ) (s m) :
    damping (r • s) m = r • damping s m :=
  smul_comm _ _ _

theorem gaugeBase_coeff (r : ℝ) (s m) :
    gaugeBase (r • s) m = r • gaugeBase s m := by
  have hb : contractGamma m (background (r • s)) = r • contractGamma m (background s) := by
    funext i
    simp only [contractGamma, background, Prod.smul_snd, Pi.smul_apply, map_smul,
      Matrix.smul_apply, Finset.mul_sum, smul_eq_mul, mul_left_comm _ r]
  rw [gaugeBase, gaugeBase, hb, damping_coeff, ← smul_add, mulVec_smul,
    Prod.smul_fst, smul_sub]

theorem gBase_coeff (r : ℝ) (s g) :
    gBase (r • s) g = r • gBase s g := by
  unfold gBase
  rw [show (fun h => gaugeBase (r • s) (mat h)) = r • (fun h => gaugeBase s (mat h)) from
    funext fun h => gaugeBase_coeff r s _, fderiv_const_smul_field, Pi.smul_apply]

theorem feed_formula (s m c) :
    feed s m c = (∑ k, c k • background s k) +
      symmMat (vecMulVec (m *ᵥ damping s m) c - ((damping s m ⬝ᵥ c) / 2) • m) := by
  simp only [feed, feedCol, smul_add, Finset.sum_add_distrib]
  congr 1
  simp only [← map_smul, ← map_sum]
  apply congrArg
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, of_apply, Matrix.sub_apply,
    vecMulVec_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp [Pi.single_apply, mul_comm]
  · simp only [dotProduct, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro _ _
    ring

theorem feed_coeff (r : ℝ) (s m c) :
    feed (r • s) m c = r • feed s m c := by
  rw [feed_formula, feed_formula, damping_coeff, mulVec_smul, smul_vecMulVec, smul_dotProduct,
    smul_eq_mul, mul_div_assoc, mul_smul, ← smul_sub, map_smul, smul_add, Finset.smul_sum]
  simp only [background, Prod.smul_snd, Pi.smul_apply, map_smul, smul_comm _ r]

theorem rateC_coeff (r : ℝ) (s g b ζ c) :
    rateC (r • s) g (r • b) ζ c = r • rateC s g b ζ c := by
  rw [rateC, rateC, feed_coeff, map_smul, mulVec_smul, smul_dotProduct, smul_eq_mul,
    mul_smul, smul_comm _ r, ← smul_add, smul_comm _ r]

theorem rateX_coeff (r : ℝ) (s g b ζ v) :
    rateX (r • s) g (r • b) ζ v = r • rateX s g b ζ v := by
  rw [rateX, rateX, gBase_coeff, _root_.smul_apply, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, ← smul_add, mulVec_smul, ← smul_neg,
    ← smul_sub, smul_comm _ r]

end Homogeneity

/-! ## Openness with a scale parameter

To include the large damping limit, divide the tests by the amplification
and let `f` denote the reciprocal amplification. `s` (irrelevant target
component) and `b` are scaled as well.
-/

private def loss (f : ℝ) (e d : M) (v w : X) : ℝ :=
  f * (80 * bil e v v + bil d v v) + bil e v w + bil e w v

private def losses (f : ℝ) (s : Settings) (g : G) (b : X) (e : Jet1 Energies) (v ζ : X) :
    ℝ × ℝ :=
  let d := energyDrift e (rayVel g ζ)
  (loss f e.1.1 d.1 v (rateC s g b ζ v), loss f e.1.2 d.2 v (rateX s g b ζ v))

private def Strict (f : ℝ) (s : Settings) (g : G) (b : X) (e : Jet1 Energies) : Prop :=
  Sliced (mat g) ∧ ∀ v, v ≠ 0 →
    0 < bil e.1.1 v v ∧ 0 < bil e.1.2 v v ∧
    ∀ ζ, ζ ≠ 0 → quadChar g ζ = 0 →
      (losses f s g b e v ζ).1 < 0 ∧ (losses f s g b e v ζ).2 < 0

private theorem losses_freq {r : ℝ} (hr : r ≠ 0) (f s g b e v ζ) :
    losses f s g b e v (r • ζ) = losses f s g b e v ζ := by
  unfold losses
  rw [rayVel_smul _ hr, rateC_freq hr, rateX_freq hr]

private theorem loss_smul (r : ℝ) (f e d v w) :
    loss f e d (r • v) (r • w) = r ^ 2 * loss f e d v w := by
  simp only [loss, bil_smul_left, bil_smul_right]
  ring

private theorem losses_smul (r : ℝ) (f s g b e v ζ) :
    losses f s g b e (r • v) ζ = (r ^ 2) • losses f s g b e v ζ := by
  simp only [losses, rateC_smul, rateX_smul, loss_smul]
  rfl

private theorem loss_scale (r : ℝ) (f e d v w) :
    loss (r * f) e d v (r • w) = r * loss f e d v w := by
  rw [loss, loss, bil_smul_left, bil_smul_right]
  ring

private theorem losses_scale (r : ℝ) (f s g b e v ζ) :
    losses (r * f) (r • s) g (r • b) e v ζ = r • losses f s g b e v ζ := by
  simp only [losses, rateC_coeff, rateX_coeff, loss_scale]
  rfl

private theorem Strict.scale {f s b e} (h : Strict f s g b e) {r : ℝ} (hr : 0 < r) :
    Strict (r * f) (r • s) g (r • b) e := by
  refine ⟨h.1, fun v hv => ?_⟩
  obtain ⟨c, x, a⟩ := h.2 v hv
  refine ⟨c, x, fun ζ hζ hp => ?_⟩
  obtain ⟨c', x'⟩ := a ζ hζ hp
  rw [losses_scale]
  exact ⟨mul_neg_of_pos_of_neg hr c', mul_neg_of_pos_of_neg hr x'⟩

private theorem damped_strict (s g c e) :
    Damped s g c e ↔
    Strict 1 s g (c - gaugeBase s (mat g)) e ∧ (Cone.ofSlice (mat g)).time s.2.1 := by
  have h1 (a d v w) : loss 1 a d v w = decayTest a d v w := by
    rw [loss, one_mul, decayTest]
  simp only [Strict, losses, h1]
  exact ⟨fun h => ⟨⟨h.sliced, fun v hv => ⟨h.posC v hv, h.posX v hv, fun ζ hζ hp =>
    ⟨h.decayC ζ hζ hp v hv, h.decayX ζ hζ hp v hv⟩⟩⟩, h.timelike⟩,
    fun ⟨h, ht⟩ => ⟨h.1, fun v hv => (h.2 v hv).1, fun v hv => (h.2 v hv).2.1,
      fun ζ hζ hp v hv => ((h.2 v hv).2.2 ζ hζ hp).1,
      fun ζ hζ hp v hv => ((h.2 v hv).2.2 ζ hζ hp).2, ht⟩⟩

private theorem tube {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x : A} {K : Set B} (hK : IsCompact K) {p : A → B → Prop}
    (h : ∀ v ∈ K, ∀ᶠ y in 𝓝 (x, v), p y.1 y.2) :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ K, p y v := by
  have hs : {x} ×ˢ K ⊆ interior {y : A × B | p y.1 y.2} := by
    rintro ⟨_, v⟩ ⟨rfl, hv⟩
    exact mem_interior_iff_mem_nhds.mpr (h v hv)
  obtain ⟨_, _, ho, _, hx, hk, hs⟩ := generalized_tube_lemma isCompact_singleton hK
    isOpen_interior hs
  filter_upwards [ho.mem_nhds (hx rfl)] with y hy v hv
  change (y, v) ∈ {y : A × B | p y.1 y.2}
  exact interior_subset (hs (a := (y, v)) ⟨hy, hk hv⟩)

private theorem tubeRay {A : Type*} [TopologicalSpace A]
    {x : A} {p : A → X → Prop}
    (scale : ∀ y v (r : ℝ), 0 < r → p y v → p y (r • v))
    (h : ∀ v, v ≠ 0 → ∀ᶠ y in 𝓝 (x, v), p y.1 y.2) :
    ∀ᶠ y in 𝓝 x, ∀ v, v ≠ 0 → p y v := by
  have ht := tube (isCompact_sphere (0 : X) 1) fun v hv =>
    h v (by rintro rfl; simp at hv)
  filter_upwards [ht] with y hy v hv
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  simpa only [smul_inv_smul₀ hp.ne'] using scale y _ _ hp (hy _ he)

private theorem loss_cd {f : E → ℝ} {e d : E → M} {v w : E → X}
    (hf : ContDiffAt ℝ n f x) (he : ContDiffAt ℝ n e x) (hd : ContDiffAt ℝ n d x)
    (hv : ContDiffAt ℝ n v x) (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => loss (f y) (e y) (d y) (v y) (w y)) x := by
  unfold loss bil
  smooth_at

section

variable {f : E → ℝ} {s : E → Settings} {g : E → G} {b : E → X}
  {e : E → Jet1 Energies} {v : E → X}

private theorem losses_cd {ζ : E → X}
    (hf : ContDiffAt ℝ n f x) (hs : ContDiffAt ℝ n s x) (hg : ContDiffAt ℝ n g x)
    (hb : ContDiffAt ℝ n b x) (he : ContDiffAt ℝ n e x)
    (hv : ContDiffAt ℝ n v x) (hζ : ContDiffAt ℝ n ζ x)
    (h : (mat (g x)).det ≠ 0) (hq : rayVec (g x) (ζ x) 0 ≠ 0) :
    ContDiffAt ℝ n (fun y =>
      losses (f y) (s y) (g y) (b y) (e y) (v y) (ζ y)) x := by
  unfold losses
  smooth_at [loss_cd, energyDrift_cd, rayVel_cd, rateC_cd, rateX_cd] <;> assumption

private theorem negLoss_eventually
    (hf : ContDiffAt ℝ n f x) (hs : ContDiffAt ℝ n s x) (hg : ContDiffAt ℝ n g x)
    (hb : ContDiffAt ℝ n b x) (he : ContDiffAt ℝ n e x)
    (hv : ContDiffAt ℝ n v x)
    (h : Strict (f x) (s x) (g x) (b x) (e x)) (hv' : v x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ ζ, ζ ≠ 0 → quadChar (g y) ζ = 0 →
      let p := losses (f y) (s y) (g y) (b y) (e y) (v y) ζ
      p.1 < 0 ∧ p.2 < 0 := by
  apply tubeRay
  · intro y ζ r hr hy hp
    rw [losses_freq hr.ne']
    rw [quadChar_smul] at hp
    exact hy ((mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hr.ne'))
  · intro ζ hζ
    have k : ContDiffAt ℝ n Prod.fst (x, ζ) := contDiffAt_fst
    by_cases hp : quadChar (g x) ζ = 0
    · obtain ⟨a, b⟩ := (h.2 _ hv').2.2 ζ hζ hp
      have hc := (losses_cd (hf.comp _ k) (hs.comp _ k) (hg.comp _ k) (hb.comp _ k)
        (he.comp _ k) (hv.comp _ k) contDiffAt_snd h.1.det_ne
        (rayVec_ne h.1 hζ hp)).continuousAt
      exact ((hc.fst.eventually (gt_mem_nhds a)).and
        (hc.snd.eventually (gt_mem_nhds b))).mono fun _ h _ => h
    · have hc := (quadChar_cd (hg.comp _ k) contDiffAt_snd h.1.det_ne).continuousAt
      exact (hc.eventually_ne hp).mono fun _ h e => (h e).elim

private theorem strict_eventually
    (hf : ContDiffAt ℝ n f x) (hs : ContDiffAt ℝ n s x) (hg : ContDiffAt ℝ n g x)
    (hb : ContDiffAt ℝ n b x) (he : ContDiffAt ℝ n e x)
    (h : Strict (f x) (s x) (g x) (b x) (e x)) :
    ∀ᶠ y in 𝓝 x, Strict (f y) (s y) (g y) (b y) (e y) := by
  apply Eventually.and
  · exact ((mat.continuous.continuousAt.comp hg.continuousAt).eventually
      h.1.eventually_symm).mono fun _ h => h (isSymm_mat _)
  apply tubeRay
  · rintro y v r hr ⟨a, b, c⟩
    simp only [bil_smul_left, bil_smul_right, losses_smul]
    refine ⟨mul_pos hr (mul_pos hr a), mul_pos hr (mul_pos hr b), fun ζ hζ hp => ?_⟩
    obtain ⟨a', b'⟩ := c ζ hζ hp
    exact ⟨mul_neg_of_pos_of_neg (pow_pos hr _) a', mul_neg_of_pos_of_neg (pow_pos hr _) b'⟩
  · intro v hv
    have k : ContDiffAt ℝ n Prod.fst (x, v) := contDiffAt_fst
    have e' := he.comp _ k
    exact ((contDiffAt_snd.dotProduct (e'.fst.fst.matrix_mulVec
        contDiffAt_snd)).continuousAt.eventually (lt_mem_nhds (h.2 v hv).1)).and
      (((contDiffAt_snd.dotProduct (e'.fst.snd.matrix_mulVec
        contDiffAt_snd)).continuousAt.eventually (lt_mem_nhds (h.2 v hv).2.1)).and
        (negLoss_eventually (hf.comp _ k) (hs.comp _ k) (hg.comp _ k) (hb.comp _ k)
          e' contDiffAt_snd h hv))

end

theorem isOpen_damped :
    IsOpen {p : Settings × G × X × Jet1 Energies |
      Damped p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  simp only [damped_strict]
  refine isOpen_iff_mem_nhds.mpr fun p ⟨h, ht⟩ => Eventually.and (
    strict_eventually (n := 1) contDiffAt_const contDiffAt_fst contDiffAt_snd.fst
      (contDiffAt_snd.snd.fst.sub (PDE.Ein.gaugeBase_cd contDiffAt_fst
        (mat.contDiff.contDiffAt.comp _ contDiffAt_snd.fst) h.1.det_ne))
      contDiffAt_snd.snd.snd h) ?_
  simp only [Cone.ofSlice_time]
  refine Eventually.and ((show ContinuousAt (fun q : Settings × G × X × Jet1 Energies =>
    bil (mat q.2.1) q.1.2.1 q.1.2.1) p from continuous_fst.snd.fst.dotProduct
      ((mat.continuous.comp continuous_snd.fst).matrix_mulVec continuous_fst.snd.fst)
      |>.continuousAt).eventually (gt_mem_nhds ht.1)) ?_
  exact ((continuous_apply _).comp continuous_fst.snd.fst).continuousAt.eventually
    (lt_mem_nhds ht.2)

/-! ## High-amplification terms

Set b and all settings except the damping field to zero. Then
(after raising the C variable) the two matrices involve just the field T
and null ray velocity y, their scalar product and rank-one terms.
This is also the part left from general settings on taking the limit
of the rescaled damping test.
-/

section Leading

private def high (T : X) : Settings := (0, T, 0)

private def weight (g : G) : ℝ := (√(dvol g))⁻¹

open SmoothBranching.PDE.Ein (background damping contractGamma)

private theorem background_high (T : X) : background (high T) = 0 :=
  funext fun _ => map_zero _

private theorem damping_high (T g) :
    damping (high T) (mat g) = weight g • T := rfl

private theorem feed_high (hg : (mat g).det ≠ 0) (T c) :
    ten (feed (high T) (mat g) c) =
      (weight g / 2) • rev g (symGauge (mat g *ᵥ T) *ᵥ c) := by
  rw [feed_formula, damping_high, mulVec_smul, background_high]
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add]
  have hm (x : X) : symmMat (vecMulVec x c) =
      (2⁻¹ : ℝ) • mat (symGauge x *ᵥ c) := by
    rw [symmMat_apply]
    congr 1
    ext i j
    rw [mat_apply, symGauge_ix]
    rfl
  rw [smul_vecMulVec, smul_dotProduct, map_sub, map_smul, hm, map_smul,
    symmMat_of_isSymm (isSymm_mat _), map_sub, map_smul, map_smul, map_smul, ten_mat, ten_mat,
    rev, tr_symGauge, inv_mv hg, dotProduct_comm T c, smul_eq_mul]
  module

theorem mat_symGauge (ξ η v : X) :
    mat (symGauge ξ *ᵥ η) *ᵥ v = (ξ ⬝ᵥ v) • η + (η ⬝ᵥ v) • ξ := by
  funext i
  change (∑ j, (symGauge ξ *ᵥ η) (ix i j) * v j) =
    (ξ ⬝ᵥ v) * η i + (η ⬝ᵥ v) * ξ i
  simp only [symGauge_ix, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mat_symGauge_g (g : G) (x y v) :
    mat (symGauge (mat g *ᵥ x) *ᵥ mat g *ᵥ y) *ᵥ v =
      mat g *ᵥ (bil (mat g) v x • y + bil (mat g) v y • x) := by
  rw [mat_symGauge, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_comm _ v,
    dotProduct_comm _ v]
  rfl

private theorem rateC_high (hg : (mat g).det ≠ 0) {y : X} (hy : y 0 = 1) (T v) :
    rateC (high T) g 0 (mat g *ᵥ y) (mat g *ᵥ v) =
      mat g *ᵥ ((weight g / 2) • (bil (mat g) y T • v + bil (mat g) y v • T)) := by
  rw [rateC, rayVec, inv_mv hg, hy, mul_one, zero_dotProduct, zero_smul, zero_add,
    inv_smul_smul₀ two_ne_zero, feed_high hg, mulVec_smul, lorenz_mulVec,
    rev_rev hg, inv_mv hg, mat_symGauge_g, mulVec_smul]

private theorem gaugeBase_high (T g) :
    gaugeBase (high T) (mat g) = -(weight g • (mat g *ᵥ T)) := by
  have h : contractGamma (mat g) 0 = 0 := by
    funext i
    simp [contractGamma]
  rw [gaugeBase, background_high, damping_high, h, zero_add, mulVec_smul,
    show (high T).1 = 0 from rfl, zero_sub]

private theorem weight_varies (hg : (mat g).det ≠ 0) (k) :
    Varies (fun t : ℝ => weight (g + t • k)) (weight g) (-weight g * tr g k / 4) := by
  have h := (Varies.line g k).map (dvol_diff hg)
  rw [fderiv_dvol hg, dens_dot] at h
  have s : 0 < √(dvol g) := Real.sqrt_pos.mpr (dvol_pos hg)
  refine ⟨by rw [zero_smul, add_zero],
    ((h.deriv.sqrt (h.value ▸ (dvol_pos hg).ne')).inv
      (by rw [h.value]; exact s.ne')).congr_deriv ?_⟩
  rw [h.value, weight, Real.sq_sqrt (dvol_pos hg).le]
  have hd := dvol_pos hg
  field_simp
  ring

private theorem gBase_high (hg : (mat g).det ≠ 0) (T k) :
    gBase (high T) g k =
      -(weight g • (mat k *ᵥ T - (tr g k / 4) • (mat g *ᵥ T))) := by
  have mv := ((Varies.line g k).clm mat).mv (Varies.const T)
  rw [mulVec_zero, add_zero] at mv
  have r := ((weight_varies hg k).smul mv).deriv.neg
  have h := (Varies.line g k).map
    ((PDE.Ein.gaugeBase_cd (k := 1) (s := fun _ => high T)
      contDiffAt_const mat.contDiff.contDiffAt hg).differentiableAt one_ne_zero)
  rw [gBase, h.deriv.unique (r.congr_of_eventuallyEq (.of_forall fun t => gaugeBase_high T _))]
  module

private theorem rateX_high (hg : (mat g).det ≠ 0) {y : X} (hy : y 0 = 1) (T v) :
    rateX (high T) g 0 (mat g *ᵥ y) v =
      (weight g / 2) • (bil (mat g) y T • v + bil (mat g) T v • y -
        (bil (mat g) y v / 2) • T) := by
  rw [rateX, rayVec, inv_mv hg, hy, mul_one, zero_dotProduct, zero_dotProduct,
    zero_smul, zero_smul, neg_zero, zero_add, zero_sub, gBase_high hg, mat_symGauge_g,
    tr_symGauge, inv_mv hg, dotProduct_comm _ y, ← bil, mulVec_neg, neg_neg, mulVec_smul,
    mulVec_sub, mulVec_smul, inv_mv hg, inv_mv hg, (isSymm_mat g).bil_comm T y]
  module

end Leading

/-! ## Dissipativity calculation -/

section Lorentz

variable {T v y : X}

private theorem rankOne (x y v : X) :
    vecMulVec x y *ᵥ v = (y ⬝ᵥ v) • x := by
  funext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem flipC (hg : (mat g).det ≠ 0) (T v w) :
    bil (flipped g T).1 (mat g *ᵥ v) (mat g *ᵥ w) = bil (flipped g T).2 v w := by
  unfold flipped
  dsimp only
  rw [bil, sub_mulVec, smul_mulVec, rankOne, inv_mv hg, bil, sub_mulVec,
    smul_mulVec, rankOne, mv_dot, (isSymm_mat _).eq, mulVec_sub, mulVec_smul,
    mulVec_smul, mv_dot (mat g), (isSymm_mat _).eq]

private theorem flipX (g T v w) :
    bil (flipped g T).2 v w = bil (mat g) v w +
      2 * bil (mat g) T v * bil (mat g) T w / (-bil (mat g) T T) := by
  unfold flipped
  dsimp only
  rw [bil, sub_mulVec, smul_mulVec, rankOne, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, mv_dot, (isSymm_mat _).eq, (isSymm_mat _).bil_comm T v]
  simp only [bil, smul_eq_mul]
  ring

private theorem flip_comm (g T v w) :
    bil (flipped g T).2 v w = bil (flipped g T).2 w v := by
  rw [flipX, flipX, (isSymm_mat g).bil_comm v w]
  ring

private theorem flip_positive (hg : Lorentz (mat g))
    (ht : bil (mat g) T T < 0) (hv : v ≠ 0) :
    0 < bil (flipped g T).2 v v := by
  rw [flipX]
  by_cases h : bil (mat g) T v = 0
  · rw [h, mul_zero, zero_div, add_zero]
    exact hg.perp_pos ht h hv
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ (neg_pos.mpr ht)]
    linarith only [hg.cauchy ht.le v, sq_pos_of_ne_zero h]

-- Parameters: -r = g(T,T), t = g(T,v), -n = g(T,y), d = g(v,y),
-- b = g(v,v), p the flipped energy.

private theorem dissipation {r n b t d p : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hp : 0 < p) (hf : p = b + 2 * t * t / r)
    (hl : 0 ≤ n * (n * b + d * t) + d * (n * t + d * -r)) :
    -n * p + d * (-t) < 0 ∧
    -n * p + t * (d + 2 * t * -n / r) - d / 2 * (-t) < 0 := by
  have he : (p - b) * r = 2 * t * t := by
    rw [hf, add_sub_cancel_left, div_mul_cancel₀ _ hr.ne']
  have h : 0 ≤ p * r * n ^ 2 - (2 * (t * n) ^ 2 - 2 * (t * n) * (d * r) + (d * r) ^ 2) := by
    linear_combination r * hl - n ^ 2 * he
  have h' : 0 < p * r * n ^ 2 := by positivity
  constructor
  · apply neg_of_mul_neg_left _ (mul_pos hr hn).le
    linear_combination h / 2 + h' / 2 + sq_nonneg (t * n) + sq_nonneg (d * r) / 2
  · apply neg_of_mul_neg_left _ (mul_pos hr hn).le
    have hdiv := div_mul_cancel₀ (2 * t * -n) hr.ne'
    linear_combination 3 * h / 4 + h' / 4 + 3 * sq_nonneg (d * r - 2 * (t * n)) / 4 +
      sq_nonneg (t * n) / 2 + t * n * hdiv

private theorem negative (hg : Sliced (mat g)) (ht : (Cone.ofSlice (mat g)).time T)
    (hv : v ≠ 0) (hy : y 0 = 1) (hy0 : bil (mat g) y y = 0) :
    bil (flipped g T).2 v
      (bil (mat g) y T • v + bil (mat g) y v • T) < 0 ∧
    bil (flipped g T).2 v
      (bil (mat g) y T • v + bil (mat g) T v • y - (bil (mat g) y v / 2) • T) < 0 := by
  have hy' : y ≠ 0 := by rintro rfl; simp at hy
  have hn : 0 < -bil (mat g) T y :=
    neg_pos.mpr (hg.good.bil_time_causal ht
      (hg.causal_iff.mpr ⟨hy0.le, hy.symm ▸ zero_le_one⟩) hy')
  have hf : bil (flipped g T).2 v T = -bil (mat g) T v := by
    rw [flipX, hg.bil_comm v T, div_neg, mul_div_cancel_right₀ _ ht.1.ne]
    ring
  have horth : bil (mat g) y (-bil (mat g) T y • v + bil (mat g) v y • T) = 0 := by
    rw [bil_add_right, bil_smul_right, bil_smul_right, hg.bil_comm y v, hg.bil_comm y T]
    ring
  have hl := hg.perp_nonneg' hy0.le hy' horth
  simp only [bil_add_left, bil_smul_left, bil_add_right, bil_smul_right, hg.bil_comm v T] at hl
  have h := dissipation (d := bil (mat g) v y)
    (neg_pos.mpr ht.1) hn (flip_positive hg.toLorentz ht.1 hv) (flipX ..)
  simp only [neg_neg] at h
  simp only [bil_add_right, bil_sub_right, bil_smul_right, hf, flipX g T v y,
    hg.bil_comm y T, hg.bil_comm y v]
  exact h hl

private theorem high_strict (hg : Sliced (mat g)) (ht : (Cone.ofSlice (mat g)).time T)
    (d : Ix → Energies) :
    Strict 0 (high T) g 0 (flipped g T, d) := by
  refine ⟨hg, fun v hv => ?_⟩
  let w := rayVec g v
  have hw : mat g *ᵥ w = v := mat_rayVec hg.det_ne _
  have hw' : w ≠ 0 := fun h => hv (hw.symm.trans (by rw [h, mulVec_zero]))
  refine ⟨?_, flip_positive hg.toLorentz ht.1 hv, ?_⟩
  · change 0 < bil (flipped _ _).1 v v
    rw [← hw, flipC hg.det_ne]
    exact flip_positive hg.toLorentz ht.1 hw'
  intro ζ hζ hp
  have hr : 0 < weight g / 2 := by
    unfold weight
    have := dvol_pos hg.det_ne
    positivity
  have q := rayVec_ne hg hζ hp
  have hy := rayVel_zero q
  have hy0 := rayVel_null hg.det_ne hp
  rw [← losses_freq (inv_ne_zero q), ← show mat g *ᵥ rayVel g ζ =
      (rayVec g ζ 0)⁻¹ • ζ by rw [rayVel, mulVec_smul, mat_rayVec hg.det_ne]]
  simp only [losses, loss, zero_mul, zero_add]
  constructor
  · rw [← hw, rateC_high hg.det_ne hy, flipC hg.det_ne, flipC hg.det_ne, flip_comm _ _ _ w,
      bil_smul_right]
    have hneg := mul_neg_of_pos_of_neg hr (negative hg ht hw' hy hy0).1
    exact add_neg hneg hneg
  · rw [rateX_high hg.det_ne hy, flip_comm _ _ _ v, bil_smul_right]
    have hneg := mul_neg_of_pos_of_neg hr (negative hg ht hv hy hy0).2
    exact add_neg hneg hneg

end Lorentz

section Amplification

local notation "Pack" => Settings × G × X × (Ix → Energies)

private def compressed (s : Settings) (f : ℝ) : Settings :=
  (0, s.2.1, f • s.2.2)

private theorem near_high {p : Pack} (hg : Sliced (mat p.2.1))
    (ht : (Cone.ofSlice (mat p.2.1)).time p.1.2.1) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), p), Strict q.1 (compressed q.2.1 q.1) q.2.2.1
      (q.1 • q.2.2.2.1) (flipped q.2.2.1 q.2.1.2.1, q.2.2.2.2) := by
  refine strict_eventually (n := 1) contDiffAt_fst ?_ contDiffAt_snd.snd.fst
    (contDiffAt_fst.smul contDiffAt_snd.snd.snd.fst) ?_ ?_
  · unfold compressed
    smooth_at
  · smooth_at [flipped_cd]
    · exact hg.det_ne
    · exact ht.1.ne
  · simp only [compressed, zero_smul]
    exact high_strict hg ht _

/-- Damping with a large timelike field (Ha2).

In `K`, store settings before amplification (irrelevant target component), metric,
contracted physical Christoffel with index lowered, and derivatives of the energies.
In the conclusion change the settings by scaling the damping field and optionally
changing the target, and compute the constraint with the new settings.
-/
theorem eventually_damped {K : Set (Pack)} (hK : IsCompact K)
    (h : ∀ p ∈ K, Sliced (mat p.2.1) ∧ (Cone.ofSlice (mat p.2.1)).time p.1.2.1) :
    ∀ᶠ (r : ℝ) in atTop, ∀ {s g b d}, (s, g, b, d) ∈ K →
      ∀ {s' : Settings} {c}, s'.2 = (r • s.2.1, s.2.2) → c - gaugeBase s' (mat g) = b →
      Damped s' g c (flipped g s.2.1, d) := by
  have hu := tube hK (p := fun f p => Strict f (compressed p.1 f) p.2.1
    (f • p.2.2.1) (flipped p.2.1 p.1.2.1, p.2.2.2))
    fun p hp => near_high (h p hp).1 (h p hp).2
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually hu] with
    r hr h' s g b d hp s' c hs hc
  have hz := (h' _ hp).scale hr
  rw [mul_inv_cancel₀ hr.ne', smul_inv_smul₀ hr.ne'] at hz
  let t := r • compressed s r⁻¹
  have hd : Damped t g (b + gaugeBase t (mat g)) (flipped g s.2.1, d) := by
    rw [damped_strict, add_sub_cancel_right]
    exact ⟨hz, (h _ hp).1.good.time_smul hr (h _ hp).2⟩
  apply hd.congr
  · rw [hs]
    exact Prod.ext rfl (smul_inv_smul₀ hr.ne' _)
  · rw [hc, add_sub_cancel_right]

end Amplification

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced
