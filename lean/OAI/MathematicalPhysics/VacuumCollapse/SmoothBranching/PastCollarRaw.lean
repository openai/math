module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastWedgeFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar.API

/-!
# Decay and stability from the far strip theorem

We prepare three kinds of estimates:

* convergence, with derivatives, in scaled charts;
* convergence of the seed angle;
* more quantitative estimates in scaled charts near Scri,
  including rate of approach to the boundary metric, and
  Schouten bounds (in particular the screen trace).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Past.Collar
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Ultra
open scoped _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-!
## Calculus in scaled charts

Throughout the incoming-coordinate construction we are working with
sequences along an ultrafilter. Here we use a notation for bounds
with derivatives, with the weight expressed as a power of a common
scale.
-/

section Calculus

/-- The scale for charting the reciprocal-radius variable. -/
structure Scale where
  lam : Hy ℝ
  pos : Ev (0 < lam)
  tiny : Near (𝓝 0) lam

/-- Our basic smallness δ (so scale = δ⁴). -/
def Scale.root (s : Scale) : Hy ℝ := √(√(s.lam))

def Scale.power (s : Scale) (d : ℤ) : Hy ℝ := s.root ^ d

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `Est s k d x f`: O(δᵈ) with k derivatives at x. -/
def Est (s : Scale) (k : ℕ) (d : ℤ) (x : Hy E) (f : Hy (E → F)) : Prop :=
  JetAt .base k (s.power d) f x

namespace Scale

variable (s : Scale)

theorem root_small : Near (𝓝 0) s.root := by
  have h := s.tiny.tendsto.sqrt.sqrt
  rw [Real.sqrt_zero, Real.sqrt_zero] at h
  exact h

theorem root_pos : Ev (0 < s.root) :=
  s.pos.mono fun h => Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)

theorem power_pos (d : ℤ) : Ev (0 < s.power d) :=
  s.root_pos.mono fun h => zpow_pos h d

theorem power_zero : Ev (s.power 0 = 1) := .of_forall (zpow_zero _)

theorem power_raw : Ev (s.power 4 = s.lam) := by
  filter_upwards [s.pos] with i hi
  change (√(√(s.lam))) ^ (2*2:ℕ) = _
  rw [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hi.le]

theorem power_add (d e : ℤ) : Ev (s.power (d+e) = s.power d * s.power e) :=
  s.root_pos.mono fun h => zpow_add₀ h.ne' _ _

theorem power_le {d e : ℤ} (h : d ≤ e) : s.power e ≲ s.power d := by
  refine .of_le ((s.power_pos _).mono fun h => h.le) ?_
  filter_upwards [s.root_pos, s.root_small.ev (ge_mem_nhds zero_lt_one)]
    with i hp h1
  exact zpow_le_zpow_right_of_le_one₀ hp h1 h

end Scale

namespace Est

variable {s : Scale} {k : ℕ} {d e : ℤ} {x : Hy E} {f g : Hy (E → F)}

theorem jet (h : Est s k d x f) : JetAt .base k (s.power d) f x := h

theorem cd (h : Est s k d x f) : Ev (ContDiffAt ℝ k f x) := h.jet.cd

theorem of_jet {A : Hy ℝ} (h : JetAt .base k A f x) (hA : A ≲ s.power d) :
    Est s k d x f :=
  h.mono (Budget.base.of_bound hA)

theorem zero_iff : Est s k 0 x f ↔ JetAt .base k 1 f x :=
  ⟨fun h => h.jet.mono (Budget.base.of_bound (.of_ev_eq s.power_zero)),
    fun h => of_jet h (.of_ev_eq (s.power_zero.mono fun h => h.symm))⟩

theorem weak (h : Est s k d x f) (he : e ≤ d := by decide) : Est s k e x f :=
  of_jet h.jet (s.power_le he)

theorem low (h : Est s k d x f) {j : ℕ} (hj : j ≤ k := by decide) : Est s j d x f :=
  h.jet.of_le (.of_forall hj)

theorem congr (h : Est s k d x f) (he : Ev (g =ᶠ[𝓝 x] f)) : Est s k d x g :=
  h.jet.congr he

theorem move (h : Est s k d x f) {y : Hy E} (he : Ev (x = y)) : Est s k d y f :=
  h.jet.congr_point he

theorem zero : Est s k d x (fun _ => (0:F)) := JetAt.zero

theorem const {c : Hy F} (h : ‖c‖ ≲ s.power d) : Est s k d x (fun _ => c) :=
  JetAt.const (Budget.base.of_bound h)

theorem fixed (c : F) : Est s k 0 x (fun _ => c) :=
  zero_iff.mpr (JetAt.const (.const _))

theorem regular {f : E → F} {y : E} (hf : ContDiffAt ℝ k f y) (hx : Near (𝓝 y) x) :
    Est s k 0 x f :=
  zero_iff.mpr (JetAt.of_near hf hx)

theorem neg (hf : Est s k d x f) : Est s k d x (fun y => -f y) := hf.jet.neg

theorem add (hf : Est s k d x f) (hg : Est s k d x g) :
    Est s k d x (fun y => f y + g y) :=
  hf.jet.add hg.jet

theorem sub (hf : Est s k d x f) (hg : Est s k d x g) :
    Est s k d x (fun y => f y - g y) :=
  hf.jet.sub hg.jet

theorem map (L : F →L[ℝ] G) (hf : Est s k d x f) :
    Est s k d x (fun y => L (f y)) :=
  hf.jet.map L

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : Est s k d x f) (hg : Est s k e x g) :
    Est s k (d+e) x (fun y => L (f y) (g y)) :=
  of_jet (hf.jet.bilinear L hg.jet (.const _))
    (.of_ev_eq ((s.power_add d e).mono fun h => h.symm))

@[elab_without_expected_type]
theorem smul {a : Hy (E → ℝ)} (ha : Est s k d x a) (hf : Est s k e x f) :
    Est s k (d+e) x (fun y => a y • f y) :=
  ha.bilinear (.lsmul ℝ ℝ) hf

@[elab_without_expected_type]
theorem mul {a b : Hy (E → ℝ)} (ha : Est s k d x a) (hb : Est s k e x b) :
    Est s k (d+e) x (fun y => a y * b y) :=
  ha.smul hb

@[elab_without_expected_type]
theorem post {g : Hy (F → G)} (hf : Est s k 0 x f) (hg : Est s k d (f x) g) :
    Est s k d x (fun y => g (f y)) :=
  (zero_iff.mp hf).comp_left hg.jet (.const _)

theorem pi {ι : Type} [Fintype ι] {p : Hy (E → ι → F)}
    (h : ∀ i : ι, Est s k d x (fun y => p y i)) : Est s k d x p :=
  JetAt.pi h

theorem entry {ι : Type} [Fintype ι] {p : Hy (E → ι → F)}
    (h : Est s k d x p) (i : ι) : Est s k d x (fun y => p y i) :=
  h.jet.apply i

theorem pd {n : ℕ} {x : Hy (V n)} {f : Hy (V n → F)}
    (h : Est s (k+1) d x f) (i : Fin n) :
    Est s k d x (pd i f) :=
  h.jet.pd i

section

variable {m n p : ℕ}
    {g : Hy (E → Mat m n)} {h : Hy (E → Mat n p)}
    {a b : Hy (E → V n)}

theorem matrix (hg : ∀ (i : Fin m) (j : Fin n), Est s k d x (fun y => g y i j)) :
    Est s k d x g :=
  show Est s k d x (fun y i j => g y i j) from pi fun i => pi (hg i)

theorem elem (hg : Est s k d x g) (i : Fin m) (j : Fin n) :
    Est s k d x (fun y => g y i j) :=
  hg.map (entryL i j)

theorem transpose (hg : Est s k d x g) : Est s k d x (fun y => (g y)ᵀ) :=
  hg.map transposeL

theorem trace {g : Hy (E → Mat n n)} (hg : Est s k d x g) :
    Est s k d x (fun y => (g y).trace) :=
  hg.map (Matrix.traceLinearMap _ ℝ ℝ).toContinuousLinearMap

@[elab_without_expected_type]
theorem mm (hg : Est s k d x g) (hh : Est s k e x h) :
    Est s k (d+e) x (fun y => g y * h y) :=
  hg.bilinear matrixMulB hh

@[elab_without_expected_type]
theorem mv (hg : Est s k d x g) (ha : Est s k e x a) :
    Est s k (d+e) x (fun y => g y *ᵥ a y) :=
  hg.bilinear mulVecB ha

@[elab_without_expected_type]
theorem dot (ha : Est s k d x a) (hb : Est s k e x b) :
    Est s k (d+e) x (fun y => a y ⬝ᵥ b y) :=
  ha.bilinear dotProductB hb

end
end Est

/-! ## Integration, including down to a singular endpoint -/

section Integral
open MeasureTheory

variable {k : ℕ}

private theorem cd_deriv {f : E → ℝ → F} {x : E} {t : ℝ}
    (hf : ContDiffAt ℝ ((k+1:ℕ) : _) (Function.uncurry f) (x,t)) :
    ContDiffAt ℝ k (Function.uncurry (fun y => deriv (f y))) (x,t) := by
  have h : ContDiffAt ℝ ((k+1:ℕ) : _)
      (Function.uncurry (fun p : E × ℝ => f p.1)) ((x,t),t) :=
    hf.comp ((x,t),t) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h.fderiv contDiffAt_snd (by simp)).clm_apply contDiffAt_const

variable [FiniteDimensional ℝ F]

private theorem step_sub {f : E → ℝ → F} {x : E} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ᶠ y in 𝓝 x, ∀ v ∈ Ioc (0:ℝ) 1,
      ContDiffAt ℝ ((k+1:ℕ) : _) (Function.uncurry f) (y,v) ∧
      jnorm k (fun z => deriv (f z) v) y ≤ B)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ContDiffAt ℝ k (fun y => f y 1 - f y t) x ∧
      jnorm k (fun y => f y 1 - f y t) x ≤ B := by
  let g := fun y => deriv (f y)
  have sub : Icc t 1 ⊆ Ioc (0:ℝ) 1 := fun _ hv => ⟨ht.1.trans_le hv.1, hv.2⟩
  have e : (fun y => f y 1 - f y t) =ᶠ[𝓝 x] fun y => ∫ v in Icc t 1, g y v := by
    filter_upwards [hf] with y hy
    symm
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
    have der : ∀ v ∈ uIcc t 1, HasDerivAt (f y) (g y v) v := by
      rw [uIcc_of_le ht.2]
      intro v hv
      have cd : ContDiffAt ℝ ((k+1:ℕ) : _) (f y) v :=
        (hy v (sub hv)).1.comp v (contDiffAt_const.prodMk contDiffAt_id)
      exact (cd.differentiableAt (by simp)).hasDerivAt
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt der
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2]
    intro v hv
    exact ((cd_deriv (hy v (sub hv)).1).comp v
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
  have cd : ∀ v ∈ Icc t 1, ContDiffAt ℝ k (Function.uncurry g) (x,v) :=
    fun v hv => cd_deriv (hf.self_of_nhds v (sub hv)).1
  refine ⟨(contDiffAt_setIntegral_compact isCompact_Icc cd
    (by simp)).congr_of_eventuallyEq e, ?_⟩
  rw [jnorm_congr e]
  refine (jnorm_setIntegral_compact isCompact_Icc cd
    (fun v hv => (hf.self_of_nhds v (sub hv)).2)).trans ?_
  apply mul_le_of_le_one_right hB
  rw [Real.volume_real_Icc]
  exact max_le (sub_le_self _ ht.1.le) zero_le_one

variable [FiniteDimensional ℝ E]

private theorem end_sub {f : E → ℝ → F} {x : E} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ᶠ y in 𝓝 x, Tendsto (f y) (𝓝[>] 0) (𝓝 (f y 0)))
    (hf : ∀ᶠ y in 𝓝 x, ∀ v ∈ Ioc (0:ℝ) 1,
      ContDiffAt ℝ ((k+2:ℕ) : _) (Function.uncurry f) (y,v) ∧
      jnorm (k+1) (fun z => deriv (f z) v) y ≤ B) :
    ContDiffAt ℝ k (fun y => f y 1 - f y 0) x ∧
      jnorm k (fun y => f y 1 - f y 0) x ≤ B := by
  let g := fun t y => f y 1 - f y t
  have h : ∀ᶠ z in 𝓝[>] (0:ℝ) ×ˢ 𝓝 x,
      ContDiffAt ℝ (k+1) (g z.1) z.2 ∧ jnorm (k+1) (g z.1) z.2 ≤ B := by
    have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 :=
      Ioc_mem_nhdsGT zero_lt_one
    filter_upwards [ht.prod_mk hf.eventually_nhds] with z hz
    rw [← Nat.cast_add_one]
    exact step_sub hB hz.2 hz.1
  have ht : TendsCAt k (𝓝[>] 0) g (g 0) x :=
    .ascoli_of_pointwise h (hc.mono fun _ hy => tendsto_const_nhds.sub hy)
  exact ⟨ht.contDiffAt, le_of_tendsto (ht.tendsto_jnorm le_rfl)
    (h.mono fun _ hz => (jnorm_mono (Nat.le_succ k)).trans hz.2)⟩

/-- To control a difference, estimate derivatives along the path between.
The lower endpoint need only be continuous for such an argument; the
estimate on the open path should include one extra spatial derivative. -/
theorem Est.by_deriv {s : Scale} {d : ℤ} {x : Hy E} {x₀ : E}
    (f : Hy (E → ℝ → F)) (hx : Near (𝓝 x₀) x)
    (hc : ∀ y : Hy E, Near (𝓝 x₀) y → Ev (Tendsto (f y) (𝓝[>] 0) (𝓝 (f y 0))))
    (hf : ∀ y : Hy E, Near (𝓝 x₀) y → ∀ v : Hy ℝ, Ev (v ∈ Ioc (0:ℝ) 1) →
      Ev (ContDiffAt ℝ ((k+2:ℕ) : _) (Function.uncurry f) (y,v)) ∧
      Est s (k+1) d y (fun z => deriv (f z) v)) :
    Est s k d x (fun z => f z 1 - f z 0) := by
  let r : Hy (Set E) := Metric.ball x s.lam
  have hr : ∀ y : Hy E, Ev (y ∈ r) → Near (𝓝 x₀) y := by
    intro y hy
    apply hx.trans_dist
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ s.tiny
    filter_upwards [hy] with i hi
    exact (dist_comm _ _).le.trans (Metric.mem_ball.mp hi).le
  have hc' : Ev (∀ y ∈ r, Tendsto (f y) (𝓝[>] 0) (𝓝 (f y 0))) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => hc y (hr y hy)
  have cd : Ev (∀ y ∈ r, ∀ v ∈ Ioc (0:ℝ) 1,
      ContDiffAt ℝ ((k+2:ℕ) : _) (Function.uncurry f) (y,v)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_forall.mpr fun v =>
      ev_imp.mpr fun hv => (hf y (hr y hy) v hv).1
  obtain ⟨C,hC,hp,h⟩ := jetAt_uniform .base
    (fun p : E × ℝ => p.1 ∈ r ∧ p.2 ∈ Ioc (0:ℝ) 1)
    (fun _ => k+1) (fun _ => s.power d)
    (fun p z => deriv (f z) p.2) Prod.fst
    (fun _ hp => (hf _ (hr _ hp.left) _ hp.right).2.jet)
  apply JetAt.of_bound (hC.mul_left (.abs (.refl (s.power d))))
  filter_upwards [s.pos,hc',cd,hp,h] with i hi hc cd hp h
  have hn : ∀ᶠ y in 𝓝 x, y ∈ r := Metric.ball_mem_nhds _ hi
  exact end_sub (mul_nonneg hp.le (abs_nonneg _)) (hn.mono hc)
    (hn.mono fun y hy v hv => ⟨cd y hy v hv, (h (y,v) ⟨hy,hv⟩).2⟩)

end Integral

/-! ## From convergence to estimates; conormal bounds under scaling -/

theorem bounded_one {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) : x ≲ 1 :=
  let ⟨C,_,h⟩ := hx.bounded
  bound_one_iff.mpr ⟨C, h.mono fun h => h.le⟩

theorem like_mul {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) (ha : a ≠ 0) (w : Hy ℝ) :
    w * x ≐ w := by
  calc
    w * x ≐ w * 1 := by
      refine .mul .rfl ⟨bounded_one hx, ?_⟩
      by_contra h
      exact ha (hx.unique (near_zero_iff.mpr h))
    _ ≐ w := .of_ev_eq (.of_forall (mul_one _))

variable {k : ℕ} {x : Hy E} {x₀ : E} {u : Hy (E → F)} {u₀ : E → F}

theorem bounded_jet (hu : NearJet k u u₀ x x₀) : JetAt .base k 1 u x :=
  ⟨hu.cd, Budget.base.of_bound (bounded_one hu.jnorm)⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.NearJet.est (hu : NearJet k u u₀ x x₀) (s : Scale) :
    Est s k 0 x u :=
  Est.zero_iff.mpr (bounded_jet hu)

theorem jet_small {w : Hy ℝ} (hu : JetAt .base k w u x)
    (hw : Near (𝓝 0) w) (hx : Near (𝓝 x₀) x) :
    NearJet k u (fun _ => 0) x x₀ :=
  NearJet.of_jnorm hx hu.cd (near_zero_iff.mpr
    ((Budget.bound_base.mp hu.bound).trans_strict (near_zero_iff.mp hw)))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.NearJet.pc_tx {n : ℕ}
    {f : Hy (E → ℝ)} {f₀ : E → ℝ} {g : Hy (E → V n)} {g₀ : E → V n}
    (hf : NearJet k f f₀ x x₀) (hg : NearJet k g g₀ x x₀) :
    NearJet k (fun y => tx (f y) (g y)) (fun y => tx (f₀ y) (g₀ y)) x x₀ :=
  (hf.prodMk hg).post (contDiffAt_fst.tx contDiffAt_snd)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.NearJet.pc_sp {n : ℕ}
    {g : Hy (E → V (n+1))} {g₀ : E → V (n+1)} (hg : NearJet k g g₀ x x₀) :
    NearJet k (fun y => sp (g y)) (fun y => sp (g₀ y)) x x₀ :=
  hg.post contDiff_sp.contDiffAt

/-- Pointwise k-jet control of charts into strip coordinates (raw or
stereo), with height divided by `l` tending to something positive. -/
structure Scaled (k : ℕ) (l : Hy ℝ) (p : Hy (E → V 4)) (p₀ : E → V 4)
    (x : Hy E) (x₀ : E) : Prop where
  pos : Ev (0 < l)
  jet : NearJet k p p₀ x x₀
  height : ∃ (z : Hy (E → ℝ)) (z₀ : E → ℝ),
    NearJet k z z₀ x x₀ ∧ 0 < z₀ x₀ ∧ Ev (∀ᶠ y in 𝓝 x, p y 0 = l * z y)

namespace Scaled

variable {l : Hy ℝ} {p : Hy (E → V 4)} {p₀ : E → V 4} (h : Scaled k l p p₀ x x₀)
include h

theorem low {j : ℕ} (hj : j ≤ k := by decide) : Scaled j l p p₀ x x₀ :=
  let ⟨_,_,hz,hp,he⟩ := h.height
  ⟨h.pos, h.jet.of_le hj, _, _, hz.of_le hj, hp, he⟩

theorem pos_height : Ev (0 < p x 0) := by
  obtain ⟨_,_,hz,hp,he⟩ := h.height
  filter_upwards [he,h.pos,hz.near.ev_pos hp] with i he hl hz
  rw [he.self_of_nhds]
  exact mul_pos hl hz

theorem like : p x 0 ≐ l :=
  let ⟨_,_,hz,hp,he⟩ := h.height
  (SameOrder.of_ev_eq (he.mono fun he => he.self_of_nhds)).trans
    (like_mul hz.near hp.ne' l)

theorem like_sqrt : √(p x 0) ≐ √l := by
  obtain ⟨_,_,hz,hp,he⟩ := h.height
  refine .trans (.of_ev_eq ?_)
    (like_mul hz.near.tendsto.sqrt (Real.sqrt_pos.mpr hp).ne' _)
  filter_upwards [he,h.pos] with i he hl
  rw [he.self_of_nhds, Real.sqrt_mul hl.le]

theorem change {q : Hy (E → V 4)} {q₀ : E → V 4} (hq : NearJet k q q₀ x x₀)
    (he : Ev (∀ᶠ y in 𝓝 x, q y 0 = p y 0)) : Scaled k l q q₀ x x₀ := by
  obtain ⟨_,_,hz,hp,he'⟩ := h.height
  refine ⟨h.pos, hq, _, _, hz, hp, ?_⟩
  filter_upwards [he,he'] with i he he'
  filter_upwards [he,he'] with y hy hy' using hy.trans hy'

open Far

private theorem centered :
    JetAt .base k 1 (fun y => toLog (p y) - toLog (p x)) x := by
  obtain ⟨z,_,hz,hp,he⟩ := h.height
  have hz' := hz.post (contDiffAt_Y2s hp)
  have hs := h.jet.pc_sp
  refine (bounded_jet ((hz'.sub (.const hz'.near hz.point)).pc_tx
    (hs.sub (.const hs.near hz.point)))).congr ?_
  filter_upwards [he,hz.near.ev_pos hp,hz.cd,h.pos] with i he hpos cd hl
  filter_upwards [he, cd.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hypos
  rw [toLog,toLog, ← tx_sub, hy, he.self_of_nhds]
  congr 1
  unfold Y2s
  rw [Real.log_mul hl.ne' hypos.ne', Real.log_mul hl.ne' hpos.ne']
  ring

/-- Conormal bounds imply ordinary jet bounds in any scaled chart. -/
theorem pull {f : Hy (V 4 → F)}
    (hf : Ev (ContDiffAt ℝ k f (p x))) :
    JetAt .base k (cnorm k f (p x)) (fun y => f (p y)) x := by
  have hf' : JetAt .base k (cnorm k f (p x)) (fun y => f (fromLog y)) (toLog (p x)) := by
    refine ⟨?_, .rfl⟩
    filter_upwards [hf,h.pos_height] with i hi hp
    apply ContDiffAt.comp _ _ contDiff_fromLog.contDiffAt
    rwa [fromLog_toLog hp]
  refine (hf'.comp_centered (f := fun y => toLog (p y)) h.centered (.const _)).congr ?_
  filter_upwards [(h.jet.apply 0).cd, h.pos_height] with i hi hp
  filter_upwards [hi.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  rw [fromLog_toLog hy]

end Scaled

theorem Scale.power_sqrt (s : Scale) : Ev (s.power 2 = √(s.lam)) :=
  .of_forall (Real.sq_sqrt (Real.sqrt_nonneg _))

theorem Est.lam (s : Scale) : Est s k 4 x (fun _ => s.lam) :=
  Est.const (Bound.abs (.of_ev_eq (s.power_raw.mono fun h => h.symm)))

namespace Scaled

variable {s : Scale} {p : Hy (E → V 4)} {p₀ : E → V 4} (h : Scaled k s.lam p p₀ x x₀)
include h

theorem est_height : Est s k 4 x (fun y => p y 0) :=
  let ⟨_,_,hz,_,he⟩ := h.height
  ((Est.lam s).mul (hz.est s)).congr he

theorem height₀ : p₀ x₀ 0 = 0 :=
  h.jet.near.apply 0 |>.unique (near_zero_iff.mpr
    (h.like.1.trans_strict (near_zero_iff.mp s.tiny)))

theorem vertical [CompleteSpace F] {f : V 4 → F}
    (hf : ContDiffAt ℝ ((k+1:ℕ) : _) f (p₀ x₀)) :
    Est s k 4 x (fun y => f (p y) - f (tx 0 (sp (p y)))) := by
  have hq := (NearJet.fixed (c := 0) h.jet.point).pc_tx h.jet.pc_sp
  have hq' := hq.near
  rw [← h.height₀, tx_sp, h.height₀] at hq'
  refine JetAt.comp_sub_of_near ?_ (bounded_jet h.jet) (bounded_jet hq) hf h.jet.near hq'
  apply JetAt.pi
  intro i
  cases i using Fin.cases with
  | zero =>
    exact h.est_height.jet.congr (.of_forall (.of_forall fun y => sub_zero _))
  | succ i =>
    exact JetAt.zero.congr (.of_forall (.of_forall fun y => sub_self _))

end Scaled

/-! ## Taking a half-Hölder trace in scaled jets -/

open Far

/-- Input to estimating a difference with the boundary value.
The point here specifies the *spatial* coordinates at the boundary.
-/
structure TraceData (k : ℕ) (f : Hy (V 4 → F)) (g : Hy (V 3 → F)) (a : V 3) : Prop where
  limit (b : Hy (V 3)) : Near (𝓝 a) b →
    Ev (Tendsto (fun t => f (tx t b)) (𝓝[>] 0) (𝓝 (g b)))
  normal (z : Hy (V 4)) : Near (𝓝 (tx 0 a)) z → Ev (0 < z 0) →
    Ev (ContDiffAt ℝ ((k+2:ℕ) : _) f z) ∧
    (√(z 0) * cnorm (k+1) (pd 0 f) z ≲ 1)

namespace TraceData

-- Move along the normal using a squared variable.

private def path (l : ℝ) (f : V 4 → F) (g : V 3 → F) (z : ℝ × V 3) (v : ℝ) : F :=
  if v = 0 then g z.2 else f (tx (v^2*l*z.1) z.2)

section

variable {l : ℝ} {f : V 4 → F} {g : V 3 → F} {z : ℝ × V 3} {v : ℝ}

omit [NormedSpace ℝ F] in
private theorem path_limit (hl : 0 < l) (hz : 0 < z.1)
    (h : Tendsto (fun t => f (tx t z.2)) (𝓝[>] 0) (𝓝 (g z.2))) :
    Tendsto (path l f g z) (𝓝[>] 0) (𝓝 (path l f g z 0)) := by
  have hp : Tendsto (fun v => v^2*l*z.1) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ((h0.pow 2).mul_const l).mul_const z.1
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mul_pos (mul_pos (pow_pos hv _) hl) hz
  rw [path, ite_eq_left rfl]
  apply (h.comp hp).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (ite_eq_right (ne_of_gt hv)).symm

private theorem path_reg (hl : 0 < l) (hv : 0 < v)
    (hf : ContDiffAt ℝ ((k+2:ℕ) : _) f (tx (v^2*l*z.1) z.2)) :
    ContDiffAt ℝ ((k+2:ℕ) : _) (Function.uncurry (path l f g)) (z,v) ∧
    (fun y => deriv (path l f g y) v) =ᶠ[𝓝 z] (fun y =>
      (2*y.1) • (√l • ((v*√l) • pd 0 f (tx (v^2*l*y.1) y.2)))) := by
  constructor
  · refine (hf.comp (z,v) ((((contDiffAt_snd.pow 2).mul (contDiffAt_const (c := l))).mul
      contDiffAt_fst.fst).tx contDiffAt_fst.snd)).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (z,v))).eventually (lt_mem_nhds hv)] with p hp
    exact ite_eq_right hp.ne'
  · have hc : ContinuousAt (fun y => tx (v^2*l*y.1) y.2) z :=
      (continuous_const.mul continuous_fst).continuousAt.tx continuousAt_snd
    filter_upwards [hc.eventually (hf.eventually (by generalize k+2 = j; simp))] with y hy
    have e : path l f g y =ᶠ[𝓝 v] fun w => f (tx (w^2*l*y.1) y.2) :=
      (eventually_gt_nhds hv).mono fun _ hw => ite_eq_right hw.ne'
    have hd : HasDerivAt (fun w => w^2*l*y.1)
        (2*y.1*(√l*(v*√l))) v := by
      convert! ((hasDerivAt_pow 2 v).mul_const l).mul_const y.1 using 1
      push_cast
      rw [mul_left_comm (√l), Real.mul_self_sqrt hl.le]
      ring
    rw [e.deriv_eq, smul_smul (√l), smul_smul]
    exact ((hasDerivAt_tx_left (hy.differentiableAt (by simp))).scomp v hd).deriv

end

variable {f : Hy (V 4 → F)} {g : Hy (V 3 → F)} {z : Hy (ℝ × V 3)} {z₀ : ℝ × V 3}

private theorem path_step (h : TraceData k f g z₀.2) (hz : Near (𝓝 z₀) z)
    (hp : 0 < z₀.1) (s : Scale) (v : Hy ℝ) (hv : Ev (v ∈ Ioc (0:ℝ) 1)) :
    Ev (ContDiffAt ℝ ((k+2:ℕ) : _) (Function.uncurry (path s.lam f g)) (z,v)) ∧
    Est s (k+1) 2 z (fun y => deriv (path s.lam f g y) v) := by
  let l : Hy ℝ := v^2*s.lam
  have hlp : Ev (0 < l) := by
    filter_upwards [hv,s.pos] with i hi hj using mul_pos (pow_pos hi.1 _) hj
  have hl : Near (𝓝 0) l := by
    obtain ⟨_,_,hv'⟩ := near_of_isCompact isCompact_Icc
      (hv.mono fun hv => Ioc_subset_Icc_self hv)
    have ht := (hv'.pow 2).mul s.tiny
    rwa [mul_zero] at ht
  let p : Hy (ℝ × V 3 → V 4) := fun y => tx (l*y.1) y.2
  have hid := NearJet.id (n := k+1) hz
  have sc : Scaled (k+1) l p (fun y => tx (0*y.1) y.2) z z₀ :=
    ⟨hlp, ((NearJet.const hl hz).mul hid.fst).pc_tx hid.snd, _, _, hid.fst, hp,
      .of_forall (.of_forall fun _ => rfl)⟩
  have hn := sc.jet.near
  rw [zero_mul] at hn
  obtain ⟨hc,hb⟩ := h.normal _ hn sc.pos_height
  constructor
  · filter_upwards [s.pos,hv,hc] with i hi hv hc using (path_reg hi hv.1 hc).1
  have hw : v*√(s.lam) ≲ √(p z 0) := by
    refine .trans (.of_ev_eq ?_) sc.like_sqrt.2
    filter_upwards [hv] with i hi
    unfold l
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hi.1.le]
  have hm : Est s (k+1) 0 z (fun y => (v*√(s.lam)) • pd 0 f (p y)) := by
    have cd := sc.pull (f := pd 0 f) (hc.mono fun hc => hc.pd 0
      (by rw [← Nat.cast_add_one]))
    have w := Budget.base.of_bound hw.abs
    exact Est.zero_iff.mpr (((JetAt.const w).smul cd (.const _)).mono
      (Budget.base.of_bound hb))
  have hs : Est s (k+1) 2 z (fun _ => √(s.lam)) :=
    Est.const (Bound.abs (.of_ev_eq (s.power_sqrt.mono fun h => h.symm)))
  refine (((Est.fixed 2).mul (hid.fst.est s)).smul (hs.smul hm)).congr ?_
  filter_upwards [s.pos,hv,hc] with i hi hv hc using (path_reg hi hv.1 hc).2

variable [FiniteDimensional ℝ F]

private theorem standard (h : TraceData k f g z₀.2) (hz : Near (𝓝 z₀) z)
    (hp : 0 < z₀.1) (s : Scale) :
    Est s k 2 z (fun y => f (tx (s.lam*y.1) y.2) - g y.2) := by
  refine (Est.by_deriv (path s.lam f g) hz ?_
    (fun _ hy => h.path_step hy hp s)).congr ?_
  · intro y hy
    filter_upwards [s.pos,hy.fst.ev_pos hp,h.limit _ hy.snd] with i hi hy ht
    exact path_limit hi hy ht
  · exact .of_forall (.of_forall fun y => by simp [path])

/-- Path integration yields a square-root rate to the boundary value. -/
theorem estimate {s : Scale} {p : Hy (E → V 4)} {p₀ : E → V 4}
    (h : TraceData k f g (sp (p₀ x₀))) (hp : Scaled k s.lam p p₀ x x₀) :
    Est s k 2 x (fun y => f (p y) - g (sp (p y))) := by
  obtain ⟨_,_,hz,hpos,he⟩ := hp.height
  have hj := hz.prodMk hp.jet.pc_sp
  refine ((hj.est s).post (standard (hz := hj.near) h hpos s)).congr ?_
  filter_upwards [he] with i he
  filter_upwards [he] with y hy
  rw [← hy, tx_sp]

end TraceData

/-! ## Transport along coordinate lines -/

/-- Change label coordinate u. -/
def putU (u : ℝ) (z : V 4) : V 4 := tx (z 0) (tx u (sp (sp z)))

theorem putU_zero (u : ℝ) (z : V 4) : putU u z 0 = z 0 := rfl
theorem putU_one (u : ℝ) (z : V 4) : putU u z 1 = u := rfl
theorem putU_ang (u : ℝ) (z : V 4) : sp (sp (putU u z)) = sp (sp z) := rfl

theorem putU_self (z : V 4) : putU (z 1) z = z := by
  change tx _ (tx (sp z 0) _) = _
  rw [tx_sp, tx_sp]

theorem cd_putU (u : ℝ) : ContDiff ℝ k (putU u) :=
  (contDiff_apply ..).tx (contDiff_const.tx (contDiff_sp.comp contDiff_sp))

theorem der_putU (z : V 4) (u : ℝ) :
    HasDerivAt (fun v => putU v z) (Pi.single 1 1) u := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, ← tx_single_succ, ← tx_single_zero]
  exact (hasDerivAt_const ..).tx ((hasDerivAt_id' _).tx (hasDerivAt_const ..))

theorem pd_putU {z : V 4} {u : ℝ} {f : V 4 → F}
    (hf : DifferentiableAt ℝ f (putU u z)) :
    HasDerivAt (fun v => f (putU v z)) (pd 1 f (putU u z)) u :=
  hf.hasFDerivAt.comp_hasDerivAt u (der_putU z u)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.NearJet.putU {u : Hy (E → ℝ)} {u₀ : E → ℝ}
    {f : Hy (E → V 4)} {f₀ : E → V 4}
    (hu : NearJet k u u₀ x x₀) (hf : NearJet k f f₀ x x₀) :
    NearJet k (fun y => putU (u y) (f y)) (fun y => putU (u₀ y) (f₀ y)) x x₀ :=
  (hf.apply 0).pc_tx (hu.pc_tx hf.pc_sp.pc_sp)

private def labelLine (a v : ℝ) (z : V 4) := putU (a + v*(z 1-a)) z

private theorem cd_labelLine (a : ℝ) :
    ContDiff ℝ k (fun p : V 4 × ℝ => labelLine a p.2 p.1) :=
  ((contDiff_apply ..).comp contDiff_fst).tx
    ((contDiff_const.add (contDiff_snd.mul
      (((contDiff_apply ..).comp contDiff_fst).sub contDiff_const))).tx
        (contDiff_sp.comp (contDiff_sp.comp contDiff_fst)))

private theorem line_deriv {a v : ℝ} {z : V 4} {f : V 4 → F}
    (hf : DifferentiableAt ℝ f (labelLine a v z)) :
    deriv (fun w => f (labelLine a w z)) v = (z 1-a) • pd 1 f (labelLine a v z) := by
  have h : HasDerivAt (fun w => a+w*(z 1-a)) (z 1-a) v := by
    simpa using ((hasDerivAt_id' v).mul_const (z 1-a)).const_add a
  exact ((pd_putU hf).scomp v h).deriv

/-- To estimate a transported field, bound the initial value and
bound the transport derivative along the segment. -/
theorem Est.transport [FiniteDimensional ℝ F] {z : Hy (V 4)} {z₀ : V 4}
    {a : ℝ} {s : Scale} {d : ℤ} {f : Hy (V 4 → F)} (hz : Near (𝓝 z₀) z)
    (hi : Est s k d z (fun y => f (putU a y)))
    (hf : ∀ u ∈ uIcc a (z₀ 1), ∀ y : Hy (V 4), Near (𝓝 (putU u z₀)) y →
      Ev (ContDiffAt ℝ ((k+2:ℕ) : _) f y) ∧ Est s (k+1) d y (SmoothBranching.pd 1 f)) :
    Est s k d z f := by
  let g : Hy (V 4 → ℝ → F) := fun y v => f (labelLine a v y)
  have hg : ∀ y : Hy (V 4), Near (𝓝 z₀) y → ∀ v : Hy ℝ, Ev (v ∈ Icc (0:ℝ) 1) →
      Ev (ContDiffAt ℝ ((k+2:ℕ) : _) (Function.uncurry g) (y,v)) ∧
      Est s (k+1) d y (fun z => deriv (g z) v) := by
    intro y hy v hv
    obtain ⟨v₀,hv₀,hv⟩ := near_of_isCompact isCompact_Icc hv
    have hid := NearJet.id (n := k+1) hy
    have hj : NearJet (k+1) (labelLine a v) (labelLine a v₀) y z₀ :=
      (hid.prodMk (.const hv hy)).post (cd_labelLine a).contDiffAt
    have hu : a + v₀*(z₀ 1-a) ∈ uIcc a (z₀ 1) := by
      rw [show a + v₀*(z₀ 1-a) = (1-v₀)*a+v₀*z₀ 1 by ring]
      exact (convex_Icc ..) left_mem_uIcc right_mem_uIcc
        (sub_nonneg.mpr hv₀.2) hv₀.1 (sub_add_cancel _ _)
    obtain ⟨hc,hd⟩ := hf _ hu _ hj.near
    refine ⟨hc.mono fun h => h.comp (y,v) (cd_labelLine a).contDiffAt, ?_⟩
    have he := (((hid.apply 1).est s).sub (.fixed a)).smul ((hj.est s).post hd)
    rw [zero_add] at he
    refine he.congr ?_
    filter_upwards [hc,hj.cd] with i hc hj
    filter_upwards [hj.continuousAt.eventually
      (hc.eventually (by generalize k+2 = j; simp))] with x hx
    exact line_deriv (hx.differentiableAt (by simp))
  refine ((Est.by_deriv g hz ?_ (fun y hy v hv =>
    hg y hy v (hv.mono fun hv => Ioc_subset_Icc_self hv))).add hi).congr ?_
  · intro y hy
    filter_upwards [(hg y hy 0 (.of_forall (left_mem_Icc.mpr zero_le_one))).1] with i h
    exact h.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  · exact .of_forall (.of_forall fun y => by simp [g,labelLine,putU_self])

end Calculus

/-! ## Strip family -/

open Far
open scoped _root_.ContDiff

abbrev Field := V 4 → Mat 4 4

structure Params where
  m : ℝ
  T : ℝ
  g : Hy Field
  C : ℝ
  ε : Hy ℝ
  mass : 0 ≤ m
  time : 20 ≤ T
  room : A T + 4 < Wedge.cut m
  tiny : Near (𝓝 0) ε
  raw : Ev (∃ g₀, FarOutput 180 false (Wedge.h m) g₀ g 1 (last m T) ε C)

namespace Params

variable (P : Params)

abbrev seam := A P.T

abbrev edge := last P.m P.T

abbrev refg := Wedge.h P.m

abbrev loc (b : Bool) : Hy Field := localMetric b P.g

abbrev loc₀ (b : Bool) : Field := localMetric b P.refg

/-- Around the part of the far strip where we adjust the coordinates. -/
structure Strip (p : V 4) : Prop where
  nz : sp p ≠ 0
  height : p 0 ∈ Ioo (-(1/20)) 1
  label : t p < P.edge

structure Patch (z : V 4) : Prop where
  height : z 0 ∈ Ioo (-(1/20)) 1
  good : SkyChart.InPatch P.edge (sp z)

theorem sky : Ev (SkyEst 180 P.g 1 P.edge P.C) :=
  P.raw.mono fun ⟨_,h⟩ => h.sky

theorem sky3 : Ev (SkyEst 3 P.g 1 P.edge P.C) :=
  P.sky.mono fun h => h.mono (by decide) zero_lt_one le_rfl le_rfl le_rfl

theorem vac {p : Hy (V 4)} (hn : Ev (sp p ≠ 0)) (hy : Ev (p 0 ∈ Ioc 0 1))
    (ht : Ev (t p < P.edge)) : Ev (StripVac 185 P.g p) := by
  filter_upwards [P.raw,hn,hy,ht] with i hr hn hy ht
  obtain ⟨_,hr⟩ := hr
  exact hr.vac _ hn hy ht

theorem seam_lt : P.seam < P.seam + 4 := lt_add_of_pos_right _ (by norm_num)

section
variable [Wedge.Chart]

theorem margin : Wedge.base P.m < Real.exp (-P.edge) := by
  have h := Wedge.Chart.DofFacts P.mass P.room
  unfold edge last Wedge.tA
  rw [neg_neg, Real.exp_log h.pos]
  exact h.lower

theorem seam_label : Wedge.tA P.m P.seam < P.edge :=
  Wedge.Chart.tA_strictMonoOn P.mass (P.seam_lt.trans P.room) P.room P.seam_lt

theorem ref_strip [Wedge.RefAPI] (k : ℕ) :
    Ref k P.refg (101 / 100) P.edge :=
  Wedge.RefAPI.ref k P.mass P.margin

end

variable {P} {p z : V 4}

theorem Strip.eventually (hp : P.Strip p) : ∀ᶠ x in 𝓝 p, P.Strip x := by
  filter_upwards [isOpen_domain.mem_nhds hp.nz,
    (continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds hp.height),
    (differentiableAt_t hp.nz).continuousAt.eventually (gt_mem_nhds hp.label)]
    with x hn hy ht using ⟨hn,hy,ht⟩

theorem Strip.zone [Wedge.Chart] (hp : P.Strip p) : Wedge.Zone P.m p := by
  refine ⟨⟨P.mass, ?_⟩, hp.height.1, hp.height.2.trans (by norm_num)⟩
  rw [← exp_neg_t hp.nz]
  exact P.margin.trans (Real.exp_lt_exp.mpr (neg_lt_neg hp.label))

theorem Patch.time (hz : P.Patch z) : z 1 < P.edge := hz.good.time

theorem Patch.eventually (hz : P.Patch z) : ∀ᶠ y in 𝓝 z, P.Patch y := by
  filter_upwards [(continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds hz.height),
    continuous_sp.continuousAt.eventually hz.good.eventually] with y hy hg using ⟨hy,hg⟩

theorem Patch.strip (hz : P.Patch z) (b : Bool) : P.Strip (stereo b z) :=
  ⟨sp_stereo_ne_zero _ _, hz.height, by rw [t_stereo]; exact hz.time⟩

theorem Strip.chart (hp : P.Strip p) :
    ∃ b, p ∈ stereoDom b ∧ P.Patch (toStereo b p) := by
  obtain ⟨b,z,rfl,hz⟩ := stereo_cover hp.nz
  refine ⟨b, stereo_mem .., ?_⟩
  rw [toStereo_stereo]
  exact ⟨hp.height, (t_stereo b z ▸ hp.label : z 1 < _), hz.trans_lt (by norm_num)⟩

end Params

/-- Regularity of a local strip metric near a point. -/
structure Regular (K : Field) (z : V 4) : Prop where
  cd : ContDiffAt ℝ 185 K z
  eventually : ∀ᶠ y in 𝓝 z, Shape (K y) (y 0)

namespace Regular

variable {K : Field} {z : V 4}

theorem of_metric {g : Field} {b : Bool}
    (hc : ContDiffAt ℝ 185 g (stereo b z))
    (hn : ∀ᶠ p in 𝓝 (stereo b z), DN (g p) p) :
    Regular (localMetric b g) z :=
  ⟨Coord.contDiffAt_pullback hc (contDiff_stereo _).contDiffAt,
    ((differentiableAt_stereo b z).continuousAt.eventually hn).mono
      fun _ hy => hy.pull_shape.1⟩

variable (h : Regular K z)
include h

theorem shape : Shape (K z) (z 0) := h.eventually.self_of_nhds

theorem det : (σ (K z)).det ≠ 0 := h.shape.posDef.det_ne

theorem metric : Coord.IsMetricAt 185 K z :=
  ⟨h.cd, h.eventually.mono fun _ hy => hy.isSymm, h.shape.lorentz.det_ne⟩

theorem low : ContDiffAt ℝ 120 K z := h.cd.of_le (by decide)

theorem cd_S : ContDiffAt ℝ 121 (Coord.schouten K) z :=
  h.metric.schouten_contDiffAt (by decide)

theorem cd_yy : ContDiffAt ℝ 121 (Syy K) z := h.cd_S.matrix_elem 0 0

theorem cd_ya : ContDiffAt ℝ 121 (Sya K) z :=
  contDiffAt_pi.mpr fun i => h.cd_S.matrix_elem 0 i.succ.succ

theorem cd_aa : ContDiffAt ℝ 121 (Saa K) z :=
  SkyChart.cd_σ.contDiffAt.comp z h.cd_S

theorem cd_trS : ContDiffAt ℝ 121 (trS K) z :=
  (Matrix.traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap.contDiff.comp_contDiffAt z
    (((SkyChart.cd_σ.contDiffAt.comp z (h.cd.of_le (by decide))).matrix_inv h.det).matrix_mul
      h.cd_aa)

end Regular

namespace Params

variable {P : Params}

theorem Patch.reg₀ [Wedge.Chart] {z : V 4} (hz : P.Patch z) (b : Bool) :
    Regular (P.loc₀ b) z := by
  have h := (hz.strip b).zone
  exact .of_metric (h.metricFacts.smooth.cd.of_le (by decide))
    (h.eventually.mono fun _ hp => hp.metricFacts.dn)

variable (P)

theorem reg (b : Bool) {z : Hy (V 4)} (hz : Ev (P.Patch z)) (hp : Ev (0 < z 0)) :
    Ev (Regular (P.loc b) z) := by
  have hs := hz.mono fun hz => hz.strip b
  have hv := P.vac (hs.mono fun h => h.nz)
    ((hp.and hs).mono fun h => ⟨h.1, h.2.height.2.le⟩) (hs.mono fun h => h.label)
  exact hv.mono fun h => .of_metric h.cd h.dn

def errorSize : Hy (V 4 → ℝ) := fun z => P.ε * wt false (z 1)

structure Site (z : Hy (V 4)) (z₀ : V 4) : Prop where
  patch : P.Patch z₀
  point : Near (𝓝 z₀) z
  pos : Ev (0 < z 0)

namespace Site

variable {P} {z : Hy (V 4)} {z₀ : V 4} (h : P.Site z z₀)
include h

theorem small : Near (𝓝 0) (P.errorSize z) := by
  have ht := P.tiny.mul ((h.point.apply 1).map_nhds
    (contDiff_wt (k := 0) false).continuous.continuousAt)
  rwa [zero_mul] at ht

theorem bdd : P.errorSize z ≲ 1 := bounded_one h.small

theorem good : Ev (P.Patch z) := h.point.ev h.patch.eventually

theorem reg (b : Bool) : Ev (Regular (P.loc b) z) := P.reg b h.good h.pos

theorem ref [Wedge.Chart] (b : Bool) : Ev (Regular (P.loc₀ b) z) :=
  h.good.mono fun hz => hz.reg₀ b

theorem err (b : Bool) :
    Ev (FarError 180 (P.loc₀ b) (P.loc b) z (P.errorSize z)) := by
  filter_upwards [P.raw,h.good,h.pos] with i hi hz hp
  obtain ⟨_,hi⟩ := hi
  exact hi.error b z ⟨hp,hz.height.2.le⟩ hz.time hz.good.ang

theorem trace [Wedge.Chart] [Wedge.RefAPI] (b : Bool) :
    Ev (cnorm 180 (trS (P.loc b) - trS (P.loc₀ b)) z ≤ P.errorSize z * √(z 0)) := by
  filter_upwards [P.raw,h.good,h.pos] with i hi hz hp
  obtain ⟨_,hi⟩ := hi
  exact hi.trace b (Wedge.RefAPI.radial b P.mass P.margin)
    z ⟨hp,hz.height.2.le⟩ hz.time hz.good.ang

end Site

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A scaled chart into the open patch. -/
structure View (l : Hy ℝ) (p : Hy (E → V 4)) (p₀ : E → V 4)
    (x : Hy E) (x₀ : E) : Prop where
  sc : Scaled 120 l p p₀ x x₀
  patch : P.Patch (p₀ x₀)

variable {P}
    {l : Hy ℝ} {p : Hy (E → V 4)} {p₀ : E → V 4}
    {x : Hy E} {x₀ : E}

namespace View

variable (h : P.View l p p₀ x x₀)
include h

theorem site : P.Site (p x) (p₀ x₀) :=
  ⟨h.patch, h.sc.jet.near, h.sc.pos_height⟩

variable [Wedge.Chart]

theorem jet_loc (b : Bool) :
    NearJet 120 (fun y => P.loc b (p y)) (fun y => P.loc₀ b (p₀ y)) x x₀ := by
  have h₀ := h.sc.jet.post (h.patch.reg₀ b).low
  have hu := h.sc.pull (f := P.loc b - P.loc₀ b)
    (((h.site.reg b).and (h.site.ref b)).mono fun h => h.1.low.sub h.2.low)
  refine h₀.trans (((h.site.reg b).and h.sc.jet.cd).mono fun h => h.1.low.comp x h.2) ?_
  exact near_zero_iff.mpr (((Budget.bound_base.mp hu.bound).trans
    (Bound.of_le (.of_forall (jnorm_nonneg ..)) ((h.site.err b).mono fun he =>
      (cnorm_mono (by decide : 120 ≤ 180)).trans he.jet))).trans_strict
        (near_zero_iff.mp h.site.small))

end View

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.NearJet.pc_eventually {k : ℕ} {f : Hy (E → F)} {f₀ : E → F}
    (hf : NearJet k f f₀ x x₀) {p : F → Prop}
    (hp : ∀ᶠ z in 𝓝 (f₀ x₀), p z) : Ev (∀ᶠ y in 𝓝 x, p (f y)) := by
  filter_upwards [hf.cd,hf.near.ev hp.eventually_nhds] with i h hi
  exact h.continuousAt.eventually hi

variable [Wedge.Chart]

/-- Stability of the raw metric in scaled coordinates. -/
theorem Strip.jet_g (hs : P.Strip (p₀ x₀)) (hp : Scaled 120 l p p₀ x x₀) :
    NearJet 120 (fun y => P.g (p y)) (fun y => P.refg (p₀ y)) x x₀ := by
  obtain ⟨b,hb,hz⟩ := hs.chart
  have hv : P.View l (fun y => toStereo b (p y)) (fun y => toStereo b (p₀ y)) x x₀ :=
    ⟨hp.change (hp.jet.post (contDiffAt_toStereo hb)) (.of_forall (.of_forall fun _ => rfl)), hz⟩
  have hj := hv.sc.jet.post (SkyEst.invJac_cd b _)
  have h := ((hv.jet_loc b).prodMk hj).post
    (SkyChart.cd_pull contDiffAt_fst contDiffAt_snd)
  have hb' := eventually_mem_set.mpr ((isOpen_stereoDom b).mem_nhds hb)
  have he (g : Field) (z : V 4) (hz : z ∈ stereoDom b) :
      pull (localMetric b g (toStereo b z)) (jacmat (stereo b) (toStereo b z))⁻¹ = g z := by
    rw [SkyChart.pullBack, stereo_toStereo hz]
  exact h.congr ((hp.jet.pc_eventually hb').mono fun h => h.mono fun _ hy => he _ _ hy)
    ((hp.jet.cd₀.continuousAt.eventually hb').mono fun _ hy => he _ _ hy)

/-- Stability of the incoming vector. -/
theorem Strip.jet_vec (hs : P.Strip (p₀ x₀)) (hp : Scaled 120 l p p₀ x x₀) :
    NearJet 120 (fun z => Coord.gradUp P.g y (p z))
      (fun z => Coord.gradUp P.refg y (p₀ z)) x x₀ :=
  ((hs.jet_g hp).prodMk (hp.jet.post (contDiffAt_dy hs.nz))).post
    (((contDiffAt_fst.matrix_inv hs.zone.metricFacts.dn.det_ne)).matrix_mulVec contDiffAt_snd)

end Params

/-! ## Stability of the seam angle -/

def theta (b : Bool) (a : V 2) : sph 2 := (sph.stereo b).symm a

theorem theta_incl (b : Bool) (a : V 2) : sph.incl (theta b a) = sph.param b a := rfl

namespace Params

variable (P : Params)

abbrev τ := Wedge.tA P.m P.seam

def seamAngle : Hy (sph 2 → sph 2) := fun θ => SkyChart.angle P.g (P.τ,θ)

variable [Wedge.Chart] [Wedge.RefAPI]

theorem skyFamily [FarAPI] : ∃ C, SkyFamily 121 uf (@Params.g P) P.refg 1 P.edge C := by
  obtain ⟨_,h⟩ := FarAPI.large (k := 121) (by decide) zero_lt_one le_rfl
    (by norm_num) P.ref_strip
  obtain ⟨C,hC⟩ := h.self
  refine ⟨max P.C C, hC.sky.mono le_rfl zero_lt_one le_rfl le_rfl (le_max_right ..),
    P.sky.mono (fun h =>
      h.mono (by decide) zero_lt_one le_rfl le_rfl (le_max_left ..)), ?_⟩
  intro b a Y hY ha
  have hx := Near.const (tx Y a)
  have hv : P.View 1 (fun z => z) (fun z => z) (tx Y a) (tx Y a) :=
    ⟨⟨.of_forall zero_lt_one, .id hx, _, _, (NearJet.id hx).apply 0, hY.1,
      .of_forall (.of_forall fun _ => (one_mul _).symm)⟩,
      ⟨(show -(1/20:ℝ) < 0 by norm_num).trans hY.1, hY.2⟩, ha⟩
  exact (hv.jet_loc b).near

-- Reference angle really is the unmodified angle.

theorem ref_angle {C : ℝ} (h : SkyEst 121 P.refg 1 P.edge C) (θ : sph 2) :
    SkyChart.angle P.refg (P.τ,θ) = θ := by
  refine (h.three (by decide)).angle_eq ?_ (p := (P.τ,θ)) P.seam_label
  intro b a ha
  have hz : P.Patch (tx 0 a) := ⟨by simp, ha⟩
  have hc : ContinuousAt (fun y => P.loc₀ b (tx y a)) 0 :=
    (hz.reg₀ b).cd.continuousAt.comp (x := 0) (continuousAt_id.tx continuousAt_const)
  have he : SkyChart.boundary b P.refg a = P.loc₀ b (tx 0 a) :=
    tendsto_nhds_unique (h.boundary_lim b ha)
      (hc.continuousWithinAt (s := Ioi 0))
  rw [SkyChart.shift, Function.comp_apply, he]
  obtain ⟨_,_,hb⟩ := (P.ref_strip 121).bounds
  exact (hb b (tx 0 a) ⟨le_rfl, by norm_num⟩ ha.time
    (ha.ang.trans (by norm_num))).shift rfl

theorem seamAngle_tends [FarAPI] (b : Bool) (a : V 2) :
    TendsCAt 120 uf (fun i y => sph.incl (@seamAngle P i (theta b y))) (sph.param b) a := by
  obtain ⟨_,h⟩ := P.skyFamily
  have hc : CdAt (flat 2) (line ×ᵐ sph 2) 120 (fun y => (P.τ,theta b y)) a :=
    cdAt_const.prodMk (sph.cd_stereo_symm b 120 a)
  have ht := hc.tendsMCAt.andThen (h.angle_tends (by decide) P.seam_label)
  refine tendsMCAt_flat_iff.mp
    ((ht.post (sph.cd_incl _ _)).congr (.of_forall fun _ => rfl)
      (.of_forall fun y => congrArg sph.incl (P.ref_angle h.limit (theta b y))))

end Params

/-! ## Decay rate to the boundary metric -/

namespace Params

open Far.SkyChart

variable {P : Params}

theorem trace_data [Wedge.Chart] (b : Bool) {a₀ : V 3} (ha₀ : InPatch P.edge a₀) :
    TraceData 120 (P.loc b - P.loc₀ b)
      (fun a => boundary b P.g a - P.loc₀ b (tx 0 a)) a₀ := by
  have good {a : V 3} (ha : InPatch P.edge a) : P.Patch (tx 0 a) := ⟨by simp, ha⟩
  constructor
  · intro a ha
    filter_upwards [ha.ev ha₀.eventually,P.sky] with i ha sky
    have hc : ContinuousAt (fun y => P.loc₀ b (tx y a)) 0 :=
      ((good ha).reg₀ b).cd.continuousAt.comp (x := 0)
        (continuousAt_id.tx continuousAt_const)
    exact (sky.boundary_lim b ha).sub hc.continuousWithinAt
  · intro z hz hp
    have h : P.Site z (tx 0 a₀) := ⟨good ha₀,hz,hp⟩
    refine ⟨((h.reg b).and (h.ref b)).mono fun h =>
      (h.1.cd.sub h.2.cd).of_le (by decide), ?_⟩
    refine .trans (.of_le (.of_forall (mul_nonneg (Real.sqrt_nonneg _) (jnorm_nonneg ..)))
      ?_) h.bdd
    filter_upwards [h.reg b,h.ref b,h.err b,hp] with i hr hr₀ he hp
    have heq : pd 0 (P.loc b - P.loc₀ b) =ᶠ[𝓝 z] pd 0 (P.loc b) - pd 0 (P.loc₀ b) := by
      filter_upwards [hr.cd.eventually (by decide),hr₀.cd.eventually (by decide)]
        with y hy hy₀
      exact pd_sub (hy.differentiableAt (by decide)) (hy₀.differentiableAt (by decide))
    rw [cnorm_congr hp heq]
    exact (mul_le_mul_of_nonneg_left (cnorm_mono (by decide : 121 ≤ 180))
      (Real.sqrt_nonneg _)).trans he.normal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Scale} {p : Hy (E → V 4)} {p₀ : E → V 4} {x : Hy E} {x₀ : E}

theorem View.rate [Wedge.Chart] (h : P.View s.lam p p₀ x x₀) (b : Bool) :
    Est s 120 2 x (fun y => P.loc b (p y) - boundary b P.g (sp (p y))) := by
  have he := (trace_data b h.patch.good).estimate h.sc
  have hs := h.sc.vertical ((h.patch.reg₀ b).cd.of_le (by decide))
  exact (he.add hs.weak).congr (.of_forall (.of_forall fun _ =>
    (by dsimp only; rw [Pi.sub_apply, sub_sub_sub_comm, sub_add_cancel])))

def move (P : Params) (b : Bool) : Hy (V 2 → V 2) := moved P.g b b P.τ

variable {a : Hy (V 2)} {a₀ : V 2}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.NearJet.pc_jac {n m k j : ℕ} {f : Hy (V n → V m)} {f₀ : V n → V m}
    {x : Hy (V n)} {x₀ : V n} (hf : NearJet k f f₀ x x₀) (hle : j+1 ≤ k) :
    NearJet j (jacmat f) (jacmat f₀) x x₀ :=
  show NearJet j (fun y i a => jacmat f y i a) (fun y i a => jacmat f₀ y i a) x x₀ from
    .pi hf.point fun i => .pi hf.point fun a => (hf.pd a hle).apply i

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI]

theorem move_near (P : Params) (b : Bool) (ha : Near (𝓝 a₀) a) :
    NearJet 120 (P.move b) (fun y => y) a a₀ ∧
    Ev (∀ᶠ z in 𝓝 a, P.seamAngle (theta b z) ∈ (sph.stereo b).source) := by
  have hj := (P.seamAngle_tends b a₀).nearJet ha
  have hd : sph.denom b (sph.param b a₀) ≠ 0 := by
    rw [sph.denom_param]
    exact (sph.factor_pos _).ne'
  refine ⟨(hj.post (sph.contDiffAt_proj _ _ hd)).congr
    (.of_forall (.of_forall fun _ => rfl)) (.of_forall (sph.proj_param _)), ?_⟩
  exact hj.pc_eventually ((sph.contDiff_denom b 0).continuous.continuousAt.eventually_ne hd)

-- At the seam, angular pull with a round cut as boundary value.

theorem View.seam_metric (h : P.View s.lam p p₀ x x₀) (b : Bool)
    {a : Hy (E → V 2)} {a₀ : E → V 2} (ha : NearJet 119 a a₀ x x₀)
    (he : Ev (∀ᶠ y in 𝓝 x, sp (p y) = tx P.τ (P.move b (a y)))) :
    Est s 119 2 x (fun y =>
      pull (σ (P.loc b (p y))) (jacmat (P.move b) (a y)) - qStereo (a y)) := by
  have hm := P.move_near b ha.near
  have hj := (ha.andThen (hm.1.pc_jac (by decide))).est s
  have hp : Est s 119 2 x (fun y => σ (P.loc b (p y)) - screen b P.g (sp (p y))) :=
    .matrix fun i j => ((h.rate b).elem i.succ.succ j.succ.succ).low
  refine ((hj.transpose.mm hp).mm hj).congr ?_
  filter_upwards [P.sky3, hm.2, ha.cd, he, h.sc.jet.pc_eventually h.patch.eventually]
    with i hi hm hc he hg
  filter_upwards [hc.continuousAt.eventually hm, he, hg] with y hm he hg
  have hn : ‖P.move b (a y)‖ < 2 := by simpa only [he,sp_tx] using hg.good.ang
  have hu : pull (screen b P.g (sp (p y))) (jacmat (P.move b) (a y)) = qStereo (a y) := by
    rw [he]
    exact hi.pull_screen b (c := b) P.seam_label ⟨hm,hn⟩
  rw [← hu, ← sub_pull]
  rfl

end Params

/-! ## Raw Schouten estimates -/

private theorem unweight {s : Scale} {d : ℤ} {w v : Hy ℝ}
    (hw : s.power d ≲ w) (h : w*v ≲ 1) : v ≲ s.power (-d) := by
  by_contra hn
  have hn : s.power (-d) ≺ v := hn
  -- Instead of multiplying out an inverse of w, use strict comparison.
  refine (hw.mul_strict hn (hw.nz ((s.power_pos d).mono fun h => h.ne'))) (h.trans ?_)
  apply Bound.of_ev_eq
  filter_upwards [s.power_add d (-d), s.power_zero] with i hi hj
  rw [← hi, add_neg_cancel, hj]

namespace Params.View

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Params}
    {s : Scale} {p : Hy (E → V 4)} {p₀ : E → V 4} {x : Hy E} {x₀ : E}
    (h : P.View s.lam p p₀ x x₀)
include h

theorem like2 : s.power 2 ≐ √(p x 0) :=
  (SameOrder.of_ev_eq s.power_sqrt).trans h.sc.like_sqrt.symm

theorem like6 : s.power 6 ≐ p x 0 * √(p x 0) :=
  (SameOrder.of_ev_eq (s.power_add 4 2)).trans
    (((SameOrder.of_ev_eq s.power_raw).trans h.sc.like.symm).mul h.like2)

theorem eta_bound : s.power 3 ≲ η (p x 0) ^ 9 := by
  by_contra hn
  have hn : η (p x 0) ^ 9 ≺ s.power 3 := hn
  apply hn.mul hn
  calc
    _ ≐ s.power 6 := (SameOrder.of_ev_eq (s.power_add 3 3)).symm
    _ ≐ p x 0 * √(p x 0) := h.like6
    _ ≲ η (p x 0) ^ 9 * η (p x 0) ^ 9 := by
      apply Bound.of_abs_le
      filter_upwards [h.site.pos,h.site.good] with i hi hz
      have hp := (η_pos (p x 0)).le
      have hh : η (p x 0) ≤ 1 := by
        by_contra! hn
        exact (one_le_pow₀ hn.le (n := 16)).not_gt (by rw [η_pow hi]; exact hz.height.2)
      calc
        _ = p x 0 * √(p x 0) := abs_of_nonneg (mul_nonneg hi.le (Real.sqrt_nonneg _))
        _ = η (p x 0) ^ (16+8) := by rw [pow_add, η_pow hi, η_pow_eight hi]
        _ ≤ η (p x 0) ^ (9+9) := pow_le_pow_of_le_one hp hh (by decide)
        _ ≤ _ := by rw [pow_add]; exact le_abs_self _

variable [Wedge.Chart]

private theorem residual (b : Bool) (M : Field → V 4 → F) {d : ℤ}
    (hc : ∀ {g z}, Regular g z → ContDiffAt ℝ 121 (M g) z)
    (hb : cnorm 180 (M (P.loc b) - M (P.loc₀ b)) (p x) ≲ s.power d) :
    Est s 120 d x (fun y => M (P.loc b) (p y) - M (P.loc₀ b) (p y)) :=
  Est.of_jet
    (h.sc.pull (f := M (P.loc b) - M (P.loc₀ b))
      (((h.site.reg b).and (h.site.ref b)).mono fun h =>
        ((hc h.1).sub (hc h.2)).of_le (by decide)))
    (.trans (.of_le (.of_forall (jnorm_nonneg ..))
      (.of_forall (cnorm_mono (by decide)))) hb)

private theorem component (b : Bool) (M : Field → V 4 → F) {d : ℤ} (hd : 0 ≤ d)
    (hc : ∀ {g z}, Regular g z → ContDiffAt ℝ 121 (M g) z)
    {w : Hy ℝ} (hw : s.power d ≲ w) (hp : Ev (0 ≤ w))
    (he : Ev (w * cnorm 180 (M (P.loc b) - M (P.loc₀ b)) (p x) ≤ P.errorSize (p x))) :
    Est s 120 (-d) x (fun y => M (P.loc b) (p y)) := by
  have hs := (h.sc.jet.post ((hc (h.patch.reg₀ b)).of_le (by decide))).est s
  refine ((h.residual b M hc ?_).add (hs.weak (neg_nonpos.mpr hd))).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
  exact unweight hw
    (.trans (.of_le (hp.mono fun hp => mul_nonneg hp (jnorm_nonneg ..)) he) h.site.bdd)

theorem est_yy (b : Bool) :
    Est s 120 (-6) x (fun y => Syy (P.loc b) (p y)) :=
  h.component b Syy (by decide) Regular.cd_yy h.like6.1
    (h.site.pos.mono fun hp => mul_nonneg hp.le (Real.sqrt_nonneg _))
    ((h.site.err b).mono fun h => h.yy)

theorem est_ya (b : Bool) :
    Est s 120 (-3) x (fun y => Sya (P.loc b) (p y)) :=
  h.component b Sya (by decide) Regular.cd_ya h.eta_bound
    (.of_forall (pow_nonneg (η_pos _).le _))
    ((h.site.err b).mono fun h => h.ya)

theorem est_aa (b : Bool) :
    Est s 120 0 x (fun y => Saa (P.loc b) (p y)) :=
  h.component b Saa (d := 0) le_rfl Regular.cd_aa (.of_ev_eq s.power_zero)
    (.of_forall zero_le_one) ((h.site.err b).mono fun h => (one_mul _).le.trans h.aa)

theorem est_trace [Wedge.RefAPI] (b : Bool) :
    Est s 120 2 x (fun y => trS (P.loc b) (p y) - 1) := by
  have hs := h.sc.vertical (h.patch.reg₀ b).cd_trS
  refine ((h.residual b trS Regular.cd_trS ?_).add hs.weak).congr ?_
  · refine .trans (.of_le (.of_forall (jnorm_nonneg ..)) (h.site.trace b))
      ((h.site.bdd.mul h.like2.2).trans (.of_ev_eq (.of_forall (one_mul _))))
  · filter_upwards [h.sc.jet.pc_eventually h.patch.eventually] with i hi
    filter_upwards [hi] with y hy
    have hp : P.Patch (tx 0 (sp (p y))) := ⟨by simp,hy.good⟩
    have ht : trS (P.loc₀ b) (tx 0 (sp (p y))) = 1 :=
      Wedge.RefAPI.tr_scri (hp.strip b).zone rfl
    rw [ht, sub_add_sub_cancel]

end Params.View

end Past.Collar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
