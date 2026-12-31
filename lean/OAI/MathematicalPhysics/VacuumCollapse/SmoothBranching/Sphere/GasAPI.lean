module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.FrameRot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Pulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Brightness in spherical panels

Two API contracts:

* `DisplayAPI`: construction of spherical solutions in a coordinate panel
  from radial fields satisfying the Pulse equations. This has applications
  to both the self-similar region (Xb; V.C5) and the caps (Io; CLK S1, S8).
  We also get extension through conformal infinity of the rescaled Riemann
  tensor under a mass hypothesis.
* `PlayAPI`: two tools to handle gas transport and stress in spherical
  backgrounds with possibly nonspherical brightness. One is an integral formula
  for the stress tensor pulled back to a `View` frame. The other is a characteristic
  equation on self-similar backgrounds, in the frame momentum coordinates of a
  `Panel`. See also Ab and V.C6.

This file also proves basic accompanying facts, e.g. applicability of `PlayAPI`
to I and E of a `Stage`, and it provides further API on the momentum coordinates:

* `View` gives algebra of a frame for the metric form of a spherical panel;
  in particular, nonzero spatial momenta can be described using `momentum`
  and `pole` rays.
* Inverse coordinate functions for momentum, and a smoothness criterion.
* Application to the spherical brightness rule `ArcRoot`, determining
  a physical square root of brightness from a radial profile in an angular
  momentum frame.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar Render.Gas MeasureTheory
open Real (exp)

/-! ## From radial fields to spherical solutions -/

/-- Physical metric where `Ω ≠ 0`. -/
def exposed (G : Met) (Ω : V 4 → ℝ) : Met :=
  fun x => (Ω x)⁻¹ ^ 2 • G x

section

variable (n : ℕ) (P : Panel) (p : Pulse)
variable (G : Met) (Ω : V 4 → ℝ) (B : V 4 → V 3 → ℝ)
variable (t : ℝ × ℝ) (g : SO)

/-- A display of a radial Pulse (normalization `ν=0`) in spacetime, as a germ
at a point. The squared angular scale in the unphysical metric `G` is `F²`;
thus with `Ω = F * R` the physical metric is as specified by the Pulse.
`B` is a (possibly signed) physical brightness square root.
Panel hypotheses here refer only to a neighborhood in the chart `P.map g`. -/
structure Display : Prop where
  order : 2 ≤ n
  regular : P.RegularAt (n+1 : ℕ) t g
  radial : p.BaseRegular n t
  chart :
    ∃ (σ : ℝ) (F : V 4 → ℝ), ContDiffAt ℝ n F (center4 t) ∧
      ∀ᶠ z in 𝓝 (center4 t),
        let T := head2 z
        let x := P.map g z
        let A := P.frame T (g * SO.r (tail2 z))
        Ω x = F z * p.R T ∧
        View (G x) A (p.q T) (F z ^ 2) σ ∧
        ArcRoot A (p.q T) σ (B x) (p.f T)

structure Display.Facts : Prop where
  metric : ContDiffAt ℝ n G (P.atFrame t g)
  sliced : Sliced (G (P.atFrame t g))
  factor : ContDiffAt ℝ n Ω (P.atFrame t g)
  factor_zero : Ω (P.atFrame t g) = 0 ↔ p.R t = 0
  gas : ∀ k, k ≠ 0 → ContDiffAt ℝ n (Function.uncurry B) (P.atFrame t g, k)
  homo : Homo (-2) (B (P.atFrame t g))
  transport : p.Law 0 t → ∀ k, k ≠ 0 → liouville G B (P.atFrame t g) k = 0

structure Display.Physical : Prop where
  ricci : Coord.ricci (exposed G Ω) (P.atFrame t g) =
    tensor (exposed G Ω (P.atFrame t g)) (B (P.atFrame t g) ^ 2)
  einstein : Coord.einstein (exposed G Ω) (P.atFrame t g) =
    tensor (exposed G Ω (P.atFrame t g)) (B (P.atFrame t g) ^ 2)
  bright : ∀ z, p.f t z ≠ 0 → Coord.ricci (exposed G Ω) (P.atFrame t g) ≠ 0

end

class DisplayAPI : Prop where
  facts {n P p G Ω B t g} :
    Display n P p G Ω B t g → Display.Facts n P p G Ω B t g
  physical {n P p G Ω B t g} :
    Display n P p G Ω B t g → p.R t ≠ 0 → (∀ᶠ t' in 𝓝 t, p.Solves 0 t') →
      Display.Physical P p G Ω B t g
  extension {n P p G Ω B t g} : Display n P p G Ω B t g →
    ∀ {M : ℝ × ℝ → ℝ}, ContDiffAt ℝ n M t →
    (∀ᶠ t' in 𝓝 t, p.R t' ≠ 0 → p.Solves 0 t' ∧ 1 - M t' * p.R t' = p.A t') →
    ∃ D, ContDiffAt ℝ n D (P.atFrame t g) ∧
      ∀ᶠ x in 𝓝 (P.atFrame t g), Ω x ≠ 0 → D x = Ω x • Coord.riemann (exposed G Ω) x

namespace Display
export DisplayAPI (facts physical extension)
end Display

/-! ## Polar integration in a frame -/

def polarW (θ z : ℝ) : V 2 := SO.rot2 θ *ᵥ ax z

def arcKernel (A : Mat 4 4) (q σ : ℝ) (B : V 3 → ℝ) (w : V 2) : Mat 4 4 :=
  B (momentum A q σ w) • vecMulVec (arcCov q w) (arcCov q w)

def polarKernel (A : Mat 4 4) (q σ : ℝ) (B : V 3 → ℝ) (θ z : ℝ) : Mat 4 4 :=
  z • arcKernel A q σ B (polarW θ z)

open scoped Real

structure PolarFacts (G A : Mat 4 4) (q r σ : ℝ) (B : V 3 → ℝ) : Prop where
  integrable : Integrable (arcKernel A q σ B)
  tensor_arc : pull (tensor G B) A = r⁻¹ • ∫ w, arcKernel A q σ B w
  polar_integrable : IntegrableOn (Function.uncurry (polarKernel A q σ B)) (Ioc (-π) π ×ˢ Ioi 0)
  polar_slice (θ) : IntegrableOn (polarKernel A q σ B θ) (Ioi 0)
  tensor_polar : pull (tensor G B) A =
    r⁻¹ • ∫ θ in Ioc (-π) π, ∫ z in Ioi 0, polarKernel A q σ B θ z
  tensor_polar' : pull (tensor G B) A =
    r⁻¹ • ∫ z in Ioi 0, ∫ θ in Ioc (-π) π, polarKernel A q σ B θ z

/-! ## Transport on a self-similar panel -/

namespace Panel

variable (P : Panel) (q : ℝ → ℝ)

def rayDir (σ : ℝ) (t : ℝ × ℝ) (g : SO) (z : ℝ) : V 3 :=
  dir (momentum (P.frame t g) (q t.2) σ (ax z))

/-- Speed normalization relating product-frame and Cartesian characteristic
vector fields. May be negative (panel of opposite orientation). -/
def speed (t : ℝ × ℝ) (g : SO) (z : ℝ) : ℝ :=
  (P.frame t g *ᵥ arcVel (q t.2) (ax z)) 0 / rad (P.atFrame t g)

structure Station (σ : ℝ) (G : Met) (y : ℝ) : Prop where
  similar : P.Similar
  cd_q : ContDiffAt ℝ 1 q y
  regular : ∀ s g, P.RegularAt 2 (s, y) g
  metric : ∀ s g, ContDiffAt ℝ 1 G (P.atFrame (s, y) g)
  ne : ∀ s g, P.atFrame (s, y) g ≠ 0
  chart : ∀ᶠ y' in 𝓝 y, ∀ s g, ∃ r,
    View (G (P.atFrame (s, y') g)) (P.frame (s, y') g) (q y') r σ

/-- A path of radial label `y`, angular parameter `u` (so the frame is
`g * SO.arc u`), and signed transverse momentum `z`. Characteristic equation
at time `τ`; similarity time velocity `a`. -/
structure Advects (y u z : ℝ → ℝ) (τ a : ℝ) : Prop where
  dy : HasDerivAt y (a * (q (y τ) + z τ ^ 2 / 2)) τ
  du : HasDerivAt u (a * z τ) τ
  dz : HasDerivAt z (a * deriv q (y τ) * z τ) τ

end Panel

class PlayAPI : Prop where
  polar {G A q r σ} {B : V 3 → ℝ} :
    View G A q r σ → Homo (-4) B → (∀ k, k ≠ 0 → ContinuousAt B k) →
      PolarFacts G A q r σ B
  path {P : Panel} {q σ G y u z τ a} {s : ℝ → ℝ} :
    Panel.Advects q y u z τ a → P.Station q σ G (y τ) → HasDerivAt s a τ → ∀ g : SO,
      let t h := (s h, y h)
      let R h := g * SO.arc (u h)
      let X h := P.atFrame (t h) (R h)
      let k h := P.rayDir q σ (t h) (R h) (z h)
      HasDerivAt (fun h => (X h, k h))
        ((a * P.speed q (t τ) (R τ) (z τ)) •
          (rad (X τ) • tang (G (X τ)) (k τ), turn (G (X τ)) (jet G (X τ)) (k τ))) τ
  rate_zero {P : Panel} {q σ G} {t : ℝ × ℝ} :
    P.Station q σ G t.2 → q t.2 = 0 → ∀ g,
      let x := P.atFrame t g
      let k := P.rayDir q σ t g 0
      P.speed q t g 0 * rate (G x) (jet G x) (dir x) k / 2 = 1 - 2 * deriv q t.2
  reduced_deriv {P : Panel} {q σ G y u z τ a} {U : V 4 → V 3 → ℝ} {g : SO} :
    Panel.Advects q y u z τ a → P.Station q σ G (y τ) →
    (∀ (b : ℝ), 0 < b → ∀ x, x ≠ 0 → U (b • x) = U x) →
    let R h := g * SO.arc (u h)
    let x := P.atFrame (0, y τ) (R τ)
    let k := P.rayDir q σ (0, y τ) (R τ) (z τ)
    let H h := P.reduced q σ U (y h) (R h) (z h)
    DifferentiableAt ℝ (Function.uncurry U) (x, k) → transport G U x k = 0 →
      HasDerivAt H (a * 2 * H τ) τ

namespace View
export PlayAPI (polar)
end View

namespace Panel.Advects
export PlayAPI (path reduced_deriv)
end Panel.Advects

namespace Panel.Station
export PlayAPI (rate_zero)
end Panel.Station

/-! ## Momentum coordinates -/

section coordinates
open scoped RealArith

variable {G A : Mat 4 4} {q r σ : ℝ}

private theorem null_cases (k : V 4) (h : bil (baseMat q)⁻¹ k k = 0) :
    (∃ (c : ℝ) (w : V 2), k = c • arcCov q w) ∨
    (∃ (c : ℝ), k = c • poleCov) := by
  induction k using pack4_cases with
  | _ a b w =>
    rw [bil_inv_baseMat] at h
    by_cases hb : b = 0
    · subst b
      have hz : w = 0 := dotProduct_self_eq_zero.mp (by rarith [h])
      exact .inr ⟨-a, by rw [hz, poleCov, smul_pack4]; simp⟩
    · refine .inl ⟨-b, (-b)⁻¹ • w, ?_⟩
      rw [arcCov, smul_dotProduct, dotProduct_smul, smul_pack4,
        smul_inv_smul₀ (neg_ne_zero.mpr hb), neg_mul_neg, mul_one, smul_eq_mul, smul_eq_mul]
      congr 1
      field_simp
      rarith [h]

/-- Past-raising null covector expressed in product coordinates (with orientation
adjusted so its raising is future w.r.t. the product orientation). -/
def into (G A : Mat 4 4) (σ : ℝ) (p : V 3) : V 4 :=
  (-σ) • (Aᵀ *ᵥ wav G p)

def arcC (G A : Mat 4 4) (σ : ℝ) (p : V 3) : ℝ := -into G A σ p 1

def arcW (G A : Mat 4 4) (σ : ℝ) (p : V 3) : V 2 :=
  (arcC G A σ p)⁻¹ • tail2 (into G A σ p)

/-! ## Momentum rays -/

private theorem scale_pos {u v : V 4} (hu : Wav G u) (hv : Wav G v)
    {c : ℝ} (e : u = c • v) : 0 < c := by
  have h := hu.neg
  rw [e, mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
  exact pos_of_mul_neg_left h hv.neg.le

namespace View

variable (h : View G A q r σ) {p : V 3}
include h

theorem raise_outCov (k : V 4) :
    G⁻¹ *ᵥ outCov A σ k = (-σ * r⁻¹) • (A *ᵥ (baseMat q)⁻¹ *ᵥ k) := by
  rw [h.raise, transpose_outCov _ _ h.det, mulVec_smul, mulVec_smul, smul_smul,
    _root_.mul_comm _ (-σ)]

private theorem outWav {k : V 4}
    (hn : bil (baseMat q)⁻¹ k k = 0)
    (hs : 0 < σ * (A *ᵥ (baseMat q)⁻¹ *ᵥ k) 0) :
    Wav G (outCov A σ k) where
  null := by
    rw [h.bil_inv, transpose_outCov _ _ h.det, bil_smul_left, bil_smul_right, hn]
    simp
  neg := by
    rw [h.raise_outCov, Pi.smul_apply, smul_eq_mul]
    rarith [mul_pos hs (inv_pos.mpr h.pos)]

theorem pole_pos : 0 < σ * (A *ᵥ poleVel) 0 := by
  rw [poleVel, ← single_pack4_one, mulVec_single_one]
  exact h.orient

theorem arc_pos (w : V 2) : 0 < σ * (A *ᵥ arcVel q w) 0 := by
  have hca : (Cone.ofSlice G).causal (σ • (A *ᵥ arcVel q w)) := by
    rw [← mulVec_smul, arcVel, smul_pack4, h.causal_iff, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    refine ⟨by rarith, by rarith [h.sign], ?_⟩
    rarith [h.sign * (w ⬝ᵥ w), (rad_sq w), sq_nonneg (rad w)]
  exact h.sliced.causal_pos hca (smul_ne_zero h.sign_ne
    (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det) (arcVel_ne q w)))

theorem wav_arc (w : V 2) : Wav G (outCov A σ (arcCov q w)) :=
  h.outWav (null_arcCov q w) (by rw [raise_arcCov]; exact h.arc_pos w)

theorem wav_pole : Wav G (outCov A σ poleCov) :=
  h.outWav (null_poleCov q) (by rw [raise_poleCov]; exact h.pole_pos)

theorem momentum_ne (w : V 2) : momentum A q σ w ≠ 0 := (h.wav_arc w).sp_ne h.sliced

theorem pole_ne : pole A σ ≠ 0 := h.wav_pole.sp_ne h.sliced

theorem wav_momentum (w : V 2) :
    wav G (momentum A q σ w) = outCov A σ (arcCov q w) := ((h.wav_arc w).eq h.sliced).symm

theorem wav_pole_eq :
    wav G (pole A σ) = outCov A σ poleCov := (h.wav_pole.eq h.sliced).symm

theorem aff_momentum (w : V 2) :
    aff G (momentum A q σ w) = (-σ * r⁻¹) * (A *ᵥ arcVel q w) 0 := by
  rw [aff, h.wav_momentum, h.raise_outCov, raise_arcCov]; rfl

theorem tang_momentum (w : V 2) :
    (A *ᵥ arcVel q w) 0 • tang G (momentum A q σ w) = A *ᵥ arcVel q w := by
  have hn := mul_ne_zero (neg_ne_zero.mpr h.sign_ne) (inv_pos.mpr h.pos).ne'
  apply smul_right_injective _ hn
  beta_reduce
  rw [smul_smul, ← h.aff_momentum, ← raise_wav h.sliced (h.momentum_ne w),
    h.wav_momentum, h.raise_outCov, raise_arcCov]

theorem out_into (p : V 3) : outCov A σ (into G A σ p) = wav G p := by
  rw [into, outCov, mulVec_smul, mulVec_mulVec, ← transpose_mul, mat_mul_inv h.det,
    transpose_one, one_mulVec, smul_smul, neg_mul_neg, h.sign, one_smul]

theorem null_into (hp : p ≠ 0) : bil (baseMat q)⁻¹ (into G A σ p) (into G A σ p) = 0 := by
  have e := (wav_spec h.sliced hp).null
  rw [h.bil_inv] at e
  rw [into, bil_smul_left, bil_smul_right, (mul_eq_zero.mp e).resolve_left
    (inv_pos.mpr h.pos).ne', mul_zero, mul_zero]

theorem rays (hp : p ≠ 0) :
    (∃ (c : ℝ) (_ : 0 < c) (w : V 2), p = c • momentum A q σ w) ∨
    (∃ (c : ℝ) (_ : 0 < c), p = c • pole A σ) := by
  have hw := wav_spec h.sliced hp
  have e := (h.out_into p).symm
  rcases null_cases _ (h.null_into hp) with ⟨c, w, hi⟩|⟨c, hi⟩
  · rw [hi, outCov_smul] at e
    exact .inl ⟨c, scale_pos hw (h.wav_arc w) e, w,
      (sp_wav G p).symm.trans (congrArg sp e)⟩
  · rw [hi, outCov_smul] at e
    exact .inr ⟨c, scale_pos hw h.wav_pole e,
      (sp_wav G p).symm.trans (congrArg sp e)⟩

variable {c : ℝ}

theorem into_momentum (hc : 0 ≤ c) (w : V 2) :
    into G A σ (c • momentum A q σ w) = c • arcCov q w := by
  rw [into, wav_smul _ _ hc, mulVec_smul, h.wav_momentum, transpose_outCov _ _ h.det,
    smul_comm _ c, smul_smul (-σ), neg_mul_neg, h.sign, one_smul]

theorem into_pole (hc : 0 ≤ c) :
    into G A σ (c • pole A σ) = c • poleCov := by
  rw [into, wav_smul _ _ hc, mulVec_smul, h.wav_pole_eq, transpose_outCov _ _ h.det,
    smul_comm _ c, smul_smul (-σ), neg_mul_neg, h.sign, one_smul]

theorem c_momentum (hc : 0 ≤ c) (w : V 2) :
    arcC G A σ (c • momentum A q σ w) = c := by
  simp [arcC, h.into_momentum hc, arcCov]

theorem w_momentum (hc : 0 < c) (w : V 2) :
    arcW G A σ (c • momentum A q σ w) = w := by
  rw [arcW, h.c_momentum hc.le, h.into_momentum hc.le, arcCov, smul_pack4, tail2_pack4,
    inv_smul_smul₀ hc.ne']

theorem c_pole (hc : 0 ≤ c) : arcC G A σ (c • pole A σ) = 0 := by
  simp [arcC, h.into_pole hc, poleCov]

theorem c_nonneg (hp : p ≠ 0) : 0 ≤ arcC G A σ p := by
  rcases h.rays hp with ⟨c, hc, w, rfl⟩|⟨c, hc, rfl⟩
  · rw [h.c_momentum hc.le]; exact hc.le
  · rw [h.c_pole hc.le]

theorem c_pos (hp : p ≠ 0) (hc : 0 < arcC G A σ p) :
    arcC G A σ p • momentum A q σ (arcW G A σ p) = p := by
  rcases h.rays hp with ⟨c, hd, w, rfl⟩|⟨c, hd, rfl⟩
  · rw [h.c_momentum hd.le, h.w_momentum hd]
  · exact False.elim <| hc.ne' (h.c_pole hd.le)

theorem c_zero (hp : p ≠ 0) (hc : arcC G A σ p = 0) :
    ∃ c > (0 : ℝ), p = c • pole A σ := by
  rcases h.rays hp with ⟨c, hd, w, rfl⟩|⟨c, hd, rfl⟩
  · rw [h.c_momentum hd.le] at hc
    exact False.elim (hd.ne' hc)
  · exact ⟨c, hd, rfl⟩

theorem c_eq {d : ℝ} {u v : V 2} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (e : c • momentum A q σ u = d • momentum A q σ v) : c = d := by
  have r := congrArg (arcC G A σ) e
  rwa [h.c_momentum hc, h.c_momentum hd] at r

theorem w_eq {d : ℝ} {u v : V 2} (hc : 0 < c) (hd : 0 < d)
    (e : c • momentum A q σ u = d • momentum A q σ v) : u = v := by
  have r := congrArg (arcW G A σ) e
  rwa [h.w_momentum hc, h.w_momentum hd] at r

theorem momentum_ne_pole {d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (w : V 2) :
    c • momentum A q σ w ≠ d • pole A σ := by
  intro e
  have r := congrArg (arcC G A σ) e
  rw [h.c_momentum hc.le, h.c_pole hd] at r
  exact hc.ne' r

theorem dir_momentum_eq {u v : V 2}
    (e : dir (momentum A q σ u) = dir (momentum A q σ v)) : u = v :=
  h.w_eq (inv_pos.mpr <| rad_pos_iff.mpr (h.momentum_ne _))
    (inv_pos.mpr <| rad_pos_iff.mpr (h.momentum_ne _)) e

end View

/-! ## Smoothness via momentum coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}

section

variable (n)

structure SmoothRay (G A : E → Mat 4 4) (q : E → ℝ) (σ : ℝ) (p : E → V 3) (x : E) : Prop where
  metric : ContDiffAt ℝ n G x
  frame : ContDiffAt ℝ n A x
  cq : ContinuousAt q x
  cd : ContDiffAt ℝ n p x
  ne : p x ≠ 0
  view : ∀ᶠ y in 𝓝 x, ∃ r, View (G y) (A y) (q y) r σ

end

namespace SmoothRay
open SmoothBranching.Extensions Sphere.Extensions

variable {G A : E → Mat 4 4} {q : E → ℝ} {p : E → V 3} {x : E}
variable (h : SmoothRay n G A q σ p x)
include h

theorem at_center : ∃ r, View (G x) (A x) (q x) r σ := h.view.self_of_nhds

theorem ev_ne : ∀ᶠ y in 𝓝 x, p y ≠ 0 := h.cd.continuousAt.eventually_ne h.ne

theorem cd_into : ContDiffAt ℝ n (fun y => into (G y) (A y) σ (p y)) x := by
  obtain ⟨_, hv⟩ := h.at_center
  exact (contDiffAt_const (c := -σ)).smul (h.frame.matrix_transpose.matrix_mulVec
    ((cd_wav hv.sliced h.ne).comp x (h.metric.prodMk h.cd) :))

theorem cd_c : ContDiffAt ℝ n (fun y => arcC (G y) (A y) σ (p y)) x :=
  (contDiffAt_pi.mp h.cd_into 1).neg

theorem cd_w (hc : 0 < arcC (G x) (A x) σ (p x)) :
    ContDiffAt ℝ n (fun y => arcW (G y) (A y) σ (p y)) x :=
  (h.cd_c.inv hc.ne').smul h.cd_into.tail2

/-- Near a pole, the coordinates escape to infinity. -/
theorem escape (hc : arcC (G x) (A x) σ (p x) = 0) (M : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ (c : ℝ), 0 < c → ∀ w,
      p y = c • momentum (A y) (q y) σ w → M < rad w := by
  obtain ⟨_, hv⟩ := h.at_center
  obtain ⟨d, hd, e⟩ := hv.c_zero h.ne hc
  have hu := ((contDiffAt_pi.mp h.cd_into 0).continuousAt).eventually_lt
    (h.cd_c.continuousAt.mul (h.cq.sub_const (M^2/2))) (by
      change into (G x) (A x) σ (p x) 0 < arcC (G x) (A x) σ (p x) * _
      rw [hc, zero_mul, e, hv.into_pole hd.le]
      simpa [poleCov] using hd)
  filter_upwards [hu, h.view] with y hy hv'
  obtain ⟨_, hv'⟩ := hv'
  intro c hc w ew
  change into (G y) (A y) σ (p y) 0 < arcC (G y) (A y) σ (p y) * _ at hy
  rw [ew, hv'.into_momentum hc.le, hv'.c_momentum hc.le, Pi.smul_apply, smul_eq_mul,
    mul_lt_mul_iff_right₀ hc, arcCov] at hy
  change q y - (w ⬝ᵥ w)/2 < q y - M^2/2 at hy
  exact lt_of_pow_lt_pow_left₀ 2 (rad_nonneg w) (by rw [rad_sq]; rarith [hy])

/-- Vanishing along a moving momentum near a pole. -/
theorem vanish {B : E → V 3 → ℝ} {M : ℝ}
    (hc : arcC (G x) (A x) σ (p x) = 0)
    (hz : ∀ᶠ y in 𝓝 x, ∀ c > (0 : ℝ), B y (c • pole (A y) σ) = 0 ∧
      ∀ w, M < rad w → B y (c • momentum (A y) (q y) σ w) = 0) :
    ∀ᶠ y in 𝓝 x, B y (p y) = 0 := by
  filter_upwards [h.escape hc M, hz, h.view, h.ev_ne] with y hy hz hv hp
  obtain ⟨_, hv⟩ := hv
  rcases hv.rays hp with ⟨c, hc, w, e⟩|⟨c, hc, e⟩
  · rw [e]; exact (hz c hc).2 _ (hy c hc w e)
  · rw [e]; exact (hz c hc).1

/-- Smoothness test along a moving momentum. -/
theorem smooth {B : E → V 3 → ℝ} {M : ℝ}
    (hz : ∀ᶠ y in 𝓝 x, ∀ c > (0 : ℝ), B y (c • pole (A y) σ) = 0 ∧
      ∀ w, M < rad w → B y (c • momentum (A y) (q y) σ w) = 0)
    (hd : ∀ (c : E → ℝ) (w : E → V 2), ContDiffAt ℝ n c x → ContDiffAt ℝ n w x → 0 < c x →
      ContDiffAt ℝ n (fun y => B y (c y • momentum (A y) (q y) σ (w y))) x) :
    ContDiffAt ℝ n (fun y => B y (p y)) x := by
  obtain ⟨_, hv⟩ := h.at_center
  rcases (hv.c_nonneg h.ne).eq_or_lt with hc|hc
  · exact contDiffAt_const.congr_of_eventuallyEq (h.vanish hc.symm hz)
  · refine (hd _ _ h.cd_c (h.cd_w hc) hc).congr_of_eventuallyEq ?_
    filter_upwards [h.view, h.ev_ne, h.cd_c.continuousAt.eventually (lt_mem_nhds hc)] with y hv hp hc
    obtain ⟨_, hv⟩ := hv
    rw [hv.c_pos hp hc]

end SmoothRay

/-! ## Radial profile -/

/-- Construct a physical square root of brightness. -/
def arcImage (G A : Mat 4 4) (σ : ℝ) (f : ℝ → ℝ) (p : V 3) : ℝ :=
  f (rad (arcW G A σ p)) / (arcC G A σ p * rad (arcW G A σ p))^2 / √Real.pi

@[simp] theorem arcImage_zero (G A : Mat 4 4) (σ : ℝ) (f : ℝ → ℝ) :
    arcImage G A σ f 0 = 0 := by simp [arcImage, arcC, into]

theorem View.image (h : View G A q r σ) (f : ℝ → ℝ) :
    ArcRoot A q σ (arcImage G A σ f) f where
  arc hc w := by rw [arcImage, h.w_momentum hc, h.c_momentum hc.le]
  radial hc := by simp [arcImage, h.c_pole hc.le]

namespace ArcRoot

variable {B C : V 3 → ℝ} {f : ℝ → ℝ}
variable (h : ArcRoot A q σ B f) (v : View G A q r σ)
include h v

theorem unique (h' : ArcRoot A q σ C f) {p : V 3} (hp : p ≠ 0) : B p = C p := by
  rcases v.rays hp with ⟨c, hc, w, rfl⟩|⟨c, hc, rfl⟩
  · rw [h.arc hc, h'.arc hc]
  · rw [h.radial hc, h'.radial hc]

theorem ext_fun (h' : ArcRoot A q σ C f) (hz : B 0 = C 0) : B = C := by
  funext p
  by_cases hp : p = 0
  · exact hp ▸ hz
  · exact h.unique v h' hp

theorem eq_image (hz : B 0 = 0) : B = arcImage G A σ f :=
  h.ext_fun v (v.image f) (by simp [hz])

theorem of_agree (he : ∀ p, p ≠ 0 → C p = B p) : ArcRoot A q σ C f where
  arc hc w := by rw [he _ (smul_ne_zero hc.ne' (v.momentum_ne _)), h.arc hc]
  radial hc := by rw [he _ (smul_ne_zero hc.ne' v.pole_ne), h.radial hc]

theorem nonneg (hn : ∀ z, 0 < z → 0 ≤ f z) {p : V 3} (hp : p ≠ 0) : 0 ≤ B p := by
  rcases v.rays hp with ⟨c, hc, w, rfl⟩|⟨c, hc, rfl⟩
  · rw [h.arc hc]
    rcases (rad_nonneg w).eq_or_lt with he|hp
    · simp [← he]
    have := hn _ hp
    positivity
  · rw [h.radial hc]

theorem homo : Homo (-2) B := by
  intro d p hd hp
  rcases v.rays hp with ⟨c, hc, w, rfl⟩|⟨c, hc, rfl⟩
  · rw [smul_smul, h.arc (mul_pos hd hc), h.arc hc]
    simp only [_root_.zpow_neg, zpow_ofNat, mul_pow, div_eq_mul_inv, mul_inv]
    ring
  · rw [smul_smul, h.radial (mul_pos hd hc), h.radial hc, mul_zero]

omit v in
theorem mul_left (a : ℝ) :
    ArcRoot A q σ (fun p => a * B p) (fun z => a * f z) where
  arc hc w := by rw [h.arc hc, ← mul_div_assoc, ← mul_div_assoc]
  radial hc := by rw [h.radial hc, mul_zero]

omit v in
theorem vanishing {M : ℝ} (hz : ∀ z, M < z → f z = 0) (c : ℝ) (hc : 0 < c) :
    B (c • pole A σ) = 0 ∧ ∀ w, M < rad w → B (c • momentum A q σ w) = 0 :=
  ⟨h.radial hc, fun w hw => by rw [h.arc hc, hz _ hw]; simp⟩

end ArcRoot

theorem SmoothRay.arc {G A : E → Mat 4 4} {q : E → ℝ} {p : E → V 3} {x : E}
    (h : SmoothRay n G A q σ p x)
    {B : E → V 3 → ℝ} {f : E → ℝ → ℝ} {M : ℝ}
    (ha : ∀ᶠ y in 𝓝 x, ArcRoot (A y) (q y) σ (B y) (f y))
    (hz : ∀ᶠ y in 𝓝 x, ∀ z, M < z → f y z = 0)
    (hd : ∀ w : E → V 2, ContDiffAt ℝ n w x →
      ContDiffAt ℝ n (fun y => f y (rad (w y)) / rad (w y)^2) x) :
    ContDiffAt ℝ n (fun y => B y (p y)) x := by
  refine h.smooth ((ha.and hz).mono fun _ hy => hy.1.vanishing hy.2) ?_
  intro c w dc dw hc
  have d := ((hd w dw).div (dc.pow 2) (pow_ne_zero _ hc.ne')).div_const √Real.pi
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [ha, dc.continuousAt.eventually (lt_mem_nhds hc)] with y h hc
  rw [Pi.div_apply]
  simp only [h.arc hc, mul_pow, div_eq_mul_inv, mul_inv]
  ring

/-! ## Chart changes -/

section

variable {G₀ G₁ M : Mat 4 4} {τ : ℝ}

theorem View.post (h : View G₁ A q r σ)
    {d : ℝ} (ht : Transfer G₀ M τ G₁ d) :
    View G₀ (M * A) q (d*r) (τ*σ) where
  pos := mul_pos ht.pos h.pos
  eqn := by rw [pull_mul, ht.eqn, smul_pull, h.eqn, smul_smul]
  sliced := ht.ambient
  sign := by rw [mul_mul_mul_comm, ht.sign, h.sign, mul_one]
  orient := by
    have he := (ht.causal_iff _).mpr h.causal_y
    rw [mulVec_smul, smul_smul, mulVec_mulVec] at he
    have hd : (M * A).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero ht.det h.det
    have hz := ht.ambient.causal_pos he (smul_ne_zero (mul_ne_zero ht.sign_ne h.sign_ne)
      (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hd) poleVel_ne))
    rw [← single_pack4_one, mulVec_single_one] at hz
    exact hz

theorem View.cross_momentum (h : View G₁ A q r σ) {c : ℝ} (hc : 0 ≤ c) (w : V 2) :
    cross G₁ M τ (c • momentum A q σ w) = c • momentum (M * A) q (τ*σ) w := by
  rw [cross, wav_smul _ _ hc, h.wav_momentum, momentum, outCov_mul_left, mulVec_smul,
    smul_comm τ c, ← mulVec_smul, outCov, outCov, smul_smul τ, mul_neg, sp_smul]

theorem View.cross_pole (h : View G₁ A q r σ) {c : ℝ} (hc : 0 ≤ c) :
    cross G₁ M τ (c • pole A σ) = c • pole (M * A) (τ*σ) := by
  rw [cross, wav_smul _ _ hc, h.wav_pole_eq, pole, outCov_mul_left, mulVec_smul,
    smul_comm τ c, ← mulVec_smul, outCov, outCov, smul_smul τ, mul_neg, sp_smul]

theorem ArcRoot.pre {B : V 3 → ℝ} {f : ℝ → ℝ}
    (h : ArcRoot (M * A) q (τ * σ) B f) (v : View G₁ A q r σ) :
    ArcRoot A q σ (fun p => B (cross G₁ M τ p)) f where
  arc hc w := by rw [v.cross_momentum hc.le, h.arc hc]
  radial hc := by rw [v.cross_pole hc.le, h.radial hc]

end

end coordinates

/-! ## Frame relations for polar coordinates -/

theorem polar_rel (g : SO) (θ : ℝ) : SO.rel g (g * SO.phase θ) = SO.rot2 θ := by
  rw [SO.rel, SO.phase_up, ← Matrix.mul_assoc, SO.down_mul_up, Matrix.one_mul]

theorem polar_ortho (θ : ℝ) : (SO.rot2 θ)ᵀ * SO.rot2 θ = 1 := by
  rw [← polar_rel 1 θ, SO.ortho_rel (SO.phase_ang 1 θ).symm]

theorem dot_polarW (θ z : ℝ) : polarW θ z ⬝ᵥ polarW θ z = z^2 := by
  rw [polarW, ortho_dot _ (polar_ortho θ), dot_ax, ax_zero, sq]

theorem rad_polarW (θ z : ℝ) : rad (polarW θ z) = |z| := by
  rw [polarW, ortho_rad _ (polar_ortho θ), rad_ax_abs]

theorem polarW_zero_slot (θ z : ℝ) : polarW θ z 0 = Real.cos θ * z := by
  unfold polarW mulVec
  rw [dot_ax]
  rfl

theorem polarW_one_slot (θ z : ℝ) : polarW θ z 1 = Real.sin θ * z := by
  unfold polarW mulVec
  rw [dot_ax]
  rfl

theorem polarW_pi (z : ℝ) : polarW π z = ax (-z) := by
  rw [polarW, SO.rot2_pi, neg_mulVec, one_mulVec, ← neg_one_smul ℝ, smul_ax, neg_one_mul]

namespace Panel

variable {P : Panel} {t : ℝ × ℝ} {g : SO} {z : ℝ}

theorem atFrame_phase (θ : ℝ) :
    P.atFrame t (g * SO.phase θ) = P.atFrame t g :=
  atFrame_congr (SO.phase_ang g θ)

namespace RegularAt

theorem frame_phase (h : P.RegularAt 1 t g) (θ : ℝ) :
    P.frame t (g * SO.phase θ) = P.frame t g * angBlock (SO.rot2 θ) := by
  rw [← polar_rel g θ, frame_rel (SO.phase_ang g θ).symm h.smooth.differentiableAt_one]

theorem momentum_phase (h : P.RegularAt 1 t g) (q σ θ z : ℝ) :
    momentum (P.frame t (g * SO.phase θ)) q σ (ax z) =
    momentum (P.frame t g) q σ (polarW θ z) := by
  rw [momentum_rel _ _ _ h (SO.phase_ang g θ).symm, polar_rel, polarW]

variable {y : ℝ}

theorem phys_polar (h : P.RegularAt 1 (0, y) g) (q : ℝ → ℝ) (σ : ℝ)
    (U : V 4 → V 3 → ℝ) (θ : ℝ) (hz : z ≠ 0) :
    phys U (P.atFrame (0, y) g) (momentum (P.frame (0, y) g) (q y) σ (polarW θ z)) =
    P.reduced q σ U y (g * SO.phase θ) z / z^4 := by
  rw [reduced, atFrame_phase, h.momentum_phase, mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]

theorem polarKernel_reduced (h : P.RegularAt 1 (0, y) g) (q : ℝ → ℝ) (σ : ℝ)
    (U : V 4 → V 3 → ℝ) (θ z : ℝ) :
    polarKernel (P.frame (0, y) g) (q y) σ (phys U (P.atFrame (0, y) g)) θ z =
    (P.reduced q σ U y (g * SO.phase θ) z / z^3) •
      vecMulVec (arcCov (q y) (polarW θ z)) (arcCov (q y) (polarW θ z)) := by
  by_cases hz : z = 0
  · simp [hz, polarKernel]
  rw [polarKernel, arcKernel, h.phys_polar q _ _ _ hz, smul_smul]
  congr 1
  field_simp

end RegularAt

/-! ## Similarity and speed -/

variable {q : ℝ → ℝ} {G : Met} {σ : ℝ}

theorem Station.view (h : P.Station q σ G t.2) (g : SO) :
    ∃ r, View (G (P.atFrame t g)) (P.frame t g) (q t.2) r σ :=
  h.chart.self_of_nhds t.1 g

theorem Station.rad_rayDir (h : P.Station q σ G t.2) (g : SO) (z : ℝ) :
    rad (P.rayDir q σ t g z) = 1 := by
  obtain ⟨_, v⟩ := h.view g
  exact rad_dir (v.momentum_ne _)

theorem Station.speed_pos (h : P.Station q σ G t.2) (g : SO) (z : ℝ) :
    0 < σ * P.speed q t g z := by
  obtain ⟨_, v⟩ := h.view g
  rw [speed, ← mul_div_assoc]
  exact div_pos (v.arc_pos _) (rad_pos_iff.mpr (h.ne _ g))

theorem Station.speed_ne (h : P.Station q σ G t.2) (g : SO) (z : ℝ) :
    P.speed q t g z ≠ 0 :=
  right_ne_zero_of_mul (h.speed_pos g z).ne'

namespace Similar

variable (h : P.Similar) (hp : P.RegularAt 1 t g)
include h hp

theorem rayDir (q : ℝ → ℝ) (σ z a : ℝ) :
    P.rayDir q σ (t.1+a, t.2) g z = P.rayDir q σ t g z := by
  rw [Panel.rayDir, h.frame hp, momentum_scale, dir_smul (inv_pos.mpr (Real.exp_pos _))]
  rfl

theorem speed (q : ℝ → ℝ) (z a : ℝ) :
    P.speed q (t.1+a, t.2) g z = P.speed q t g z := by
  rw [Panel.speed, h.frame hp, h, smul_mulVec, Pi.smul_apply, smul_eq_mul, rad_smul,
    abs_of_pos (Real.exp_pos _), mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

variable {U : V 4 → V 3 → ℝ} (hu : ∀ (b : ℝ), 0 < b → ∀ x, x ≠ 0 → U (b • x) = U x)
include hu

omit h hp in
private theorem phys_css {b : ℝ} (hb : 0 < b) (x : V 4) (p : V 3) :
    phys U (b • x) (b⁻¹ • p) = b^2 * phys U x p := by
  by_cases hx : x = 0
  · simp [phys, hx]
  rw [phys, phys, hu b hb x hx, dir_smul (inv_pos.mpr hb), rad_smul, rad_smul, abs_of_pos hb,
    abs_of_pos (inv_pos.mpr hb), mul_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_pow, inv_inv]
  field_simp

theorem phys_shift (q σ a : ℝ) (w : V 2) :
    phys U (P.atFrame (t.1+a, t.2) g) (momentum (P.frame (t.1+a, t.2) g) q σ w) =
      exp (-a)^2 * phys U (P.atFrame t g) (momentum (P.frame t g) q σ w) := by
  rw [h, h.frame hp, momentum_scale, phys_css hu (Real.exp_pos _)]

theorem reduced (q : ℝ → ℝ) (σ z : ℝ) :
    P.reduced q σ U t.2 g z = z^4 * (exp t.1 ^ 2 *
      phys U (P.atFrame t g) (momentum (P.frame t g) (q t.2) σ (ax z))) := by
  have he := h.phys_shift hp hu (q t.2) σ (-t.1) (ax z)
  rw [add_neg_cancel, neg_neg] at he
  rw [Panel.reduced, he]

end Similar

end Panel

/-! ## Application to stages -/

namespace Stage.Valid

variable {S : Stage} {n : ℕ} (h : S.Valid n)
include h

theorem cd_metric {x : V 4} (hx : x ≠ 0) :
    ContDiffAt ℝ n (Cyl.met S.g) x :=
  EAlg.mat.contDiff.contDiffAt.comp x (h.g_cd hx)

private theorem lower : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast (le_trans (by decide) h.order)

omit h in
private theorem two_le : 2 ≤ ((n+2 : ℕ) : ℕ∞ω) := by
  exact_mod_cast (show 2 ≤ n+2 by omega)

theorem stationI {y} (hy : y < S.Y - S.h) :
    S.I.Station S.qI 1 (Cyl.met S.g) y where
  similar := S.similarI
  cd_q := (h.qI_cd hy).of_le (one_le n)
  regular _ g := (h.regularI hy g).of_le two_le
  metric _ g := (h.cd_metric (S.atFrameI_ne _ g)).of_le h.lower
  ne _ g := S.atFrameI_ne _ g
  chart := (gt_mem_nhds hy).mono fun _ hy _ g => ⟨_, h.viewI hy g⟩

theorem stationE {x} (hx : x < S.Y - S.c) :
    S.E.Station S.qE (-1) (Cyl.met S.g) x where
  similar := S.similarE
  cd_q := (h.qE_cd hx).of_le (one_le n)
  regular _ g := (h.regularE hx g).of_le two_le
  metric _ g := (h.cd_metric (S.atFrameE_ne _ g)).of_le h.lower
  ne _ g := S.atFrameE_ne _ g
  chart := (gt_mem_nhds hx).mono fun _ hx _ g => ⟨_, h.viewE hx g⟩

end Stage.Valid

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
