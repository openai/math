module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tick

/-!
# Stationary sheets and I poles: results interface

`CSSAPI` stationary formulas on a sheet, including the spherical case.
`PoleAPI` covers both the stationary steering target (`Star`) and
periodic source conditions (`Pole`). Exports rate estimates, transfer,
and the cycles argument of Xe2.

Unless otherwise stated, quantitative rates are *for the given station*
(constant prefactors need not be uniform).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Set Filter Bichar Ultra
open scoped Topology ContDiff FastInstances

section
variable {h : Sheet} {g : Met}

lemma CSS.periodic (hc : h.CSS g) {P : ℝ} (hP : 0 < P) : h.Periodic g P :=
  ⟨hP, hc.steady _, hc.static _⟩

lemma sphere_static (r σ t : ℝ) : (sphere r σ).shift t = sphere r σ := rfl

lemma sphere_r (r σ s : ℝ) (x : V 3) : (sphere r σ).r s x = r := rfl

lemma sphere_p (r σ s : ℝ) (x : V 3) :
    (sphere r σ).p s x = σ • angle x := rfl

lemma sphere_facing (r σ s : ℝ) (x : V 3) :
    (sphere r σ).facing s x = σ := by
  rw [facing, sphere_p, smul_dotProduct, rad_eq_one.mp (rad_angle _), smul_eq_mul, mul_one]

lemma sphere_phase (r σ s : ℝ) (x : V 3) :
    (sphere r σ).phase s x = (r • angle x, σ • angle x) := rfl

lemma sphere_reg (r σ : ℝ) (k : ℕ∞ω) : (sphere r σ).Reg k := by
  intro s x hx
  have hx0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  exact contDiffAt_const.prodMk
    ((contDiffAt_const (c := σ)).smul ((contDiffAt_angle hx0).comp (s, x) contDiffAt_snd))

lemma rad_N : rad N = 1 := by simp [N, rad_eq_one]
lemma rad_hor (i : Fin 2) : rad (hor i) = 1 := by simp [hor, rad_eq_one]

end

/-! ## Stationary -/

/-- Generator written with the wind on a stationary sheet. -/
def generator (h : Sheet) (g : Met) (x : V 3) : V 4 :=
  tx 1 (fderiv ℝ (h.phase 0) x (h.wind g x)).1

structure CSSLaws (h : Sheet) (g : Met) : Prop where
  cd {x : V 3} : rad x = 1 → ContDiffAt ℝ 2 (h.wind g) x
  tang {x : V 3} : rad x = 1 → x ⬝ᵥ h.wind g x = 0
  velocity {x : V 3} : rad x = 1 →
    h.generator g x = tx 1 (Bichar.vel (g (h.pt 0 x)) (h.p 0 x))
  null {x : V 3} : rad x = 1 →
    bil (g (h.pt 0 x)) (h.generator g x) (h.generator g x) = 0
  orth {x : V 3} : rad x = 1 → ∀ v,
    bil (g (h.pt 0 x)) (h.generator g x) (tx 0 (fderiv ℝ (h.phase 0) x v).1) = 0
  step_deriv (s x t) : HasDerivAt (h.step g s x) (h.wind g (h.step g s x t)) t
  orbit {x : V 3} : rad x = 1 → h.wind g x = 0 → h.Orbit g (fun _ => x)
  mult {x : V 3} : rad x = 1 → h.wind g x = 0 →
    ∀ s t, h.m g s x t = Real.exp (h.grav g x * (t-s))
  jac {x v : V 3} {d : ℝ} : rad x = 1 → h.wind g x = 0 → x ⬝ᵥ v = 0 →
    fderiv ℝ (h.wind g) x v = d • v →
    ∀ s t, h.jac g s x t v = Real.exp (d * (t-s)) • v
  round {κ d : ℝ} :
    (∀ x, rad x = 1 → h.wind g x = 0) →
    (∀ x, rad x = 1 → h.grav g x = κ) → |d| = 1 → d * κ < 0 →
    h.Gentle g d |κ| ∧ ∀ j, h.Strict g d j

class CSSAPI : Prop where
  laws {h : Sheet} {g : Met} : h.CSS g → h.CSSLaws g
  sphere_css {r σ : ℝ} {g : Met} :
    0 < r → |σ| = 1 → SteadyMetric g →
    (∀ x, rad x = 1 →
      Regular g (tx 0 (r • x)) ∧
      timeSq g (r • x) = 0 ∧
      ∃ D : ℝ, 0 < D ∧ ∀ v,
        bil (g (tx 0 (r • x))) (tx 1 0) (tx 0 v) = -σ * D * (x ⬝ᵥ v)) →
    (sphere r σ).CSS g ∧ ∀ x, (sphere r σ).wind g x = 0

export CSSAPI (sphere_css)

namespace CSS
export CSSAPI (laws)

variable [CSSAPI] {h : Sheet} {g : Met}

lemma step_pole (hc : h.CSS g) (s : ℝ) (x : V 3) (t : ℝ)
    (he : h.wind g (angle x) = 0) :
    h.step g s x t = angle x := by
  have hs := (hc.laws.orbit (rad_angle _) he).step s t
  change h.step g s (angle x) t = _ at hs
  rw [step, hc.valid.canonical.phase] at hs
  exact hs

lemma m_pole (hc : h.CSS g) (s : ℝ) (x : V 3) (t : ℝ)
    (he : h.wind g (angle x) = 0) :
    h.m g s x t = Real.exp (h.grav g (angle x) * (t-s)) := by
  have hm := hc.laws.mult (rad_angle _) he s t
  rw [m, hc.valid.canonical.phase] at hm
  exact hm
end CSS

/-! ## Pole estimates -/

structure StarLaws (h : Sheet) (g : Met) (κ : ℝ) (b : V 2) (k μ : ℝ) : Prop where
  congr {g' : Met} : SteadyMetric g' →
    (∀ s x, rad x = 1 → g =ᶠ[𝓝 (h.pt s x)] g') → h.Star g' κ b k μ
  ns : (∀ i, 0 < b i) → 0 < μ → h.NS g 1 (fun _ => N) (fun _ => -N)
  rates {α : ℝ} : 0 < α → α ≤ 0.0001 →
    0 < κ → k ∈ Icc κ (1.05 * κ) →
    (∀ i, b i ∈ Ioo 0 (2*α*κ)) → μ ∈ Ioo 0 (2*α*κ) →
    h.Gentle g (-1) κ ∧ ∀ j : ℕ, j * α ≤ 0.01 → h.Strict g (-1) j

structure PoleLaws (h : Sheet) (g : Met) (P : ℝ) (a : ℕ) (src sink : ℝ → V 3)
    (κ : ℝ) (b : V 2) (k : ℝ) : Prop where
  periodic_src : Function.Periodic src P
  periodic_sink : Function.Periodic sink P
  periodic_mult_src (s) : h.m g s (src s) (s+P) = Real.exp (κ * P)
  periodic_mult_sink (s) : h.m g s (sink s) (s+P) = Real.exp (k * P)
  eq_src {q : ℝ → V 3} : h.Orbit g q → (∀ s, 0 ≤ q s 0) → q = src
  eq_sink {q : ℝ → V 3} : h.Orbit g q → (∀ s, q s 0 ≤ 0) → q = sink
  unique {src' sink' : ℝ → V 3} {κ' : ℝ} {b' : V 2} {k' : ℝ} :
    h.Pole g P a src' sink' κ' b' k' →
    src' = src ∧ sink' = sink ∧ κ' = κ ∧ b' = b ∧ k' = k
  decay_mult {r : ℝ} : r < κ → Decay (-1) (exponential (-r) * h.m g)
  decay_mult_inv {r : ℝ} : k < r → Decay (-1) (exponential r * (h.m g)⁻¹)
  decay_a : Decay (-1) (exponential (2*Frame.common a*κ) * h.a g)
  decay_b : Decay (-1) (exponential (2*Frame.common a*κ) * h.b g)
  gentle : Frame.common a ≤ 0.0001 → κ ≤ 1 → h.Gentle g (-1) κ
  strict {j : ℕ} : j * Frame.common a ≤ 0.01 → h.Strict g (-1) j
  congr {g' : Met} : Bichar.shift P g' = g' →
    (∀ s x, rad x = 1 → g =ᶠ[𝓝 (h.pt s x)] g') →
    h.Pole g' P a src sink κ b k
  shift (t : ℝ) : (h.shift t).Pole (Bichar.shift t g) P a
    (fun s => src (s+t)) (fun s => sink (s+t)) κ b k
  rep {n : ℕ} : 0 < n → h.Pole g (n • P) a src sink κ b k
  red : ∃ spin, Frame.Red a P g (h.phase 0 (src 0)) (κ,b,spin)
  slow {e} : h.Axes g P src b e → ∀ spin,
    Frame.Slow P g (h.phase 0 (src 0)) (κ,b,spin)
      (fun i => fderiv ℝ (h.phase 0) (src 0) (e i 0))

class PoleAPI : Prop where
  star_laws {h : Sheet} {g : Met} {κ : ℝ} {b : V 2} {k μ : ℝ} :
    h.Star g κ b k μ → h.StarLaws g κ b k μ
  laws {h : Sheet} {g : Met} {P : ℝ} {a : ℕ} {src sink : ℝ → V 3}
      {κ : ℝ} {b : V 2} {k : ℝ} :
    h.Pole g P a src sink κ b k → h.PoleLaws g P a src sink κ b k
  /-- Transfer with a fixed period under weak comparison,
  given continuing sheets and NS dynamics. -/
  transfer {P : ℝ} {a : ℕ} {h₀ : Sheet} {g₀ : Met} {src₀ sink₀ : ℝ → V 3}
      {κ₀ : ℝ} {b₀ : V 2} {k₀ : ℝ} {U : Set (V 4)}
      {h : Hy Sheet} {g : Hy Met} {c : Hy Corr} {src sink : Hy (ℝ → V 3)} :
    h₀.Pole g₀ P a src₀ sink₀ κ₀ b₀ k₀ →
    Ev (h.Valid g) → Ev (h.Periodic g P) →
    Ev (Function.Periodic src P) → Ev (Function.Periodic sink P) →
    Ev (h.NS g 1 src sink) →
    Window g c 0 g₀ h₀ U → Tracks 1 (h.corrected c) 0 h₀ → Tracks 0 h 0 h₀ →
    Follows src 0 src₀ → Follows sink 0 sink₀ →
    ∃ (κ : Hy ℝ) (b : Hy (V 2)) (k : Hy ℝ),
      Ev (h.Pole g P a src sink κ b k) ∧
      Near (𝓝 κ₀) κ ∧ Near (𝓝 b₀) b ∧ Near (𝓝 k₀) k
  /-- Cycled stationary stars. The numerical tests need only hold
  for the *averaged* rates. One period `P` can span many (identical)
  slow cycles of length `Q`. -/
  cycle {P Q : Hy ℝ} {a : ℕ}
      {κ₀ : ℝ → ℝ} {b₀ : ℝ → V 2} {k₀ μ₀ : ℝ → ℝ}
      {κa : ℝ} {ba : V 2} {ka μa : ℝ}
      {h : Hy Sheet} {g : Hy Met} (c : Hy Corr) :
    Continuous κ₀ → Continuous b₀ → Continuous k₀ → Continuous μ₀ →
    Function.Periodic κ₀ 1 → Function.Periodic b₀ 1 →
    Function.Periodic k₀ 1 → Function.Periodic μ₀ 1 →
    (∀ u, 0 < b₀ u 0) → (∀ u, b₀ u 0 < b₀ u 1) → (∀ u, 0 < μ₀ u) →
    (∫ u in (0:ℝ)..1, κ₀ u) = κa →
    (∀ i, (∫ u in (0:ℝ)..1, b₀ u i) = ba i) →
    (∫ u in (0:ℝ)..1, k₀ u) = ka →
    (∫ u in (0:ℝ)..1, μ₀ u) = μa →
    PoleNumbers a κa ba ka →
    μa ∈ Ioo (0.5 * Frame.common a * κa) (2 * Frame.common a * κa) →
    Sphere.Looping P Q → Ev (h.Valid g) → Ev (h.Periodic g P) →
    (∀ (τ : Hy ℝ) (u : ℝ), Sphere.Tick Q τ u →
      ∃ (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)),
        h₀.Star g₀ (κ₀ u) (b₀ u) (k₀ u) (μ₀ u) ∧ Window g c τ g₀ h₀ U ∧
        Tracks 1 (h.corrected c) τ h₀ ∧ Tracks 0 h τ h₀) →
    ∃ (src sink : Hy (ℝ → V 3)) (κ : Hy ℝ) (b : Hy (V 2)) (k : Hy ℝ),
      Ev (h.Pole g P a src sink κ b k) ∧
      AngularClose src (fun _ => N) ∧ AngularClose sink (fun _ => -N) ∧
      Near (𝓝 κa) κ ∧ Near (𝓝 ba) b ∧ Near (𝓝 ka) k

namespace Star
lemma laws [PoleAPI] {h : Sheet} {g : Met} {κ : ℝ} {b : V 2} {k μ : ℝ}
    (hs : h.Star g κ b k μ) : h.StarLaws g κ b k μ :=
  PoleAPI.star_laws hs
end Star

namespace Pole
export PoleAPI (laws transfer)
end Pole

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
