module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box

/-!
# Phase configurations for wall records

ADp2–3. Emit short incoming packets, with:
* direct phase running from a chosen aperture on the initial slice to a target;
* two other modes needed at the start for matching data;
* reflected mode at the wall.

For control *at a point*, phases only need to be genuine near their
respective cores in the past of the point. For instance the reflected phase
only needs to be genuine near the point itself. We can even use globally
regular phases, with their zero sets in the past given exactly by the cores.

`Score.Good` are the requirements for WKB. By `PhaseAPI`, in a safe
collar we can emit such packets from apertures around the optical foot.
The output frequencies have interior. One is allowed a conformal change
in the relevant region (convenient when using a rescaling for the PDEs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

structure Score where
  direct : V 4 → ℝ
  contra : V 4 → ℝ
  hold : V 4 → ℝ
  echo : V 4 → ℝ
  ray : ℝ → V 4

namespace Score

variable (s : Score)

/-- Conditions in a (perhaps rescaled) metric. `P` the relevant past,
`x` the issuing point of space, `q` the target on the wall. -/
structure Good (n : ℕ) (g : Met) (P : Set (V 4)) (x : V 3) (q : V 4) : Prop where
  positive : 0 < q 0
  depth_zero : depth q = 0

  start : s.ray 0 = tx 0 x
  finish : s.ray (q 0) = q
  time : ∀ t ∈ Icc 0 (q 0), s.ray t 0 = t
  inside : ∀ t ∈ Ico 0 (q 0), 0 < depth (s.ray t)
  mem : ∀ t ∈ Icc 0 (q 0), s.ray t ∈ P
  deriv : ∀ t ∈ Icc 0 (q 0), HasDerivAt s.ray (Eikonal.direction g s.direct (s.ray t)) t

  direct : ContDiff ℝ n s.direct
  contra : ContDiff ℝ n s.contra
  hold : ContDiff ℝ n s.hold
  echo : ContDiff ℝ n s.echo
  direct_core : ∀ p ∈ P, s.direct p = 0 ↔ p ∈ s.ray '' Icc 0 (q 0)
  contra_core : ∀ p ∈ P, s.contra p = 0 ↔ p = tx 0 x
  hold_core : ∀ p ∈ P, s.hold p = 0 ↔ p = tx 0 x
  echo_core : ∀ p ∈ P, s.echo p = 0 ↔ p = q

  contra_eq : s.contra ∘ tx 0 =ᶠ[𝓝 x] s.direct ∘ tx 0
  hold_eq : s.hold ∘ tx 0 =ᶠ[𝓝 x] s.direct ∘ tx 0
  echo_eq : s.echo =ᶠ[𝓝[{p | depth p = 0}] q] s.direct

  direct_wave : ∀ t ∈ Icc 0 (q 0), ∀ᶠ p in 𝓝 (s.ray t), Wav (g p) (grad s.direct p)
  contra_wave : ∀ᶠ p in 𝓝 (tx 0 x), Wav (g p) (-grad s.contra p)
  hold_still : ∀ᶠ p in 𝓝 (tx 0 x), grad s.hold p 0 = 0
  echo_wave : ∀ᶠ p in 𝓝 q, Wav (g p) (grad s.echo p)

  direct_angle : grad depth q ⬝ᵥ Eikonal.direction g s.direct q < 0
  echo_angle : 0 < grad depth q ⬝ᵥ Eikonal.direction g s.echo q
  reflected : ∀ᶠ p in 𝓝[{p | depth p = 0}] q, ∃ c : ℝ, c ≠ 0 ∧
    grad s.echo p = grad s.direct p + c • grad depth p

lemma Good.of_le {s : Score} {n m : ℕ} {g P x q}
    (h : s.Good n g P x q) (l : m ≤ n) : s.Good m g P x q :=
  have l' : (m : ℕ∞ω) ≤ n := by exact_mod_cast l
  { h with direct := h.direct.of_le l', contra := h.contra.of_le l',
           hold := h.hold.of_le l', echo := h.echo.of_le l' }

end Score

/-- A local parametrization of the wall for observation at a point. -/
structure Listener (f : V 3 → V 4) (x : V 3) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  on_wall : ∀ᶠ y in 𝓝 x, depth (f y) = 0
  rank : Function.Injective (fderiv ℝ f x)

class PhaseAPI : Prop where
  emit (n : ℕ) {B : Box} {g h : Met} (safe : B.Safe) (ha : B.Agrees 4 g)
      {f : V 3 → V 4} {y : V 3} (hf : Listener f y)
      (ht : f y ∈ B.K) (ht' : 0 < f y 0) (hg : 0 < B.gap (f y))
      (hreg : ∀ p ∈ B.Past g (f y), ∀ᶠ v in 𝓝 p,
        ContDiffAt ℝ (n+100:ℕ) g v ∧ ∃ c : ℝ, 0 < c ∧ h v = c • g v)
      {U} (hU : U ∈ 𝓝 (B.foot g (f y))) :
    ∃ W : Set (V 3), IsOpen W ∧ W.Nonempty ∧
      ∀ ξ ∈ W, ∃ x ∈ U, 0 < B.A x ∧
        ∃ s : Score, s.Good n h (B.Past g (f y)) x (f y) ∧ grad (s.direct ∘ f) y = ξ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
