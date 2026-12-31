module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieStir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraPencil

/-!
# Single-ray algebra

See ADS Xflat ("Single-ray response"). This file gives the
specifications of our ray current and response.

* `legTest`: a low solder variation, paired against two states
  using the principal Hessian. Polarized, it factors exactly
  at opposition, through the current `jLow` and `rayGram`.
* `collinear`: second-order null cancellation.
* `beat`: two residuals are small when the exchange frequency
  is near the beat plane.
* `decomp`: for an exact ray, a more precise expression,
  exhibiting derivatives along the ray (the factor `ξ ⬝ᵥ n`).
* `caps`: the cap estimates; the jets priced here include deformations
  acting on both frequencies.

We use the normalization in which `jLow` is minus the variation of
the root magnitude, divided by the spatial frequency magnitude.
It uses a time-normalized ray tangent, and does not include a wall sign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra RM Action Matrix
open scoped Matrix.Norms.Elementwise Topology ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

def legMatrix (q : S3) (e : Mat 4 4) (a : Ix.a) :=
  Pencil.dK q e (legDir a)

/-- Solder variation of the principal action, in bilinear conventions. -/
def legTest (q : S3) (e : Mat 4 4) (x : Ix.a → ℂ) (u v : Ix.State → ℂ) : ℂ :=
  ∑ a, x a * (u ⬝ᵥ (legMatrix q e a *ᵥ v))

/-- Column spelling of the ray current symbol on the full state. -/
def jHigh [KitSym] [TieSym] (q : S3) (e : Mat 4 4) (ξ n : V 4) : Ix.State → ℂ :=
  (symConn q e ξ)ᴴ *ᵥ jLow e n

/-- Symbols for decomposing residuals as (ray derivative term) + error. -/
class ResidualSym where
  rColumn (q : S3) (e : Mat 4 4) (a : ℝ) (ξ π : V 4) : Ix.State → ℂ
  rScalar (q : S3) (e : Mat 4 4) (a : ℝ) (ξ π : V 4) : ℂ
  eColumn (q : S3) (e : Mat 4 4) (a : ℝ) (ξ π : V 4) : Ix.State → ℂ
  eScalar (q : S3) (e : Mat 4 4) (a : ℝ) (ξ π : V 4) : ℂ

export ResidualSym (rColumn rScalar eColumn eScalar)

/-- Exact statements at fixed solder. -/
structure TieFiber [KitSym] [TieSym] (e : Mat 4 4) : Prop where
  reversal (q : S3) {a : ℝ} {ξ π : V 4} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
      (hx : ξ ≠ 0) (hp : π ≠ 0) :
    response q e a (-ξ) π = star (response q e a ξ π)
  scale (q : S3) {a r t : ℝ} {ξ π : V 4} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
      (hx : ξ ≠ 0) (hp : π ≠ 0) (hr : 0 < r) (ht : t ≠ 0) :
    response q e a (r • ξ) (t • π) = r⁻¹ • response q e a ξ π
  gram_rev (q : S3) {π : V 4} (hp : π ≠ 0) :
    rayGram q e (-π) = (rayGram q e π).map (conj : ℂ → ℂ)
  gram_herm (q : S3) {π : V 4} (hp : π ≠ 0) : (rayGram q e π)ᴴ = rayGram q e π
  gram_root (q : S3) (s : Sense) {u : V 3} (hu : u ≠ 0) :
    let π := rootCov (solderMetric e) s u
    (symU q e π)ᴴ * rayGram q e π * symU q e π = (rad u / 2) • singleTT s u
  leg_root (q : S3) (s : Sense) {u : V 3} (hu : u ≠ 0) (a : Ix.a) :
    let π := rootCov (solderMetric e) s u
    let n := rootRay (solderMetric e) s u
    (symU q e π)ᴴ * legMatrix q e a * symU q e π =
      rad u • jLow e n a • singleTT s u
  opposition (q : S3) (s : Sense) {u : V 3} (hu : u ≠ 0)
      (x : Ix.a → ℂ) (ψ₁ ψ₂ : WaveIx → ℂ) :
    let π := rootCov (solderMetric e) s u
    let n := rootRay (solderMetric e) s u
    let v₁ := symU q e (-π) *ᵥ ψ₁
    let v₂ := symU q e π *ᵥ ψ₂
    legTest q e x v₁ v₂ = (x ⬝ᵥ jLow e n) * (v₁ ⬝ᵥ (rayGram q e π *ᵥ v₂)) * 2
  root_read (s : Sense) {u : V 3} (hu : u ≠ 0) (a : Ix.a) :
    let π := rootCov (solderMetric e) s u
    let n := rootRay (solderMetric e) s u
    let v := raised e π
    let A := solderVar e (legDir a)
    rad u • jLow e n a = ((s.val * (v ⬝ᵥ (A *ᵥ v)) / (2 * v 0) : ℝ) : ℂ)

/-- A test for cap regularity: the two frequencies deform together.
Specifically a linear combination cancelling the `π` direction still
has jets at the scale of the cap around that direction. -/
structure CapTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (k p a : Hy ℝ) (q : Hy (E → S3)) (e : Hy (E → Mat 4 4))
    (ξ π : Hy (E → V 4)) : Prop where
  k_pos : Ev (0 < k)
  p_pos : Ev (0 < p)
  a_mem : Ev (a ∈ Set.Ioc (0 : ℝ) 1)
  near_id : ‖e 0 - 1‖ ≺ 1
  xi_size : ‖ξ 0‖ ≐ k
  pi_size : ‖π 0‖ ≐ p
  q_jet : CapJet b 1 (fun v => (q v).1)
  e_jet : CapJet b 1 e
  xi_jet : CapJet b k ξ
  pi_jet : CapJet b p π
  aligned : ∃ c : Hy (E → ℝ),
    CapJet b (k * (a + axisGap (k⁻¹ • ξ 0) (π 0))) (fun v => ξ v - c v • π v)

/-- Spatial direction with sign. -/
def signedDir (s : Sense) (u : V 3) := (s.val / rad u) • u

class TieSymOK [KitSym] [TieSym] : Prop where
  jLow_eq (e : Mat 4 4) (n : V 4) :
    jLow e n = (rad (space (solderMetric e *ᵥ n)))⁻¹ • probe e n n
  jLow_real (e : Mat 4 4) (n : V 4) : star (jLow e n) = jLow e n
  jLow_turn (e : Mat 4 4) (n : V 4) (r : Reflection) (q : S3) :
    jLow (turnSolder q e) (turnLeg q n) = connSign r • (viaConnMat r q *ᵥ jLow e n)
  gram_eq (q : S3) (e : Mat 4 4) (π : V 4) :
    rayGram q e π = (rad (space π) / 2) • (symV q e π * (symV q e π)ᴴ)
  gram : CompactSym 0 rayGram
  fiber {e : Hy (Mat 4 4)} : ‖e - 1‖ ≺ 1 → Ev (TieFiber e)

  collinear (q : Hy S3) {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1)
      (s₁ s₂ s₃ : Hy Sense) {u₁ u₂ u₃ : Hy (V 3)}
      (h₁ : Ev (u₁ ≠ 0)) (h₂ : Ev (u₂ ≠ 0)) (h₃ : Ev (u₃ ≠ 0))
      (ψ₁ ψ₂ ψ₃ : Hy (WaveIx → ℂ)) :
    let ζ₁ : Hy (V 4) := rootCov (solderMetric e) s₁ u₁
    let ζ₂ : Hy (V 4) := rootCov (solderMetric e) s₂ u₂
    let ζ₃ : Hy (V 4) := rootCov (solderMetric e) s₃ u₃
    let x : Hy (Ix.a → ℂ) := symConn q e ζ₁ *ᵥ (symU q e ζ₁ *ᵥ ψ₁)
    ‖legTest q e x (symU q e ζ₂ *ᵥ ψ₂) (symU q e ζ₃ *ᵥ ψ₃)‖ ≲
      (‖signedDir s₁ u₁ - signedDir s₂ u₂‖ +
        ‖signedDir s₁ u₁ - signedDir s₃ u₃‖) ^ 2 *
      Real.sqrt (rad u₂ * rad u₃ / rad u₁) * ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖

  size (q : Hy S3) {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1)
      {a : Hy ℝ} (ha : Ev (a ∈ Set.Ioc (0 : ℝ) 1))
      {ξ π : Hy (V 4)} (hx : Ev (ξ ≠ 0)) (hp : Ev (π ≠ 0)) :
    ‖response q e a ξ π‖ ≲ (rad ξ)⁻¹

  beat (q : Hy S3) {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1)
      {a : Hy ℝ} (ha : Ev (a ∈ Set.Ioc (0 : ℝ) 1))
      {ξ π : Hy (V 4)} (hx : Ev (ξ ≠ 0)) (hp : Ev (π ≠ 0))
      (s : Hy Sense) (hc : Ev (|π 0 + s.val * rad (space π)| ≤ 0.05 * rad (space π))) :
    let n : Hy (V 4) := rootRay (solderMetric e) s (space π)
    let j : Hy (Ix.State → ℂ) := jHigh q e ξ n
    let t : Hy (Ix.State → ℂ) := response q e a ξ π
    rad ξ * ‖symK q e ξ *ᵥ t + j‖ + rad ξ ^ 2 * ‖star j ⬝ᵥ t‖ ≲
      |ξ ⬝ᵥ n| / rad ξ + |π ⬝ᵥ n| / rad π +
      (if axisGap ξ π ≤ 2 * a * rad ξ then a ^ 2 else 0)

  caps {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {b : Budget} {k p a : Hy ℝ} {q : Hy (E → S3)} {e : Hy (E → Mat 4 4)}
      {ξ π : Hy (E → V 4)} (h : CapTest b k p a q e ξ π) :
    CapJet b k⁻¹ (fun v => response (q v) (e v) a (ξ v) (π v))

class ResidualSymOK [KitSym] [TieSym] [ResidualSym] : Prop where
  decomp {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1) :
    Ev (∀ (q : S3) (a : ℝ), a ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ (ξ : V 4), ξ ≠ 0 → ∀ (s : Sense) (u : V 3), u ≠ 0 →
      let π := rootCov (solderMetric e) s u
      let n := rootRay (solderMetric e) s u
      let j := jHigh q e ξ n
      let t := response q e a ξ π
      symK q e ξ *ᵥ t + j =
        (ξ ⬝ᵥ n) • rColumn q e a ξ π + eColumn q e a ξ π ∧
      star j ⬝ᵥ t =
        (ξ ⬝ᵥ n) • rScalar q e a ξ π + eScalar q e a ξ π)

  caps {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {b : Budget} {k p a : Hy ℝ} {q : Hy (E → S3)} {e : Hy (E → Mat 4 4)}
      {ξ π : Hy (E → V 4)} (h : CapTest b k p a q e ξ π) :
    let g : Hy ℝ := a + axisGap (k⁻¹ • ξ 0) (π 0)
    CapJet b (k⁻¹ ^ 2) (fun v => rColumn (q v) (e v) a (ξ v) (π v)) ∧
    CapJet b (k⁻¹ ^ 3) (fun v => rScalar (q v) (e v) a (ξ v) (π v)) ∧
    CapJet b (k⁻¹ * a ^ 3 / g) (fun v => eColumn (q v) (e v) a (ξ v) (π v)) ∧
    CapJet b (k⁻¹ ^ 2 * a ^ 3 / g) (fun v => eScalar (q v) (e v) a (ξ v) (π v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
