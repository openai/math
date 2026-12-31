module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Extend

/-!
# Compact Sweep: stability under perturbations

A consequence of WP on a compact sweep. Given a solution, perturb the
data, gauge and other inputs in high regularity; get solutions near the
same compact, converging in the desired order. As in WP:

* We work with the reduced system (constraint propagation is separate).
* No drainage condition on the compact set.
* Nonstandard perturbations.

`Stability.perturb` handles both high finite regularity and smooth
convergence. For a requested convergence order k, it assumes convergence
of inputs through `price n` for each finite n ≤ k. Smoothness *without*
estimates can be obtained even in the finite case, assuming smooth
perturbed inputs (`Fine`).

Proof plan. Apply WP with the reference solution as guide. Convergence of
inputs gives the Trial requirements with some infinitesimal uniform error
(by compactness, since input convergence is on a possibly larger fixed
neighborhood). Doing this at each finite order and diagonalizing gives
solutions converging to all required orders at once; then apply the standard
extension of Extend for convergence even through the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Stability assumptions at one point (in the tube). The reference
solution needn't be for valid inputs — e.g., we allow `P₀.α = 0`.

* `n` in this definition is the required order for inputs.
* NearJet convergence throughout each relative halo; tested only at
  bottom points for bottom data and walls for shadows.
* `P`: perturbed problem. `b`: perturbed bottom. -/
structure PerturbAt (d : Drum) (n : ℕ)
    (P₀ : Problem) (w₀ : V 4 → State) (P : Hy Problem) (b : Hy (V 3 → State))
    (q : V 4) : Prop where
  cd : ContDiffAt ℝ n w₀ q
  thread : Thread (P₀.cof w₀ q) 0
  eqn : P₀.resid w₀ q = 0
  bc : q ∈ d.wall → P₀.gap d w₀ q = 0
  nice (p : Hy (V 4)) : Near (𝓝[d.tube] q) p → Ev (P.Nice d p)
  corner (y : V 3) : tx 0 y = q → ∀ x : Hy (V 3), Near (𝓝[d.rim] y) x →
    Ev (SmoothNear P.a (tx 0 x) ∧ SmoothNear b x ∧ P.Corner d b x)
  c : Near (𝓝 P₀.c) P.c
  α : Near (𝓝 P₀.α) P.α
  a (p : Hy (V 4)) : Near (𝓝[d.tube] q) p → NearJet n P.a P₀.a p q
  shadow (p : Hy (V 4)) : Near (𝓝[d.wall] q) p → NearJet n P.shadow P₀.shadow p q
  force (p : Hy (V 4)) : Near (𝓝[d.tube] q) p →
    ∀ τ₀ : ℝ, ∀ τ : Hy ℝ, Near (𝓝 τ₀) τ → NearJet n P.force P₀.force (p, τ) (q, τ₀)
  bottom (y : V 3) : tx 0 y = q → ∀ x : Hy (V 3), Near (𝓝[d.base] y) x →
    NearJet n b (w₀ ∘ tx 0) x y

/-- Stable solution, normalized by extension. `O` an ambient neighborhood
of `K`. On tube points, convergence (in the sense of TendsCAt) with target
the original reference as well as with target its extension.

Even in the finite-order stability result we can have smooth solutions, if
perturbed inputs are smooth. -/
structure Perturbed (d : Drum) (k : ℕ∞ω)
    (K O : Set (V 4)) (w₀ : V 4 → State)
    (P : Hy Problem) (b : Hy (V 3 → State)) (u : Hy (V 4 → State)) : Prop where
  isOpen : IsOpen O
  sub : K ⊆ O
  sol : Ev (∀ p ∈ O ∩ d.tube, P.Sol d u p)
  bottom : Ev (∀ x, tx 0 x ∈ O ∩ d.tube → u (tx 0 x) = b x)
  normalized : Ev (d.extend u = u)
  clean : Ev (Clean d.tube u)
  smooth : Fine d K P b → Ev (∀ p ∈ O, SmoothNear u p)
  tends : ∀ p ∈ O ∩ d.tube, TendsCAt k uf @u w₀ p
  tends_extended : ∀ p ∈ O, TendsCAt k uf @u (d.extend w₀) p

class Stability : Prop where
  /-- Continuous stability around reference sweeps.
  Inputs on a fixed relative neighborhood (`d.hood K`). -/
  perturb {d : Drum} {k : ℕ∞ω} (hk : k ≤ ∞)
    {P₀ : Problem} {w₀ : V 4 → State} {P : Hy Problem} {b : Hy (V 3 → State)}
    {K : Set (V 4)} (hc : IsCompact K) (hs : K ⊆ d.tube)
    (h : ∀ᶠ q in d.hood K, ∀ n : ℕ, n ≤ k → PerturbAt d (price n) P₀ w₀ P b q) :
    ∃ (O : Set (V 4)) (u : Hy (V 4 → State)), Perturbed d k K O w₀ P b u

/-! ## Convenience lemmas -/

variable {d : Drum} {k : ℕ∞ω} {P₀ : Problem} {w₀ : V 4 → State}
  {P : Hy Problem} {b : Hy (V 3 → State)}
  {K O : Set (V 4)} {q : V 4} {u : Hy (V 4 → State)}

lemma PerturbAt.of_le {m n : ℕ} (h : PerturbAt d m P₀ w₀ P b q) (hle : n ≤ m) :
    PerturbAt d n P₀ w₀ P b q where
  cd := h.cd.of_le (by exact_mod_cast hle)
  thread := h.thread
  eqn := h.eqn
  bc := h.bc
  nice := h.nice
  corner := h.corner
  c := h.c
  α := h.α
  a p hp := (h.a p hp).of_le hle
  shadow p hp := (h.shadow p hp).of_le hle
  force p hp τ₀ τ hτ := (h.force p hp τ₀ τ hτ).of_le hle
  bottom y he x hx := (h.bottom y he x hx).of_le hle

lemma price_mono : Monotone price := by intro m n h; unfold price; omega

lemma Stability.finite [Stability] {n : ℕ} (hc : IsCompact K) (hs : K ⊆ d.tube)
    (h : ∀ᶠ q in d.hood K, PerturbAt d (price n) P₀ w₀ P b q) :
    ∃ (O : Set (V 4)) (u : Hy (V 4 → State)), Perturbed d n K O w₀ P b u :=
  Stability.perturb (P₀ := P₀) (cast_le_infty _) hc hs
    (h.mono fun _ h _ hj => h.of_le (price_mono (Nat.cast_le.mp hj)))

lemma Stability.infty [Stability] (hc : IsCompact K) (hs : K ⊆ d.tube)
    (h : ∀ᶠ q in d.hood K, ∀ n : ℕ, PerturbAt d n P₀ w₀ P b q) :
    ∃ (O : Set (V 4)) (u : Hy (V 4 → State)), Perturbed d ∞ K O w₀ P b u :=
  Stability.perturb (P₀ := P₀) le_rfl hc hs (h.mono fun _ h _ _ => h _)

namespace Perturbed
variable (h : Perturbed d k K O w₀ P b u)
include h

lemma mem {p : Hy (V 4)} (hp : d.Halo K p) : Ev (p ∈ O ∩ d.tube) := by
  obtain ⟨x, hx, hn⟩ := hp.near
  have ho : Ev (p ∈ O) := hn.tendsto (h.isOpen.mem_nhds (h.sub hx))
  exact ho.and hp.mem

lemma sol_at (p : Hy (V 4)) (hp : d.Halo K p) : Ev (P.Sol d u p) :=
  (h.sol.and (h.mem hp)).mono fun g => g.1 _ g.2

lemma bottom_at (x : Hy (V 3)) (hx : d.Halo K (tx 0 x)) : Ev (u (tx 0 x) = b x) :=
  (h.bottom.and (h.mem hx)).mono fun g => g.1 _ g.2

lemma nearJet (hq : q ∈ O ∩ d.tube) {n : ℕ} (hn : n ≤ k)
    {p : Hy (V 4)} (hp : Near (𝓝 q) p) :
    NearJet n u w₀ p q :=
  ((h.tends q hq).of_le hn).nearJet hp

end Perturbed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
