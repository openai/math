module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
public import Mathlib.Order.Filter.Basic

/-! # Dense improvement of a chart

`Seal f c d` says that d is a partial relaxation of c at the filter f,
with simultaneous recovery and upper bound at newly regular points.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

structure Seal (f : Filter ℕ) (c d : Chart L ι) : Prop where
  reg : ∀ {x}, c.reg x → d.reg x
  total : c.deg ⊤ = d.deg ⊤
  upper : ∀ X ∈ tests ι, ∀ x, d.reg x → ∀ a : ℕ → L,
    (∀ i, c.reg (a i)) →
    Tendsto (fun i => rdist (a i) x) f (𝓝 0) →
    ∀ b, d.d X x < b → ∀ᶠ i in f, c.d X (a i) < b
  get : ∀ x, d.reg x → ∃ a : ℕ → L, (∀ i, c.reg (a i)) ∧
    Tendsto (fun i => rdist (a i) x) f (𝓝 0) ∧
    ∀ X, Tendsto (fun i => c.d X (a i)) f (𝓝 (d.d X x))

variable {f : Filter ℕ} [f.NeBot] {c d : Chart L ι}

lemma Seal.le (h : Seal f c d) {X} (hx : X ∈ tests ι) {x} (g : c.reg x) :
    c.d X x ≤ d.d X x := by
  by_contra! gt
  obtain ⟨_,u⟩ := (h.upper X hx x (h.reg g) _ (fun _ => g) (by simp) _ gt).exists
  exact lt_irrefl _ u

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
