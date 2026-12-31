module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.CaptureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene

/-!
# API for price-independent capture
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC

variable {p : ℕ} [Fact p.Prime] {N M V : Type} {s : Scale}

def Kit.Bus (K : Kit s p N M) : Prop :=
  ∃ t₁ t₂, ∀ o ∈ K.osc.dom, (K.osc.port o).lo = t₁ ∧ (K.osc.port o).hi = t₂

def BandCell (σ : ℝ) (d : Cell Plane) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ q ∈ d, σ * q.im ∈ Set.Ioo l u

variable [Nontrivial N] [Finite M] [RawLaw] [Assembly.Theorem]

structure Atlas.Uniform {a : Apt N} {bit : V → Set M} {cut}
    (A : Atlas p a bit cut) : Prop where
  bus c n : (A.page c n).K.Bus
  same {s : Scale} {f : Frame s} (c c' : FixedScene f p N) (n : ℕ) :
    let u := A.page c.toLocalScene n
    let v := A.page c'.toLocalScene n
    u.K = v.K ∧ u.x = v.x ∧ u.offset = v.offset

class UniformAtlasAPI [RawLaw] [Assembly.Theorem] : Prop where
  capture {N M V : Type} [Nontrivial N] [Finite M] [Finite V] (p : ℕ) [Fact p.Prime]
    (a : Apt N) (bit : V → Set M) {cut} {σ} (hs : σ = 1 ∨ σ = -1)
    (hc : ∀ j, BandCell σ (cut j)) : ∃ A : Atlas p a bit cut, A.Uniform

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
