module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face

/-!
# Sharpened piecewise gauge estimates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment

open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} (p : D.Pigment)

/-- Mask on disjoint paired cuts at or below active widths. -/
def RectangleSharp : Prop :=
  ∀ (M : ℕ) [NeZero M] {x y : ℕ}, x ≠ y →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Pole K) (b : κ → Pole K),
    (∀ i, 0 ≤ a i) → Pairwise (fun i j => a i ⊓ a j = 0) →
    (∀ i, 0 ≤ b i) → Pairwise (fun i j => b i ⊓ b j = 0) →
    ∀ d, Pole.width (∑ i, a i) ≤ boxWidth D.b d x →
    Pole.width (∑ i, b i) ≤ boxWidth D.b d y →
    ∀ {H r : ℝ}, 1 < H → 1 ≤ r →
    ∀ z : ι → κ → D.M (Coef.pair M), (∀ i j, z i j ∈ p.low M d r) →
    ∃ t ∈ D.X (Coef.pair M) d,
      (∀ i j, t - z i j ∈ D.X (Coef.pair M) (d - Finsupp.single x (a i)) ⊔
        D.X (Coef.pair M) (d - Finsupp.single y (b j))) ∧
      D.E.Force (1000 * boxVol D.b d / H) (fun g => g • t ∈ p.low M d ((100 * H)^3 * (r / 2)))

variable (R : Rates K)

/-- Mask on tuples of seam pieces at one place and depth pair. -/
def PhantasmSharp : Prop :=
  ∀ (M : ℕ) [NeZero M] {x y : ℕ}, x ≠ y →
    ∀ (v : Place ℚ) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    ∀ {σ : Type} [Finite σ] (e : σ → Echo K),
    (∀ j, (e j).Chamber R v) →
    (∀ j, MaxPlateau (e j).P v (4 * a) (4 * b)) →
    ∀ d, a ≤ boxWidth D.b d x → b ≤ boxWidth D.b d y →
    ∀ {H r : ℝ}, 1 < H → 1 ≤ r →
    ∀ z : (∀ j, (e j).I) → D.M (Coef.pair M), (∀ i, z i ∈ p.low M d r) →
    ∃ t ∈ D.X (Coef.pair M) d,
      (∀ i, t - z i ∈ ((D.rect (Coef.pair M)).film x y).block v
        (coin K v a) (coin K v b) d e i) ∧
      D.E.Force (1000 * boxVol D.b d / H) (fun g => g • t ∈ p.low M d ((100 * H)^3 * (r / 2)))

structure Sculpt : Prop where
  rectangle : p.RectangleSharp
  ghost : p.PhantasmSharp R

variable {p R}

private lemma diameter {H r : ℝ} (hH : 1 < H) (hr : 1 ≤ r) :
    (100 * H)^3 * (r / 2) ≤ (100 * H)^3 * r :=
  mul_le_mul_of_nonneg_left (by linarith) (by
    have : 0 < H := by linarith
    positivity)

lemma Sculpt.face (h : p.Sculpt R)
    (m : ∀ (M : ℕ) [NeZero M] d, Monotone (p.low M d)) : p.Face R where
  rectangle := by
    intro M _ x y ne ι κ _ _ a b ha xa hb xb d wa wb H r hH hr z hz
    obtain ⟨t, ht, fit, force⟩ := h.rectangle M ne a b ha xa hb xb d wa wb hH hr z hz
    exact ⟨t, ht, fit, force.imp fun _ hx => m M d (diameter hH hr) hx⟩
  ghost := by
    intro M _ x y ne v a b ha hb σ _ e hc hp d wa wb H r hH hr z hz
    obtain ⟨t, ht, fit, force⟩ := h.ghost M ne v ha hb e hc hp d wa wb hH hr z hz
    exact ⟨t, ht, fit, force.imp fun _ hx => m M d (diameter hH hr) hx⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment
