module

public import OAI.NumberTheory.Langlands.Bose.Reads
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison
public import OAI.NumberTheory.Langlands.Bose.Label

/-!
# Arithmetic and installation rules for exposures

Work in arbitrary background `s`, with `H : ReadLaw p τ b s` given by
`ReadAPI.law hp hτ hb s`. For example, to show a mask from one layout
can be added for free to another, show that (in that other layout)
one can read its observable to its profile and to a profile higher
at zero, then use the max rule and mask purchase.

Label rules here are given in a general probe algebra receiving the
function algebra; for the usual case of the function algebra itself
we plan more specialized lemmas.
-/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor _root_.MeasureTheory

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

structure ReadLaw (p : Price Space K) (τ : Tariff K) (b : ℝ)
    (s : Back Space K A) : Prop where
  mono : ∀ {x y f}, Reads p b s x y f → ∀ {g}, IsPL g → g ≤ f → Reads p b s x y g
  max : ∀ {x y f g}, Reads p b s x y f → Reads p b s x y g →
    Reads p b s x y (fun z => max (f z) (g z))
  zero : ∀ (x) {f}, IsPL f → Reads p b s x 0 f
  scalar : ∀ (x) {f}, IsPL f → ∀ (c : K),
    τ.charge c ≤ ↑(-(f 0) / b) →
    Reads p b s x (algebraMap K A c) f
  add : ∀ {x y y' f g}, Reads p b s x y f → Reads p b s x y' g →
    Reads p b s x (y + y') (fun z => min (f z) (g z))
  neg : ∀ {x y f}, Reads p b s x y f → Reads p b s x (-y) f
  smul : ∀ {x y f}, Reads p b s x y f → ∀ (c : K) (d : ℝ),
    τ.charge c ≤ ↑(-d / b) → Reads p b s x (c • y) (fun z => f z + d)
  prod : ∀ {ι : Type} [Fintype ι] {x} {y : ι → A} {f : ι → Space → ℝ} {g},
    (∀ i, Reads p b s x (y i) (f i)) →
    IsPL g →
    (∀ v : ι → Space, g (∑ i, v i) ≤ ∑ i, f i (v i)) →
    Reads p b s x (∏ i, y i) g
  frobenius : ∀ {x y f}, Reads p b s x y f → ∀ (n : ℕ), 0 < n →
    (∃ l k : ℕ, l.Prime ∧ CharP K l ∧ n = l^k) →
    Reads p b s x (y ^ n) (fun z => n * f ((n : ℝ)⁻¹ • z))

  /- ## Taps and masks -/
  tap_del : ∀ e y, Under p s 1 (tap b e y)
  tap_read : ∀ e y, Reads p b s (tap b e y) y (aff e)
  tap_free : ∀ {x y f}, Reads p b s x y f → ∀ e, aff e ≤ f → Free p s x (tap b e y)
  mask_del : ∀ (m : Mask Space), m.Valid → ∀ y, Under p s 1 (m.sheet b y)
  mask_read : ∀ (m : Mask Space), m.Valid → ∀ y,
    Reads p b s (m.sheet b y) y m.profile


  lens_pay : ∀ {x y f}, Reads p b s x y f → ∀ (l : Lens Space),
    l.Valid (f 0) →
    Pays p s x (l.sheet b y)
      (∫ z, l.profile f z - f z ∂(beta b))

  /- ## Label taps -/
  label_del : ∀ {L ι} [Finite ι] (φ : (L → K) →ₐ[K] A) (z : Space) (f : L → ι),
    Under p s 1 ((label z f).map φ)
  label_self : ∀ {L ι} [Finite ι] (φ : (L → K) →ₐ[K] A) (z : Space) (f : L → ι),
    Free p s ((label z f).map φ) ((label z f).map φ)
  label_hull : ∀ {L ι} [Finite ι] (φ : (L → K) →ₐ[K] A) (f : L → ι)
    (x : Sheet Space A),
    Convex ℝ {z | Free p s x ((label z f).map φ)}
  /-- Compute any function of finitely many labels available at one position. -/
  label_compute : ∀ {L I : Type} [Finite I] (φ : (L → K) →ₐ[K] A)
    {ι : I → Type} [∀ i, Finite (ι i)] (f : ∀ i, L → ι i)
    {z : Space} {x : Sheet Space A},
    (∀ i, Free p s x ((label z (f i)).map φ)) →
    ∀ {J} [Finite J] (g : L → J),
      (∀ l l', (∀ i, f i l = f i l') → g l = g l') →
      Free p s x ((label z g).map φ)

  label_read : ∀ {L ι} [Finite ι] (φ : (L → K) →ₐ[K] A)
    (z : Space) (f : L → ι) (y : L → K),
    (∀ l l', f l = f l' → y l = y l') →
    ∀ (d : ℝ), (∀ l, τ.charge (y l) ≤ ↑(-d / b)) →
    Reads p b s ((label z f).map φ) (φ y) (aff (z, d))

class ReadAPI : Prop where
  law : ∀ {K} [Field K] {p : Price Space K} {τ}, p.MetricLaw τ → τ.side = 0 →
    ∀ {b}, 0 < b → ∀ {A} [CommRing A] [Algebra K A] (s : Back Space K A),
      ReadLaw p τ b s

end OAI.NumberTheory.Langlands.Bose
