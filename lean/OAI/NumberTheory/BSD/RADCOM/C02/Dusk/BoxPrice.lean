module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxCopy

/-! # Two-site price on a box -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace
open OAI.NumberTheory.HeckeWeil


/-- Two placements and profiles, for branch tests. -/
structure Span (E : Type) where
  x : E
  y : E
  f : E → ℝ
  g : E → ℝ


namespace Span
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a b : Span E)

/-- Record support. -/
def h (u : E) := max ⟪a.x,u⟫ ⟪a.y,u⟫

/-- Branch support. -/
def j (u : E) :=
  max (⟪a.x,u⟫ + (a.f u)⁺) (⟪a.y,u⟫ + (a.g u)⁺)

lemma h_le_j (u : E) : a.h u ≤ a.j u :=
  max_le_max (le_add_of_nonneg_right (posPart_nonneg _))
    (le_add_of_nonneg_right (posPart_nonneg _))


variable [FiniteDimensional ℝ E] [MeasurableSpace E]

def OK (Ω : Set E) : Prop := Licit a.f ∧ Licit a.g ∧ Within Ω a.f ∧ Within Ω a.g

variable (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (M q : ℕ) (Ω : Set E)

/-- Price on entire box. -/
def quote :=
  ∫ u in Ω, gamma p K M q * a.h u + q * a.j u ∂Λ _

/-- Extra bill for b after a. -/
def extra :=
  ∫ u in Ω, gamma p K M q * (b.h u - a.h u)⁺ +
            q * (b.j u - a.j u)⁺ ∂Λ _


variable {p Ω} [BorelSpace E]

lemma integrable_h (sh : Shell p Ω) :
    IntegrableOn a.h Ω (Λ E) :=
  (sh.inner_int a.x).sup (sh.inner_int a.y)

lemma OK.integrable_j {a : Span E} (ha : a.OK Ω) (sh : Shell p Ω) :
    IntegrableOn a.j Ω (Λ E) :=
  ((sh.inner_int a.x).add (Integrable.integrableOn ha.1)).sup
    ((sh.inner_int a.y).add (Integrable.integrableOn ha.2.1))

lemma integral_h (sh : Shell p Ω) :
    (∫ u in Ω, a.h u ∂Λ _) = Real.log p.val * dist a.x a.y := by
  have eq : a.h = fun u => ⟪a.y,u⟫ + ⟪a.x-a.y,u⟫⁺ := by
    ext u; rw [h, inner_sub_left, posPart_def, add_max,add_zero]
    congr 1
    abel
  have ih : IntegrableOn (fun u => ⟪a.x-a.y,u⟫⁺) Ω (Λ E) := (sh.inner_int _).pos_part
  rw [eq, integral_add (sh.inner_int _) ih,
    sh.inner_zero, zero_add, sh.inner_pos, dist_eq_norm]

lemma OK.quote_eq {a : Span E} (ha : a.OK Ω) (sh : Shell p Ω) :
    a.quote p K M q Ω =
    Module.finrank ℚ K * Real.log M * dist a.x a.y +
    q * ∫ u in Ω, a.j u - a.h u ∂Λ _ := by
  have ih := a.integrable_h sh
  have ij := ha.integrable_j sh
  rw [quote, integral_sub ij ih, integral_add (ih.const_mul _) (ij.const_mul _),
    integral_const_mul, integral_const_mul, integral_h a sh, gamma]
  field_simp [(W.log_pos p).ne']; ring


end Span

section
variable {S : Scene} {p : Nat.Primes} {K : Type} [Field K]

/-- Branch demands at two sites. -/
def Span.tag (F : Frame S) (σ : K →+* Cp p) (q : ℕ)
    (a : Span F.M) {α : Type} (z : α → 𝓞 K) : Ledger S p α :=
  branch F σ a.x z q a.f + branch F σ a.y z q a.g

instance (F : Frame S) (σ : K →+* Cp p) (q : ℕ)
    (a : Span F.M) {α : Type} (z : α → 𝓞 K) :
    Token (a.tag F σ q z) := by unfold Span.tag; infer_instance
end


class BoxPriceAPI : Prop where
  cost_tag {S : Scene} (F : Frame S) {p : Nat.Primes}
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (σ : K →+* Cp p) (d : Day S p)
      {M q : ℕ} [NeZero M] (dvd : p.val ^ q ∣ M)
      {Ω} (sh : Shell p Ω)
      {a : Span F.M} (ha : a.OK Ω) :
    cost d (a.tag F σ q (Tile.read : Tile.Box K M → _)) = a.quote p K M q Ω

  /-- Insertion bill -/
  tag_extra {S : Scene} (F : Frame S) {p : Nat.Primes}
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (σ : K →+* Cp p)
      {M q : ℕ} (dvd : p.val ^ q ∣ M)
      {α : Type} [Finite α] [Nonempty α] {z : α → 𝓞 K} (fit : Fits M z)
      {Ω} (sh : Shell p Ω)
      {a b : Span F.M} (ha : a.OK Ω) (hb : b.OK Ω) :
    a.tag F σ q z + b.tag F σ q z ≤
    a.tag F σ q z + cash (a.extra b p K M q Ω)

export BoxPriceAPI (cost_tag tag_extra)
