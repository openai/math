module

public import OAI.NumberTheory.BSD.C02.Charge.Run
public import OAI.NumberTheory.BSD.C02.Courier.Forms
public import OAI.NumberTheory.BSD.C02.Charge.Rows

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Momentum MeasureTheory
open scoped NumberField RealInnerProductSpace

class Charge [Timbre] : Prop where
  digit_hold {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ) (u : Plane → ℝ) :
      (digit x f k u).Gives (hold p x f)
  digit_zero {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ) :
      (digit x f k 0).Equiv (hold p x f)
  digit_zero_order {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (u : Plane → ℝ) :
      (digit x f 0 u).Equiv (hold p x f)
  digit_default {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ) {u : Plane → ℝ} (hu : ¬ Costed u) :
      (digit x f k u).Equiv (hold p x f)
  digit_const {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (c : Ainf p) (k : ℕ) (u : Plane → ℝ) :
      (digit x (fun _ : α => c) k u).Equiv (hold p x (fun _ : α => c))
  digit_weaken {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) {k l : ℕ} (h : l ≤ k) (u : Plane → ℝ) :
      (digit x f k u).Gives (digit x f l u)
  digit_mono {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u')
      (h : ∀ᵐ q ∂Λ Plane, u' q ≤ (u q)⁺) :
      (digit x f k u).Gives (digit x f k u')
  digit_sup {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u') :
      (digit x f k (u ⊔ u')).Equiv (digit x f k u + digit x f k u')
  digit_pays {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u') :
      (digit x f k u).Pays (digit x f k u')
        (k * ∫ q, ((u' q)⁺ - (u q)⁺)⁺ ∂Λ Plane)
  digit_add {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f g : α → Ainf p) (k : ℕ) (u : Plane → ℝ) :
      (digit x f k u + digit x g k u).Gives (digit x (f + g) k u)
  digit_mul {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (c : Ainf p) (f : α → Ainf p) (k : ℕ) (u : Plane → ℝ) :
      (digit x f k u).Gives (digit x (fun a => c * f a) k u)
  digit_frob {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ) (u : Plane → ℝ) (i : ℤ) :
      (digit x f k u).Equiv
        (digit x (fun a => W.phi (-i) (f a)) k
          (fun q => (p.val : ℝ)^(-i) * u ((p.val : ℝ)^i • q)))
  digit_transport {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (y : Plane) (f : α → Ainf p) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u')
      (h : ∀ᵐ q ∂Λ Plane, u' q ≤ ((u q)⁺ + ⟪x - y, q⟫)⁺) :
      (digit x f k u + hold p y f).Gives (digit y f k u')
  digit_dvd {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k : ℕ)
      (h : ∀ a, (p.val : Ainf p) ^ k ∣ f a) (u : Plane → ℝ) :
      (digit x f k u).Equiv (hold p x f)

  /-- Cost for raising the remaining digits. -/
  digit_pays_tail {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (f : α → Ainf p) (k l : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u') :
      (digit x f l u + digit x f k u').Pays (digit x f l u')
        (((l - k : ℕ) : ℝ) * ∫ q, ((u' q)⁺ - (u q)⁺)⁺ ∂Λ Plane)

  digit_pays_row {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      (P : RingPrism p)
      {M : Type} [AddCommGroup M] [Module P.R M] (f : α → M)
      {ι ι' : Type} [Fintype ι] [Fintype ι']
      (r : ι → P.Row M) (r' : ι' → P.Row M)
      (d : Plane → ι → ℝ) (d' : Plane → ι' → ℝ)
      (hd : ∀ i, Costed (fun q => d q i))
      (hd' : ∀ i, Costed (fun q => d' q i)) :
      (hold p x f +
        ∑ i, digit x (fun a => P.map ((r i).y (f a))) (r i).k (fun q => d q i)).Pays
        (∑ i, digit x (fun a => P.map ((r' i).y (f a))) (r' i).k (fun q => d' q i))
        (∫ q, P.col (Sum.elim r r') (Sum.elim (d q) (d' q)) - P.col r (d q) ∂Λ Plane)
  integrable_col {p : Nat.Primes} (P : RingPrism p)
      {M : Type} [AddCommGroup M] [Module P.R M]
      {ι : Type} [Finite ι] (r : ι → P.Row M)
      (d : Plane → ι → ℝ) (hd : ∀ i, Costed (fun q => d q i)) :
      Integrable (fun q => P.col r (d q)) (Λ Plane)
  costed_frob (p : Nat.Primes) (u : Plane → ℝ) (i : ℤ) :
      Costed (fun q => (p.val : ℝ)^(-i) * u ((p.val : ℝ)^i • q)) ↔ Costed u

  branch_hold {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (k : ℕ) (u : Plane → ℝ) :
      (branch x v j f k u).Gives (hold p x f)
  branch_zero {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (k : ℕ) :
      (branch x v j f k 0).Equiv (hold p x f)
  branch_zero_order {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (u : Plane → ℝ) :
      (branch x v j f 0 u).Equiv (hold p x f)
  branch_default {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (k : ℕ) {u : Plane → ℝ} (hu : ¬ Costed u) :
      (branch x v j f k u).Equiv (hold p x f)
  branch_const {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (c : 𝓞 K) (k : ℕ) (u : Plane → ℝ) :
      (branch x v j (fun _ : α => c) k u).Equiv (hold p x (fun _ : α => c))
  branch_weaken {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) {k l : ℕ} (h : l ≤ k) (u : Plane → ℝ) :
      (branch x v j f k u).Gives (branch x v j f l u)
  branch_mono {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u')
      (h : ∀ᵐ q ∂Λ Plane, u' q ≤ (u q)⁺) :
      (branch x v j f k u).Gives (branch x v j f k u')
  branch_sup {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u') :
      (branch x v j f k (u ⊔ u')).Equiv (branch x v j f k u + branch x v j f k u')
  branch_pays {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u') :
      (branch x v j f k u).Pays (branch x v j f k u')
        (k * ∫ q, ((u' q)⁺ - (u q)⁺)⁺ ∂Λ Plane)
  branch_add {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f g : α → 𝓞 K) (k : ℕ) (u : Plane → ℝ) :
      (branch x v j f k u + branch x v j g k u).Gives (branch x v j (f + g) k u)
  branch_mul {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (c : 𝓞 K) (f : α → 𝓞 K) (k : ℕ) (u : Plane → ℝ) :
      (branch x v j f k u).Gives (branch x v j (fun a => c * f a) k u)
  branch_frob {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (k : ℕ) (u : Plane → ℝ) (i : ℤ) :
      (branch x v j f k u).Equiv
        (branch x v (j+i) f k
          (fun q => (p.val : ℝ)^(-i) * u ((p.val : ℝ)^i • q)))
  branch_transport {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (y : Plane) (f : α → 𝓞 K) (k : ℕ)
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u')
      (h : ∀ᵐ q ∂Λ Plane, u' q ≤ ((u q)⁺ + ⟪x - y, q⟫)⁺) :
      (branch x v j f k u + hold p y f).Gives (branch y v j f k u')
  branch_discount {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p) (j : ℤ)
      (f : α → 𝓞 K) (m : ℕ)
      {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
      {u u' : Plane → ℝ} (hu : Costed u) (hu' : Costed u') :
      (branch x v j f m u' + coords p x b f m u).Pays (coords p x b f m u')
        (((Nat.card ι : ℝ) * m - m) * (∫ q, ((u' q)⁺ - (u q)⁺)⁺ ∂Λ Plane)
          + m * ∫ q, ((u' q)⁺ - (p.val : ℝ)^(-j) * Real.log p.val)⁺ ∂Λ Plane)

  branch_rect {p : Nat.Primes} {α : Type} [Finite α] (x : Plane)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {v : FinEmb K p}
      {P : RingPrism p} (B : BranchPacket P v)
      {i : WPrism.Node K P.J} {m k N : ℕ} {c : P.T K}
      (hc : B.RectComp i m k c N)
      (f : α → 𝓞 K) {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
      (u : Plane → ℝ) (h : ∀ᵐ q ∂Λ Plane, u q ≤ N * P.μ) :
      (branch x (PrismRaw.changeColor v i.2) i.1.val f m u).Equiv
        (hold p x f +
          ∑ l, digit x
            (fun a => P.map (Over.coord b l (c * Over.ofR P.R (f a)))) k u)

end OAI.NumberTheory.BSD.C02
