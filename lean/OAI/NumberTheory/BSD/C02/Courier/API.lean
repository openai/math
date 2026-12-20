module

public import OAI.NumberTheory.BSD.C02.Charge.Run
public import OAI.NumberTheory.BSD.C02.Chime.Market
public import OAI.NumberTheory.BSD.C02.Charge.Rows
public import OAI.NumberTheory.BSD.C02.Courier.Mail

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter MeasureTheory RankCircuits Momentum
open scoped NumberField RealInnerProductSpace

/-- Row tests on one shell, with an initial holding. -/
def RingPrism.cartRows {p : Nat.Primes} (P : RingPrism p) (S : Set Plane)
    (x : Plane) {α X ι : Type} [Fintype ι] (f : α → X → ℤ)
    (r : ι → P.Row (X → P.R)) (d : Plane → ι → ℝ) : Cart p α :=
  hold p x f +
  ∑ i, digit x (fun a => P.map ((r i).y (fun j => (f a j : P.R))))
    (r i).k (S.indicator fun q => d q i)

class CourierAPI [Timbre] : Prop where
  /-- Basic upper finiteness. For safe costs, also ensure a suitable record. -/
  upper {p : Nat.Primes} {α : Type} [Finite α] [Nonempty α] (C : Cart p α) :
    C.run.Upper
  copy {p : Nat.Primes} {S : Set Plane} (hS : Shell p S) (x y : Plane)
      {α : Type} [Finite α] [Nonempty α] (f : α → ℤ) (k : ℕ) :
    (hold p x f +
      digit x (fun a => (f a : Ainf p)) k (S.indicator fun q => ⟪y - x, q⟫)).Equiv
    (hold p x f + hold p y (fun a => (f a : ZMod (p.val^k))))
  copyRows {p : Nat.Primes} {S : Set Plane} (hS : Shell p S) (x y : Plane)
      (P : RingPrism p) {α X : Type} [Finite α] [Nonempty α] [Fintype X]
      (f : α → X → ℤ) (k : ℕ) :
    (P.cartRows S x f (P.unitRows k) (fun q _ => ⟪y - x, q⟫)).Equiv
    (hold p x f + hold p y (fun a i => (f a i : ZMod (p.val^k))))
  cost_cartRows {p : Nat.Primes} {S : Set Plane} (hS : Shell p S) (x : Plane)
      (P : RingPrism p) (M : Bell.Market p) {α X ι : Type} [Finite α] [Nonempty α]
      [Finite X] [Fintype ι] (k : ℕ)
      {f : α → X → ℤ}
      (hf : Function.Bijective (fun a i => (f a i : ZMod (p.val^k))))
      {r : ι → P.Row (X → P.R)} (hr : P.RowsBound r k)
      {d : Plane → ι → ℝ} (hd : ∀ i, IntegrableOn (fun q => d q i) S (Λ Plane)) :
    M.cost (P.cartRows S x f r d).run = ∫ q in S, P.col r (d q) ∂Λ Plane
  integrableOn_col {p : Nat.Primes} {S : Set Plane} (hS : Shell p S)
      (P : RingPrism p) {X ι : Type} [Finite X] [Finite ι]
      (r : ι → P.Row (X → P.R))
      {d : Plane → ι → ℝ} (hd : ∀ i, IntegrableOn (fun q => d q i) S (Λ Plane)) :
    IntegrableOn (fun q => P.col r (d q)) S (Λ Plane)
  cost_cartRows₂ {p : Nat.Primes} {S : Set Plane} (hS : Shell p S) (x y : Plane)
      (P : RingPrism p) (M : Bell.Market p) {α X ι ι' : Type} [Finite α] [Nonempty α]
      [Finite X] [Fintype ι] [Fintype ι'] (k : ℕ)
      {f : α → X → ℤ}
      (hf : Function.Bijective (fun a i => (f a i : ZMod (p.val^k))))
      {r : ι → P.Row (X → P.R)} (hr : P.RowsBound r k)
      {r' : ι' → P.Row (X → P.R)} (hr' : P.RowsBound r' k)
      {d : Plane → ι → ℝ} (hd : ∀ i, IntegrableOn (fun q => d q i) S (Λ Plane))
      {d' : Plane → ι' → ℝ} (hd' : ∀ i, IntegrableOn (fun q => d' q i) S (Λ Plane)) :
    M.cost (P.cartRows S x f r d + P.cartRows S y f r' d').run =
      ∫ q in S, P.col2 k r (d q) r' (d' q) ⟪y - x, q⟫ ∂Λ Plane
  integrableOn_col2 {p : Nat.Primes} {S : Set Plane} (hS : Shell p S)
      (P : RingPrism p) {X ι ι' : Type} [Finite X] [Finite ι] [Finite ι'] (k : ℕ)
      (r : ι → P.Row (X → P.R)) (r' : ι' → P.Row (X → P.R))
      {d : Plane → ι → ℝ} (hd : ∀ i, IntegrableOn (fun q => d q i) S (Λ Plane))
      {d' : Plane → ι' → ℝ} (hd' : ∀ i, IntegrableOn (fun q => d' q i) S (Λ Plane))
      {w : Plane → ℝ} (hw : IntegrableOn w S (Λ Plane)) :
    IntegrableOn (fun q => P.col2 k r (d q) r' (d' q) (w q)) S (Λ Plane)
  wallet {p : Nat.Primes} {S : Set Plane} (hS : Shell p S)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p)
      {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
      {M m : ℕ} (hM : 0 < M) (dvd : p.val ^ m ∣ M)
      (x y : Plane) {g j : Plane → ℝ} (hg : Costed g) (hj : Costed j)
      {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ {α : Type} [Finite α] [Nonempty α] {z : α → 𝓞 K}, BoxFits b M z →
      (coords p x b z k g + branch x v 0 z m j).Pays (hold p y z)
        (ε + ∫ q in S,
          boxWeight p (Module.finrank ℚ K) M m * (⟪y - x, q⟫ - (g q)⁺)⁺ +
          m * (⟪y - x, q⟫ - (j q)⁺)⁺ ∂Λ Plane)
  mail_pays {p : Nat.Primes} {S : Set Plane} (hS : Shell p S)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p)
      {ι : Type} {b : Module.Basis ι ℤ (𝓞 K)}
      {M m : ℕ} (hM : 0 < M) (dvd : p.val ^ m ∣ M)
      {α : Type} [Finite α] [Nonempty α] {z : α → 𝓞 K} (hz : BoxFits b M z)
      {P Q : Mail} (hp : P.On S) (hq : Q.On S) :
    (P.cart v z m).Pays (Q.cart v z m)
      ((P.join Q).bill S (boxWeight p (Module.finrank ℚ K) M m) m -
        P.bill S (boxWeight p (Module.finrank ℚ K) M m) m)
  cost_mail {p : Nat.Primes} {S : Set Plane} (hS : Shell p S) (μ : Bell.Market p)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p)
      {ι : Type} {b : Module.Basis ι ℤ (𝓞 K)}
      {M m : ℕ} (hM : 0 < M) (dvd : p.val ^ m ∣ M)
      {α : Type} [Finite α] [Nonempty α] {z : α → 𝓞 K} (hz : BoxFull b M z)
      {P : Mail} (hp : P.On S) :
    μ.cost (P.cart v z m).run = P.bill S (boxWeight p (Module.finrank ℚ K) M m) m
  cost_records {p : Nat.Primes} (μ : Bell.Market p) {s : Finset Plane} (hs : s.Nonempty)
      {α X : Type} [Finite α] [Nonempty α] {f : α → X} (hf : Function.Injective f) :
    μ.cost (∑ x ∈ s, hold p x f).run = gwidth s * Real.log (Nat.card α)

end OAI.NumberTheory.BSD.C02
