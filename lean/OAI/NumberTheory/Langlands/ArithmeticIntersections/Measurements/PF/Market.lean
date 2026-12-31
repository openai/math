module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Budget
public import OAI.NumberTheory.Langlands.GField

/-!
# Sensor comparison interface

Instead of one large comparison theorem (indexed families of all processes,
many hypotheses), we specify predicates on families of probes, with closure
properties. To use the sensor comparison:

* Have `B : Samples N`, `[VerticalSystem] [Nontrivial N]`, `M : Market B`, `[M.Law]`.
* `M.Regular x` ensures generic pricing regularity at one configuration.
* `M.Dil x` concerns a family `x` of configurations parametrized by a
  nonnegative dilation about the origin. It additionally ensures homogeneity
  and convexity (even with vertical translations).
* `M.Compare E x y c` is a secant comparison (supporting-generic `x`
  parametrized by a small nonnegative real, versus measured-mean `y` at
  primes in `E`, cost allowance `c`).
* `M.Compatible R x y` says `x,y` are dilation families compatible for
  a total measuring scale `R` (a background permitted in sensor comparison).

Use constructors `M.dil_sensor`, `M.compare_sensor` etc., then dot notation on
proofs: e.g. `h.mul`, `h.regular`, `h.bound`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open Filter
open scoped Topology

variable {N : Type}

/-- Sensor market. Use the `Law` typeclass. -/
structure Market (B : Samples N) where
  Regular {L : Type} [Finite L] : B.Pack L → Prop
  Dil {L : Type} [Finite L] : (ℝ → B.Pack L) → Prop
  Compare {L : Type} [Finite L] :
    Finset Nat.Primes → (ℝ → B.Pack L) → B.Pack L → ℝ → Prop

/-- Include alphabet values in the algebraic closure. -/
def includeY (F : GField) {I L : Type} (y : I → L → F) (i : I) (l : L) :
    AlgClosure ℚ := F.emb (y i l)

namespace Market

variable {B : Samples N}

/-- Compatible pair of background families for measuring at total scale `R`.
Both have dilation laws down to zero scale; comparison is possible between
the first at scale `R / #E` and the second at local scales. -/
structure Compatible {L : Type} [Finite L] (M : Market B) (R : ℝ) (x y : ℝ → B.Pack L) :
    Prop where
  left : M.Dil x
  right : M.Dil y
  compare (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ) : E.Nonempty →
    (∀ p ∈ E, 0 ≤ γ p) → ∑ p ∈ E, γ p = R →
      M.Compare E (fun _ => x (R / E.card)) (B.mix fun p => y (γ p)) 0

/-- Market laws. -/
class Law [VerticalSystem] [Nontrivial N] (M : Market B) : Prop where
  regular_one {L} [Finite L] : M.Regular (1 : B.Pack L)
  regular_mul {L} [Finite L] {x y : B.Pack L} :
    M.Regular x → M.Regular y → M.Regular (x * y)
  regular_pull {L K} [Finite L] [Finite K] {x : B.Pack L} :
    M.Regular x → ∀ f : K → L, M.Regular (B.pull f x)
  regular_push {L K} [Finite L] [Finite K] {x : B.Pack L} :
    M.Regular x → ∀ f : L → K, M.Regular (B.push f x)
  regular_vert {L} [Finite L] {x : B.Pack L} :
    M.Regular x → ∀ v, M.Regular (B.vert v x)
  regular_lt_top {L} [Finite L] {x : B.Pack L} :
    M.Regular x → B.price x < ⊤
  regular_losses {L} [Finite L] {x : B.Pack L} :
    M.Regular x → ∃ c : ℝ, ∀ E : Finset Nat.Primes,
      E.card * B.price x ≤ (∑ p ∈ E, B.av p x) + c

  dil_regular {L} [Finite L] {x : ℝ → B.Pack L} :
    M.Dil x → ∀ {t}, 0 ≤ t → M.Regular (x t)
  dil_one {L} [Finite L] : M.Dil (fun _ => (1 : B.Pack L))
  dil_congr {L} [Finite L] {x y : ℝ → B.Pack L} :
    M.Dil x → (∀ t, 0 ≤ t → x t = y t) → M.Dil y
  dil_reparam {L} [Finite L] {x : ℝ → B.Pack L} :
    M.Dil x → ∀ {b : ℝ}, 0 ≤ b → M.Dil (fun t => x (t * b))
  dil_mul {L} [Finite L] {x y : ℝ → B.Pack L} :
    M.Dil x → M.Dil y → M.Dil (fun t => x t * y t)
  dil_pull {L K} [Finite L] [Finite K] {x : ℝ → B.Pack L} :
    M.Dil x → ∀ f : K → L, M.Dil (fun t => B.pull f (x t))
  dil_push {L K} [Finite L] [Finite K] {x : ℝ → B.Pack L} :
    M.Dil x → ∀ f : L → K, M.Dil (fun t => B.push f (x t))
  dil_vert {L} [Finite L] {x : ℝ → B.Pack L} :
    M.Dil x → ∀ v, M.Dil (fun t => B.vert (t * v) (x t))
  dil_price {L} [Finite L] {x : ℝ → B.Pack L} :
    M.Dil x → ∀ {t b : ℝ}, 0 < t → 0 ≤ b → B.price (x (t * b)) = (t : EReal) * B.price (x b)
  dil_blend {L} [Finite L] {x : ℝ → B.Pack L} :
    M.Dil x → ∀ {ι : Type} [Finite ι] (w : Weight ι) (s v : ι → ℝ), (∀ i, 0 ≤ s i) →
      B.Blend w (B.vert (w.bary v) (x (w.bary s))) (fun i => B.vert (v i) (x (s i)))

  compare_regular {L} [Finite L] {x : ℝ → B.Pack L} {E y c} :
    M.Compare E x y c → E.Nonempty → ∀ᶠ δ in 𝓝[≥] (0 : ℝ), M.Regular (x δ)
  compare_one (E) {L} [Finite L] :
    M.Compare E (fun _ => (1 : B.Pack L)) 1 0
  compare_mono {L} [Finite L] {x x' : ℝ → B.Pack L} {y y' : B.Pack L} {E c c'} :
    M.Compare E x y c →
    x =ᶠ[𝓝[≥] (0 : ℝ)] x' → (∀ p ∈ E, y p ≤ y' p) → c ≤ c' →
    M.Compare E x' y' c'
  compare_mul {L} [Finite L] {x x' : ℝ → B.Pack L} {E y y' c c'} :
    M.Compare E x y c → M.Compare E x' y' c' →
      M.Compare E (fun δ => x δ * x' δ) (y * y') (c + c')
  compare_pull {L K} [Finite L] [Finite K] {x : ℝ → B.Pack L} {E y c} :
    M.Compare E x y c → ∀ f : K → L, M.Compare E (fun δ => B.pull f (x δ)) (B.pull f y) c
  compare_push {L K} [Finite L] [Finite K] {x : ℝ → B.Pack L} {E y c} :
    M.Compare E x y c → ∀ f : L → K, M.Compare E (fun δ => B.push f (x δ)) (B.push f y) c
  compare_vertAvg {L} [Finite L] {x : ℝ → B.Pack L} {E y c} :
    M.Compare E x y c → ∀ (b : ℝ) (v : Nat.Primes → ℝ), ∑ p ∈ E, v p = E.card * b →
      M.Compare E (fun δ => B.vert b (x δ)) (B.mix fun p => B.vert (v p) y) c
  compare_bound {L} [Finite L] {x : ℝ → B.Pack L} {E y c} :
    M.Compare E x y c → E.Nonempty → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        B.price (x δ) ≤ (δ : EReal) * ((∑ p ∈ E, B.av p y) + c + ε)
          + ((1 - δ * E.card : ℝ) : EReal) * B.price (x 0)

  dil_score {L K} [Finite L] [Finite K] (a : Apt N) (v : Plane) (f : L → K) (s : K → ℝ) :
    M.Dil (fun t => B.score (a.site (t • v)) f (fun l => t * s l))
  compare_score {L K} [Finite L] [Finite K] (E : Finset Nat.Primes)
      (a : Apt N) (v : Plane) (u : Nat.Primes → Plane) (f : L → K)
      (s d : K → ℝ) (t : Nat.Primes → K → ℝ) :
    ∑ p ∈ E, u p = (E.card : ℝ) • v →
    (∀ k, ∑ p ∈ E, t p k = E.card * s k + d k) →
    M.Compare E (fun δ => B.score (a.site v) f (fun k => s k + δ * d k))
      (B.mix fun p => B.score (a.site (u p)) f (t p)) 0

  dil_sensor {I J L} [Finite I] [Finite J] [Nonempty J] [Finite L]
      (F : GField) (a : Apt N) {y : I → L → F} {r : Receiver I J} :
    (∀ i l, IsIntegral ℤ (y i l)) → r.Valid →
    M.Dil (fun t => B.sensor a (includeY F y) r t 0)
  compare_sensor {I J L} [Finite I] [Finite J] [Nonempty J] [Finite L]
      (F : GField) (a : Apt N) {y : I → L → F} {r : Receiver I J}
      {E : Finset Nat.Primes} {γ : Nat.Primes → ℝ}
      {u : ℝ} {o : Offer I J L F} :
    (∀ i l, IsIntegral ℤ (y i l)) → r.Valid → o.Valid r y E γ →
    0 < u → (∀ p ∈ E, 0 ≤ γ p) → ∑ p ∈ E, γ p = E.card * u →
    M.Compare E
      (fun δ => B.sensor a (includeY F y) r u (fun i => -δ * o.d i) *
        B.score 0 id (fun l => -δ * o.levy l))
      (B.mix fun p => B.sensor a (includeY F y) r (γ p) 0)
      (o.fee r)

export Law (regular_one dil_one compare_one dil_score compare_score dil_sensor compare_sensor)

alias Regular.mul := Law.regular_mul
alias Regular.pull := Law.regular_pull
alias Regular.push := Law.regular_push
alias Regular.vert := Law.regular_vert
alias Regular.lt_top := Law.regular_lt_top
alias Regular.losses := Law.regular_losses
alias Dil.regular := Law.dil_regular
alias Dil.congr := Law.dil_congr
alias Dil.reparam := Law.dil_reparam
alias Dil.mul := Law.dil_mul
alias Dil.pull := Law.dil_pull
alias Dil.push := Law.dil_push
alias Dil.vert := Law.dil_vert
alias Dil.price := Law.dil_price
alias Dil.blend := Law.dil_blend
alias Compare.regular := Law.compare_regular
alias Compare.mono := Law.compare_mono
alias Compare.mul := Law.compare_mul
alias Compare.pull := Law.compare_pull
alias Compare.push := Law.compare_push
alias Compare.vertAvg := Law.compare_vertAvg
alias Compare.bound := Law.compare_bound

end Market
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
