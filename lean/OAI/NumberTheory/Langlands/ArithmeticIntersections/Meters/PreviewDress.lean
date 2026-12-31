module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tailor

/-!
# Preview of a mounted play on a single channel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {K : LabelKit}
variable {p : Nat.Primes}

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
variable {o : Loom K} {c : Crown U o.proto} {σ : Script K} {E : Finset Nat.Primes}

/-- Channel on which a dress rehearsal can be tested. -/
structure Look (T : PlaceTower) (U : UFrame ℕ) (p : Nat.Primes) where
  f : Filter (Lantern p)
  ne : f.NeBot
  sky : f ≤ Lantern.sky U p
  v : Sectors
  level (m : ℕ) (v₀ : AbovePrime (T.K m) p) (h : v (T.K m) = v₀.val) :
    ∀ᶠ j in f, ∀ᶠ s in haze.f,
      ∀ x, j.ear.e s ((T.K m).emb x) = (T.emb p m v₀) x

variable {T : PlaceTower}

def Look.links (l : Look T U p) {x y : Stock U} (g : GA x y) (a : Gleam p x) (b : Gleam p y) :
    Prop :=
  ∀ᶠ j in l.f, ∃ g', Stack.Shows j.n g g' ∧ j.wire g' (a j) = b j

def Gleam.pair {x y : ChainShelf} (a : Gleam p x) (b : Gleam p y) :
    Gleam p (fun n => x n ⋄₉ y n) :=
  fun j => j.couple (a j) (b j)

/-- The evaluator and witnesses in spots. -/
structure Preview (a : Tailor o c σ) (l : Look T U p) (t : PosReal) where
  X : Lab K → Type
  dist : ∀ A, X A → X A → ℝ
  P : Play σ p X
  W {A : Lab K} : X A → Gleam p (slot o c t A) → Prop
  sample (i) : W (P.sample i) (a.sample i t)
  shot (i h) : W (P.shot i h) ((a.shot i t).glimpse p h.val)
  anchor (A z) : W (P.anchor A z) (Gleam.red p _ z)
  congr {A} {x : X A} {α β} : W x α → (∀ᶠ j in l.f, α j = β j) → W x β
  length {A} {x y : X A} {α β} {r : ℝ} :
    W x α → W y β →
    Tendsto (fun j => Dist.dist (α j) (β j)^2) l.f (𝓝 r) → dist A x y ^ 2 = r

  gate {A B} (g : Gate A B) {x : X A} {α β} :
    W x α → l.links (turn o c t g) α β → W (P.push g x) β
  prod {A B} {x : X A} {y : X B} {α β γ} :
    W x α → W y β → l.links (mix o c t A B) (Gleam.pair α β) γ → W (P.tens x y) γ

namespace Tailor

structure Ready [VerticalSystem] (a : Tailor o c σ) (T : PlaceTower) (E : Finset Nat.Primes)
    (sch : Story.Schedule) : Prop extends a.PaidUp E sch where
  on : c.On
  OK {p : Nat.Primes} (hp : p ∈ E) (t) (l : Look T U p) (w : Preview a l t) :
    w.P.Correct w.dist l.v o.rate t

end Tailor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
