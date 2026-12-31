module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Written

/-!
# Names for clips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements

/-- A name for a listener-synchronous clip at prime `p`. -/
abbrev Volume (p : ℕ) [Fact p.Prime] (X : ℕ → Type) :=
  (s : ℕ) → Scroll p (X s)

variable [VerticalSystem]
variable {p : ℕ} [Fact p.Prime] {X : ℕ → Type} [∀ s, Finite (X s)]

def Volume.openAt (v : Volume p X) (a : Ear p) : a.r.Clip X :=
  fun s => draw s a (v s)

lemma Written.named {x : (a : Ear p) → a.r.Clip X}
    (h : Written p x) : ∃ v : Volume p X, Volume.openAt v = x := by
  choose v hv using h
  exact ⟨v, funext fun a => funext fun s => hv s a⟩

/-- Name for a listener-synchronous grant. -/
abbrev Catalog (S : ChainShelf) :=
  (n : ℕ) → (p : Nat.Primes) → ℝ → ℝ → Volume p (S n).flat

variable {S T : ChainShelf}

def Catalog.act (c : Catalog S) : Grant S :=
  fun n l m t => Volume.openAt (c n l.p m t) l.ear

namespace Grant

def Listed (x : Grant S) : Prop :=
  ∀ n (p : Nat.Primes) m t, Written p fun a => x n a.listener m t

variable {x : Grant S} {y : Grant T}

lemma Listed.pair (h : x.Listed) (k : y.Listed) : (x.pair y).Listed :=
  fun n p m t => (h n p m t).both (k n p m t)

lemma Listed.dil (h : x.Listed) (q : ℝ) : (x.dil q).Listed :=
  fun n p m t => h n p m (t*q)

lemma Listed.named (h : x.Listed) : ∃ c : Catalog S, Catalog.act c = x := by
  choose c hc using fun n p m t => (h n p m t).named
  refine ⟨c, ?_⟩
  funext n l m t
  exact congrFun (hc n l.p m t) l.ear

end Grant
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
