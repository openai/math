module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Console.Stride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

/-- Boolean time splitting and Witt action. -/
@[ext]
structure Actor (p : Nat.Primes) (X : C) where
  time : Events ℝ (End X)
  scalar : AInf p →+* End X
  range : time (Ico 0 (Phase.period p)) = 1
  countable : time.IsCountablyAdditive
  comm (B a) : Commute (time B) (scalar a)

namespace Actor
open Phase
variable (A : Actor p X)

def twist (j : ℤ) := A.scalar.comp (AInf.phi ^ j).toRingHom

def eval : Set ℝ ⊕ AInf p → End X
  | .inl B => A.time B
  | .inr a => A.scalar a

def space (B) := reach (A.time B)

/-- The multiples of ξ (in Frobenius frame j). Modding these out
is taking the untilt quotient. -/
def ash (j) := reach (A.twist j (AInf.xi p 0))

/-- Multiples of p. -/
def residue (p : Nat.Primes) (X : C) := reach (p : End X)

variable (k : Console (Cp p) (End X) u)

structure Centered : Prop where
  time (B) : k.Central (A.time B)
  scalar (a) : k.Central (A.scalar a)

/-- A characterization condition, local in time, with a loss in jet
precision and strict margins. Shift read off modulo p. -/
structure Resonates (D : ℝ) : Prop extends A.Centered k where
  near {x j lo hi w} (hl : lo < wave p j x) (hr : wave p j x < hi)
      (hw : w < wave p j x - D) :
    ∃ U ∈ 𝓝 x, ∀ B, MeasurableSet B → B ⊆ U →
    ∀ b : TiltInt p, k.Stride (A.space B) (residue p X) (TiltInt.sharp b)
      (A.twist j (AInf.teich b)) lo hi w

/-- Shift by the speed fits, and we ask for a precision r between
destination width and speed. -/
structure Flight (I J : NonemptyInterval ℝ) (r v : ℝ) : Prop where
  width : J.length ≤ r
  step : r ≤ v
  shift : I + NonemptyInterval.pure v ≤ J

/-- Precise shift rule: no loss, margins closed, on the untilt quotient.
For each direction read off both forward and backward jets. -/
structure Sharp : Prop extends A.Centered k where
  leap {I J} (hi : I ≤ u.span) (hj : J ≤ u.span)
      {B j r} (h : ∀ x ∈ B, Flight I J r (wave p j x)) (a : AInf p) :
    Sends (k.shift J - A.twist j a) (A.space B ⊓ k.band I)
      (k.van (AInf.θ a) r ⊔ A.ash j) ∧
    Sends (A.twist j a * k.shift J - 1) (A.space B ⊓ k.band I)
      (k.flip.van (AInf.θ a) r ⊔ A.ash j)

/-- At the window endpoint. -/
def Vanishes (D : ℝ) : Prop :=
  ∀ (a : TiltInt p) B, (∀ x ∈ B, ↑(D * Real.exp x) ≤ Tilt.v a.val) →
    A.scalar (AInf.teich a) * A.time B = 0

variable {A k}

lemma Centered.space (h : A.Centered k) (B) : k.Stable (A.space B) :=
  (h.time B).reach

lemma Centered.ash (h : A.Centered k) (j) : k.Stable (A.ash j) :=
  (h.scalar _).reach

lemma Resonates.mono {D D'} (h : A.Resonates k D) (hd : D ≤ D') :
    A.Resonates k D' where
  toCentered := h.toCentered
  near hl hr hw := h.near hl hr (hw.trans_le (sub_le_sub_left hd _))

lemma mem_space {B f} : f ∈ A.space B ↔ A.time B ❯ f = f :=
  mem_reach_idem (A.time.idempotent _)

variable (A)

lemma twist_space (B j a) : Pres (A.twist j a) (A.space B) :=
  Sends.reach_of_comm (A.comm _ _).symm

lemma twist_ash (j a) : Pres (A.twist j a) (A.ash j) :=
  Sends.reach_of_comm ((Commute.all _ _).map (A.twist j))

end Actor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
