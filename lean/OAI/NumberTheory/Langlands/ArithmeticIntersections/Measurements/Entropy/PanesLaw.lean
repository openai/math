module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Policy

/-!
# Terminal rewards and arithmetic comparison with K packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Horiz

open Thin Desk

def task (r : Request) (i : r.idx) : Leaf :=
  ⟨r.P,(r.bin i).s,(r.bin i).c,r.q,r.a/(r.bin i).c.h,r.b/(r.bin i).c.l,r.N⟩

end Horiz

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue}

/-- One literal packet per bin. -/
abbrev Suite (V : Venue) (P : File V → Prop) (rigid : Bool) (r : Request) :=
  ∀ i, Packet V P rigid (Horiz.task r i)

def showings {P rigid r} (x : Suite V P rigid r) (h : Bundle V → ℝ) :=
  fun i => (x i).report h

/-- Full N price inequality, in threshold form over venue,
all linked price problems simultaneously. -/
def Answers {I : Type} (E : Finset Nat.Primes) (r : I → Request)
    (P : File V → Prop) (rigid : Bool) (h : Bundle V → ℝ) : Prop :=
  ∀ x : ∀ i, Suite V P rigid (r i),
    Support V.B V.ap V.M E r (fun i => showings (x i) h)

/-- Any selection among the two families of special starts.
Apply for example to `special U` for some palette subset U. -/
def Selection (P : File V → Prop) : Prop :=
  ∀ F, P F → special Set.univ F

lemma selection_special (U : Set Palette) : Selection (V := V) (special U) := by
  rintro _ ⟨_,h,rfl⟩
  cases h with
  | spark g b n _ hn => exact ⟨_,.spark g b n (Set.mem_univ _) hn,rfl⟩
  | marker g m G hg => exact ⟨_,.marker g m G hg,rfl⟩


variable {I : Type} {r : I → Request} {E : Finset Nat.Primes}

/-- A bid for comparison. For each task (bin), ask for
some number of copies, each a terminal of some lane count with
that task's specification. (Lanes meeting the specification must
encode the terminal symbol exactly.) Make the total lane count
`width` per bin. We allow such a group even if empty. -/
structure Bid (V : Venue) (E : Finset Nat.Primes) (r : I → Request) where
  contest : Contest V E r
  width : ℕ
  wide : 0 < width
  copies : Tasks r → ℕ
  lanes : Tasks r → ℕ
  pos (b) : 0 < lanes b
  line (b) : Fin width ≃ Fin (copies b) × Fin (lanes b)

namespace Bid
variable (a : Bid V E r)

/-- Members of the group. -/
abbrev Member := Σ b, Fin (a.copies b)

/-- Terminal for the given bin serving one particular line. -/
def terminal (j : Fin a.width) (b : Tasks r) : a.Member :=
  ⟨b,(a.line b j).1⟩

/-- Raw entropy per lane. -/
def energy (e : a.Member → ℝ) (j : Fin a.width) (b : Tasks r) :=
  e (a.terminal j b) / a.lanes b

/-- Report on each line: normalize by aperture,
and set height to zero. -/
def sheet (e : a.Member → ℝ) (j : Fin a.width) (i : I) (b : (r i).idx) : Ridge.Report :=
  ⟨a.energy e j ⟨i,b⟩ / ((r i).bin b).c.arch, 0⟩


/-- Offer that many copies of the reward in measurements:N:pf.
Use the stronger threshold stake at the bid's chosen contest:
the bound on every positive-mass threshold recovers
the conditional-average price estimate as well. -/
def reward (e : a.Member → ℝ) :=
  ∑ j, (a.contest.stake - ∑ᶠ i, (r i).charge E.card (a.sheet e j i))

/-- Slice by the total entropy at each terminal. -/
def slice [Finite I] (ok : Reflects V) (e : a.Member → ℝ) : Rule V where
  J := a.Member
  pole t := ((r t.1.1).bin t.1.2).s
  entropy := e
  accepts t u := u.Registers (Horiz.task (r t.1.1) t.1.2) (a.lanes t.1)
  stable h := ok h
  reward := a.reward e

end Bid

/-- Terminal reward schedule. All slices. -/
def auction (ok : Reflects V) [Finite I] (E : Finset Nat.Primes) (r : I → Request)
    (P : File V → Prop) (rigid : Bool) : Law P where
  rigid := rigid
  rules := {s | ∃ (a : Bid V E r) (e : a.Member → ℝ), s = a.slice ok e}


/-- N:pf at one venue (threshold version), also stating
budget splitting in this setting. -/
structure Pricing (V : Venue) : Prop where
  reflects : Reflects V
  budget (P : File V → Prop) : Selection P → BudgetPrinciple P
  pays (E : Finset Nat.Primes)
    {I : Type} [Finite I] (r : I → Request) (hr : ∀ i, (r i).Valid E)
    (P : File V → Prop) (sel : Selection P) (rigid) :
    (auction reflects E r P rigid).Valid ∧
      ∀ h, (auction reflects E r P rigid).Feasible h → Answers E r P rigid h
  exists_packet (r : Leaf) : 0 < r.N → ∀ P rigid, Nonempty (Packet V P rigid r)
  deficit (E : Finset Nat.Primes) (r : Request)
    (he : two ∈ E) (hr : r.Valid E)
    (P) (sel : Selection P) (rigid) (x : Suite V P rigid r) (h) (i : r.idx) :
    (showings x h i).entropy ∈ Set.Icc 0 r.K

lemma Pricing.fund (k : Pricing V)
    (E : Finset Nat.Primes)
    {I : Type} [Finite I] (r : I → Request) (hr : ∀ i, (r i).Valid E)
    (P) (sel : Selection P) (rigid) :
    ∃ h, (auction k.reflects E r P rigid).MinimalHeight h ∧ Answers E r P rigid h := by
  have := k.budget P sel
  obtain ⟨v,t⟩ := k.pays E r hr P sel rigid
  obtain ⟨h,m⟩ := BudgetPrinciple.existence _ v
  exact ⟨h,m,t _ m.1⟩

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
