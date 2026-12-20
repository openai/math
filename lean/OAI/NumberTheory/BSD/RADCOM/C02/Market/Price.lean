module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Show
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Stamp
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
public import OAI.NumberTheory.RankCircuits.DeskTheory.Clock

@[expose] public section
noncomputable section

open Filter Topology
open OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM
open Dusk

variable {K : Type} [Field K]
variable {S : Scene} {α β ξ : Type}

/-- A matrix card fired locally (automatically subtracts meter). -/
def Charge.Card.dusk (C : Charge.Card K) (v : FinPlace K) (x : α → C.X) (p q : S.Site)
    (s r : ℝ) : Ledger S v.1 α :=
  pack fun i => C.ledger v.2 i.market ⟨i.t,i.pos⟩ x p q s r

@[simp] lemma Charge.Card.pre_dusk (C : Charge.Card K) (v : FinPlace K) (x : α → C.X)
    (p q : S.Site) (s r : ℝ) (g : β → α) :
    pre g (C.dusk v x p q s r) = C.dusk v (x ∘ g) p q s r := by
  rw [dusk, dusk, pre_pack]
  apply pack_congr (.of_forall fun i => ?_)
  simp only [ledger, map_add, Aero.pre_mint, Aero.pre_coin]
  rfl

namespace Rostrum

abbrev Deck := TPM.Deck Fan.E
abbrev Clock := DeskTheory.Proof.Clock
abbrev horizon : Filter Clock := DeskTheory.Proof.Clock.horizon

variable (D : Deck)

def Show.dusk (q : Show K α ξ) (v : FinPlace K) (s : ℝ) : Ledger D.S v.1 (α × ξ) :=
  (∑ i, (q.hit i).card.dusk v ((q.hit i).sym ∘ Prod.snd)
    (D.a.site (s • (q.hit i).col)) (D.a.site (s • (q.hit i).row)) s s) +
  ∑ j, Dusk.stamp D.S v.1 (D.a.site (s • (q.note j).p)) (q.note j).read

def pay [Finite α] {p} (d : Day S p) (x : Ledger S p α) : ℝ :=
  (cost d x).toReal

/-- A packet, its price parameters, and its finite-place background.
It may use extra hidden legs Ω behind the service alphabet `α`. -/
structure Package (D : Deck) (K : Type) [Field K] (α : Type) where
  Ω : Type
  [fin : Finite Ω]
  [inh : Nonempty Ω]
  read : Ω → α
  state (v : FinPlace K) (j : Clock) : Ledger D.S v.1 Ω
  /-- Entropy. -/
  e : ℝ
  /-- Height allowance. -/
  h : ℝ

attribute [instance] Package.fin Package.inh

variable {D}

namespace Package
variable (P : Package D K α)

/-- Submit. -/
def add (q : Show K α ξ) (v : FinPlace K) (j : Clock) (s : ℝ) :
    Ledger D.S v.1 (P.Ω × ξ) :=
  pre Prod.fst (P.state v j) + pre (Prod.map P.read id) (q.dusk D v s)

/-- Increment for the submission. -/
def tick [Finite ξ] (q : Show K α ξ) (s : ℝ) (v : FinPlace K) (j : Clock)
    (d : Day D.S v.1) : ℝ :=
  pay d (P.add q v j s) - pay d (P.state v j)

/-- Forward copy increment. -/
def turn (s : ℝ) (v : FinPlace K) (j : Clock) (d : Day D.S v.1) : ℝ :=
  pay d (P.state v j + stamp D.S v.1 (D.S.core s) P.read) - pay d (P.state v j)

def send (f : α → β) : Package D K β :=
  ⟨P.Ω, f ∘ P.read, P.state, P.e, P.h⟩

def pi {I : Type} [Fintype I] {A : I → Type}
    (g : ∀ i, Package D K (A i)) : Package D K (∀ i, A i) :=
  ⟨∀ i, (g i).Ω, fun w i => (g i).read (w i),
    fun v j => ∑ i, pre (· i) ((g i).state v j),
    ∑ i, (g i).e, ∑ i, (g i).h⟩

/-- The package's background is nonnegative, holds its port,
and has bounded finite price each clock tick (not necessarily uniformly). -/
structure Ready : Prop where
  pos (v j) : 0 ≤ P.state v j
  holds (v j) : P.state v j + stamp D.S v.1 0 P.read ≤ P.state v j
  price (v j d) : cost d (P.state v j) = pay d (P.state v j)
  bounded (v j) : Mean.Bounded (fun d => pay d (P.state v j))
  e : 0 ≤ P.e
  h : 0 ≤ P.h

end Package

variable [NumberField K]

abbrev Means (S : Scene) (K : Type) [Field K] :=
  ∀ v : FinPlace K, Mean (Day S v.1)

def weight (K : Type) [Field K] [NumberField K] : ℝ := (Module.finrank ℚ K : ℝ)⁻¹

structure Award (μ : Means D.S K) (P : Package D K α) [Finite ξ]
    (q : Show K α ξ) (U : ℝ) : Prop where
  price (v j d) {s} (hs : 0 ≤ s) :
    cost d (P.add q v j s) = pay d (P.add q v j s)
  bounded (v j) {s} (hs : 0 ≤ s) :
    Mean.Bounded (P.tick q s v j)
  upper (v) {s} (hs : 0 ≤ s) :
    Tendsto (fun j => (μ v).avg (fun d => (P.tick q s v j d - s * U)⁺))
      horizon (𝓝 0)
  budget (vs : Finset (FinPlace K)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in horizon, weight K * ∑ v ∈ vs, (U - (μ v).avg (P.tick q 1 v j)) ≤
      P.h + q.charge + ε

/-- Local entropy price rule. -/
structure Revenue (μ : Means D.S K) (P : Package D K α) : Prop where
  bounded (v j) {s} (hs : 0 ≤ s) : Mean.Bounded (P.turn s v j)
  copy (v) {s} (hs : 0 ≤ s) :
    Tendsto (fun j => (μ v).avg (fun d => |P.turn s v j d - s * P.e|))
      horizon (𝓝 0)

/-- Joint budget rule. -/
structure Prizes (D : Deck) (K : Type) [Field K] [NumberField K] (μ : Means D.S K) where
  /-- Allowed package. -/
  ok {α : Type} [Finite α] [Nonempty α] (P : Package D K α) : Prop
  ready {α : Type} [Finite α] [Nonempty α] {P : Package D K α} :
    ok P → P.Ready
  pi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {g : ∀ i, Package D K (A i)} :
    (∀ i, ok (g i)) → ok (Package.pi g)
  send {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] {P : Package D K α}
    {f : α → β} :
    ok P → Function.Injective f → ok (P.send f)
  revenue {α : Type} [Finite α] [Nonempty α] {P : Package D K α} :
    ok P → Revenue μ P
  award {α ξ : Type} [Finite α] [Nonempty α] [Finite ξ] [Nonempty ξ] {P : Package D K α}
    (h : ok P) (q : Show K α ξ) :
    ∃ U, Award μ P q U

end Rostrum
end OAI.NumberTheory.BSD.RADCOM
