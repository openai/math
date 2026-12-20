module
public import OAI.NumberTheory.EllipticRank.Apex.Mist.Routing
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Chord
public import OAI.NumberTheory.RankCircuits.Config.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- Input bits and exterior bits. -/
structure Cabin (C : B.Coast) (α : Type) where
  wire : A.Wire → α → ZMod 2
  echo : (j : B.F.Entry) → (k : C.sea j) → α → ZMod 2

namespace Cabin

variable (P : Cabin C α)

/-- Literal raw-minus-exterior. -/
def air [Fintype A.Wire] (j : B.F.Entry) :=
  chord (B.joins j) P.wire - ∑ k, P.echo j k

variable {β : Type}

def comp (f : β → α) : Cabin C β where
  wire i := P.wire i ∘ f
  echo j k := P.echo j k ∘ f

lemma air_comp [Fintype A.Wire] (f : β → α) (j) :
    (P.comp f).air j = P.air j ∘ f := by
  ext
  simp [air,chord,comp]

variable (K) [Fintype A.Wire]

def In : Config S K α := ∑ i, Config.record (S.core (B.depth i)) (P.wire i)
def Out : Config S K α := ∑ j, Config.record (S.core beat) (P.air j)

@[simp] lemma good_In : (P.In K).Good := by simp [In]
@[simp] lemma good_Out : (P.Out K).Good := by simp [Out]

variable (f : β → α)
@[simp] lemma pull_In : Config.pull f (P.In K) = (P.comp f).In K := by
  simp [In,comp]
@[simp] lemma pull_Out : Config.pull f (P.Out K) = (P.comp f).Out K := by
  simp [Out,air_comp]

end Cabin

namespace Coast
variable (C)

abbrev Port := A.Wire ⊕ ((j : B.F.Entry) × (C.sea j : Type))

def color : C.Port → Sector ι
  | .inl i => A.color i
  | .inr q => q.2

end Coast

namespace Cabin
variable (P : Cabin C α)

def send : C.Port → α → ZMod 2
  | .inl i => P.wire i
  | .inr q => P.echo q.1 q.2

lemma send_comp {β : Type} (f : β → α) (q) : (P.comp f).send q = P.send q ∘ f := by
  cases q <;> rfl

/-- Taps at zero and along faces to ensure halo confinement. -/
structure Shield (d : ℝ) (c : Config S K α) : Prop where
  held q : c.Holds (S.core 0) (P.send q)
  dry (q) : ∀ f ∈ (C.color q).faces,
    c.Holds (here a (dab (C.color q) d f)) (P.send q)

/-- Extra taps to get approximate propagation via Hoist. -/
def Back (t : A.Wire → ℝ) (c : Config S K α) :=
  ∀ i, c.Holds (S.core (-(t i))) (P.wire i)

variable {P} {d : ℝ} {t : A.Wire → ℝ} {c x : Config S K α}

lemma Shield.add (h : P.Shield d c) : P.Shield d (c+x) :=
  ⟨fun q => (h.held q).add,fun q f m => (h.dry q f m).add⟩

lemma Back.add (h : P.Back t c) : P.Back t (c+x) :=
  fun i => (h i).add

lemma Shield.air [Fintype A.Wire] (h : P.Shield d c) (j) :
    c.Holds (S.core 0) (P.air j) := by
  intro a b e
  have ew (i) : P.wire i a = P.wire i b := h.held (.inl i) e
  have ee (k) : P.echo j k a = P.echo j k b := h.held (.inr ⟨j,k⟩) e
  simp [Cabin.air,chord,ew,ee]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
