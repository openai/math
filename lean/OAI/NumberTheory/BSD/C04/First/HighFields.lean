module
public import OAI.NumberTheory.BSD.C04.High
public import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
# Eventual availability of points and fields

High exhaustion of coefficient fields lets us use finite data in a
component, where even the amount of data may vary with the counter.
-/

@[expose] public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04
open C02

variable {I : Type} {u : Ultrafilter I} {K : I → NF} {n : I → ℕ} {E : Geo}

theorem Exhausts.nf (h : Exhausts u K) (F : NF) :
    ∀ᶠ i in u, F ≤ K i := h F

theorem High.nf (h : High u K n) (F : ℕ → NF) :
    ∀ᶠ i in u, F (n i) ≤ K i := h.contains fun j => F j

theorem Exhausts.defined (h : Exhausts u K) {P : Pt}
    (hP : P ∈ Algebraic E) :
    ∀ᶠ i in u, P ∈ Defined E (K i).field := by
  obtain ⟨F, _, hp⟩ := exists_defined hP
  exact (h F).mono fun _ hi => Defined.mono hi hp

theorem Exhausts.defined_all (h : Exhausts u K)
    {α : Type*} [Finite α] {P : α → Pt}
    (hP : ∀ a, P a ∈ Algebraic E) :
    ∀ᶠ i in u, ∀ a, P a ∈ Defined E (K i).field :=
  eventually_all.mpr fun a => h.defined (hP a)

/-- Eventual properties increasing in the field also apply on the diagonal. -/
theorem High.diagonal (h : High u K n) {P : ℕ → NF → Prop}
    (hmono : ∀ j, Monotone (P j))
    (hp : ∀ j, ∀ᶠ i in u, P j (K i)) :
    ∀ᶠ i in u, P (n i) (K i) := by
  choose k hk using fun j => (hp j).exists
  exact (h.nf (fun j => K (k j))).mono fun i hi => hmono (n i) hi (hk (n i))

theorem High.defined_all (h : High u K n)
    {α : ℕ → Type*} [∀ j, Finite (α j)] {P : ∀ j, α j → Pt}
    (hP : ∀ j a, P j a ∈ Algebraic E) :
    ∀ᶠ i in u, ∀ a, P (n i) a ∈ Defined E (K i).field :=
  h.diagonal (P := fun j F => ∀ a, P j a ∈ Defined E F.field)
    (fun _ _ _ he hp a => Defined.mono he (hp a))
    (fun j => h.exhausts.defined_all (hP j))

end OAI.NumberTheory.BSD.C04
