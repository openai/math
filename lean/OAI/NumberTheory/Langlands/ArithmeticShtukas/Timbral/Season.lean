module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.Spring

/-! An abstract season at a fixed width sequence. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary

structure Season (t : Timbral d) (l : S.Scope p) (y : ℕ → S.QuakeShape)
    {I : Type} (U : UFrame I) where
  base : I → t.Tally l y
  P : I → ℝ
  D : I → ℝ

namespace Season

variable {I : Type} {U : UFrame I} (s : t.Season l y U)

abbrev year (i : I) (n : ℕ) : t.Tally l y := { s.base i with n }

def Fair : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ ε > 0, ∀ᶠ i in U.f, (s.year i n).Fair ε δ (s.P i) (s.D i)

variable (m : I → Cabin)

abbrev hosts := fun i => (s.base i).host (m i)
abbrev lineup : ∀ i, ℕ → Set ((s.base i).Purse (m i)) := fun i n => (s.year i n).lineup (m i)
abbrev purses := ∀ i, (s.base i).Purse (m i)

abbrev posts := Host.Posts (s.hosts m)

abbrev row (z : s.posts m) (i : I) := fun j => z ⟨i,j⟩

abbrev raw (z : s.posts m) : ∀ j : Cabin.Ix m, ℕ → Set ((s.base j.1).Note) := fun j : Cabin.Ix m =>
  fun n => (s.year j.1 n).raw ((s.base j.1).v.inc (z j))

abbrev notes := ∀ j : Cabin.Ix m, (s.base j.1).Note
abbrev Pe := fun j : Cabin.Ix m => s.P j.1
abbrev De := fun j : Cabin.Ix m => s.D j.1

abbrev loft := Host.loft U (s.hosts m)
abbrev High := Host.Loft (s.hosts m)
abbrev inlays := ∀ j : s.High m, (s.base j.1).Note

abbrev Ph := fun j : s.High m => s.P j.1
abbrev Dh := fun j : s.High m => s.D j.1
abbrev air : ∀ j : s.High m, ℕ → Set ((s.base j.1).Note) := fun (j : s.High m) n =>
  (s.year j.1 n).raw ((s.base j.1).v.inc ((s.base j.1).v.a.trim j.2.2))

namespace Fair

variable {s} (h : s.Fair)
include h

lemma money : ∀ᶠ i in U.f, 0 < s.D i := by
  obtain ⟨_,_,e⟩ := h 0 1 one_pos
  exact e.mono fun _ h => h.unit

lemma mass : ∀ᶠ i in U.f, 0 < s.P i := by
  obtain ⟨_,_,e⟩ := h 0 1 one_pos
  exact e.mono fun _ h => h.mass

lemma money_e : ∀ᶠ j in (Cabin.era U m).f, 0 < s.De m j :=
  (Cabin.fst U m).tendsto.eventually h.money

end Fair
end Season
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
