module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive

/-! A passive column with a rotor on its domain. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply.Insert
open scoped Ac

variable {N : Ac.{0}} [Tensor N]

structure Coal (Y : N) where
  F : N
  P : N
  p : Mor P (Y ⊗ₒ F)
  x : Spigot P

namespace Coal

variable {X Y : N} (a : Coal Y)

structure Good (r : N → ℝ) : Prop where
  rank : r a.F = 1
  rotor : a.x.Rotor r

abbrev source := a.x.carrier
abbrev target := a.F ⊗ₒ a.source

def ray : Mor a.source (Y ⊗ₒ a.target) := through a.p a.x.val

def send (f : Mor Y X) : Coal X :=
  ⟨a.F, a.P, a.p ≫ₐ f ▷ₐ _, a.x⟩

end Coal
end OAI.NumberTheory.Langlands.ArithmeticShtukas
