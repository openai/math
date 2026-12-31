module

public import OAI.ArithmeticGeometry.Langlands.RootCriterion

/-!
# Complete algebraically closed enlargement, unchanged value group.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

variable {K L M : Type} [NormedField K] [NormedField L] [NormedField M]

structure Same (K L : Type) [NormedField K] [NormedField L] where
  i : K →+* L
  iso (a) : ‖i a‖ = ‖a‖
  value (x : L) : ∃ a : K, ‖a‖ = ‖x‖

structure Basin (K : Type) [NormedField K] where
  L : Type
  [normed : NontriviallyNormedField L]
  [ultra : IsUltrametricDist L]
  [complete : CompleteSpace L]
  [closed : IsAlgClosed L]
  same : Same K L

attribute [instance] Basin.normed Basin.ultra Basin.complete Basin.closed

def Same.trans (s : Same K L) (t : Same L M) : Same K M where
  i := t.i.comp s.i
  iso _ := (t.iso _).trans (s.iso _)
  value x := by
    obtain ⟨y,hy⟩ := t.value x
    obtain ⟨a,ha⟩ := s.value y
    exact ⟨a,ha.trans hy⟩

def Basin.pre (s : Same K L) (b : Basin L) : Basin K where
  L := b.L
  same := s.trans b.same
