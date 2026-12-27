module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Companion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned.VanishingAPI

/-! Matching a tuned system and a standard marker family. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Project
open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P3 Jump

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]

/-- Rebuild a window with definitionally given data. -/
def fill (D : WindowData p C) (m : ℕ)
    (h : ∃ w : Window p C, w.toWindowData = D ∧ Nonempty (w.Companion m)) :
    Window p C := by
  apply Window.mk D
  all_goals
    obtain ⟨w, rfl, _⟩ := h
    cases w
    assumption

lemma fill_companion (D : WindowData p C) (m : ℕ)
    (h : ∃ w : Window p C, w.toWindowData = D ∧ Nonempty (w.Companion m)) :
    Nonempty ((fill D m h).Companion m) := by
  obtain ⟨w, e, hw⟩ := h
  subst D
  exact hw

variable {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}

structure Layout (τ : Tuning) (S : Stack (Cp p) M W) where
  tuned : Tuned τ S
  κ : Marker → M
  injective : Function.Injective κ
  width (m) : S.width (κ m) = (m.width : ℝ)

namespace Layout

variable {τ : Tuning} {S : Stack (Cp p) M W} (B : Layout τ S)

def ops (i) : Marker.Ops (Cp p) (End (W.V i)) where
  proj u J := S.keys.op i (B.κ u.marker) u.rev (.freq J)
  repl u c J := S.keys.op i (B.κ u.marker) u.rev (.taylor J c)

def pattern (i : L.Index)
    (tube : {ι : Type} → [Finite ι] → (ι → Marker.Ori) → Set (Challenge p ι) →
      Subobject (W.V i)) : WindowData p C where
  V := W.V i
  D := i.dur
  wt := W.weight * i.m
  u := τ.u
  tail := W.tail i
  ops := B.ops i
  tube := tube

def Fits (i : L.Index) :=
  ∃ tube, ∃ w : Window p C, w.toWindowData = B.pattern i tube ∧ Nonempty (w.Companion i.m)

def openWith (i : L.Index) (h : B.Fits i) : Window p C :=
  fill (B.pattern i h.choose) i.m h.choose_spec

lemma companion (i : L.Index) (h : B.Fits i) : Nonempty ((B.openWith i h).Companion i.m) :=
  fill_companion ..

end Layout
end Project
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
