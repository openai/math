module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Sub
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-! Γ and boundaries for a band complex. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function
open scoped DC

/-- The denominator for a band. Think: at a fixed stage, the two
objects are global cochain spaces at different allowed widths. -/
structure Stripe (R : Type) [Ring R] where
  low : DC R
  high : DC R
  i : low ⟶d high

namespace Stripe
variable {R : Type} [Ring R] (X Y : Stripe R)

abbrev strip := X.i.coker
abbrev proj : X.high ⟶d X.strip := X.i.range.proj

/-- A band is Γ of a strip. -/
abbrev Band := ↥(X.strip.cycles 0)

def ink : X.high.cycles 0 →ₗ[R] X.Band := X.proj.cycles 0

def Sound : Prop := Injective X.i.f

lemma short (h : X.Sound) : DC.Short X.i X.proj := X.i.short_coker h

open Classical in
/-- Send a band element to the quotient by sections
(as used when `X.Front` holds). -/
def send : X.Band →ₗ[R] X.low.H 1 :=
  if h : X.Sound then (X.short h).δ 0 1 rfl ∘ₗ X.strip.mkH 0 else 0

structure Front : Prop where
  sound : X.Sound
  ink_inj : Injective X.ink
  exact : Function.Exact X.ink X.send
  quotient : Surjective X.send

def Maps (a : X.low ⟶d Y.low) (b : X.high ⟶d Y.high) : Prop :=
  b.comp X.i = Y.i.comp a

open Classical in
def parallel (b : X.high ⟶d Y.high) : X.strip ⟶d Y.strip :=
  if h : ∀ x ∈ X.i.range.space, b.f x ∈ Y.i.range.space then
    b.mapQ X.i.range Y.i.range h
  else ⟨0, by simp, by simp⟩


/-- Passage to bands of a cochain map preserving the low space.
See `Maps`, a square certifying the descent. -/
def pass (b : X.high ⟶d Y.high) : X.Band →ₗ[R] Y.Band :=
  (X.parallel Y b).cycles 0

end Stripe

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
