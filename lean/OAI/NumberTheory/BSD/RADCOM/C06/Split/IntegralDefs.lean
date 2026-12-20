module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs

/-!
# Integral labels on the generic fiber
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet

variable {W : Coh} {X Y : W.G.Ob} {α : Type*} [MeasurableSpace α]

/-- All event projectors are integral on the given bundle. -/
structure IntegralOn (L : Label X.End α) (A : W.C.Ob) : Prop where
  proj (s) : W.Integral A A (L.proj s)

namespace IntegralOn

variable {L : Label X.End α} {M : Label Y.End α} {A : W.C.Ob}

lemma bundle (h : L.IntegralOn A) : W.Bundle A := (h.proj ∅).left

lemma obj (h : L.IntegralOn A) : X = W.η.ob A :=
  (L.src_proj ∅).symm.trans (h.proj ∅).on.src

lemma of_same (h : L.IntegralOn A) (e : M.Same L) : M.IntegralOn A where
  proj s := by rw [e.proj_eq]; exact h.proj s

end IntegralOn
end OAI.NumberTheory.BSD.RADCOM.Label
