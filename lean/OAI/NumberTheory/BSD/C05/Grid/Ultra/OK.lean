module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Post

/-!
# Preservation of padding hypotheses by extension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05


theorem Padding.OK.post {b : Type} [Finite b]
    {A B : Env} {ι : Type} {u : Ultrafilter ι} {Y : Pad b A.C}
    (h : Y.OK) (e : A.Ext B u) :
    (Y.post e.F).OK where
  vol l f W := (e.vol (Y.cell l f W)).trans (h.vol ..)
  detect l W := by
    obtain ⟨f, hf, hi⟩ := h.detect l W
    exact ⟨f, hf, e.F.map_injective hi⟩

end OAI.NumberTheory.BSD.C05
