module
public import OAI.NumberTheory.BSD.C06.Lex.Basic
import OAI.NumberTheory.BSD.AG.VB.Subquot

/-! Lex preserves injections. Exact lex preserves surjections. -/

public section
namespace OAI.NumberTheory.BSD.LexMod

open AG ShaFiniteness ShaFiniteness.Stage

variable {S : LexChart} {C : Stage}
variable (F : LexMod S C) {A B : VB S.X}

theorem map_inj (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Inj) :
    Function.Injective (F.map U V f) := by
  obtain ⟨W, g, hs⟩ := hf.coker
  exact (F.map_ses U V (.ofVB W) hs).1

theorem hom_inj {f : A ⟶ᵥ B} (hf : f.Inj) :
    Function.Injective (F.hom f) :=
  F.map_inj (.ofVB A) (.ofVB B) hf

variable {F}

theorem Exact.map_surj (h : F.Exact) (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb}
    (hf : f.Surj) : Function.Surjective (F.map U V f) := by
  obtain ⟨W, g, hs⟩ := hf.ker
  exact (h.map_ses (.ofVB W) U V hs).2.2

theorem Exact.hom_surj (h : F.Exact) {f : A ⟶ᵥ B} (hf : f.Surj) :
    Function.Surjective (F.hom f) :=
  h.map_surj (.ofVB A) (.ofVB B) hf

end OAI.NumberTheory.BSD.LexMod
