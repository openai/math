module

public import Mathlib.Basic.Real.Basic

/-!
# Coefficient labels for stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

/-- A label for an implementation of a wire at a given width.
The real `tag` doesn't have numerical meaning; this type is used
to permit up to continuum many different implementations. -/
structure Cartridge where
  tag : ℝ
  width : ℝ

/-- Use with a sector, `width` initially its probability:
at duration d use width probability × d. -/
abbrev Cartridge.slot (c : Cartridge) (d : ℝ) : Cartridge := ⟨c.tag,c.width * d⟩

/-- Coefficient slot labels for a layout. -/
structure Magazine (C : Type) where
  label : C → Cartridge
  pos c : 0 < (label c).width

namespace Magazine

variable {C D : Type}

abbrev size (v : Magazine C) (c : C) := (v.label c).width

instance : CoeFun (Magazine C) (fun _ => C → ℝ) := ⟨size⟩

def restrict (v : Magazine C) (f : D → C) : Magazine D :=
  ⟨fun c => v.label (f c), fun c => v.pos (f c)⟩

end Magazine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
