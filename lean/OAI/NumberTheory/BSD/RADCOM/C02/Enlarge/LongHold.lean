module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Input
public import OAI.NumberTheory.BSD.RADCOM.C02.Buoy
public import OAI.NumberTheory.BSD.RADCOM.C02.Zoom

/-! Anchors in marked webs, before enlargement. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil.G

variable {τ : Type} {F : Frame}

namespace Mark

/-- Lift a recoding, adding empty layouts. -/
abbrev lift {G : Frame} (r : Recode G F) : Recode G (frame F τ) where
  obj A := r A ⌢ₘ Layout.empty
  map g := (r.map g, .refl _)
  zip A B := (r.zip A B, .left _)
  start := (r.start, .refl _)
  map_id A := Prod.ext (r.map_id A) rfl
  map_seq g h := Prod.ext (r.map_seq g h) rfl
  zip_par g h := by apply ext_empty_layout; exact r.zip_par g h
  zip_swap A B := by apply ext_empty_layout; exact r.zip_swap A B
  zip_assoc A B C := by apply ext_empty_layout; exact r.zip_assoc A B C
  zip_unitor A := by apply ext_empty_layout; exact r.zip_unitor A

end Mark

namespace Enlarge

open C02

variable [Copies F] {S : Signals F} {s : OAI.NumberTheory.HeckeWeil.Ent.Scale}

/-- Hold with arbitrary spectator including extra legs, after zooming. -/
abbrev LongHold (b : Buoy s S) (r : Meter S τ) (z : ℝ) : Prop :=
  AnchorLaws (W := r.W.scaled z⁻¹) (Mark.lift b.r)
    (b.atRoom (r.room.zoom z)) (0 ≤ ·)

end Enlarge
end OAI.NumberTheory.BSD.RADCOM
