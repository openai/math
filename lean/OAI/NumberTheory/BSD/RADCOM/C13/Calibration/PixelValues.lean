module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Pixel
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.CutGram

/-!
# Pixel service by rank Gram valuation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

theorem pixelService [Pen.Laws] [Eul.GramTheory] : PixelService where
  rule f y p :=
    pixelRule y {
      mono f x z hb l := y.gram_sub_mono f x z l hb
      quot f x b := y.gram_quot f x b
      sup f x z hi _ b := eq_sub_iff_add_eq.mpr (y.gram_sub_sup_inf f x z hi b)
    } f p

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
