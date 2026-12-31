module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.BoxViaPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated.ColorPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated.ColorUnram

/-!
# Colored assembly
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac
open Arith


open Price Spindle

theorem ColorTheory.of_price [PricingTheory] [ArchPriceTheory] [ApertureTheory]
    [ScalarOffset] [ETape.StructureAPI]
    [BotPlaces] [Seated.ProjKit]
    (kits : ∀ R : Arith, GroupingKit R) : ColorTheory := by
  constructor
  intro R _ s A S r hs hg
  have := kits R
  obtain ⟨h,b,k⟩ := hs.seated hg
  have c {F} (hf : F ∈ S) : (s.color A.P r F).Valid :=
    h.color_valid hf (fun B Z {_} hw => hs.slot_quote hg hf (B.mass_pos.le.trans hw.le) B Z)
  exact ⟨b, h.tape, k, h.ev, c, fun {_} _ {_} _ hf => h.cell_ev hf _,
    fun e hf hk => h.refine hf hk e, fun hf => h.clustered hf (c hf)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
