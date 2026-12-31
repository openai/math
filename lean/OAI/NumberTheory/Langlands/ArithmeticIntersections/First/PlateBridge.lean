module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PlateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Access.Access
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationEarly

/-! # Obtaining offer and launch -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith

variable [Fire] [PairAPI]

theorem offer_of_access [HaveSun] [Access] : OfferAPI where
  plan o T B _ := by
    obtain ⟨C,N,G,S,_,_,h⟩ := Access.narrow o T B
    have := G.blue
    exact ⟨_,PairAPI.offer G ⟨S,h⟩⟩

variable [WidthTheory]

theorem launch_of_width [PostAPI] : LaunchAPI where
  machine G _ _ S h := by
    have := G.blue
    exact ⟨_,PostAPI.launch G ⟨S,h⟩ (PairAPI.offer G ⟨S,h⟩).upgrade.1⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
