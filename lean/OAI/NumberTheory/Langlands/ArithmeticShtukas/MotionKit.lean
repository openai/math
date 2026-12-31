module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitAPI

/-!
# Kit for horizontal palette and billing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Lab

class MotionKit : Prop where
  timing : StandardLaw
  grow : Theme.GrowLaw
  cable : CableKit
  book : BookLaw
  price : Price.InitialAPI
  split : SplitLaw

namespace MotionKit

attribute [scoped instance] timing grow cable book price split

end MotionKit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
