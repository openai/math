module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.WPSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Pairing

/-!

# Mixed polarization for disjoint pools

See `WPSpec` for signatures. Proof: work first on two legs, using movement
to bring both primary coefficients onto the second leg, then applying an
ordinary coefficient operation there ([`WPCore`](../WX/Waltz/WPCore.lean)). This suffices for
the equation at finite places ([`WPFinite`](../WX/WPFinite.lean)). The archimedean equation
takes more work ([`HodgeWP`](../WX/Waltz/HodgeWP.lean)). Then double pack
([`Pairing`](../TwoPack/Pairing.lean)).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

variable {C : Context} (P Q : Pool C) (X Y Z : Primary)

variable (C) in
theorem couples (f : X.obj.tensor Y.obj ⟶ Z.obj) : Couples C X Y Z f := by
  exact TwoPack.couples ..

variable (C) in
theorem decouples (r : Z.obj ⟶ X.obj.tensor Y.obj) : Decouples C X Y Z r := by
  exact TwoPack.decouples ..

theorem exists_couple (hd : Disjoint P.supp Q.supp) (f : X.obj.tensor Y.obj ⟶ Z.obj) :
    ∃ T, IsCouple P Q X Y Z f T := by
  obtain ⟨_,h,_⟩ := couples C X Y Z f
  exact ⟨_,h ⟨P,Q,hd⟩⟩

theorem exists_decouple (hd : Disjoint P.supp Q.supp) (r : Z.obj ⟶ X.obj.tensor Y.obj) :
    ∃ T, IsDecouple P Q X Y Z r T := by
  obtain ⟨_,h,_⟩ := decouples C X Y Z r
  exact ⟨_,h ⟨P,Q,hd⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
