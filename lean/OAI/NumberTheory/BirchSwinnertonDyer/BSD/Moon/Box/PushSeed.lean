module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.PushImpl

/-!
# Raw pushforward existence: API wrapper
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

namespace Box

theorem exists_rawCart {X Y : Land} (f : Y ⟶ X) (B : Box Y) :
    ∃ (A : Box X) (e : (pull f A).raw B), RawCart f e :=
  by exact exists_rawCart_impl f B

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
