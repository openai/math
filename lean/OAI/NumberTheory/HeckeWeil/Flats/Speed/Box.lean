module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.BoxSpec
public import OAI.NumberTheory.HeckeWeil.Flats.StampSpec
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Transfer
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Price
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Machine

/-!
# Box assembly
-/

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box

open scoped Classical
-- Large nested data types
set_option synthInstance.maxSize 32768

private theorem boxed [PairAPI] {c : Scale} (g : Data c) : Boxed c := by
  refine ⟨g.layout, fun f => ⟨?_⟩⟩
  exact {
    coeff := g.coeff f
    total := g.total f
    balance := g.balance f
    price := g.price f
    bank := { α := g.Guess f }
    small := g.small f
    run := g.run f
    gates := g.gates f
    spec := g.spec f
    visited := g.visited f
  }

public theorem boxAPI [PairAPI] [Stamp.API] [Euc.FrameAPI] : BoxAPI where
  boxes _ hk fail :=
    (data_large (by omega) fail).mono fun _ _ ⟨g⟩ => boxed g

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
