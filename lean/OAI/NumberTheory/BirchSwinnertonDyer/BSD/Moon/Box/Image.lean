module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinH

/-!
Finite pushforward preserves and reflects noetherianity.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory
variable {X Y : Land} {f : Y ⟶ X} {A : Box X} {B : Box Y}

namespace Cart

variable {i : ℤ} {e : pull f A ⟶ B}

theorem dNoeth (h : Cart f e i) (hf : FinMap f) (b : DNoeth B) :
    DNoeth A :=
  Noeth.by_fiber_sep hf.ft hf.lqf (Hmap e) (fun _ => b.noeth.pull)
    (fun x _ m => h.coord_ext hf.thin <| fun y p => by rw [map_zero]; exact m y p) (𝟙 X)

theorem dNoeth_iff (h : Cart f e i) (hf : FinMap f) :
    DNoeth A ↔ DNoeth B :=
  ⟨fun a => (a.pull f).noeth.of_epic (h.epic_thin hf.thin), h.dNoeth hf⟩

end Cart

protected theorem DNoeth.push (b : DNoeth B) (hf : FinMap f) :
    DNoeth (push f B) :=
  (cart_revPush hf.thin B).dNoeth hf b

protected theorem DNoeth.R (b : DNoeth B) (hf : FinMap f) :
    DNoeth (R f B) :=
  (cartR f B).dNoeth hf b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
