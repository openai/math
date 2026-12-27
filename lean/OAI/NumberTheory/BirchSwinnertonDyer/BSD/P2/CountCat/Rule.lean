module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Category

/-!
# Specifying arrows by relations on tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory
open Count

namespace CountCat

variable {σ : Scale} {X Y : CountCat σ}

open Classical in
/-- The arrow realizing the specified relation on tests, if one exists. -/
def byRule (R : ∀ I : Index, X.Test I → Y.Test I → Prop) : X ⟶ Y :=
  if h : ∃ f : X ⟶ Y, ∀ I x y, R I x y → app I f x = y then h.choose else 0

structure GoodRule (R : ∀ I : Index, X.Test I → Y.Test I → Prop) : Prop where
  total I x : ∃ y, R I x y
  unique {I x y y'} : R I x y → R I x y' → y = y'
  add {I x y x' y'} : R I x y → R I x' y' → R I (x+x') (y+y')
  nat {I J x y} (p : ∀ n, J n → I n) :
    R I x y → R J (Reduced.reindex p x) (Reduced.reindex p y)

theorem GoodRule.spec {R : ∀ I : Index, X.Test I → Y.Test I → Prop} (h : GoodRule R)
    {I x y} (hxy : R I x y) : app I (byRule R) x = y := by
  choose g hg using h.total
  have ha I x x' : g I (x+x') = g I x + g I x' :=
    h.unique (hg ..) (h.add (hg ..) (hg ..))
  let G (I) : X.Test I →+ Y.Test I := {
    toFun := g I
    map_add' := ha I
    map_zero' := by simpa using ha I 0 0
  }
  have hn : Natural (X:=X) (Y:=Y) G :=
    fun I J p x => h.unique (h.nat p (hg I x)) (hg ..)
  have hex : ∃ f : X ⟶ Y, ∀ I x y, R I x y → app I f x = y :=
    ⟨mkHom G hn, fun I x _ hr => show g I x = _ from h.unique (hg ..) hr⟩
  rw [byRule, _root_.dite_eq_left hex]
  exact hex.choose_spec _ _ _ hxy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat
