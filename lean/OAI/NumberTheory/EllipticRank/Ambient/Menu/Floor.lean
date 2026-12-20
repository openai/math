module

public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Usher
public import OAI.NumberTheory.EllipticRank.Ambient.Scenery
public import OAI.NumberTheory.EllipticRank.Gate.Script

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Scenery
variable (z : Scenery)
open NumberField

instance : Fintype z.L := Fintype.ofFinite _

abbrev Col := Gal(z.K/ℚ) → Matrix z.L z.L z.K
abbrev Cols := Usher.Cols z.K z.L z.Pad
abbrev Rod := z.L → 𝓞 z.K
abbrev Letter := Usher.Letter z.K z.L z.Pad
abbrev Lane := z.stage.D ⊕ z.stage.D

abbrev Numeral := z.Rows → ℤ
abbrev Line := z.Lane → ℤ

/-- Input and output pad positions. -/
abbrev Path := z.Pad ⊕ z.Pad

def walk : z.Path → z.Rows → z.Lane
  | .inl j => fun i => .inl (j,i)
  | .inr j => fun i => .inr (j,i)

def spread {α : Type*} (f : z.Path → z.Rows → α) : z.Lane → α
  | .inl (j,i) => f (.inl j) i
  | .inr (j,i) => f (.inr j) i

@[simp] theorem spread_walk {α : Type*} (f : z.Path → z.Rows → α) (i j) :
    z.spread f (z.walk i j) = f i j := by cases i <;> rfl

theorem lane (a : z.Lane) : ∃ i j, a = z.walk i j := by
  cases a
  · exact ⟨.inl _,_,rfl⟩
  · exact ⟨.inr _,_,rfl⟩

def format {α : Type*} [Zero α] (x : z.Pad → α) (y : α) : z.Path → α
  | .inl j => x j
  | .inr j => if j = 0 then y else 0

abbrev encode := z.kit.coord z.L
abbrev decode := z.encode.symm

def unpack (p : z.Path) : z.Line →+ z.Rod where
  toFun l := z.decode (fun i => l (z.walk p i))
  map_zero' := map_zero z.decode
  map_add' _ _ := map_add z.decode _ _

def place (m : z.Letter) : z.Line :=
  z.spread (fun p => z.encode (z.format m.1 m.2 p))

@[simp] theorem place_walk (m : z.Letter) (p i) :
    z.place m (z.walk p i) = z.encode (z.format m.1 m.2 p) i :=
  z.spread_walk ..

@[simp] theorem unpack_place (m : z.Letter) (p) :
    z.unpack p (z.place m) = z.format m.1 m.2 p := by
  change z.decode _ = _
  simp_rw [place_walk]
  exact z.encode.symm_apply_apply _

def read : z.Line →+ z.Letter where
  toFun l := (fun j => z.unpack (.inl j) l, z.unpack (.inr 0) l)
  map_zero' := Prod.ext (funext fun _ => map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (funext fun _ => map_add _ _ _) (map_add _ _ _)

@[simp] theorem read_place (m : z.Letter) : z.read (z.place m) = m := by
  simp [read,format]

theorem place_injective : Function.Injective z.place :=
  Function.LeftInverse.injective z.read_place

end Scenery
end OAI.NumberTheory.EllipticRank.Casting
