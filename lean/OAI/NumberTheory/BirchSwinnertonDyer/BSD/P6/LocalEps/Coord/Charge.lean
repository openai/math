module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube

/-!
# Column tray and transfer charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common Common.Hodge Module
namespace Coord

variable {p : Nat.Primes} {K : Base p} {b : K}
    {V : CRep ℚ_[p] (Gp p)}
    (c : Coord V) (D : ColumnDisc K b) (a : K) {ι κ : Type}


/-- Tray with flexible syntax for parameter (constant along the column). -/
abbrev trayAt (u : D.R) (hu : u = algebraMap K D.R a) : Tray D where
  disc := c.cube u D.w
  bot := c.cube a 0
  top := c.cube a b
  low := c.cubeMap D.bot.toAlgHom D.bot.cont (by rw [hu]; exact D.bot_const a) D.bot_w
  high := c.cubeMap D.top.toAlgHom D.top.cont (by rw [hu]; exact D.top_const a) D.top_w

/-- Tray at constant parameter `a`. -/
abbrev tray := c.trayAt D a _ rfl

lemma trayAt_eq (u : D.R) (hu) : c.trayAt D a u hu = c.tray D a := by
  subst u
  rfl

/-- Tray at 1. -/
abbrev trayOne := c.trayAt D 1 1 (map_one _).symm

/-- Transfer charge at chosen frames. -/
abbrev charge (x : Basis ι K (c.cube a 0).H1) (y : Basis κ K (c.cube a b).H1) :=
  (c.tray D a).gap x y

lemma gap_trayAt (u : D.R) (hu)
    (x : Basis ι K (c.cube a 0).H1) (y : Basis κ K (c.cube a b).H1) :
    (c.trayAt D a u hu).gap x y = c.charge D a x y := by
  subst u
  rfl

lemma gap_trayOne
    (x : Basis ι K (c.cube (1 : K) 0).H1) (y : Basis κ K (c.cube 1 b).H1) :
    (c.trayOne D).gap x y = c.charge D 1 x y :=
  c.gap_trayAt D _ _ _ ..

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
