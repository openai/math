module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Diagram
public import OAI.NumberTheory.BirchSwinnertonDyer.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Operations

/-!
# Finite bar input to the Thom construction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate

open CategoryTheory Dia BSDSpec.RegImage

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {G : Type} [Group G] {r : ℕ} (f : G →* SquareGL R r)
variable (T : Slat.Bank G)

@[instance_reducible]
def bankTip : Tip T.dia where
  coda := T.coda
  pos _ := Int.natCast_nonneg _
  cell := T.root
  deg := rfl
  unique i e := T.root_len i (Int.ofNat_inj.mp e)
  val := T.val_coda _

abbrev bankRoute : Dia (Bfun R r) := T.dia.map f.toFunctor
abbrev routeTip : Tip (bankRoute f T) := (bankTip T).map f.toFunctor

variable {T} {d : ℤ} (y : T.dia.Intro (-d))

abbrev flag : (bankRoute f T).Intro (-d) := y.tag f.toFunctor
abbrev route := air k a ha (flag f y)
abbrev pinRoute := pinAir k a ha (flag f y)
abbrev bowRoute := bow k a ha (flag f y) (routeTip f T)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
