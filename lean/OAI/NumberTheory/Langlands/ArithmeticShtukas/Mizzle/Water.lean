module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Pasture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Basin
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# Watered V Pasture
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open CategoryTheory DG Mountain
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

def liters (m : Puddle S) := (Offset.Haar S.n F S.b).real m

variable {l : S.Scope p} {X Y : Dial}

def Watered (V : Set (Offset S.n F)) (g : Parcel (Puddle S) X Y) (label : ℚ) :=
  ∃ c, ∀ a ∈ Set.Ioc 0 1, Basin (Thick V) liters (fun m => g ⟨a,label,m⟩) (label + c*a)

/-- Cash charged on a Dial. -/
abbrev DialCharge (X : Dial) (q : X.C.Obj → ℂ) :=
  IsCharge (show X.C.triCat → ℂ from q)

class WaterAPI : Prop where
  Xpool {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {X Y : Dial} {P : Pasture l X Y} {V} :
    Watered V P.parcel P.label →
    ∀ v w, DialCharge X (fun x => P.x x w) → Consistent V (fun m => P.bladeX v m w)
  Ypool {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {X Y : Dial} {P : Pasture l X Y} {V} :
    Watered V P.parcel P.label →
    ∀ v w, DialCharge Y (fun x => P.y x w) → Consistent V (fun m => P.bladeY v m w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
