module

public import OAI.NumberTheory.Langlands.Avg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Gear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift

/-!
# A parcel watered by gauges

Blades here include operation bills
at all **positive** apertures, not just the unit range. This strengthens
`Fresh`'s fits requirement and `Green`'s conclusions (still only along width
lines). Pooling and kindling can still use unit-range hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open UpperHalfPlane ArithmeticGeometry.Langlands.Slot Peak Lab

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {X Y : Dial}

structure Pasture (l : S.Scope p) (X Y : Dial) where
  parcel : Mountain.Parcel (Puddle S) X Y
  x : X.C.Obj → l.Weight → ℂ
  y : Y.C.Obj → l.Weight → ℂ
  label : ℚ
  d : ℕ

namespace Pasture

variable (P : Pasture l X Y)

def bladeX (v : X.C.Obj) (Ω : Puddle S) (w : l.Weight) : Ripple :=
  fun a b z => 0 < a ∧
    let g := P.parcel ⟨a,P.label,Ω⟩
    ∃ t ∈ g.T (P.label+b), g.rate • P.x (t.tgt.ob v) w = z

def bladeY (v : X.C.Obj) (Ω : Puddle S) (w : l.Weight) : Ripple :=
  fun a b z => 0 < a ∧
    let g := P.parcel ⟨a,P.label,Ω⟩
    ∃ s ∈ g.S (P.label+b), g.rate • P.y (s.tgt.ob v) w = z

structure Fresh [HaveLocale] (V : Set (Offset S.n F)) : Prop where
  linearX (v) : ∃ L : l.Weight →ₗ[ℂ] ℂ, Set.EqOn (P.x v) L {w | l.Bank w}
  moneyX (v) : ContinuousOn (P.x v) {w | l.Bank w}
  moneyY (v) : ContinuousOn (P.y v) {w | l.Bank w}
  spins : ∃ d, X.Spins d
  fits (v) : ∃ B ≥ 0, ∀ Ω : Puddle S, Thick V Ω → ∀ wx wy, l.Mint wx → l.Mint wy →
    ∀ δ ≥ 0, l.Gap wx wy Ω δ →
    ∃ (K : Key) (inp : ℂ → Fare) (s : Score), K.OK ∧ K.D ≤ P.d ∧
      (∀ z : ℍ, inp (z:ℂ) = (X.price z).fare v) ∧
      s.OK K inp (δ*B) ∧
      (P.bladeX v Ω wx).Fits s.X ∧ (P.bladeY v Ω wy).Fits s.Y
  poolX (v wx) : l.Mint wx → Consistent V (fun Ω => P.bladeX v Ω wx)
  poolY (v wy) : l.Mint wy → Consistent V (fun Ω => P.bladeY v Ω wy)
  kindle (v wx) : l.Mint wx → Kindled V (fun Ω => P.bladeX v Ω wx) (P.x v wx)

structure Green (V : Set (Offset S.n F)) : Prop where
  X (v Ω w) : Thick V Ω → l.Bank w → (P.bladeX v Ω w).Rises P.d (P.x v w)
  Y (v) (Ω : Puddle S) (w u) :
     (Ω : Set (Offset S.n F)) ⊆ V → l.Avg Ω w u → (P.bladeY v Ω w).Rises P.d (P.x v u)

end Pasture

class SpritzerAPI : Prop where
  green {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} [HaveLocale] {X Y} {P : Pasture l X Y} {V} : P.Fresh V → P.Green V

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
