module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Sonar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Cockle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Pearl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Ruby
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart

/-! # Customers of the Wool ABI -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open LatticeModifications Emission Supply PIT Cuisine Stereo Cache

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
  {m : S.Records} {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]
  {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}

open _root_.CategoryTheory Filter

structure Wool (H : h.Listed p s σ r) (Ω : M) (a : Aglet I) : Prop where
  reel (v v' : h.seed) (q q' : h.tX.Packet) :
    Cache.Open σ.left (labelX h v q) → labelX h v q = labelX h v' q' →
    massX h v q = massX h v' q' →
    Nonempty (Cockle (h.cart σ r Ω a) (h.cart σ r Ω a)
      v q v' q' (𝟙 _) Rod.Self)
  roll (b : Aglet I) : h.Moon b → a.width = b.width →
    ∀ R : Region (x.machine m), (∀ᶠ i in U.f, R i ≤ h.gapX i) → BankZone U R →
    ∀ v : h.seed, Cache.Open σ.left (labelX h v (unitX h)) →
    Nonempty (Pearl (h.cart σ r Ω a) (h.cart σ r Ω b) v (unitX h) R)
  slide {n : S.Records} {r' : Recipe U (x.lamp n) M}
    {H' : (Gear.repoint h n).Listed p s σ r'} (g : Gear.Board H H') :
    let h' := Gear.repoint h n
    h'.Moon a → ∀ (v : h.seed) (v' : h'.seed), v.grain = v'.grain →
    Cache.Open σ.left (labelX h v (unitX h)) →
    Nonempty (Cockle (h.cart σ r Ω a) (h'.cart σ r' Ω a)
      v (unitX h) v' (unitX h') g.arr.Y (Rod.Row _))
  fly {J : Type} {T : Theme J} {V : UFrame J} {y : Years K T}
    {n : T.Records} {h' : Perch y V t.fx t.fy n} {p' : y.Buttons} {r' : Recipe V (y.lamp n) M}
    {π : U.Branch V} {k : Shift x π y} {H' : h'.Listed p' s σ r'}
    (g : Gear.Fly H H' k) :
    let b := echoMoon π.base a
    let k' := k.resize h.B h'.B
    h'.Moon b → ∀ (v : h.seed) (v' : h'.seed) w,
      v.grain = (h.ex.lot U t.fx m).grain w →
      v'.grain = (h'.ex.lot V t.fx n).grain (echoGrain π.base w) →
      Cache.Open σ.left (labelX h v (unitX h)) →
      Nonempty (Cockle (h.cart σ r Ω a) (h'.cart σ r' Ω b)
        v (unitX h) v' (unitX h') g.arr.Y (Rod.Fly k' _))

class WoolLaw : Prop where
  wool {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
    {m : S.Records} {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]
    {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}
    (H : h.Listed p s σ r) (Ω : M) {a : Aglet I} : h.Moon a → Wool H Ω a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
