module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Luff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Shines.Orbit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Sonar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Ruby
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart

/-! # Lower law after cash squares; unveiled movement interface -/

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

open _root_.CategoryTheory Filter Rod

section
variable {c d : Trolley h M} {v : h.seed} {q : h.tX.Packet}
  (l : Luff c v q) (l' : Luff d v q)

def Spins (μ : M) :=
  ∀ rz (hr : h.ey.Sounding U rz),
    (∃ R : Region (x.machine m), (∀ᶠ i in U.f, R i ≤ h.gapX i) ∧
      BankZone U R ∧ ∀ᶠ i in U.f, Disjoint (rz i) (R i)) →
    ∃ (j : l.core.littoral .direct hr ≅ l'.core.littoral .direct hr)
      (z : l.tgt ≅ l'.tgt),
      l.arrow μ ≫ z.hom = j.hom.app l.payload ≫ l'.arrow μ
end

structure Rosette (H : h.Listed p s σ r) (Ω : M) (a : Aglet I) : Prop where
  paid {v q} : Cache.Open σ.left (labelX h v q) →
    Nonempty (Luff (h.cart σ r Ω a) v q)
  reel {v q v' q'}
    (l : Luff (h.cart σ r Ω a) v q) (l' : Luff (h.cart σ r Ω a) v' q') :
    labelX h v q = labelX h v' q' → massX h v q = massX h v' q' →
    ∀ μ, Chord Rod.Self (l.arrow μ) (l'.arrow μ)
  roll {v b}
    (l : Luff (h.cart σ r Ω a) v (unitX h))
    (l' : Luff (h.cart σ r Ω b) v (unitX h)) :
    Shines U h.ey t.fy m → a.width = b.width →
    ∀ μ, Spins l l' μ
  slide {n : S.Records} {r' : Recipe U (x.lamp n) M}
    {H' : (Gear.repoint h n).Listed p s σ r'} (g : Gear.Board H H') :
    Detects g.arr.Y →
    let h' := Gear.repoint h n
    ∀ {v v'} (l : Luff (h.cart σ r Ω a) v (unitX h))
      (l' : Luff (h'.cart σ r' Ω a) v' (unitX h')),
      v.grain = v'.grain → ∀ μ, Chord (Rod.Row g.arr.Y) (l.arrow μ) (l'.arrow μ)
  fly {J : Type} {T : Theme J} {V : UFrame J} {y : Years K T}
    {n : T.Records} {h' : Perch y V t.fx t.fy n} {p' : y.Buttons} {r' : Recipe V (y.lamp n) M}
    {π : U.Branch V} {k : Shift x π y} {H' : h'.Listed p' s σ r'}
    (g : Gear.Fly H H' k) :
    Detects g.arr.Y →
    let b := echoMoon π.base a
    let k' := k.resize h.B h'.B
    ∀ {v v'} (l : Luff (h.cart σ r Ω a) v (unitX h))
      (l' : Luff (h'.cart σ r' Ω b) v' (unitX h')) w,
      v.grain = (h.ex.lot U t.fx m).grain w →
      v'.grain = (h'.ex.lot V t.fx n).grain (echoGrain π.base w) →
      ∀ μ, Chord (Rod.Fly k' g.arr.Y) (l.arrow μ) (l'.arrow μ)

class RosetteLaw : Prop where
  rosette {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
    {m : S.Records} {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]
    {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}
    (H : h.Listed p s σ r) (Ω : M) {a : Aglet I} : h.Moon a → Rosette H Ω a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
