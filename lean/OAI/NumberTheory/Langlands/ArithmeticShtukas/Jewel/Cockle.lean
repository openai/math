module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Blow
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Stern

/-! # Gate pulse through trusted Rods -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications DG Emission Supply PIT Cuisine Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type}
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F G : Face} {m : S.Records} {n : T.Records}
  {h : Perch x U F G m} {h' : Perch y V F G n}

def Level {L : Type} {l : Filter L} {H : Heart} (a : Flute x U G m l H) :=
  ∀ {v w} (e : Shoot (x.machine m) v w), a.ok e →
    v.w = w.w ∧ v.width = w.width

structure Cockle (c : Trolley h M) (c' : Trolley h' M)
    (v : h.seed) (p : h.tX.Packet) (v' : h'.seed) (p' : h'.tX.Packet)
    (θ : h.Y ⟶ h'.Y) (R : Rod.Rule θ) where
  s : Scanner h'.Y
  H : Heart
  B : Bandstand s H
  a : Flute h.ey U G m s.high H
  b : Flute h'.ey V G n s.high H
  g : Tube.Gate a.tube b.tube
  A : Cache.Tour B θ a
  D : Cache.Tour B (𝟙 h'.Y) b
  high : ∀ᶠ i in s.high, c.HotY (a.tick i)
  high' : ∀ᶠ i in s.high, c'.HotY (b.tick i)
  stern : Antennas.Stern R A D g
  left : Level a
  right : Level b
  pulse : Tube.Pulse g (c.pierY a v p) (c'.pierY b v' p')

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
