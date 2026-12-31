module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Blow
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Stern
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Leap.Lunar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Surf

/-! # Pulse via Moon path -/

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


structure Pearl (c c' : Trolley h M) (v : h.seed) (p : h.tX.Packet)
    (R : Region (x.machine m)) where
  s : Scanner h.Y
  H : Heart
  B : Bandstand s H
  a : Flute h.ey U G m s.high H
  A : Cache.Tour B (𝟙 h.Y) a
  strict : Antennas.StrictTour A
  high : ∀ᶠ i in s.high, c.HotY (a.tick i)
  high' : ∀ᶠ i in s.high, c'.HotY (a.tick i)
  g : Tube.Gate a.tube a.tube
  pulse : Tube.Pulse g (c.pierY a v p) (c'.pierY a v p)
  walk : Freight.Tour (Leap (x.machine m)) c.moon c'.moon
  nodes : walk.Nodes (fun b => h.Moon b ∧ b.width = c.moon.width)
  uses : walk.All (fun f => f.Rises U R)
  valid : (walk.map Leap.jump).Valid (a.tube.mount (Tube.haulTour (Trolley.wx (x := x) h v p)))
  iso : (walk.map Leap.jump).eval _ valid = pulse.iso

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
