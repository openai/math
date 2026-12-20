module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceValid
public import OAI.NumberTheory.BSD.Central.Point.KLin
public import OAI.NumberTheory.BSD.C07.Horiz.UnaryShortening
public import OAI.NumberTheory.BSD.C07.Horiz.Diag
public import OAI.NumberTheory.BSD.C07.Pair.Base

public section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Horiz

open scoped HeckeWeil.AR.DualLen

/-- Horizontal directness at strict depths: the specialized generic
rectangles span at least the sum of their lengths.

The Y-axis is written first; we sum the other depths.
-/
class StrictDirect : Prop where
  bound (S : ArithSys) (E : Geo) (P : S.A.Point)
      (hp : P.Good (fun p : goodPrimes E => S.place p))
      {A C : ℚ} (hA : 0 < A) (hC : 0 < C)
      {s : Finset Dyad} {b c : Dyad → ℚ}
      (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i)
      (h : ∀ i ∈ s, (b i : ℝ) + c i < C07.harm A C)
      (hs : ∑ i ∈ s, b i < A + C) :
    ∑ i ∈ s, (b i : ℝ) * c i ≤
      len (s.sup fun i =>
        P.dspec (Z S.coord C ⊗ᵦ Z S.coord A)
          (pkt S.coord E C i (c i) ⊗ᵈ pkt S.coord E A i (b i)))

/-- Horizontal unary packet compatibility with markers.
No positivity on widths or bounds on the depth are needed here. -/
class Reflected : Prop where
  P_pkt_Zop (S : ArithSys) (P : S.A.Point) {E : Geo} {z : Axis}
      (hz : z.div = true)
      (hp : P.Good (fun p : goodPrimes (z.color.geo E) => S.place p))
      {a b : ℚ} {s} (hs : s ∈ marks E ((b - a) • z.sq))
      (g : Dyad) (d : ℝ) :
    (P.map (Zop S.coord E z a b s)).dmap
        (P.dspec _ (pkt S.coord (z.color.geo E) b g d)) ≤
      P.dspec _ (pkt S.coord (z.color.geo E) a g d)
  P_pkt_Zop_sup (S : ArithSys) (P : S.A.Point) {E : Geo} {z : Axis}
      (hz : z.div = true)
      (hp : P.Good (fun p : goodPrimes (z.color.geo E) => S.place p))
      {a b : ℚ} {s t}
      (hs : s ∈ marks E ((b - a) • z.sq))
      (ht : t ∈ marks E ((b - a) • z.sq))
      (h : NoBase s t) (g : Dyad) (d : ℝ) :
    (P.map (Zop S.coord E z a b s)).dmap
        (P.dspec _ (pkt S.coord (z.color.geo E) b g d)) ⊔
      (P.map (Zop S.coord E z a b t)).dmap
        (P.dspec _ (pkt S.coord (z.color.geo E) b g d)) =
      P.dspec _ (pkt S.coord (z.color.geo E) a g d)

export Reflected (P_pkt_Zop P_pkt_Zop_sup)

@[expose]
noncomputable def ZVoice (S : ArithSys) (E : Geo) (P : S.A.Point) (z : Axis) :
    C07.Voice (fun a => P.obj (Z S.coord a)) where
  op a b s := P.map (Zop S.coord E z a b s)

class PointVoice : Prop where
  P_Zop_smul (S : ArithSys) (P : S.A.Point) {E : Geo} {z : Axis}
      (hz : z.div = true) {a b : ℚ} {s} (r : Kalg)
      (hs : s ∈ marks E ((b - a) • z.sq)) :
    P.map (Zop S.coord E z a b (r • s)) =
      (P.pushKLin S.k).act r (P.map (Zop S.coord E z a b s))
  Zop_pencil (S : ArithSys) (P : S.A.Point) {E : Geo} {z : Axis}
      (hz : z.div = true) {a b c : ℚ} {s t}
      (hs : s ∈ marks E ((b - a) • z.sq))
      (ht : t ∈ marks E ((b - a) • z.sq))
      (h : NoBase s t)
      (he : c - b = b - a) (ha : 0 < a) :
    (ZVoice S E P z).Pencil s t a b c
  ZVoice_valid (S : ArithSys) (E : Geo) (P : S.A.Point) {z : Axis} (hz : z.div = true) :
    (ZVoice S E P z).Valid E (P.pushKLin S.k).toScalars z (Set.Ioi 0)

export PointVoice (P_Zop_smul Zop_pencil ZVoice_valid)

end OAI.NumberTheory.BSD.Horiz
