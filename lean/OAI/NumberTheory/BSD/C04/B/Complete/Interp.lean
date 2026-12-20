module

public import OAI.NumberTheory.BSD.C04.B.Complete.Contact
public import OAI.NumberTheory.BSD.C03.Coord.Here
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C07.Horiz.Unary

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Horiz
open RankCircuits RankCircuits.EC ShaFiniteness

class InterpAPI : Prop where
  /-- With contact `L`, jet packets specialize over duration δL
  with inclusion allowing shift δ in depth. -/
  pkt_contact {A : AC} [A.Tensor] (c : A.Coord ⊤) [c.HasPlaces] {E : Geo}
      {w : ℚ} (hw : 0 < w) {p : Nat.Primes} (good : E.Good p)
      {F : Amb} [NumberField F] (v : Spot F (some p)) {P Q : Pt}
      (hP : P ∈ Defined E F) (hQ : Q ∈ Defined E F)
      {L : ℝ} (hL : 0 < L) (h : contact E v.world P Q = L)
      (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (c.loc v le_top).dsp (δ * L) (Z c w) (pkt c E w P d) ≤
      (c.loc v le_top).dsp (δ * L) (Z c w) (pkt c E w Q (d+δ))

  /-- Recovering jet packets over the initial segment by interpolation
  from equidistant centers. -/
  pkt_interp {A : AC} [A.Tensor] (c : A.Coord ⊤) [c.HasPlaces] {E : Geo}
      {w : ℚ} (hw : 0 < w) {p : Nat.Primes} (good : E.Good p)
      {F : Amb} [NumberField F] (v : Spot F (some p)) {P : Pt} {m : ℕ} (Q : Fin m → Pt)
      (hP : P ∈ Defined E F) (hQ : ∀ i, Q i ∈ Defined E F)
      {L : ℝ} (hL : 0 < L) (hpq : ∀ i, contact E v.world P (Q i) = L)
      (hqq : Pairwise fun i j => contact E v.world (Q i) (Q j) = L)
      {z D e : ℝ} (hz : 0 < z) (he : 0 < e) (hzw : z ≤ w) (hew : e ≤ w)
      (hlt : z < D) (hD : D < m * e)
      (hst : (D - z) * L ≤ D * L) :
    (c.loc v le_top).dsp (D * L) (Z c w) (pkt c E w P z) ⊓
      ((c.loc v le_top).shorterL hst (Z c w).obj).drange ≤
        Finset.univ.sup fun i => (c.loc v le_top).dsp (D * L) (Z c w) (pkt c E w (Q i) e)

export InterpAPI (pkt_contact pkt_interp)

end OAI.NumberTheory.BSD.Horiz
