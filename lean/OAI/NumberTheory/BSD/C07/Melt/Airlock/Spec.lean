module
public import OAI.NumberTheory.BSD.C07.Melt.Event
public import OAI.NumberTheory.BSD.C07.Trial.Samples

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage Obj AC
open scoped HeckeWeil.AR.DualLen
open RankCircuits.EC (Geo)

variable [RFClosed]
variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι] {d : Dial}
    {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}
    (n : Nook T R X)

namespace Nook

/-- Push from horizontal factor through freezing. -/
def pumpAt (B : Box) (w : ℝ) (P : S.A.Point)
    (z : (P.obj (d.water S)).DCut) :
    (P.obj (X.slot B w)).DCut :=
  P.tug (n.slot B w) (P.dbox _ _ ⊤ (P.dbox _ _ z ⊤))

abbrev pump (B : Box) (w : ℝ) (z : (d.water S).DCut) :
    (X.slot B w).DCut :=
  n.pumpAt B w S.A.genPoint z

def vp (B : Box) (w : ℝ) (g : Dyad) (r : ℝ) : (X.slot B w).DCut :=
  n.push B w (T.pktCut n.a B w n.i g r)

def hp (B : Box) (w : ℝ) (g : Dyad) (r : ℝ) : (X.slot B w).DCut :=
  n.pump B w (horizPkt S.coord E (fun _ : Unit => d.cq) () g r)

/-- Properties guaranteed going into the airlock. -/
structure Armor (m : PktMode) (c K : ℝ) : Prop extends n.Basic m c K where
  full : X.Full (S.goodEnv E)
  degree : X.DegreeBound K
  cost (B k) : (X.slot B B.m).cost (n.wing B B.m none k) ≤ (X.slot B B.m).mass
  cross (p : goodPrimes E) {t : ℝ} (ht : 0 < t) {j : ℤ}
      {B C : Box} (h : CrossAt p j t B C) (w k) :
      let v := (S.goodEnv E).place p
      (X.cross v t B C w).dmap (Samples.sp v t _ (n.wing C w none k)) ≤
      Samples.sp v t _ (n.wing B w none k)
  shield (p : goodPrimes E) {t : ℝ} (ht : 0 < t) {B : Box} {e : ℝ}
      (h : d.Good B e) (w k) :
      let sp := ((S.goodEnv E).place p).dspec t (X.slot B w)
      sp (n.wing B w e k) =
        sp (n.wing B w none k) ⊓
          diagCut B (fun b => sp (X.slotCut B w b))
            (fun g r s => sp (n.vp B w g r) ⊓ sp (n.hp B w (g + n.τ) s)) d.ell e

end Nook

/-- Local preservation of specialized cuts. -/
def Guard {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (Y : A.Bundle)
    (f : v.R t Y ⟶ₒ v.R t Y) (x : Y.DCut) : Prop :=
  f.dmap (Samples.sp v t _ x) ≤ Samples.sp v t _ x

structure Nook.Trip (v : S.A.Place) (t : ℝ) (B C D : Box) (w : ℝ)
    (f : v.R t (X.slot C w) ⟶ₒ v.R t (X.slot C w)) : Prop where
  band (I : Band) (hB : I ≤ B.band) (hD : I ≤ D.band) :
    (X.roundTrip v t B C D w f).dmap
      (Samples.sp v t _ (X.slotCut D w {D with band := I})) ≤
      Samples.sp v t _ (X.slotCut B w {B with band := I})
  hit (e e' : ℝ) (shift : e' = e + d.ell * B.h)
      (hB : d.Good B e') (hD : d.Good D e) (k : Sig) :
    (X.roundTrip v t B C D w f).dmap (Samples.sp v t _ (n.wing D w e k)) ≤
      Samples.sp v t _ (n.wing B w e' k)

structure Nook.Suit (L : ℝ) : Prop where
  billed (B : Box) : Billed L B (X.slot B B.m) d (fun e => n.wing B B.m e)
  trip (p : goodPrimes E) {t : ℝ} (ht : 0 < t) {j : ℤ} {B C D : Box}
      (hbc : CrossAt p j t B C) (hcd : CrossAt p (-j) t C D) (w : ℝ) :
      let v := (S.goodEnv E).place p
      ∀ (f : v.R t (X.slot C w) ⟶ₒ v.R t (X.slot C w)),
        (∀ b ≤ C, Guard v t _ f (X.slotCut C w b)) →
        (∀ k, Guard v t _ f (n.wing C w none k)) →
        (∀ g r, Guard v t _ f (n.vp C w g r)) →
        (∀ g r, Guard v t _ f (n.hp C w g r)) →
        n.Trip v t B C D w f

class Airlock : Prop where
  get (S : ArithSys) (E : Geo) (K : ℝ) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type} [Finite ι] {d : Dial}
      {T : Thermos S E ι} {R : Recipe S E d}
      {X : RDiag S.A (goodPrimes E)}
      {n : Nook T R X} {m : PktMode} {c : ℝ}, n.Armor m c K → n.Suit L

end OAI.NumberTheory.BSD.C07.Trial
