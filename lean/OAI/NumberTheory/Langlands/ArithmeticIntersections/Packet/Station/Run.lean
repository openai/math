module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stabilize
public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightUL
public import OAI.NumberTheory.Langlands.RankUL.WindowUL

/-!
# Indiscernibilizing a Station via a metric ultrapower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

/-- An ultrafilter and epoch placements (new to integer), strictly ordered a.e.
on each pair. -/
structure Plan (ι : Type) [LinearOrder ι] where
  Index : Type
  u : UFrame Index
  ci : u.CI
  pos : Index → ι → ℤ
  lt {i j : ι} (h : i < j) : ∀ᶠ k in u.f, pos k i < pos k j

attribute [instance] Plan.ci

/-- Placement distribution independent of order-preserving reindexing of
any finite sample. This purely combinatorial criterion is sufficient, not
necessary, for rank indiscernibility. -/
def Plan.Ramsey (P : Plan ι) : Prop :=
  ∀ {κ : Type} [LinearOrder κ] [Finite κ] (e e' : κ → ι), StrictMono e → StrictMono e' →
    P.u.f.map (fun k => P.pos k ∘ e) = P.u.f.map (fun k => P.pos k ∘ e')

/-- Wordwise ultrapower of the rank systems. -/
structure WordUL {I : Type} (U : UFrame I) (K L : WordKit) where
  atWord : ∀ X : Word, RankPP.UL (C := Mat) U (fun _ => K.sys X) (L.sys X)
  cyl {X Y : Word} (f : X.Ar Y) {a} (p : I → (K.sys X).pred a) :
    (atWord Y).cls (fun k => K.cyl f (p k)) = L.cyl f ((atWord X).cls p)

/-- Witness that B is a station ultrapower of A along P. -/
structure Run (A : Station G ℤ K) (P : Plan ι) {L : WordKit} (B : Station G ι L)
    extends WordUL P.u K L where
  gauge (i : ι) (X : Word) :
    (atWord X).IsHeightUL (fun k => A.gauge (P.pos k i) X) (B.gauge i X)
  horizon {i j : ι} (h : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) (X : Word) :
    (atWord X).WindowUL (fun k => A.horizon (P.pos k j) (P.pos k i) c d X) (B.horizon j i c d X)
  good : B.good = A.good
  slot (n : ℕ) (f : MP G ι) :
    (atWord (stationWord n)).cls (fun k => A.slot n (f.mapDomain (P.pos k))) = B.slot n f

/-- A raw slot placed in a common stabilization. Level agrees with the
index of `Pack`; for 0,1 we still use the raw system of width two here. -/
def placed (A : Station G ι K) (T : K.Stabilization) (p : Pack)
    (f : MP G ι) : T.space.pred Mat.one :=
  T.put (X := stationWord p.level) p.wire.place (A.slot p.level f)

/-- Ranks of slot expressions are indiscernible in epoch order. -/
def Indisc (A : Station G ι K) (T : K.Stabilization) : Prop :=
  UnitIndisc T.space (A.placed T)

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
