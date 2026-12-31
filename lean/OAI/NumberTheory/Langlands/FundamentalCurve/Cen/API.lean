module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Venue

/-!
# Geometry API: comparison with a fixed stack of profiles

Hypothesis for each edge: `Close` to the fixed one with error tending to 0.
Typical application: almost-null error between a centering approximation
and exact wave.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

structure GeoLaws (s : Sample p G) (I : Type) [LinearOrder I] [Fintype I] : Prop where
  scene (T : Room R) (x : I → Slot s) : Nonempty (Scene T x)
  rank {T : Room R} (B : Venue s T I)
      (x : I → Slot s) (P : Link I → LProfile G) (sc : Scene T x) :
    B.rank x P = rk (B.eval sc.a sc.g P) / ∏ i, (x i).mu
  zero {T : Room R} (B : Venue s T I)
      (x : I → Slot s) (P : Link I → LProfile G) (i : I) (hi : (x i).w ≤ 0) :
    B.rank x P = 0
  volume_bare {T : Room R} (L : Trace T)
      (M : Source s) (k : I → ℝ) (P : Link I → LProfile G) :
    (bare s I L).volume (fun _ => M) k P =
      rk L.val * M.t.vol Finset.univ k (mirror P)
  /-- Comparison limit; incoming energy errors can depend on edge. -/
  convergence {T : Room R} (hne : T.Neutral) (B : Venue s T I)
      (M : Source s) (k : I → ℝ) (P : Link I → LProfile G)
      {α : Type} {l : Filter α}
      (N : α → I → Source s) (w : α → I → ℝ) (Q : α → Link I → LProfile G)
      (hw : Tendsto w l (𝓝 k))
      (hQ : ∀ i, ∃ err : α → ℝ, Tendsto err l (𝓝 0) ∧
        ∀ᶠ n in l, Close M (Q n i) (P i) (err n)) :
    Tendsto (fun n => B.volume (N n) (w n) (Q n)) l
      (𝓝 (B.volume (fun _ => M) k P))

class GeoAPI : Prop where
  geo {R : Arith} [Ambient R]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {p : PrimePlaces R} (s : Sample p G)
      (I : Type) [LinearOrder I] [Fintype I] :
    GeoLaws s I

export GeoAPI (geo)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
