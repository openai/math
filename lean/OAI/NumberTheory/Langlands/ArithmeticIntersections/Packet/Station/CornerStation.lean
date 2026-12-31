module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Result
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerCompare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.MDS.CornerMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart
import OAI.NumberTheory.Langlands.HeightULBasic

/-!
# Corollaries for Station: reading the formula with packet corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open Langlands

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

open Corner
open scoped ENNReal

/-- Fresh frame corners are available. -/
theorem MDS.corners [T2Space G] [NoMinOrder ι] {A : Station G ι K} (m : A.MDS) (i : ι) :
    ∃ (x : MP G ι) (c : Choice (A.gauge i)), x.mass = 1 ∧ (∀ j ∈ x.support, j < i) ∧
      ∀ n, (c (.inl n)).n = max 2 n ∧ (c (.inl n)).cell = A.slot n x := by
  obtain ⟨x,hx,e,_⟩ := MDS.reserve (G := G) i 0 0 zero_le_one
  let c : Choice (A.gauge i)
    | .inl n => m.piece n i (m.flat n i x hx) e
    | .inr _ => Piece.trivial _
  exact ⟨x,c,e,hx,fun _ => ⟨rfl,rfl⟩⟩

variable {A : Station G ℤ K} {L : WordKit} {B : Station G ι L} {pi : Plan ι}

/-- If the raw system has duplicates, the consequent harmlessness of
restricting passive tags passes to every run. -/
theorem Run.rebase (R : A.Run pi B) {X : Word} {r}
    (hr : ∀ j, Rebase (A.gauge j) X r) (i : ι) : Rebase (B.gauge i) X r := by
  intro l x y
  obtain ⟨p,rfl⟩ := (R.atWord X).surj x
  obtain ⟨q,rfl,hq⟩ := (R.gauge i _).recover y
  choose w hd hw using fun k => hr (pi.pos k i) l (p k) (q k)
  refine ⟨_, ?_, (R.gauge i _).le_of_le w hq (Eventually.of_forall hw)⟩
  rw [RankPP.dist_eq, RankPP.dist_eq, ← R.cyl, ← R.cyl]
  refine tendsto_nhds_unique ((R.atWord _).tendsto_dist ..)
    (((R.atWord _).tendsto_dist ..).congr fun k => ?_)
  rw [← RankPP.dist_eq, ← RankPP.dist_eq, hd]

theorem Formula.cost_corner {T : L.Stabilization} {h E} (F : B.Formula T h E)
    (R : A.Run pi B) (i : ι) (n : ℕ) (hn : 2 ≤ n)
    {allowed : List Tag → Prop} {r} (ha : ∀ l, allowed (r l))
    (hr : ∀ j, Rebase (A.gauge j) (stationWord n) r)
    (c : Choice (B.gauge i)) (b : MP G ι) (hb : ∀ j ∈ b.support, j < i) (f : Profile G) :
    ENNReal.ofReal (stationSize n) * sInf {v | CanPay c allowed
      (B.slot n (b + Finsupp.single i f)) v} = h (stationSize n - b.mass) f := by
  let p : Pack := ⟨n,default⟩
  have e (v) := canPay_iff c T (X := stationWord n) p.wire.place
    (B.slot n (b + Finsupp.single i f)) v ha (R.rebase hr i)
  have inf (x : ℝ≥0∞) : sInf {v | x ≤ v} = x :=
    le_antisymm (sInf_le (show x ≤ x from le_rfl)) (le_sInf fun _ h => h)
  simp only [e, inf]
  exact F.cost i p hn b hb f

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
