module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Prep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.WordWindow

/-!
# Raw station: horizon system and weak slots on a word kit

A precise presentation of P1 stabilization hypotheses (with Provider of
prepared slots from the elementary input kept separate).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set Filter Langlands.TimeGroup
open scoped Topology

abbrev stationWord (n : ℕ) : Word := .leaf (.inl n)

/-- Levels 0,1 also width 2. -/
def stationSize (n : ℕ) : ℝ := ↑(max 2 n)

theorem stationSize_pos (n : ℕ) : 0 < stationSize n :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _))

variable (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]

structure StationBase (K : WordKit) where
  gauge : ι → K.Height
  /-- Each fixed age bound admits all sufficiently small cells. -/
  good : ℕ → ℝ → Cell G → Prop
  fine (n : ℕ) (a : ℝ) : Cell.Fine (good n a)
  /-- `horizon j i c a` is the depth-a window in gauge j from i, bin c.
  Only used for i < j, a ≥ 0. -/
  horizon : ι → ι → Cell G → ℝ → K.Window
  scale {i j : ι} (h : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) :
    (horizon j i c d).scale = c.area * d
  rect {i j : ι} (h : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) :
    (horizon j i c d).Rect
  depth {i j : ι} (h : i < j) (c : Cell G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (horizon j i c a).Depth (horizon j i c b) (horizon j i c (a+b))
  /-- Joint budget for disjoint bins (across earlier epochs too). -/
  pays (j : ι) {κ : Type} [Fintype κ] (i : κ → ι) (c : κ → Cell G) (d : κ → ℝ)
      (hi : ∀ k, i k < j) (hd : ∀ k, 0 ≤ d k)
      (hc : Pairwise fun k l => i k = i l → Disjoint (c k).set (c l).set) :
    (gauge j).Pays (fun _ => 1) (fun k => horizon j (i k) (c k) (d k))

/-- Horizon system with slots and weak fee. Slots are normalized; width times
height is the original height. Weak fee uses height already normalized (MS coefficient width
before normalization).
-/
structure Station (K : WordKit) extends StationBase G ι K where
  slot : ∀ n : ℕ, MP G ι → (K.sys (stationWord n)).pred Mat.one
  /-- Earlier epochs are constant in the gauge. -/
  fresh (n : ℕ) (f : Profile G) {i j : ι} (h : i < j) :
    gauge j (stationWord n) (slot n (.single i f)) = 0
  early {i j : ι} (h : i < j) (n : ℕ) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : good n a s.cell) (gt : good n a t.cell)
      (c : Cell G) {d : ℝ} (hd : 0 < d) (hm : MatchEarly s t c d) :
    (horizon j i c d (stationWord n)).sp (slot n (.single i s.profile)) ≤
      (horizon j i c d (stationWord n)).sp (slot n (.single j t.profile))
  late {i j : ι} (h : i < j) (n : ℕ) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : good n a s.cell) (gt : good n a t.cell)
      (c : Cell G) {d : ℝ} (hd : 0 < d) (hm : MatchLate s t c d) :
    (horizon j i c d (stationWord n)).sp (slot n (.single j s.profile)) ≤
      (horizon j i c d (stationWord n)).sp (slot n (.single i t.profile))
  weak (n : ℕ) (c : Cell G) (hc : good n 1 c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ X, stationSize n * dist (slot n (.single j (c.strip a))) X ≤ a * ε ∧
        gauge j (stationWord n) X ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)

variable {G ι} {K : WordKit}

def Station.Prep (A : Station G ι K) : Prop :=
  ∀ n, UnitPrep (K.sys (stationWord n)) (stationSize n) (A.slot n)

structure Station.MDS (A : Station G ι K) : Prop where
  sup (n : ℕ) (f g : MP G ι) : A.slot n (f ⊔ g) = A.slot n f ⊔ A.slot n g
  len (n : ℕ) (f : MP G ι) :
    stationSize n * (K.sys (stationWord n)).len (A.slot n f) = min (stationSize n) f.mass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
