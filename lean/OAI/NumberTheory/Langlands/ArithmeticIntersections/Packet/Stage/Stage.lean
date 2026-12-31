module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotBase

/-!
# Packet theorem input: a stage

Compare P1 stabilization:input.

Each epoch has a gauge, and in that gauge horizon windows from
every earlier epoch. We use open Jordan rectangles, and inverse
shifts for the bins. Window lengths *include* the bin weight. The
only inter-depth compatibility here is a gap inequality recording
the effect of two layers. We assume **outer** small-age proxies
(with actual containment). Here we assume full slot interpolation
on all profiles.

Slot predicates are normalized to a single copy of the common
unit. Multiply rank and height by width to get the unnormalized
values.

Packet applications will usually give a stage with indiscernibility
of the epochs (see `Stage.Indisc`), e.g. epochs indexed by ℝ.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

variable (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]

/-- Stabilized packet system (before imposing indiscernibility). -/
structure Stage (S : Space) where
  slot : Pack → MP G ι → S.pred Mat.one
  mds : UnitMDS S slot
  slot_smul (g : Sym) (p : Pack) (f : MP G ι) :
    slot (g • p) f = g • slot p f
  gauge : ι → S.Gauge
  /-- Each fixed age bound admits all sufficiently small cells. -/
  good : Pack → ℝ → Cell G → Prop
  fine (p : Pack) (a : ℝ) : Cell.Fine (good p a)
  /-- Earlier epochs are constant in the gauge. -/
  fresh (p : Pack) (f : Profile G) {i j : ι} (h : i < j) :
    gauge j (slot p (.single i f)) = 0
  /-- Outer proxies in the active epoch, with uniform error. -/
  fee (p : Pack) (c : Cell G) (hc : good p 1 c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ X, slot p (.single j (c.strip a)) ≤ X ∧
        p.size * S.len X ≤ (c.strip a).mass + a * ε ∧
        gauge j X ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)
  /-- `horizon j i c a` is the depth-a window in gauge j from i, bin c.
  Only used for i < j, a ≥ 0. -/
  horizon : ι → ι → Cell G → ℝ → S.Window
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
  early {i j : ι} (h : i < j) (p : Pack) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : good p a s.cell) (gt : good p a t.cell)
      (c : Cell G) {d : ℝ} (hd : 0 < d) (hm : MatchEarly s t c d) :
    (horizon j i c d).sp (slot p (.single i s.profile)) ≤
      (horizon j i c d).sp (slot p (.single j t.profile))
  late {i j : ι} (h : i < j) (p : Pack) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : good p a s.cell) (gt : good p a t.cell)
      (c : Cell G) {d : ℝ} (hd : 0 < d) (hm : MatchLate s t c d) :
    (horizon j i c d).sp (slot p (.single j s.profile)) ≤
      (horizon j i c d).sp (slot p (.single i t.profile))

variable {G ι}

abbrev Stage.Indisc {S : Space} (T : Stage G ι S) : Prop :=
  UnitIndisc S T.slot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
