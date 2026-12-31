module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots

/-!
# Forum: like Stage, separating the fee assumption

A forum has horizons and slot interpolation. A pre-forum need
not yet have slot interpolation beyond the union rule.

Weak vs strong refers to the fee hypothesis:
* weak: approximating proxies;
* strong: outer proxies (the one assumed in `Stage`).

Here we explicitly reuse the fields of Stage in parallel, to leave
that (widely used) interface stable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set Filter Langlands.TimeGroup
open scoped Topology

variable (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]

structure PreForum (S : Space) where
  slot : Pack → MP G ι → S.pred Mat.one
  slot_sup (p : Pack) (f g : MP G ι) : slot p (f ⊔ g) = slot p f ⊔ slot p g
  slot_smul (g : Sym) (p : Pack) (f : MP G ι) :
    slot (g • p) f = g • slot p f
  gauge : ι → S.Gauge
  /-- Each fixed age bound admits all sufficiently small cells. -/
  good : Pack → ℝ → Cell G → Prop
  fine (p : Pack) (a : ℝ) : Cell.Fine (good p a)
  /-- Earlier epochs are constant in the gauge. -/
  fresh (p : Pack) (f : Profile G) {i j : ι} (h : i < j) :
    gauge j (slot p (.single i f)) = 0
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

structure Forum (S : Space) extends PreForum G ι S where
  len (p : Pack) (f : MP G ι) : p.size * S.len (slot p f) = min p.size f.mass

variable {G ι} {S : Space}

namespace PreForum

variable (T : PreForum G ι S)

abbrev Indisc : Prop :=
  UnitIndisc S T.slot

@[instance_reducible] def slots : Slots G ι S := ⟨T.slot⟩

theorem core_slots : T.slots.core = T.slot := rfl

/-- Approximating proxies. -/
def Weak : Prop :=
  ∀ (p : Pack) (c : Cell G), T.good p 1 c → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ X, p.size * dist (T.slot p (.single j (c.strip a))) X ≤ a * ε ∧
        T.gauge j X ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)

/-- Outer proxies. -/
def Strong : Prop :=
  ∀ (p : Pack) (c : Cell G), T.good p 1 c → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ X, T.slot p (.single j (c.strip a)) ≤ X ∧
        p.size * S.len X ≤ (c.strip a).mass + a * ε ∧
        T.gauge j X ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)

end PreForum

theorem Forum.mds (T : Forum G ι S) : UnitMDS S T.slot :=
  ⟨T.slot_sup, T.len⟩

@[instance_reducible]
def Stage.forum (T : Stage G ι S) : Forum G ι S :=
  { T with slot_sup := T.mds.sup, len := T.mds.len }

theorem Stage.strong (T : Stage G ι S) : T.forum.Strong := T.fee

@[instance_reducible]
def Forum.stage (T : Forum G ι S) (h : T.Strong) : Stage G ι S :=
  { T with mds := T.mds, fee := h }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
