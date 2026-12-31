module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Atlas.Axes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer.LayerDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Restr

/-!
# Book station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Atlas

open Imprint

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (B : Book G)

open Strata Filter
open scoped NNReal Topology

def earlier (j i : ℝ) : ℝ := if i < j then i else j-1

theorem lt (j i : ℝ) : earlier j i < j := by
  unfold earlier
  split
  · assumption
  · exact sub_lt_self _ zero_lt_one

variable {i j : ℝ}

theorem compat (h : i < j) (c : Cell G) (d : ℝ≥0) :
    (realm B).Coherent (B.pane j i h (.ofCell c) d) :=
  fun f => (B.compat h _ (finite B f)).window _ _

def wnd (h : i < j) (c : Cell G) (d : ℝ≥0) : (realm B).kit.Window :=
  (realm B).window (compat B h c d)

def horizon (j i : ℝ) (c : Cell G) (d : ℝ) :=
  wnd B (lt j i) c d.toNNReal

theorem horizon_eq (h : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) :
    horizon B j i c d = wnd B h c ⟨d, hd⟩ := by
  unfold horizon
  congr 1
  · exact ite_eq_left h
  · exact NNReal.eq (Real.coe_toNNReal _ hd)

theorem supports (n : ℕ) (f : MP G ℝ) :
    Supports (Set.range ((realm B).axis (stationWord n))) (B.slot (packet n) f) := by
  rw [range]
  exact B.supports _ _

def ticket (n : ℕ) (f : MP G ℝ) :=
  (realm B).load (stationWord n) _ (supports B n f)

theorem pays (j : ℝ) {κ : Type} [Fintype κ] (i : κ → ℝ)
    (c : κ → Cell G) (d : κ → ℝ)
    (hi : ∀ k, i k < j) (hd : ∀ k, 0 ≤ d k)
    (hc : Pairwise fun k l => i k = i l → Disjoint (c k).set (c l).set) :
    ((realm B).height (B.gauge j)).Pays (fun _ => 1)
      (fun k => horizon B j (i k) (c k) (d k)) := by
  rw [funext (fun k => horizon_eq B (hi k) (c k) (hd k))]
  exact (realm B).pays _
    (B.pays j i _ _ hi hc)
    (fun k => compat B (hi k) (c k) ⟨_, hd k⟩)

theorem weak (n : ℕ) (c : Cell G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ℝ,
      ∃ X, stationSize n * dist (ticket B n (.single j (c.strip a))) X ≤ a * ε ∧
        (realm B).height (B.gauge j) (stationWord n) X ≤
          ENNReal.ofReal ((c.strip a).moment + a * ε) := by
  filter_upwards [B.fee (packet n) c ε hε, self_mem_nhdsWithin] with a h ha j
  rw [← size B]
  refine (realm B).normalize_proxy _ _ (one_le B n) (mul_nonneg (le_of_lt ha) hε.le) ?_
  rw [size_packet, range]
  exact h j

/-- Book interpreted on words. -/
def site : Station G ℝ (realm B).kit where
  gauge j := (realm B).height (B.gauge j)
  good _ _ _ := True
  fine _ _ _ := ⟨univ, univ_mem, fun _ _ => trivial⟩
  horizon := horizon B
  scale h c _ hd := by
    rw [horizon_eq B h c hd]
    exact (B.pane _ _ h).scale _ _
  rect h c _ hd := by
    rw [horizon_eq B h c hd]
    exact (realm B).window_rect _ (B.rect h _ _)
  depth h c _ _ ha hb := by
    rw [horizon_eq B h c ha, horizon_eq B h c hb,
      horizon_eq B h c (add_nonneg ha hb)]
    exact (realm B).window_depth (Layer.depth _ ⟨_, ha⟩ ⟨_, hb⟩) _ _ _
  pays := pays B
  slot := ticket B
  fresh _ _ _ _ hij := (realm B).zero_load _ _ (B.fresh _ _ _ fun _ hk =>
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hk)).trans_lt hij)
  early h _ s t _ _ _ _ _ c _ hd hm := by
    rw [horizon_eq B h c hd.le]
    exact (realm B).specializes _ _ _ (B.early h _ s t _ hd hm)
  late h _ s t _ _ _ _ _ c _ hd hm := by
    rw [horizon_eq B h c hd.le]
    exact (realm B).specializes _ _ _ (B.late h _ s t _ hd hm)
  weak n c _ := weak B n c

theorem mds : (site B).MDS where
  sup n f g := (realm B).load_sup (supports B n f) (supports B n g)
    (supports B n _) (B.union _ f g)
  len n f := by
    rw [← size B]
    exact ((realm B).len_load (supports B n f)).trans
      ((B.rank _ f).trans (by rw [size_packet]))

theorem view_slot (n : ℕ) (f : MP G ℝ) :
    (realm B).view ((site B).slot n f) =
      B.carrier.map ((realm B).loader (stationWord n)).hom (B.slot (packet n) f) :=
  (realm B).view_load (supports B n f)

end Atlas
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
