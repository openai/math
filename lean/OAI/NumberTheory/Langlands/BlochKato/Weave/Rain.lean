module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileAction
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ClusterAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
import OAI.NumberTheory.Langlands.CopiesCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CopiesTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.BlochKato.World.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
import OAI.NumberTheory.Langlands.FreshChart
import OAI.Analysis.Langlands.Age.Profile
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Finite direct wet groups (P9 D8)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Analysis.Langlands

section Margin

open ArithmeticIntersections Packet Arith
open scoped Pointwise

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good]

private lemma single {S : PP Mat} (u : S.pred Mat.one) :
    Cut.place (.single 0) u = Cut.copies {0} u := by
  rw [Cut.copies, Finset.sup_singleton]

private lemma glow_copies (x : v.Lat M.hub) (a b : ℝ) (D : Finset Key)
    (u : M.space.pred Mat.one) :
    M.glow s a b x (Cut.copies D u) =
      Cut.copies D ((M.window s a b).sp u ⊓ x.peek a b) := by
  classical
  erw [Mega.glow, Obs.cut_copies, Mega.lamp, single, Cut.tensor_copies,
    show ({0} : Finset Key) = 0 from rfl, add_zero]

lemma margin_copies [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    (z : v.system (M.hub.row M.quality.pos)) (D : Finset Key)
    (u : M.space.pred Mat.one) :
    M.margin s z (Cut.copies D u) =
      D.card * M.margin s z (Cut.place (.single 0) u) := by
  induction z using (v.denseRange_pt _).induction_on with
  | hp =>
    exact isClosed_eq (M.continuous_margin ..) (continuous_const.mul (M.continuous_margin ..))
  | ih x =>
    rw [single, M.margin_pt, M.margin_pt]
    simp only [Mega.J, glow_copies, Cut.rk_copies, Finset.card_singleton, Nat.cast_one, one_mul]
    ring

end Margin

open Set World Booth ArithmeticIntersections Packet Mark Section Age Stitch

section Direct

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ι : Type}

/-- Direct finite sum of any subpredicates of slot caps, for pairwise disjoint
caps fitting jointly within packet width. -/
private lemma direct [Fintype ι] {S : Space} (T : Stage G ℝ S) (P : Pack)
    (f : ι → Profile G) (hp : Pairwise fun i j => Disjoint (f i) (f j))
    (w : ∑ i, (f i).mass ≤ P.size)
    {x : ι → S.pred Mat.one} (hx : ∀ i, x i ≤ T.slot P (.single 0 (f i)))
    (i : ι) (s : Finset ι) (h : i ∉ s) : Disjoint (x i) (s.sup x) := by
  have hu : s.sup x ≤ T.slot P (.single 0 (s.sup f)) :=
    Finset.sup_le fun j hj => (hx j).trans
      (T.mds.mono P (Finsupp.single_le_single.mpr (Finset.le_sup hj)))
  refine Disjoint.mono (hx i) hu ?_
  have b j : f j ≤ ∑ k, f k := Finset.single_le_sum (fun k _ => bot_le) (Finset.mem_univ j)
  have d : Disjoint (f i) (s.sup f) :=
    Finset.disjoint_sup_right.mpr fun j hj => hp (by rintro rfl; contradiction)
  rw [disjoint_iff, ← (T.mds.interp P).inf]
  · convert T.mds.zero P using 2
    ext1 z
    rw [Finsupp.inf_apply, Finsupp.zero_apply]
    by_cases e : 0 = z
    · subst z
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      exact d.eq_bot
    simp [e]
  · apply le_trans (MP.mass_le_mass (g := .single 0 (∑ k, f k))
      (sup_le (Finsupp.single_le_single.mpr (b i))
        (Finsupp.single_le_single.mpr (Finset.sup_le fun j _ => b j))))
    rwa [MP.mass_single, Profile.mass_sum]

variable {S U : Space} (e : S.NomEmb U)

private lemma direct_marker (A : CellFrame (S.pred Mat.one)ᵒᵈ ι)
    {x : ι → U.pred Mat.one} (h : ∀ i, x i ≤ e (OrderDual.ofDual (A.other i)))
    (i : ι) (s : Finset ι) (hi : i ∉ s) : Disjoint (x i) (s.sup x) := by
  have hs : s.sup x ≤ e (OrderDual.ofDual (A.cell i)) := by
    apply Finset.sup_le
    intro j hj
    exact (h j).trans (e.toHom.mono (A.cell_le (show i ∈ ({j} : Set ι)ᶜ by
      simpa using (show i ≠ j by rintro rfl; contradiction))))
  refine Disjoint.mono (h i) hs ?_
  rw [disjoint_iff, ← e.app_inf, ← e.app_bot]
  exact congrArg _ (congrArg OrderDual.ofDual (A.other_sup i))

end Direct

private lemma finite_pair {S : Space} (g : S.Gauge) {x y : S.pred Mat.one}
    (hx : g x ≠ ⊤) (hy : g y ≠ ⊤) :
    g (x ⊔ y) ≠ ⊤ ∧ g (x ⊓ y) ≠ ⊤ :=
  ENNReal.add_ne_top.mp
    ((g.submod x y).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hx, hy⟩))).ne

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  [HaveMarker] {T : Surface (C.G k)} [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {R : b.Room i p → W.Sea p.val → Prop}

private def Rain (b : W.Booth T) (i : Bool) (p : T.Bad)
    (R : b.Room i p → W.Sea p.val → Prop) (x : W.mega.space.pred Mat.one) : Prop :=
  W.stage.gauge 0 x ≠ ⊤ ∧ b.Wet i p R x

variable [Fam.BasicAPI] {h : Heat W.Ext} (sp : Pasture.Spring b i p R h)
    (P : Pack)

include sp P

private lemma rain_bot : Rain b i p R ⊥ := by
  have d : Apart P (⊥ : W.fresh.space.pred Mat.one) :=
    ⟨_, ∅, .singleton _, .empty, P.supports, fun _ _ => by simp, disjoint_empty _⟩
  have t := sp.wet_slot P (f := 0) le_rfl Compact.zero
    (by rw [map_zero]; exact P.size_pos) _ d
  rw [W.fresh.emb.app_bot, inf_bot_eq] at t
  exact ⟨by rw [RawPP.Height.bot]; exact ENNReal.zero_ne_top, t⟩

private lemma rain_sum {ι : Type} [Fintype ι] {x : ι → W.mega.space.pred Mat.one}
    (hx : ∀ j, Rain b i p R (x j))
    (d : ∀ j (s : Finset ι), j ∉ s → Disjoint (x j) (s.sup x)) :
    Rain b i p R (⨆ j, x j) := by
  classical
  suffices ∀ s : Finset ι, Rain b i p R (s.sup x) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact rain_bot sp P
  | @insert j s hj ih =>
    rw [Finset.sup_insert]
    exact ⟨(finite_pair _ (hx j).1 ih.1).1,
      sp.wet_sup (hx j).1 ih.1 (d j s hj).eq_bot (hx j).2 ih.2⟩

variable [Stabilization]

private lemma rain_tile {f : Age (C.G k)} (nn : 0 ≤ f) (c : f.Compact)
    (w : f.H < P.size) {u : W.fresh.space.pred Mat.one} (d : Apart P u) :
    Rain b i p R (W.stage.slot P (.single 0 f.toProfile) ⊓ W.fresh.emb u) := by
  have fee : W.stage.gauge 0 (W.stage.slot P (.single 0 f.toProfile)) ≠ ⊤ := by
    obtain ⟨_, hc⟩ := W.scalarLaw b.stagePayload.tallies 0 f nn c
    have sf := (hc P.chart (P.fresh_chart 0) (by rwa [Chart.width_chart])).1.ne
    rw [Slots.slot_chart, Slots.atPack, RawPP.Height.cut_copies, P.card_keys] at sf
    intro e
    apply sf
    change (_ : ENNReal) * W.stage.gauge 0 (W.stage.slot P _) = ⊤
    rw [e, ENNReal.mul_top]
    simpa using P.width_pos.ne'
  refine ⟨(finite_pair _ fee ?_).2, sp.wet_slot P nn c w u d⟩
  rw [(W.fresh_mem _).mp (W.fresh.emb_mem u)]
  exact ENNReal.zero_ne_top

private lemma rain_lane {l : Stitch (C.G k) W.Ext} (hl : l.Valid)
    (j : Bool) {u} (hu : Local u) (based : l.Based u) (d : P.wire ∉ u)
    (w : H (turn j l.cap) < P.size) :
    Rain b i p R (l.slim W.fresh.emb j W.stage 0 P) := by
  apply rain_sum sp P
  · intro m
    apply rain_tile sp P (turn_nonneg j (hl.age_nonneg m))
      (turn_compact j (hl.age_compact m)) ((H_mono (turn_mono j (hl.age_le m))).trans_lt w)
    exact ⟨_, _, .singleton _, hu, P.supports,
      based _, Set.disjoint_singleton_left.mpr d⟩
  · exact direct_marker W.fresh.emb l.frame (fun _ => inf_le_right)

private lemma rain_all {l : Stitches (C.G k) W.Ext} (hl : l.Valid)
    (j : Bool) {u} (hu : Local u) (based : l.Based u) (d : P.wire ∉ u)
    (w : H (turn j l.cap) < P.size) :
    Rain b i p R (l.slim W.fresh.emb j W.stage 0 P) := by
  apply rain_sum sp P
  · intro k
    apply rain_lane sp P (hl.pins _) j hu (based k) d
    refine (H_mono (turn_mono j ?_)).trans_lt w
    exact Finset.single_le_sum (f := fun k => (l.pin k).cap)
      (fun k _ => (hl.pins k).nonneg) (Finset.mem_univ k)
  have c k := turn_compact j (hl.pins k).compact
  have nn k := turn_nonneg j (hl.pins k).nonneg
  apply direct W.stage P (fun k => (turn j (l.pin k).cap).toProfile)
  · intro k m hkm
    rw [disjoint_iff, ← toProfile_inf (c k) (c m), ← turn_inf, hl.disjoint hkm,
      map_zero, toProfile_zero]
    rfl
  · simpa only [mass_toProfile (c _) (nn _), Stitches.cap, map_sum] using w.le
  · intro k
    apply iSup_le
    intro m
    refine inf_le_left.trans (W.stage.mds.mono P (Finsupp.single_le_single.mpr ?_))
    exact toProfile_mono (turn_compact j ((hl.pins k).age_compact m)) (c _)
      (turn_mono j ((hl.pins k).age_le m))

omit P in
lemma cluster [LMS.JTheory.{0}] : Cluster b i p R where
  copies z D a := margin_copies W.mega (W.spec p.val) z.pt D a
  wet _ hl j _ hu based P d w := (rain_all sp P hl j hu based d w).2

end Weave

end OAI.NumberTheory.Langlands.BlochKato
