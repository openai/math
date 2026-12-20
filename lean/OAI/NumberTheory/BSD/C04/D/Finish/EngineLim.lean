module

public import OAI.NumberTheory.BSD.C04.D.Finish.RealizeGap
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.TestTransfer
public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
public import OAI.NumberTheory.BSD.C02.Launch.API
public import OAI.NumberTheory.BSD.C02.Launch.CoGraphsAPI
public import OAI.NumberTheory.BSD.C03.Coord.Initial
public import OAI.NumberTheory.BSD.C02.Fence.API
import OAI.NumberTheory.BSD.C03.Place.Dense
import OAI.NumberTheory.BSD.Central.Arith.Scalable
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C04.D.Finish.OverlapLink
import OAI.NumberTheory.BSD.C04.D.Finish.Engine
import OAI.NumberTheory.BSD.C04.D.Finish.Cost
import OAI.NumberTheory.BSD.C04.D.Finish.Neutral
import OAI.NumberTheory.BSD.Central.Arith.Dense
import OAI.NumberTheory.BSD.C03.Coord.More
import OAI.NumberTheory.BSD.C03.Coord.Place
import OAI.NumberTheory.BSD.C03.Form.TwistMaps
import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.Cat.Opp.Stage
import OAI.NumberTheory.BSD.C03.Slope.HN

/-!
# The ambient limit of engines

* First restrict the bundles to windows (there need not be control on the
  whole bundles).
* The windows give a neutral limit bundle. For cost control on a cut of
  that bundle choose representatives recovering height.
* Overlap passes to the limit on all cuts.
-/

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C04

open C02

variable {ι : Type} {u : Ultrafilter ι} {K : ι → NF} {T : ∀ i, CA (K i)}
    {A : ι → AC} [∀ i, (A i).Tensor]
    {B : AC} [B.Tensor]
    (P : AC.Transport u A B)
    {v : ∀ i, Sector → (A i).Place} (w : Sector → B.Place)
    {k s : ι → ℝ} {C : ∀ i, (T i).L}
    (M : AmbientModel u T k s C)
    (R : ∀ i, Engine (v i) (T i) (k i) (s i)) (hC : ∀ i, (T i).ht (C i) ≠ ⊤)

private theorem realizeWindow (b : B.Bundle)
    (l : P.Link (fun i => (R i).window (hC i)) b)
    (hn : b.Neutral)
    (hv : ∀ (g : Sector) (d : ℝ) (U V : ∀ i, ((R i).window (hC i)).DCut),
      Tendsto
        (fun i => (v i g).dualOverlap d ((R i).window (hC i)) (U i) (V i)) u
        (𝓝 ((w g).dualOverlap d b (l.fiber.dcut U) (l.fiber.dcut V)))) :
    Nonempty (RawRealization B w M.a) := by
  let f (x : ∀ i, Set.Iic (C i)) :=
    l.fiber.dcut (fun i => (R i).view (hC i) (x i))
  have flen (x) : len (f x) = len (M.r.lim x) := by
    apply tendsto_nhds_unique (l.tendsto_dual_len (l.fiber.rel_dcut _))
    exact (M.r.tendsto_len x).congr (fun i => ((R i).len_view _ _).symm)
  have finf (x y) : f (fun i => x i ⊓ y i) = f x ⊓ f y := by
    unfold f
    simp_rw [Engine.view_inf]
    exact l.fiber.dcut_inf _ _
  have mono (x y) (h : M.r.lim x ≤ M.r.lim y) : f x ≤ f y := by
    rw [← gap_eq_zero, gap, ← finf, flen, flen, M.r.lim_inf, inf_eq_left.mpr h, sub_self]
  let send (z) := f (M.r.rep z)
  have send_lim (x) : send (M.r.lim x) = f x :=
    le_antisymm (mono _ _ (M.r.lim_rep _).le) (mono _ _ (M.r.lim_rep _).ge)
  refine ⟨⟨b, hn, send, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← M.r.lim_bot, send_lim]
    unfold f
    simp_rw [Engine.view_bot]
    exact l.fiber.dcut_bot
  · rw [← M.r.lim_top, send_lim]
    unfold f
    simp_rw [Engine.view_top]
    exact l.fiber.dcut_top
  · refine fun z => M.r.induction z fun x z' => M.r.induction z' fun y => ?_
    rw [← M.r.lim_inf, send_lim, send_lim, send_lim, finf]
  · refine fun z => M.r.induction z fun x z' => M.r.induction z' fun y => ?_
    rw [← M.r.lim_sup, send_lim, send_lim, send_lim]
    unfold f
    simp_rw [Engine.view_sup]
    exact l.fiber.dcut_sup _ _
  · intro z
    unfold send
    rw [flen, M.r.lim_rep]
  · intro z
    obtain ⟨x, rfl, hx⟩ := M.ht_opt z
    rw [send_lim]
    exact l.cost_le_of_le (l.fiber.rel_dcut _) hx
      (.of_forall fun i => (R i).cost_view _ _)
  · refine fun g d z => M.r.induction z fun x z' => M.r.induction z' fun y => ?_
    rw [send_lim, send_lim]
    exact tendsto_nhds_unique (hv g d _ _) (window_overlap_lim M R hC g d x y)

include M in
private theorem window_neutral :
    ∃ b, Nonempty (P.Link (fun i => (R i).window (hC i)) b) ∧ b.Neutral := by
  have h : ∀ᶠ i in (u : Filter ι), ((R i).window (hC i)).SlopesGE 0 :=
    .of_forall fun i =>
      ((R i).B.proj _ ((R i).dgood (hC i)).good).integral.slopesGE
        (Cut.proj_surjective _) (R i).neutral.slopesGE
  have hm := window_mass_lim M R hC
  obtain ⟨b, ⟨l⟩⟩ := P.has (AC.ui_of_slopesGE_zero h (window_rank_lim M R hC) hm)
  exact ⟨b, ⟨l⟩, l.neutral_of_slopesGE_zero h hm⟩

end OAI.NumberTheory.BSD.C04

namespace OAI.NumberTheory.BSD.C04

open C02

/-! ## Engines at the component index -/

private theorem sector_budget {K : NF} (g : Sector) (hg : g.F ≤ K) (w : K.Pl)
    (hw : w ∈ g.group K) :
    (Spot.finite (F := K.field) w.2).budget le_rfl ≤ g.v.budget hg := by
  rcases w with ⟨p, e⟩
  have he : p = g.p := g.prime_of_mem_group _ hw
  subst p
  have h := (Spot.finite e).budget_le_restrict le_rfl hg
  rwa [(g.pair_mem_group hg _).mp hw] at h

private theorem component_engines [CoGraphs.CoordAPI] {K : NF}
    (S : HeckeWeil.G.Stage K.wt) [Windowed S.toBare]
    {A : AC} [A.Tensor] [A.Dense] {s : ℝ}
    (L : Launch S.rev s A) (G : CoGraphs K L.place) :
    ∃ (c : A.Coord K.field) (_ : c.HasPlaces),
    ∀ v : Sector → A.Place, (∀ (g : Sector) (hg : g.F ≤ K), (v g).toBarePlace = c.loc g.v hg) →
      ∀ (a : S.F) (k : ℝ), 0 < k → Nonempty (Engine v (S.ca a) k s) := by
  obtain ⟨c, -, hc⟩ := G.exists_coord
  have := c.hasPlaces
  refine ⟨c, inferInstance, fun v hv a k hk => ?_⟩
  refine L.engine (S.revObj a) (S.len_revObj) (S.h_revObj)
    (S.overlap_revObj) v ?_ ?_ k hk
  · intro g hg
    rw [hv g hg]
    exact c.n_loc _ _
  · intro g hg w hw
    apply AC.Place.projects
    rw [hv g hg]
    intro t ht X M
    rw [c.shift_here, (L.place w).shift_eq, Spot.budget_region]
    refine AC.Form.twist_le_twist (le_trans ?_ (hc w t ht)) le_rfl
    exact c.line_mono (smul_le_smul_of_nonpos_left (sector_budget g hg w hw) ht)

end OAI.NumberTheory.BSD.C04

namespace OAI.NumberTheory.BSD.C04

open C02

private structure Component {K : NF} {s : Scale} {D : Sep.Schedule}
    (O : Orchestra D s.ent K) (μ : ℝ) where
  A : AC
  [tensor : A.Tensor]
  [ambient : A.Ambient]
  [dense : A.Dense]
  [scalable : A.Scalable]
  tests : A.TestsWith D
  c : A.Coord K.field
  [hasPlaces : c.HasPlaces]
  v : Sector → A.Place
  bare (g : Sector) (hg : g.F ≤ K) : (v g).toBarePlace = c.loc g.v hg
  engines (a : O.S.F) (k : ℝ) (hk : 0 < k) : Nonempty (Engine v (O.S.ca a) k μ)

attribute [local instance] Component.tensor Component.ambient Component.dense
  Component.scalable Component.hasPlaces

private theorem component [LaunchAPI] [CoGraphsAPI] [CoGraphs.CoordAPI] [Fence.API]
    {K : NF} {s : Scale} {D : Sep.Schedule} (O : Orchestra D s.ent K)
    (μ : ℝ) (hμ : 0 < μ) : Nonempty (Component O μ) := by
  obtain ⟨A,_,_,_,_,⟨L⟩⟩ := LaunchAPI.make O.S.rev (O.S.trimmed_rev O.trimmed)
    (O.S.robust_rev O.robust) (O.S.witnessed_rev O.witnessed) μ hμ
  obtain ⟨sep,bin⟩ := Fence.API.deliver O.separates O.lift L
  obtain ⟨G⟩ := CoGraphsAPI.make K L O.graphs
  obtain ⟨c,_,h⟩ := component_engines O.S L G
  classical
  let v (g : Sector) :=
    if hg : g.F ≤ K then (c.loc g.v hg).toPlace else (c.place none).toPlace
  have hv (g : Sector) (hg : g.F ≤ K) : (v g).toBarePlace = c.loc g.v hg := by
    unfold v
    rw [dite_eq_left hg]
    rfl
  exact ⟨⟨A, ⟨sep,bin⟩, c, v, hv, h v hv⟩⟩

public theorem realizeGap [LaunchAPI] [CoGraphsAPI] [CoGraphs.CoordAPI] [Fence.API]
    [AC.Transport.LimitAPI] [AC.LimitCompleteAPI] [ArithSys.Build] [AC.TestsWith.Transfer] :
    RealizeGap where
  make u _ _ hK _ _ O μ hμ := by
    let W i := Classical.choice (component (O i) (μ i) (hμ i))
    obtain ⟨B,_,P,_⟩ := AC.Transport.exists_limit u (fun i => (W i).A)
    have : B.Ambient :=
      { toTilted := P.tilted, toTorsionComplete := (AC.LimitCompleteAPI.get P).1 }
    have := P.scalable
    obtain ⟨d, hd⟩ := ArithSys.exists_vary P (fun i => (W i).c) hK
    refine ⟨d.sys, AC.TestsWith.transport P (fun i => (W i).tests), ?_⟩
    intro a T k C hC M
    let R i := Classical.choice ((W i).engines (a i) (k i) (M.k_pos i))
    obtain ⟨b,⟨l⟩,hn⟩ := window_neutral P M R hC
    refine realizeWindow P d.sys.sector M R hC b l hn ?_
    intro g t U V
    have hv := hd.spot g.v (fun i => (W i).v g)
      (.of_forall fun i => (W i).bare g)
    exact hv.tendsto_dualOverlap l t (l.fiber.rel_dcut U) (l.fiber.rel_dcut V)

end OAI.NumberTheory.BSD.C04
