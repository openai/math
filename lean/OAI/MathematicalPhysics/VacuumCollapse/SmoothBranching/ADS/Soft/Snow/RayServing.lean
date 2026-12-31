module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsErgoHSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow.RayGarnish

/-!
# Angular forcing

Assembly of the packet estimates and proofs of the contracts
on the day-local and model forcing.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow

set_option autoImplicit false
noncomputable section

section
open scoped Extensions.Matrix Ultra.Grow

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open WGeo Null Packet
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Real Years.TimePrice Bay

open Null.RayPrice
open scoped Null.RayPrice.RailPrices

open scoped Null.RayPrice.Prices

/-! ## Galactic localization -/

section Total

variable [Request] [Design] [Scene]

lemma integral_moot {α : Type} [MeasurableSpace α]
    {μ : Hy (Measure α)} {s : Hy (Set α)} {f : Hy (α → ℂ)}
    (hs : Ev (μ s < ⊤)) (he : Ev (∀ x ∉ s, f x = 0))
    (hv : μ.real s ≲[coarse] 1)
    (h : ∀ x : Hy α, Ev (x ∈ s) → ‖f x‖ ≺[coarse] 1) :
    ‖∫ x, f x ∂μ‖ ≺[coarse] 1 := by
  intro bad
  apply RayPrice.gap
  have less : ‖∫ x, f x ∂μ‖ ≲[faint] m * ‖∫ x, f x ∂μ‖ :=
    .norm_integral hs he fun x hx => by ugrow [hv, h x hx, coarse_m, RayPrice.widen, bad]
  ugrow [less, bad]

lemma avg_moot {s : Hy ℝ} {a : Hy Cloud} (h : Ev (a.Clean s))
    {F : Hy (ℝ → S2 → ℂ)}
    (hb : ∀ t : Hy ℝ, Ev (|t-s| ≤ 200) → ∀ n : Hy S2, ‖a.recv F t n‖ ≺[coarse] 1) :
    ‖a.avg F‖ ≺[coarse] 1 := by
  change ‖∫ n, (∫ t, a.recv F t n ∂volume) ∂area2‖ ≺[coarse] 1
  refine integral_moot (s := univ) (.of_forall (measure_lt_top ..))
    (.of_forall (fun _ ht => (ht trivial).elim)) (by ugrow []) fun n _ => ?_
  have hv : volume.real (watch s) ≲[coarse] 1 := by
    simp only [watch, measureReal_def, Real.volume_Icc,
      show ∀ s : ℝ, s+200 - (s-200) = 400 by intro; ring]
    ugrow []
  exact integral_moot (s := watch s) (.of_forall isCompact_Icc.measure_lt_top)
    (h.mono fun e _ ht => e.recv_vanish ht n F) hv fun t ht => hb t (ht.mono mem_watch.mp) n

section

variable [Stage] [Kit] [RawKit] [TieSym] [Span]

structure LocalPod (l : Hy Label) (bg : Hy RayBG) (i : HPane) : Prop extends Tag l where
  beam : BeamLip bg
  sight : Ev (Sight bg l)
  loc : arc (mark i) (ticket l).center.1 ≲ d ^ (-0.5 : ℝ)

lemma Tag.low_ticket [Sparse] {l : Hy Label} (p : Tag l) : Ev (Diag.Low (ticket l)) := by
  change Ev (l.k * l.tile.R ≤ _)
  price [below, p.radius, p.low, p.k]

namespace LocalPod
variable [Sparse] [BaseAPI] [GalaxyAPI] [RoughAPI] [PaneAPI] [CutAPI] [BrightSky]
  [BandsAPI] [StageCost] [StageDuo] [KitSym] [TieSymOK] [ReflectionAPI]
variable {l : Hy Label} {bg : Hy RayBG} {i : HPane} (h : LocalPod l bg i)
include h

omit [BaseAPI] [GalaxyAPI] [RoughAPI] [PaneAPI] [CutAPI] [BrightSky] [BandsAPI] in
lemma stamp : Stamp (ticket l) :=
  ⟨h.toStand, h.low_ticket, beam_actual⟩

variable {v : Hy RawField} (hv : SeedFund v) (ha : Agree v 0 i)
include hv ha

lemma point (x : Hy ESU) (hx : Ev (town (ticket l) x)) :
    ‖toFn (cut l.k v) x‖ ≺[coarse] 1 := by
  have hf : Funds (cut l.k v) := h.stamp.cut_funds hv
  have hl := hf.inside _ x hx
  have hg := hf.tiny (h.stamp.cut_agree hv ha) h.loc
  ugrow [hl, hg]

lemma conn_point [ExtractionCost] (x : Hy ESU) (hx : Ev (town (ticket l) x)) :
    ‖toFn (projectConn (cut l.k v)) x‖ ≺[coarse] 1 := by
  have hf : Funds (projectConn (cut l.k v)) := by
    have hs := (ExtractionCost.conn_smooth.mono_budget (Budget.base_le coarse)).shift
    have ht := hs.omb (show (8 : ℝ) + (-1) ≤ 8 by norm_num)
    exact (ht.ap (h.stamp.cut_funds hv)).trans (by ugrow [])
  have hh := seed_send (BandsAPI.cut h.k).rough hv
  have hz := agree_send (ExtractionCost.conn.order (by norm_num))
    ExtractionCost.conn_deep hh (h.stamp.cut_agree hv ha)
  ugrow [hf.inside _ x hx, hf.tiny hz h.loc]

variable [Diag.CloseAPI] [LocalGeoAPI]

lemma echo (y : Hy ESU) (n : Hy S2) :
    ‖cbra (bg.echo l.tile l.k y n) v‖ ≺[coarse] 1 := by
  let f : Hy (ESU → Ix.State → ℂ) := fun x => bg.reach l.tile l.k x y n
  have hc : Ev (cbra (bg.echo l.tile l.k y n) v =
      ∫ x, f x ⬝ᵥ toFn (cut l.k v) x ∂cylVol) :=
    h.sight.mono fun e => (e.eye false).echo_test y n v
  suffices hh : ‖∫ x, f x ⬝ᵥ toFn (cut l.k v) x ∂cylVol‖ ≺[coarse] 1 by vgrow [hc, hh]
  apply cyl_tiny
  intro x
  by_cases hx : Ev (town (ticket l) x)
  · have hf : ‖f x‖ ≲[coarse] 1 := by
      have hf : ‖f x‖ ≲ l.k ^ 3 * Diag.dye 0 l.tile.R x y :=
        Diag.CloseAPI.bridge_price h.k h.rule.right.right.right h.rule.right.right.left
          0 (h.beam.tiny y) (h.beam.cov_size y n) x y
      have hk : l.k ≲[coarse] 1 := h.k_hi
      unfold Diag.dye at hf
      ugrow [hf, hk]
    ugrow [dot_cost (f x) (toFn (cut l.k v) x), hf, h.point hv ha x hx]
  · have hz : Ev (f x ⬝ᵥ toFn (cut l.k v) x = 0) := by
      obtain ⟨_, _, hs⟩ := h.site
      filter_upwards [hs, ev_not.mpr hx] with _ hs hx
      have hc : l.tile.curtain x = 0 := by_contra fun hn => hx (curtain_town hs hn)
      unfold f RayBG.reach bridge
      rw [hc, zero_mul, zero_smul, zero_dotProduct]
    vgrow [hz]

variable [ExtractionCost]

lemma flake_test (j : Side) (t : Hy ℝ) (n : Hy S2) :
    ‖cbra (flake bg l j t n) v‖ ≺[coarse] 1 := by
  let y : Hy ESU := Packet.sheet l.north t n
  let m : Hy S2 := angle l.north n
  change ‖cbra ((ticket l).signed y • spark bg l y m j) v‖ ≺[coarse] 1
  by_cases hy : Ev (town (ticket l) y)
  · have hh : ‖cbra (spark bg l y m j) v‖ ≺[coarse] 1 := by
      cases j
      · have hc : Ev (cbra (spark bg l y m .J) v =
            jVec bg y m ⬝ᵥ toFn (projectConn (cut l.k v)) y) :=
          h.sight.mono fun e => (e.eye false).j_test y m v
        vgrow [hc, dot_cost (jVec bg y m) (toFn (projectConn (cut l.k v)) y),
          h.conn_point hv ha y hy, h.beam.j_bound y m]
      · exact h.echo hv ha y m
    simp only [cbra_real_smul]
    vgrow [hh, h.sign y]
  · obtain ⟨_, _, hs⟩ := h.site
    have hz : Ev (cbra ((ticket l).signed y • spark bg l y m j) v = 0) := by
      filter_upwards [hs, ev_not.mpr hy] with _ hs hy
      have hz : (ticket l).signed y = 0 := by_contra fun hn => hy (signed_town hs hn)
      rw [cbra_real_smul, hz, zero_smul]
    vgrow [hz]

omit hv ha

lemma near {s : Hy ℝ} {a : Hy Cloud} (hc : Ev (a.Clean s))
    (hb : ∀ t : Hy ℝ, Ev (|t-s| ≤ 200) → ∀ n : Hy S2, a.wt t n ≲[puff] 1)
    (j : Side) (hu : SeedFund (seedling bg a l j)) :
    RM.Near (seedling bg a l j) i := by
  rw [near_iff]
  intro z hz
  refine Agree.of_test (by simpa only [sub_zero] using hu) ?_
  intro v hn hv
  simp only [sub_zero]
  let f : Hy (ℝ → S2 → ℂ) := fun t n => cbra (flake bg l j t n) v
  have e : Ev (‖pair v (seedling bg a l j)‖ = ‖a.avg f‖) := by
    filter_upwards [h.sight, hc] with i he hc
    have heq : cbra (seedling bg a l j) v = a.avg f := he.map hc j (leftPair v)
    rw [← heq, cbra, he.cbar_seedling hc, ← conj_pair, RCLike.norm_conj]
  have hh : ‖a.avg f‖ ≺[coarse] 1 := by
    apply avg_moot hc
    intro t ht n
    unfold Cloud.recv f
    vprice [h.flake_test hv (hn.away (mt Galaxy.symm hz)) j t (a.u t n), hb t ht n]
  ugrow [e, hh]

end LocalPod
end

/-! ## Total packet estimates -/

lemma tiny_widen [Sparse] : puff ≤ coarse :=
  (show puff ≤ faint from poly_M_faint).trans RayPrice.widen

omit [Request] [Design] [Scene] in
private lemma inhabited_label : Nonempty Label := by
  exact ⟨⟨1, ⟨(0, 1), ⟨⟨false⟩, 0⟩, 1, 1, 0, 0, 0⟩, false⟩⟩

section

lemma Twin.same_op {w : Hy (Wt (RM.CIdx × Ix.State))} {x y : Hy RawField} {A : Hy ℝ}
    (h : Twin w x y A) {T : Hy (COp Ix.State Ix.State)} (ht : OMB puff w w T 1) :
    Twin w (T x) (T y) A where
  wet := (ht.ap h.wet).trans (by ugrow [])
  delta := ((ht.ap h.delta).trans (by ugrow [])).congr (.of_forall (map_sub ..))

variable [MirrorOK] [RoughAPI]

omit [RoughAPI] in
lemma Twin.twice {x y : Hy RawField} {A : Hy ℝ} {j : ℝ} (h : Twin (temp j) x y A) :
    Twin (temp j) (twice x) (twice y) A := by
  have b := (MirrorOK.state.shift .wall .T).bound j
  simp only [add_zero, Lane.wt_T] at b
  exact h.add (h.same_op (b.mono (Budget.base_le puff)))

omit [MirrorOK] [RoughAPI] in
lemma Twin.gather {s : Hy (Finset Label)} {x y : Hy (Label → RawField)}
    {w : Hy (Wt (RM.CIdx × Ix.State))} {A : Hy ℝ}
    (hs : Nat.cast s.card ≲[puff] 1)
    (h : ∀ l : Hy Label, Ev (l ∈ s) → Twin w (x l) (y l) A) :
    Twin w (∑ l ∈ s, x l) (∑ l ∈ s, y l) A where
  wet := RBall.hsum_card hs fun l hl => (h l hl).wet
  delta := by
    simp only [← Finset.sum_sub_distrib]
    exact RBall.hsum_card hs fun l hl => (h l hl).delta

variable [BrightSky] [GalaxyAPI]

lemma twice_near {x : Hy RawField} {i : HPane} (hx : SeedFund x) (hn : RM.Near x i) :
    RM.Near (twice x) i :=
  hn.add (hn.op (MirrorOK.state.deep _) ((MirrorOK.state.shift .wall .T).l2.mono
    (Budget.base_le coarse)) hx)

omit [BrightSky] [MirrorOK] [RoughAPI] in
lemma sum_near {s : Hy (Finset Label)} {i : HPane} (x : Hy (Label → RawField))
    (hs : Nat.cast s.card ≲[coarse] 1) (h : ∀ l : Hy Label, Ev (l ∈ s) → RM.Near (x l) i) :
    RM.Near (∑ l ∈ s, x l) i := by
  refine near_iff.mpr fun u e => ?_
  simpa using Agree.hsum (i := u) (α := Label) inhabited_label s x (fun _ => 0) hs
    fun l hl => near_iff.mp (h l hl) u e

end

variable [RawKit] [TieSym] [Mosaic] [Span]

def package [UIdx] (bg : RayBG) (a : Cloud) := bundle (bank bg a)

def stew [UIdx] (bg : RayBG) (a : Cloud) := baseMix bg (package bg a)

structure Display (s : Hy ℝ) (bg : Hy RayBG) (a : Hy Cloud) : Prop where
  clean : Ev (a.Clean s)
  gallery : Ev (Gallery bg)
  beam : BeamLip bg
  show_bank : Ev (∀ j, bank bg a j = ∑ l ∈ here s, twice (seedling bg a l j))
  commute : Ev (bg.hessian ⊚ reflectState .wall = reflectState .wall ⊚ bg.hessian)

namespace Display
variable [CutAPI] [MirrorOK] {s : Hy ℝ} {bg : Hy RayBG} {a : Hy Cloud} (h : Display s bg a)
include h

lemma finite : Ev ((package bg a).Finite) :=
  (h.gallery.and h.clean).mono fun e => ⟨e.1.finite e.2 .J, e.1.finite e.2 .T⟩

omit [MirrorOK] in
lemma sum_mix :
    Ev (stew bg a = ∑ l ∈ here s, twice (baseMix bg (pod bg a l))) := by
  filter_upwards [h.gallery, h.clean, h.show_bank, h.commute] with _ g hc e hr
  change bank _ _ _ + bg.hessian (bank _ _ _) = _
  rw [e, e, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hf := (g.sight _ (Finset.mem_filter.mp hl).1).finite hc .T
  simp only [twice, baseMix, pod, bundle, map_add]
  rw [← MatOp.mul_ap_finSupp hf, hr, MatOp.mul_ap_finSupp hf]
  exact add_add_add_comm ..

end Display

variable [Stage] [Kit]

structure Table (s : Hy ℝ) (a b : Hy Cloud) : Prop extends Bath s a b where
  left : Display s .actual a
  right : Display s .clear b
  count : Nat.cast (here s).card ≲[puff] 1
  tag {l : Hy Label} (hl : Ev (l ∈ here s)) : Tag l

lemma table [Sparse] [Pace] [GoodSpan] [CutAPI] [MosaicOK] [OpticsAPI] [SiteAPI]
    [StageCost] [StageDuo] [ReflectionAPI] [KitSym] [TieSymOK] [KitBasic] [RawBasic]
    {s : Hy ℝ} {a b : Hy Cloud} (h : Bath s a b) : Table s a b where
  toBath := h
  left := ⟨h.fresh, galleries.left, beam_actual,
    (localize.and h.fresh).mono fun z => z.1 a s z.2 _, KitBasic.k_reflect _⟩
  right := ⟨h.clear, galleries.right, by
    have tiny : ∀ y : Hy ESU, ‖RayBG.clear.solder y - 1‖ ≺ 1 := by
      simp only [RayBG.clear, sub_self, norm_zero]
      intro; ugrow []
    refine ⟨fun y z => ?_, tiny, fun y n => cone_tame (tiny y) n⟩
    simp only [RayBG.clear, dist_self]
    ugrow [],
    (localize.and h.clear).mono fun z => z.1 b s z.2 _, .of_forall (RawBasic.k_reflect _)⟩
  count := count_here s
  tag hl := tag (hl.mono fun z => (Finset.mem_filter.mp z).1)

def Home (s : Hy ℝ) (i : HPane) := arc (mark i) s ≲ d ^ (-0.5 : ℝ)

namespace Table
variable {s : Hy ℝ} {a b : Hy Cloud} (h : Table s a b)
include h

lemma pair_tag {i} (hi : Home s i) {l : Hy Label} (hl : Ev (l ∈ here s)) :
    LocalPod l .actual i ∧ LocalPod l .clear i := by
  have e : arc (mark i) (ticket l).center.1 ≲ d ^ (-0.5 : ℝ) := by
    change arc (mark i) l.tile.center.1 ≲ _
    have he : Ev (arc (mark i) l.tile.center.1 ≤ arc (mark i) s + 201) :=
      hl.mono fun z => (arc_triangle _ s _).trans
        (add_le_add le_rfl ((arc_comm ..).le.trans (Finset.mem_filter.mp z).2))
    unfold Home at hi
    price [hi, he]
  have t := h.tag hl
  exact ⟨⟨t, h.left.beam, t.left, e⟩, ⟨t, h.right.beam, t.right, e⟩⟩

variable [MirrorOK] [CutAPI]

lemma stew_twin (j : ℝ) (A : Hy ℝ)
    (p : ∀ l : Hy Label, Tag l → Twin (temp j)
      (baseMix .actual (pod .actual a l)) (baseMix .clear (pod .clear b l)) A) :
    Twin (temp j) (stew .actual a) (stew .clear b) A :=
  .congr (by exact Twin.gather h.count (fun _ hl => (p _ (h.tag hl)).twice))
    (h.left.sum_mix.mono fun e => e.symm)
    (h.right.sum_mix.mono fun e => e.symm)

variable [Sparse] [RoughAPI] [BaseAPI] [LocalGeoAPI] [Glaze.GlazeAPI]

lemma stew_high [Vac] [KitCost] [KitChange] {j : ℝ} (hj : 0 ≤ j) :
    Twin (temp j) (stew .actual a) (stew .clear b) (lowRadius ^ j) := by
  apply h.stew_twin
  intro l p
  refine (h.mix_high p hj).weaken ?_
  have he := (p.k.and p.low).mono fun z =>
    And.intro (Real.rpow_nonneg (zero_le_one.trans z.1) j)
      (Real.rpow_le_rpow (zero_le_one.trans z.1) z.2 hj)
  price [he]

lemma stew_low [KitSym] [ThroughAPI] [KitBasic] [RawBasic] :
    Twin (temp 0.51) (stew .actual a) (stew .clear b) 1 :=
  h.stew_twin _ _ fun _ p => (h.mix_low p).weaken (by price [p.k])

lemma bank_cost (j : Side) : Twin 1 (bank .actual a j) (bank .clear b j) 1 := by
  refine Twin.congr ?_ (h.left.show_bank.mono fun e => (e j).symm)
    (h.right.show_bank.mono fun e => (e j).symm)
  apply Twin.gather h.count
  intro l hl
  have s := h.stash (h.tag hl) j
  have e [UIdx] : (temp 0 : Wt (RM.CIdx × Ix.State)) = 1 := by simp
  simp only [←e] at s ⊢
  exact s.twice

variable [GalaxyAPI] [PaneAPI] [BrightSky] [Diag.CloseAPI] [BandsAPI]
  [ExtractionCost] [StageCost] [StageDuo] [KitSym] [TieSymOK] [ReflectionAPI]

lemma bank_near {i} (hi : Home s i) (j : Side) :
    RM.Near (bank .actual a j) i ∧ RM.Near (bank .clear b j) i := by
  have p := h.count.mono tiny_widen
  refine ⟨RM.Near.congr ?_ (h.left.show_bank.mono fun e => (e j).symm),
    RM.Near.congr ?_ (h.right.show_bank.mono fun e => (e j).symm)⟩
  · refine sum_near _ p fun l hl => ?_
    have hc := (h.stash (h.tag hl) j).wet.mono tiny_widen
    refine twice_near hc ((h.pair_tag hi hl).1.near h.fresh ?_ _ hc)
    intro t ht n
    price [(h.cost t ht n).1.left]
  · refine sum_near _ p fun l hl => ?_
    have hc := (h.stash (h.tag hl) j).dry.mono tiny_widen
    refine twice_near hc ((h.pair_tag hi hl).2.near h.clear ?_ _ hc)
    intro t ht n
    obtain ⟨m, e⟩ := h.to_angle ht n
    price [(h.cost t ht m).1.right, e.mono fun z => congrArg (b.wt t) z]

end Table

end Total

/-! ## Wave properties of the forcing -/

abbrev Lift := COp WaveIx Ix.State

section
variable [Period]

structure Pitch (u : Lift) : Prop where
  cone : ∃ w ≤ 0.1, u ⊚ coneCut w = u
  tt : u ⊚ projectTT = u
  mirror : u ⊚ reflectWave .wall = reflectState .wall ⊚ u
  real : cbarMat u = u
  bound : MMaps (temp 0.51) (full 0.01) (u†)

namespace Pitch
variable {u : Lift} (p : Pitch u)
include p

lemma reflect [MirrorOK] {x : RawField} (hx : Fits (temp 0.51) x) :
    u† (reflectState .wall x) = reflectWave .wall (u† x) := by
  have e := congrArg MatOp.dag p.mirror
  rw [MatOp.dag_mul, MatOp.dag_mul, MirrorOK.state.dag, MirrorOK.wave.dag] at e
  rw [← (MirrorOK.wave.rowFin .wall).mul_ap, e,
      p.bound.mul_ap (MirrorOK.state.mbd_temp .wall _).maps hx]

omit p [Period] in
lemma on_cut (c : ℝ) (x : RawField) {k : COp WaveIx WaveIx} (h : u ⊚ k = u)
    (hk : k† = k) (hr : k.RowFin) :
    k (c • u† x) = c • u† x := by
  rw [LinearMap.map_smul_of_tower, ← hr.mul_ap]
  nth_rw 1 [← hk]
  rw [← MatOp.dag_mul, h]

omit p in
lemma cone_widen [JointAPI] {w : ℝ} (hw : w ≤ 0.1) {x : Wave} (hx : InCone w x) :
    InCone 0.1 x := by
  have hr : (coneCut 0.1).RowFin := by joint_norm; apply rowFin_cjoint
  have e : coneCut 0.1 ⊚ coneCut w = coneCut w := by
    joint_norm
    apply cjoint_congr
    intro s l m k _
    by_cases h : coneOK w s l (waveFreq m k)
    · have h' : coneOK 0.1 s l (waveFreq m k) :=
        le_trans h (mul_le_mul_of_nonneg_right hw (by positivity))
      rw [ite_eq_left h, ite_eq_left h', one_mul]
    · rw [ite_eq_right h, mul_zero]
  unfold InCone at *
  nth_rw 1 [← hx]
  rw [← hr.mul_ap, e, hx]

lemma musical [JointAPI] [MirrorOK] [BaseAPI] (c : ℝ)
    {x : RawField} (hx : Fits (temp 0.51) x) (hr : cbar x = x) (hm : reflectState .wall x = x) :
    Musical 0.1 (c • u† x) where
  cone := by
    obtain ⟨w, hw, h⟩ := p.cone
    refine cone_widen hw (on_cut c x h ?_ ?_)
    · joint_norm
      apply cjoint_congr
      intros; split <;> simp
    · joint_norm; apply rowFin_cjoint
  tt := by
    refine on_cut c x p.tt ?_ ?_
    · joint_norm
      apply cjoint_congr
      intros; split <;> simp
    · joint_norm; apply rowFin_cjoint
  mirror := by rw [LinearMap.map_smul_of_tower, ← p.reflect hx, hm]
  real := by
    rw [bar_rsmul, ← cbarMat_ap_cbar (.of_mmaps p.bound hx), ← dag_cbarMat, p.real, hr]

end Pitch
end

variable [Request] [Design] [Scene]

structure Chef (bg : Hy RayBG) (u : Hy Lift) : Prop where
  real : Ev (cbarMat bg.hessian = bg.hessian)
  pitch : Ev (Pitch u)
  k_rough : Rough .base 1 0 .T .T bg.hessian
  u_rough : Rough .base 1 0.5 .F .T u
  k_deep : Deep bg.hessian
  u_deep : Deep u

lemma pitch_bound [RoughAPI] {u : Hy Lift} (hu : Rough .base 1 0.5 .F .T u) :
    OMB .base (temp 0.51) (full 0.01) (u†) 1 := by
  have h := hu.dag.shift.bound 0.01
  rw [show (0.01 : ℝ) + 0.5 = 0.51 by norm_num] at h
  exact h

lemma chef_actual [Stage] [Kit] [KitBasic] [KitCost] [RoughAPI] : Chef .actual injectU :=
  ⟨KitBasic.k_bar, by
    filter_upwards [KitBasic.u_cone, KitBasic.u_tt, KitBasic.u_reflect .wall,
      KitBasic.u_bar, (pitch_bound KitCost.u).maps]
      with _ c t r b h using ⟨⟨_, by norm_num, c⟩, t, r, b, h⟩,
    KitCost.k, KitCost.u, KitCost.k_deep, KitCost.u_deep⟩

lemma chef_clear [RawKit] [Vac] [VacBasic] [RawBasic] [VacCost] [RoughAPI] : Chef .clear freeU :=
  ⟨.of_forall RawBasic.k_bar,
    (pitch_bound VacCost.u).maps.mono fun e =>
      ⟨⟨_, by norm_num, VacBasic.u_cone⟩, VacBasic.u_tt, VacBasic.u_reflect _, VacBasic.u_bar, e⟩,
    VacCost.k, VacCost.u, VacCost.k_deep, VacCost.u_deep⟩

lemma radius [Sparse] (j : ℝ) : lowRadius ^ j ≲[coarse] 1 := by
  unfold lowRadius
  price []

section
variable [RawKit] [TieSym] [Mosaic] [Span]

def dish [UIdx] (bg : RayBG) (u : Lift) (a : Cloud) : Wave :=
  -m • u† (stew bg a)

structure Service (s : Hy ℝ) (i : HPane) (bg : Hy RayBG) (u : Hy Lift) (a : Hy Cloud) : Prop
    extends Display s bg a, Chef bg u where
  low : OBall puff (temp 0.51) (stew bg a) 1
  high (j : ℝ) : 0 ≤ j → OBall puff (temp j) (stew bg a) (lowRadius ^ j)
  bank_cost (j : Side) : OBall puff 1 (bank bg a j) 1
  bank_near (j : Side) : RM.Near (bank bg a j) i

namespace Service
variable {s : Hy ℝ} {i : HPane} {bg : Hy RayBG} {u : Hy Lift} {a : Hy Cloud}
  (h : Service s i bg u a)
include h

lemma musical [CutAPI] [MirrorOK] [JointAPI] [BaseAPI] :
    Ev (Musical 0.1 (dish bg u a)) := by
  filter_upwards [h.pitch, h.real, h.commute, h.gallery, h.clean, h.low.fits]
    with _ p hr hm g ha hx
  have f := g.finite ha .T
  refine p.musical _ hx ?_ ?_
  · unfold stew baseMix package bundle
    rw [map_add, g.real ha, ← cbarMat_ap_cbar (.of_finSupp f), hr, g.real ha]
  · unfold stew baseMix package bundle
    rw [map_add, bank_wall, ← MatOp.mul_ap_finSupp f, ← hm, MatOp.mul_ap_finSupp f, bank_wall]

variable [Sparse] [RoughAPI]

lemma regular (j : ℝ) : OBall coarse (full j) (dish bg u a) 1 := by
  let j' := max j 0
  have b := (h.u_rough.dag.shift.bound j').mono (Budget.base_le coarse)
  have t := b.ap ((h.high _ (by unfold j'; positivity)).mono tiny_widen)
  have r := (t.rsmul (show -m ≲[coarse] 1 by price [])).trans
    (show _ ≲[coarse] 1 by price [radius (j' + 0.5)])
  exact r.wmono fun i =>
    .of_le (.of_forall ((full j).pos i).le) (.of_forall (lesser (le_max_left j 0) _))

omit [Sparse] in
lemma price_low : OBall puff (full 0.01) (dish bg u a) m := by
  have t := ((pitch_bound h.u_rough).mono (Budget.base_le puff)).ap h.low
  exact (t.rsmul (show -m ≲[puff] m by ugrow [])).trans (by ugrow [])

lemma near [GalaxyAPI] [BrightSky] : RM.Near (dish bg u a) i := by
  have n : RM.Near (stew bg a) i := (h.bank_near .J).add ((h.bank_near .T).op h.k_deep
    (h.k_rough.shift.l2.mono (Budget.base_le coarse)) ((h.bank_cost .T).mono tiny_widen))
  have b := (h.u_rough.dag.shift.bound 0).mono (Budget.base_le coarse)
  have e [UIdx] : (full 0 : Wt (RM.CIdx × WaveIx)) = 1 := by simp
  simp only [zero_add, Lane.wt_F, e] at b
  have d := h.u_deep.dag (h.u_rough.shift.bound 0).maps
  exact (n.op_high d b (s := 0.51) (h.low.mono tiny_widen) (by norm_num) (by norm_num)).smul_real
    (by price [])

lemma cost [JointAPI] [MirrorOK] [BaseAPI] [GalaxyAPI] [BrightSky] [CutAPI] :
    RainCost i (dish bg u a) where
  score := ⟨h.musical, fun j => (h.regular j).fits, h.regular _⟩
  near := h.near
  price := h.price_low

end Service

variable [Stage] [Kit] [Vac]

namespace Table
variable {s : Hy ℝ} {a b : Hy Cloud} (h : Table s a b)
variable [Sparse] [MirrorOK] [CutAPI] [BaseAPI] [RoughAPI] [LocalGeoAPI] [Glaze.GlazeAPI]
  [KitSym] [ThroughAPI] [KitBasic] [RawBasic] [KitCost] [KitChange]
include h

lemma close :
    OBall puff (full 0.01) (dish .actual injectU a - dish .clear freeU b) (m * √M) := by
  have g := h.stew_low
  rw [show (0.51 : ℝ) = 0.01 + 0.5 by norm_num] at g
  simp only [dish, ← smul_sub]
  exact ((Bath.push g).delta.rsmul (show -m ≲[puff] m by price [])).trans (by price [])

lemma services [VacBasic] [VacCost] [GalaxyAPI] [PaneAPI] [BrightSky] [Diag.CloseAPI] [BandsAPI]
    [ExtractionCost] [StageCost] [StageDuo] [TieSymOK] [ReflectionAPI] {i : HPane}
    (hi : Home s i) : Service s i .actual injectU a ∧ Service s i .clear freeU b :=
  ⟨⟨h.left, chef_actual, h.stew_low.wet, fun _ hj => (h.stew_high hj).wet,
    fun j => (h.bank_cost j).wet, fun j => (h.bank_near hi j).1⟩,
   ⟨h.right, chef_clear, h.stew_low.dry, fun _ hj => (h.stew_high hj).dry,
    fun j => (h.bank_cost j).dry, fun j => (h.bank_near hi j).2⟩⟩

omit h

variable {γ : Hy (ℝ → Dens)} (r : Table s a (dry γ))
include r

omit [MirrorOK] in
lemma piece {l : Hy Label} (hl : Ev (l ∈ here s)) :
    Packet.Piece γ l (pod .clear (dry γ) l) := by
  have p := r.tag hl
  refine ⟨hl.mono fun e => labels_mem.mp (Finset.mem_filter.mp e).1, p.radius,
    (p.right.and r.clear).mono fun h => ⟨h.1.finite h.2 _, h.1.finite h.2 _⟩,
    (p.right.and r.clear).mono fun h v _ => (h.1.testJ h.2 v).trans (single_launch ..),
    (p.right.and r.clear).mono fun h v _ => (h.1.testT h.2 v).trans (single_launch ..),
    ?_, ?_, ?_⟩
  · intro j
    have g := (r.pods_high p (show 0 ≤ max j 0 + 0.5 by positivity)).wmono
      (.of_forall (lesser (le_max_left j 0)))
    exact g.dry.fits
  · simpa using ((r.pods_low p).wmono (.of_forall (lesser (show (0:ℝ) ≤ 0.01 by norm_num)))).dry
  · exact (r.pods_high p (by norm_num)).dry.trans (by price [p.k])

lemma clear_packets [VacBasic] [VacCost] :
    Clear γ (dish .clear freeU (dry γ)) ∧ Packet.Split γ (dish .clear freeU (dry γ)) := by
  constructor
  · refine ⟨package .clear (dry γ), ?_⟩
    filter_upwards [r.right.finite, r.right.gallery, r.clear] with _ f g c
    refine ⟨f, rfl, fun v _ => g.unfolded c v (fun K => ∑ n, Packet.launch γ n K) ?_⟩
    intros; simp only [Cloud.roll, single_launch]
  refine ⟨here s, pod .clear (dry γ), r.count, ?_, fun _ hl => r.piece hl⟩
  have fit : Ev (∀ l ∈ here s, Fits (temp 0.51) (baseMix .clear (pod .clear (dry γ) l))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hl => (r.mix_low (r.tag hl)).dry.fits
  filter_upwards [chef_clear.pitch, r.right.sum_mix, fit] with _ p e f
  rw [dish, e, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  rw [twice, map_add, p.reflect (f l hl)]
  rfl

end Table

end

/-! ## Low kernel test -/

section
omit [Request] [Design] [Scene]

lemma Pitch.test [Period] [BaseAPI] {u : Lift} (p : Pitch u) {x : RawField}
    (hx : Fits (temp 0.51) x) {y : Wave} (hy : Fits 1 y) :
    cbra y (u† x) = cbra x (u y) := by
  have h : MMaps (temp 0.51) 1 (u†) := by
    refine p.bound.wmono le_rfl ?_
    simpa using lesser (I := WaveIx) (show (0 : ℝ) ≤ 0.01 by norm_num)
  have hg : Fits (1⁻¹) (cbar y) := by rw [inv_one]; exact hy.cbar (fun _ => rfl)
  rw [hy.cbra_comm_one (h.ap hx), h.cbraLaw hx hg, MatOp.dag_dag, p.real]

def half (t : Wave) := (2:ℂ)⁻¹ • (t + reflectWave .wall t)

lemma testMirror_wave [AlignedAPI] (t : Wave) :
    testMirror (sumPair t 0) = sumLeft† (half t) := by
  rw [testMirror, reflectRun_ap, wavePart, ellPart, sumLeft_sumPair, sumRight_sumPair, map_zero]
  simp only [sumPair, map_zero, add_zero, half, map_smul, map_add]

variable [MirrorOK] {t : Wave} (ht : Fits 1 t)
include ht

lemma half_fits : Fits 1 (half t) :=
  (ht.add ((MirrorOK.wave.mbd _).maps.ap ht)).smul _

lemma half_test [BaseAPI] {x : Wave} (hx : Fits 1 x) (hm : reflectWave .wall x = x) :
    cbra (half t) x = cbra t x := by
  have hg : Fits (1⁻¹) (cbar x) := by rw [inv_one]; exact hx.cbar (fun _ => rfl)
  rw [half, cbra_smul_left, cbra_add_left, (MirrorOK.wave.mbd _).maps.cbraLaw ht hg,
      MirrorOK.wave.dag, MirrorOK.wave.bar, hm]
  ring

end

variable [Kit]

lemma mirror_push [MirrorOK] [AlignedAPI] [RunAPI] [RoughAPI] :
    Ev (∀ t, Fits 1 t → injectPair (testMirror (sumPair t 0)) = injectU (half t)) := by
  have h := (rough_injectPair.shift.bound (-0.5)).maps
  have h' : Ev (MMaps 1 (temp (-0.5)) injectPair) := by simpa using h
  filter_upwards [h'] with _ hu t ht
  rw [testMirror_wave, ← hu.mul_ap (mbd_sumLeft_dag 1).maps (half_fits ht),
    injectPair, sumRow_mul_left]

variable [RawKit] [TieSym] [Mosaic] [Stage] [Yard]

section
variable [Span]

structure Letter (a : Hy Cloud) (γ : Hy (ℝ → Dens)) (f : Hy Wave) : Prop where
  roll : Ev (∀ K, LitPair K → a.roll K = markIntegral γ K)
  eq : Ev (f = dish .actual injectU a)

namespace Service

variable {s : Hy ℝ} {i : HPane} {a : Hy Cloud} {γ : Hy (ℝ → Dens)} {f : Hy Wave}
  (h : Service s i .actual injectU a) (l : Letter a γ f)
variable [CutAPI] [MirrorOK]
include h l

lemma actual : Packet.Actual i γ f := by
  refine ⟨package .actual a, h.bank_near .J, h.bank_near .T, h.bank_cost .J, h.bank_cost .T, ?_⟩
  filter_upwards [h.gallery, h.clean, h.finite, l.roll, l.eq] with _ g c hf r e
  exact ⟨hf, e, fun v _ => g.unfolded c v _ r⟩

lemma link [JointAPI] [BaseAPI] [AlignedAPI] [RunAPI] [RoughAPI] [KitBasic] [Sparse]
    {t : Hy Wave} (ht : Full t) :
    Ev (cbra t f = -m • markIntegral γ (lowKern (sumPair t 0))) := by
  have ht : Ev (Fits 1 t) := by simpa using ht 0
  have hf : Ev (Fits 1 (dish .actual injectU a)) := by simpa using (h.regular 0).fits
  filter_upwards [ht, hf, h.pitch, h.musical, h.low.fits, h.gallery, h.clean,
    mirror_push, KitBasic.k_dag, KitBasic.k_bar, l.roll, l.eq] with _ ht hf p hm hw g c tP kd kb r e
  let v := injectU (half t)
  have z := g.roll c v
  have k : lowKern (sumPair t 0) = fun y n => lowProbe .actual y n v :=
    funext fun y => funext fun n => congrArg _ (tP t ht)
  have hz : markIntegral γ (lowKern (sumPair t 0)) = cbra (stew .actual a) v := by
    rw [k, ← r _ z.1, z.2]
    change _ = cbra (bank _ _ _ + opK (bank _ _ _)) _
    rw [cbra_add_left, (g.finite c .T).cbraLaw, kd, kb]
    rfl
  rw [e, ← half_test ht hf hm.mirror, dish, cbra_rsmul_right, p.test hw (half_fits ht), hz,
    ← Complex.coe_smul]
  rfl

end Service

end

/-! ## Definition and assembly -/

@[instance_reducible]
def forecast : Rain where
  rainfall γ := -m • (bundle (bank .actual (wet 0 γ))).actual

attribute [local instance] forecast

section
variable [Span]

lemma rainfall_eq [UIdx] (γ) : rainfall γ = dish .actual injectU (wet 0 γ) := rfl

lemma rainfall_zero : Ev (rainfall 0 = 0) := by
  filter_upwards with i
  rw [rainfall_eq]
  simp only [dish, stew, baseMix, package, bundle,
    bank_zero .actual (show (wet 0 0).γ = 0 from rfl), map_zero, add_zero, smul_zero]

variable [Ray.FlowTheory] [Ray.GaugeTheory]

lemma letter {s : Hy ℝ} {γ : Hy (ℝ → Dens)}
    (w : Weather) (h : Window γ s) : Letter (wet 0 γ) γ (rainfall γ) where
  eq := .of_forall (rainfall_eq _)
  roll := (w.incidence.and (h.fresh_at w.toCalm 0)).mono fun z _ => z.1.roll z.2

variable [Pace] [YardOptics] [Sparse] [Timing]

lemma letter_day {j : Hy ℕ} {ρ : Hy Dens}
    (w : Weather) (g : Ev (Gallery .actual)) (h : RainDay j ρ) :
    Letter (wet (date j) (pulse j (reset Yard.dome j ρ))) (pulse j ρ) (rain j ρ) := by
  have d := ready_day h.mem
  have p := pulse_window j h.spray
  have r := letter w p
  let a : Hy Cloud := wet 0 (pulse j ρ)
  let b : Hy Cloud := wet (date j) (pulse j (reset Yard.dome j ρ))
  have t := p.fresh_at w.toCalm 0
  have hp : Ev (Passage a b (back Yard.dome j)) := by
    filter_upwards [d.optics.close.good, d.optics.returns, d.fits] with _ hd hr ht
    exact passage_reset hd hr ht _
  change Letter b _ _
  constructor
  · filter_upwards [r.roll, hp, t] with _ r hp t K hk
    rw [← r K hk]
    exact Finset.sum_congr rfl fun n _ => (t.passage (hk n) hp).symm
  · filter_upwards [g, hp, t] with _ g hp t
    have e : bank .actual a = bank .actual b := funext (g.passage t hp)
    change dish .actual injectU a = _
    unfold dish stew package
    rw [e]

end

def copy [UIdx] (j : ℕ) (ρ : Dens) := reset Yard.dome j ρ

section
variable [Span]

structure Course (s : Hy ℝ) (i : HPane) (γ δ : Hy (ℝ → Dens)) : Prop where
  table : Table s (wet s δ) (dry δ)
  letter : Letter (wet s δ) γ (rainfall γ)
  home : Home s i

variable [Pace] [Ray.FlowTheory] [Ray.GaugeTheory] [Sparse] [Ray.ShortTheory] [YardOK]
  [Leak.Rays.RayShape] [Geo.Match] [StageDuo] [DoubleTheory] [CutAPI] [MosaicOK]
  [OpticsAPI] [SiteAPI] [StageCost] [ReflectionAPI] [KitSym] [TieSymOK] [KitBasic] [RawBasic]
variable [GoodSpan]

lemma drip_course {γ} (h : Drip γ) : Course 0 0 γ γ :=
  let p := drip_window h
  ⟨table (weather.bath (.of_forall bell_zero) p), letter weather p, by
    simp only [Home, mark_zero, arc_self]
    price []⟩

variable [YardOptics] [Timing] [PaneAPI]

lemma day_course {j : Hy ℕ} {ρ : Hy Dens} (h : RainDay j ρ) :
    Course (date j) (paneAt (date j)) (pulse j ρ) (pulse j (copy j ρ)) := by
  have p := pulse_window j ((ready_day h.mem).spray h.spray)
  have t := table (weather.bath (.of_forall (bell_date _)) p)
  refine ⟨t, letter_day weather t.left.gallery h, ?_⟩
  have he : Ev (arc (mark (paneAt (date j))) (date j) ≤ 1) :=
    .of_forall ((arc_comm ..).le.trans (arc_paneAt _))
  have he' : Ev (0 ≤ arc (mark (paneAt (date j))) (date j)) := .of_forall (arc_nonneg ..)
  unfold Home
  price [he, he']

end

variable [Sparse] [MirrorOK] [Vac] [CutAPI] [BaseAPI] [RoughAPI] [LocalGeoAPI]
  [Glaze.GlazeAPI] [KitSym] [ThroughAPI] [KitBasic] [RawBasic] [KitCost]
  [KitChange] [VacBasic] [VacCost] [GalaxyAPI] [PaneAPI] [BrightSky] [Diag.CloseAPI]
  [BandsAPI] [ExtractionCost] [StageCost] [StageDuo] [TieSymOK] [ReflectionAPI] [JointAPI]

namespace Course

variable [Span] {s i γ δ} (p : Course s i γ δ)
include p

lemma cost : RainCost i (rainfall γ) := by
  have e := p.letter.eq.mono fun h => h.symm
  have c := (p.table.services p.home).1.cost
  exact ⟨c.score.congr e, c.near.congr e, c.price.congr e⟩

lemma link [AlignedAPI] [RunAPI] {t : Hy Wave} (ht : Full t) :
    Ev (cbra t (rainfall γ) = -m • markIntegral γ (lowKern (sumPair t 0))) :=
  (p.table.services p.home).1.link p.letter ht

end Course

variable [Pace] [Ray.FlowTheory] [Ray.GaugeTheory] [Ray.ShortTheory] [YardOK]
  [Leak.Rays.RayShape] [Geo.Match] [DoubleTheory] [MosaicOK]
  [OpticsAPI] [SiteAPI] [YardOptics] [Timing]

theorem rainOK : RainOK where
  zero := rainfall_zero
  drip h := (drip_course h).cost
  day h := (day_course h).cost

theorem rainLink [AlignedAPI] [RunAPI] : RainLink where
  drip h := (drip_course h).link
  day h := (day_course h).link

theorem silver : Silver where
  count := count
  packets := by
    intro _ _ _
    refine ⟨fun j ρ => dish .clear freeU (dry (pulse j (copy j ρ))), fun {j ρ} h => ?_⟩
    have p := day_course h
    obtain ⟨l, r⟩ := p.table.services p.home
    refine ⟨l.actual p.letter, r.cost, r.regular _, p.table.close.congr ?_,
      copy j ρ, (ready_day h.mem).spray h.spray, p.table.clear_packets⟩
    exact p.letter.eq.mono fun e => congrArg (· - _) e.symm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Snow.forecast
  SmoothBranching.ADS.Soft.Snow.rainOK SmoothBranching.ADS.Soft.Snow.rainLink SmoothBranching.ADS.Soft.Snow.silver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow
