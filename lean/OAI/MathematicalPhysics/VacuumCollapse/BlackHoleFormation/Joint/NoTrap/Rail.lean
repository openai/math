module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap.Index
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Prompt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryTube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.SlowExit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Split chamber tube

For no-trap we look at a narrow expanding tube including a seam.
It sits in the spacetime by two placement charts, one per side;
the normalized metric and the room test are likewise side-by-side.
No chart derivative matching is needed.

`Rail.Ok.no_source` rules out a trap in a narrower tube if room
is available from each of its points.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap

set_option autoImplicit false

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.World.Signal SmoothBranching.Bichar
open scoped Topology Matrix.Norms.Elementwise

@[expose] public section

abbrev low : ℝ := 0.135
abbrev high : ℝ := 0.184

def physical (g : Met) : Lor (flat 4) :=
  Lor.ofSlice (fun p => Real.exp (2 * p 0) • g p)

/-- Negative side up to `0`, positive from `0` to `T`. -/
def side : Bool → Set ℝ
  | false => Iic 0
  | true => Ici 0

def span (T : ℝ) : Bool → Set ℝ
  | false => Iic 0
  | true => Icc 0 T

def slab (T : ℝ) (i : Bool) := tube low high (span T i)

/-- A side chart covers the tube in its time range with margin. -/
structure Placement {M : Mfd 4} (G : Lor M) (U : Set M) (g : Met)
    (f : OpenPartialHomeomorph (V 4) M) (J : Set ℝ) : Prop where
  cd : ∀ p ∈ tube low high J, ContDiffAt ℝ 3 g p
  tube_ok : Tube g low high J
  margin : ∃ O, tube low high J ⊆ O ∧ O ⊆ f.source ∧
    (physical g).IsoEmb G 2 O U f

/-- Split tube data. The seam at 0 coincides with part of a cut in the
spacetime. -/
structure Rail (M : Mfd 4) where
  T : ℝ
  g : Bool → Met
  f : Bool → OpenPartialHomeomorph (V 4) M
  cut : M → ℝ

def SameSign (x t : ℝ) : Prop :=
  ∀ i, x ∈ side i ↔ t ∈ side i

namespace Rail
variable {M : Mfd 4} (r : Rail M)

structure Ok (G : Lor M) (U : Set M) : Prop where
  pos : 0 < r.T
  placed : ∀ i, Placement G U (r.g i) (r.f i) (span r.T i)
  crossing : G.Crossing U r.cut
  sign : ∀ i, ∀ p ∈ slab r.T i, SameSign (r.cut (r.f i p)) (p 0)
  seam : ∀ p ∈ narrow, p 0 = 0 → r.f false p = r.f true p

end Rail

/-- Split analogue of `RoomAt`. Slow exit must be available
side-by-side; expansion only needs to hold on one interval on one side. -/
structure Guard (g : Bool → Met) (T t b : ℝ) : Prop where
  pos : 0 < b
  end_lt : t + 3 * b < T
  slow : ∀ i s u, t ≤ s → s < u → u ≤ t + 3 * b →
    Icc s u ⊆ span T i → SlowExit (g i) s u b
  expansion : ∃ i s u, t ≤ s ∧ s < u ∧ u < t + 3 * b ∧
    Icc s u ⊆ span T i ∧ Spacious (g i) s u

end

section

variable {M : Mfd 4} {G : Lor M} {U : Set M} {r : Rail M}
  {T t : ℝ} {i : Bool} {x : M} {p : V 4}

lemma span_iff (h : 0 ≤ T) : t ∈ span T i ↔ t ∈ side i ∧ t ≤ T := by
  cases i
  · exact ⟨fun ht => ⟨ht, le_trans (mem_Iic.mp ht) h⟩, And.left⟩
  · exact Iff.rfl

lemma side_of_span : t ∈ span T i → t ∈ side i := by
  cases i
  · exact id
  · exact And.left

lemma Placement.source {g : Met} {f : OpenPartialHomeomorph (V 4) M}
    {J : Set ℝ} (h : Placement G U g f J) : tube low high J ⊆ f.source :=
  let ⟨_, hs, hf, _⟩ := h.margin
  hs.trans hf

namespace Rail

variable (r)

-- The placed tube and its coordinates.

def ground : Set M :=
  ⋃ i, r.f i '' slab r.T i

def loc (x : M) : V 4 :=
  if r.cut x ≤ 0 then (r.f false).symm x else (r.f true).symm x

def time (x : M) : ℝ := r.loc x 0
def radius (x : M) : ℝ := rad (sp (r.loc x))

variable {r}

lemma ground_mem (r : Rail M) (hp : p ∈ slab r.T i) : r.f i p ∈ r.ground :=
  mem_iUnion.mpr ⟨i, p, hp, rfl⟩

namespace Ok
variable (h : r.Ok G U)
include h

lemma sub : r.ground ⊆ U := by
  intro x hx
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨_, hs, _, iso⟩ := (h.placed i).margin
  exact iso.mapsTo (hs hp)

lemma seam_eq {j : Bool} (hp : p ∈ slab r.T i) (hj : p 0 ∈ side j) :
    p ∈ slab r.T j ∧ r.f i p = r.f j p := by
  obtain ⟨hi, ht⟩ := (span_iff h.pos.le).mp hp.1
  refine ⟨⟨(span_iff h.pos.le).mpr ⟨hj, ht⟩, hp.2⟩, ?_⟩
  cases i <;> cases j
  · rfl
  · exact h.seam p hp.2 (le_antisymm hi hj)
  · exact (h.seam p hp.2 (le_antisymm hj hi)).symm
  · rfl

lemma loc_f (hp : p ∈ slab r.T i) : r.loc (r.f i p) = p := by
  have aux (j) (hj : r.cut (r.f i p) ∈ side j) : (r.f j).symm (r.f i p) = p := by
    obtain ⟨hp', e⟩ := h.seam_eq hp ((h.sign i p hp j).mp hj)
    rw [e, (r.f j).left_inv ((h.placed j).source hp')]
  unfold loc
  split
  · exact aux false (by assumption)
  · exact aux true (le_of_not_ge ‹¬ _›)

lemma time_f (hp : p ∈ slab r.T i) : r.time (r.f i p) = p 0 := by
  rw [time, h.loc_f hp]

lemma radius_f (hp : p ∈ slab r.T i) : r.radius (r.f i p) = rad (sp p) := by
  rw [radius, h.loc_f hp]

lemma sign_time (hx : x ∈ r.ground) : SameSign (r.cut x) (r.time x) := by
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp hx
  rw [h.time_f hp]
  exact h.sign _ _ hp

lemma radius_mem (hx : x ∈ r.ground) : r.radius x ∈ Icc low high := by
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp hx
  rw [h.radius_f hp]
  exact hp.2

lemma on_slab (hx : x ∈ r.ground) (hi : r.cut x ∈ side i) :
    r.loc x ∈ slab r.T i ∧ x = r.f i (r.loc x) := by
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.mp hx
  rw [h.loc_f hp]
  exact h.seam_eq hp ((h.sign j p hp i).mp hi)

lemma in_chart (hx : x ∈ r.ground) (hi : r.cut x ∈ side i) :
    x ∈ (r.f i).target ∧ (r.f i).symm x = r.loc x := by
  obtain ⟨hp, e⟩ := h.on_slab hx hi
  have hm := (h.placed i).source hp
  exact ⟨e.symm ▸ (r.f i).map_source hm, (congrArg _ e).trans ((r.f i).left_inv hm)⟩

lemma cont : ContinuousOn r.loc r.ground := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have chart (i) : ContinuousOn (fun x : r.ground => (r.f i).symm x)
      {x | r.cut x ∈ side i} :=
    (r.f i).symm.continuousOn.comp continuous_subtype_val.continuousOn
      (fun x hx => (h.in_chart x.prop hx).1)
  exact continuous_if_le (h.crossing.continuousOn.mono h.sub).domRestrict continuous_const
    (chart false) (chart true) (fun x e =>
      (h.in_chart (i := false) x.prop e.le).2.trans (h.in_chart (i := true) x.prop e.ge).2.symm)

lemma cont_time : ContinuousOn r.time r.ground :=
  (continuous_apply 0).comp_continuousOn h.cont

lemma cont_radius : ContinuousOn r.radius r.ground :=
  (continuous_rad.comp continuous_sp).comp_continuousOn h.cont

end Ok
end Rail
end

/-!
## Traffic on the tube

Clock monotonicity, radial barriers, compact future, survival.
-/

lemma physical_same (g : Met) : (physical g).SameCones (Lor.ofSlice g) := by
  have c (p : V 4) :
      (physical g).cone p = ((Lor.ofSlice g).cone p).scale (Real.exp (2 * p 0)) :=
    Cone.ofSlice_smul (Real.exp_pos _) _
  constructor
  · funext p v
    rw [Lor.time, c]
    rfl
  · ext p v
    rw [Lor.causal, c]
    exact Cone.scale_causal _ (Real.exp_pos _)

namespace Rail.Ok
open SmoothBranching.Extensions

variable {M : Mfd 4} {G : Lor M} {U : Set M} {r : Rail M}
  (h : r.Ok G U) {i : Bool} {x y : M}
include h

/-- Includes interior seam points: by chronology, each side's placement
covers its whole side locally up to the seam. -/
lemma interior_of [Lor.PathTheory] (ho : IsOpen U) (hx : x ∈ r.ground)
    (ht : r.time x < r.T) (hr : r.radius x ∈ Ioo low high) : x ∈ interior r.ground := by
  suffices cover : ∀ i, ∀ᶠ y in 𝓝 x, r.cut y ∈ side i → y ∈ r.ground by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [cover false, cover true] with y m p using (le_total (r.cut y) 0).elim m p
  intro i
  by_cases hi : r.cut x ∈ side i
  swap
  · have closed : IsClosed (side i) := by cases i; exact isClosed_Iic; exact isClosed_Ici
    have cont := h.crossing.continuousOn.continuousAt (ho.mem_nhds (h.sub hx))
    filter_upwards [cont.eventually (closed.isOpen_compl.eventually_mem hi)]
      with y n hy using (n hy).elim
  let p := r.loc x
  obtain ⟨hp, e⟩ := h.on_slab hx hi
  obtain ⟨O, sub, src, iso⟩ := (h.placed i).margin

  -- Small coordinate patch V about p, small enough that the i side belongs to the slab.
  have ht0 : {q | q 0 ∈ side i → q ∈ slab r.T i} ∈ 𝓝 p := by
    change p 0 < _ at ht
    change rad (sp p) ∈ _ at hr
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht),
      (continuous_rad.comp continuous_sp).continuousAt.eventually (Icc_mem_nhds hr.1 hr.2)]
      with q hq hr
    exact fun s => ⟨(span_iff h.pos.le).mpr ⟨s, hq.le⟩, hr⟩
  obtain ⟨V, s, op, me⟩ := mem_nhds_iff.mp (inter_mem (iso.isOpen.mem_nhds (sub hp))
    (inter_mem ht0 ((h.placed i).tube_ok.reg _ hp).eventually))
  have sl : ∀ q ∈ V, Sliced (r.g i q) := fun _ a => (s a).2.2.sliced
  have reg := Lor.goodOn_ofSlice sl (fun _ a => (s a).2.2.cd.continuousAt.continuousWithinAt)
  have tmp := Lor.temporalOn_ofSlice sl
  have step {a b} (path : (Lor.ofSlice (r.g i)).Causal V a b)
      (ha : 0 ≤ r.cut (r.f i a)) (hb : r.cut (r.f i b) ≤ 0) : a = b := by
    refine iso.injOn (s path.left_mem).1 (s path.right_mem).1 (h.crossing.eq ?_ ha hb)
    rw [← (physical_same _).causal_rel] at path
    exact iso.map_causal (path.mono (fun _ a => (s a).1))
  have zero {a} (v : a ∈ V) (z : a 0 = 0) : r.cut (r.f i a) = 0 :=
    let k := h.sign i a ((s v).2.1 (by cases i; exact z.le; exact z.ge))
    le_antisymm ((k false).mpr z.le) ((k true).mpr z.ge)

  have hpi : p 0 ∈ side i := side_of_span hp.1
  rw [e, ← (r.f i).map_nhds_eq (src (sub hp)), eventually_map]
  have freq := reg.frequent_chron (op.mem_nhds me)
  -- E.g. on negative side take an anchor in V strictly preceding p.
  -- If q near p has positive time, a path to q from the anchor meets t=0;
  -- so at q the cut must also be positive.
  cases i
  · obtain ⟨a, c⟩ := freq.2.exists
    filter_upwards [c.eventually_right reg op] with q b k
    refine r.ground_mem ((s b.right_mem).2.1 ?_)
    change q 0 ≤ 0
    refine le_of_not_gt fun hg => ?_
    obtain ⟨z, ze, -, zq⟩ := intermediate_causal (b.causal reg) (continuous_apply 0).continuousOn
      ⟨(c.causal reg |>.temporal_le tmp).trans hpi, hg.le⟩
    exact hg.ne' (step zq (zero zq.left_mem ze).ge k ▸ ze)
  · obtain ⟨a, c⟩ := freq.1.exists
    filter_upwards [c.eventually_left reg op] with q b k
    refine r.ground_mem ((s b.left_mem).2.1 ?_)
    change 0 ≤ q 0
    refine le_of_not_gt fun hg => ?_
    obtain ⟨z, ze, qz, -⟩ := intermediate_causal (b.causal reg) (continuous_apply 0).continuousOn
      ⟨hg.le, le_trans hpi ((c.causal reg).temporal_le tmp)⟩
    exact hg.ne ((step qz k (zero qz.right_mem ze).le).symm ▸ ze)

/-- Inverse-chart lift of a causal path. Records where it goes. -/
lemma lift [Lor.PathTheory] {V : Set M} (hs : V ⊆ r.ground)
    (hc : G.Causal V x y)
    (hx : r.cut x ∈ side i) (hy : r.cut y ∈ side i) :
    (Lor.ofSlice (r.g i)).Causal {p ∈ slab r.T i | r.f i p ∈ V} (r.loc x) (r.loc y) := by
  let Z := {z ∈ V | r.cut z ∈ side i}
  have hc' : G.Causal Z x y := by
    refine hc.restrict fun z a b => ⟨a.right_mem, ?_⟩
    cases i
    · exact h.crossing.past_nonpos (b.mono (hs.trans h.sub)) hy
    · exact h.crossing.future_nonneg (a.mono (hs.trans h.sub)) hx
  obtain ⟨_, ho, src, iso⟩ := (h.placed i).margin
  have inv := iso.inverse (s := (r.f i).symm) (fun _ hp => (r.f i).left_inv (src hp))
  rw [← (physical_same _).causal_rel,
      ← (h.in_chart (hs hc.left_mem) hx).2, ← (h.in_chart (hs hc.right_mem) hy).2]
  refine inv.map_causal' ?_ ?_ hc'
  · intro z hz
    obtain ⟨p, e⟩ := h.on_slab (hs hz.1) hz.2
    exact ⟨_, ho p, e.symm⟩
  · intro z hz
    rw [(h.in_chart (hs hz.1) hz.2).2]
    obtain ⟨p, e⟩ := h.on_slab (hs hz.1) hz.2
    exact ⟨p, e ▸ hz.1⟩

structure Forward (r : Rail M) (x y : M) : Prop where
  time : r.time x ≤ r.time y
  inner : low < r.radius x → low < r.radius y
  outer : r.radius y < high → r.radius x < high

lemma forward [Lor.PathTheory] (hc : G.Causal r.ground x y) : Forward r x y := by
  have aux {x y} (hc : G.Causal r.ground x y) (i)
      (hx : r.cut x ∈ side i) (hy : r.cut y ∈ side i) : Forward r x y := by
    have lift := (h.lift Subset.rfl hc hx hy).mono (V := slab r.T i) (fun _ hp => hp.1)
    have tube := (h.placed i).tube_ok
    have lo : 0 < low := by norm_num [low]
    have inner := Geometry.crossing lo tube.reg (tube.inflow lo.ne')
    have outer := Geometry.crossing (lo.trans tube.lt) tube.reg tube.outflow
    exact ⟨lift.temporal_le tube.temporal,
      fun hx => sub_pos.mp (inner.future_pos lift (sub_pos.mpr hx)),
      fun hy => sub_neg.mp (outer.past_neg lift (sub_neg.mpr hy))⟩
  have cr := h.crossing.mono h.sub
  rcases le_or_gt 0 (r.cut x) with hx | hx
  · exact aux hc true hx (cr.future_nonneg hc hx)
  rcases le_total (r.cut y) 0 with hy | hy
  · exact aux hc false hx.le hy
  obtain ⟨z, hz, a, b⟩ := cr.split hc hx.le hy
  have A := aux a false hx.le hz.le
  have B := aux b true hz.ge hy
  exact ⟨A.time.trans B.time, fun h => B.inner (A.inner h), fun h => A.outer (B.outer h)⟩

lemma compact_after (t : ℝ) : IsCompact {x ∈ r.ground | t ≤ r.time x} := by
  let B i := tube low high (Ici t ∩ span r.T i)
  have sub (i) : B i ⊆ slab r.T i := tube_mono inter_subset_right
  have e : {x ∈ r.ground | t ≤ r.time x} = ⋃ i, r.f i '' B i := by
    apply Subset.antisymm
    · rintro x ⟨hx, ht⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hx
      rw [h.time_f hp] at ht
      exact mem_iUnion.mpr ⟨i, p, ⟨⟨ht, hp.1⟩, hp.2⟩, rfl⟩
    · intro x hx
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hx
      exact ⟨r.ground_mem (sub i hp), by rw [h.time_f (sub i hp)]; exact hp.1.1⟩
  rw [e]
  apply isCompact_iUnion
  intro i
  refine (isCompact_tube ?_).image_of_continuousOn
    ((r.f i).continuousOn.mono ((sub i).trans (h.placed i).source))
  cases i
  · exact isCompact_Icc
  · exact isCompact_Icc.inter_left isClosed_Ici

lemma compact_future [Lor.PathTheory] [Lor.LimitAPI]
    (good : G.GoodOn U) (strong : G.StronglyCausal U)
    {K : Set M} (hk : IsCompact K) (hs : K ⊆ r.ground) :
    IsCompact (G.future r.ground K) := by
  obtain ⟨t, ht⟩ := hk.bddBelow_image (h.cont_time.mono hs)
  let C := {x ∈ r.ground | t ≤ r.time x}
  have sub : C ⊆ r.ground := fun _ hx => hx.1
  have sU := sub.trans h.sub
  have k : K ⊆ C := fun _ hx => ⟨hs hx, ht ⟨_, hx, rfl⟩⟩
  have e : G.future r.ground K = G.future C K := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, xy⟩
      exact ⟨x, hx, xy.restrict fun _ a _ => ⟨a.right_mem, (k hx).2.trans (h.forward a).time⟩⟩
    · rintro y ⟨x, hx, xy⟩
      exact ⟨x, hx, xy.mono sub⟩
  rw [e]
  have cmp := h.compact_after t
  exact (good.mono sU).isCompact_future_of_no_ray cmp.isClosed.isLocallyClosed hk k
    fun _ hp => ((strong.mono sU).not_ray cmp hp).elim

/-- From an interior point we can move to smaller radius at fixed clock. -/
lemma move_in (hy : y ∈ r.ground)
    (hr : r.radius y ∈ Ioo low high) {D : Set M} (hD : D ∈ 𝓝 y) :
    ∃ z ∈ r.ground, z ∈ D ∧ r.time z = r.time y ∧ r.radius z < r.radius y := by
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hy
  rw [h.radius_f hp] at hr
  rw [h.time_f hp, h.radius_f hp]
  let q (m : ℝ) := tx (p 0) (m • sp p)
  have e : q 1 = p := by simp [q, tx_sp]
  have t : Tendsto q (𝓝[<] 1) (𝓝 p) := by
    have cq : Continuous q := continuous_const.tx (continuous_id.smul continuous_const)
    simpa only [ContinuousWithinAt, e] using cq.continuousWithinAt (x := 1) (s := Iio 1)
  have hit := (r.f i).continuousAt ((h.placed i).source hp)
  obtain ⟨m, hm, ml, pos, lt⟩ : ∃ m, r.f i (q m) ∈ D ∧
      rad (sp (q m)) ∈ Icc low high ∧ 0 < m ∧ m < 1 :=
    (((hit.tendsto.comp t).eventually_mem hD).and
      ((((continuous_rad.comp continuous_sp).continuousAt.tendsto.comp t).eventually_mem
        (Icc_mem_nhds hr.1 hr.2)).and
        ((eventually_gt_nhds (zero_lt_one (α := ℝ))).filter_mono nhdsWithin_le_nhds |>.and
          self_mem_nhdsWithin))).exists
  have hq : q m ∈ slab r.T i := ⟨hp.1, ml⟩
  refine ⟨_, r.ground_mem hq, hm, h.time_f hq, ?_⟩
  rw [h.radius_f hq]
  unfold q
  rw [sp_tx, rad_smul, abs_of_pos pos]
  exact mul_lt_of_lt_one_left ((by norm_num [low] : 0 < low).trans hr.1) lt

/-- A winner on a clock slice. Minimize radius among points reachable
from the potential source. If one point can be reached strictly below
the high wall, the route to a minimizer lies in the interior; and
radial minimality then excludes chronological shortcuts. -/
lemma winner [Lor.PathTheory] [Lor.LimitAPI] (ho : IsOpen U)
    (good : G.GoodOn U) (strong : G.StronglyCausal U)
    {K : Set M} (hk : IsCompact K) (hs : K ⊆ r.ground) (lo : ∀ x ∈ K, low < r.radius x)
    (hy : y ∈ G.future r.ground K)
    (ht : r.time y < r.T) (hi : r.radius y < high) :
    ∃ z, z ∈ G.future (interior r.ground) K ∧
      z ∉ G.chronFuture (interior r.ground) K ∧ r.time z = r.time y := by
  let S := G.future r.ground K ∩ r.time ⁻¹' {r.time y}
  have ys : y ∈ S := ⟨hy, rfl⟩
  have sub : S ⊆ r.ground := inter_subset_left.trans Lor.future_subset
  have cmp := h.compact_future good strong hk hs
  have cmp' : IsCompact S := cmp.of_isClosed_subset
    ((h.cont_time.mono Lor.future_subset).preimage_isClosed_of_isClosed
      cmp.isClosed isClosed_singleton)
    inter_subset_left
  obtain ⟨z, hz, min⟩ := cmp'.exists_isMinOn ⟨y, ys⟩ (h.cont_radius.mono sub)
  obtain ⟨x, hx, xz⟩ := hz.1
  have e : r.time z = r.time y := hz.2
  have high_z := lt_of_le_of_lt (min ys) hi
  refine ⟨z, ⟨x, hx, xz.restrict ?_⟩, ?_, e⟩
  · intro w a b
    exact h.interior_of ho a.right_mem
      ((h.forward b).time.trans_lt (e.trans_lt ht))
      ⟨(h.forward a).inner (lo _ hx), (h.forward b).outer high_z⟩
  · intro hc
    have g := good.mono (interior_subset.trans h.sub)
    obtain ⟨w, -, hw, ew, rw⟩ := h.move_in (sub hz) ⟨(h.forward xz).inner (lo _ hx), high_z⟩
      ((g.isOpen_chronFuture isOpen_interior).mem_nhds hc)
    obtain ⟨a, ha, aw⟩ := g.chronFuture_subset_future hw
    exact rw.not_ge (min (show w ∈ S from ⟨⟨a, ha, aw.mono interior_subset⟩, ew.trans e⟩))

lemma survive [Lor.PathTheory] [TubeAPI] {t b : ℝ}
    (guard : Guard r.g r.T t b)
    (hx : x ∈ r.ground) (et : r.time x = t) (rx : r.radius x ≤ 0.183) :
    ∃ y, G.Causal r.ground x y ∧ r.time y = t + 3 * b ∧ r.radius y < high := by
  let cap (u : ℝ) := 0.183 + 0.0002 / b * (u - t)
  let alive (u : ℝ) := ∃ y, G.Causal r.ground x y ∧ r.time y = u ∧ r.radius y ≤ cap u
  have bp := guard.pos
  have ct : cap t = 0.183 := by simp [cap]
  have mono : Monotone cap := fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h t) (by positivity))
  have top : cap (t + 3 * b) < high := by
    have : 0.0002 / b * (3 * b) = 0.0006 := by field_simp; ring
    unfold cap; rw [add_sub_cancel_left, this]
    norm_num [high]
  have start : alive t := ⟨x, .refl hx, et, ct.symm ▸ rx⟩
  have step (i) (s u) (ts : t ≤ s) (su : s < u) (ut : u ≤ t + 3 * b)
      (sub : Icc s u ⊆ span r.T i) (a : alive s) : alive u := by
    obtain ⟨y, xy, ey, ry⟩ := a
    have hy := xy.right_mem
    have cap_u : cap s + 0.0002 / b * (u - s) = cap u := by unfold cap; ring
    have ok := (h.placed i).tube_ok.mono sub
    obtain ⟨z, rz, ht⟩ := (guard.slow i s u ts su ut sub).survive bp ok su
      (ct.ge.trans (mono ts)) (x := sp (r.loc y)) ⟨(h.radius_mem hy).1, ry⟩
      (cap_u.le.trans ((mono ut).trans top.le))
    rw [show tx s (sp (r.loc y)) = r.loc y by rw [← ey, time, tx_sp]] at ht
    have hs := side_of_span (sub (left_mem_Icc.mpr su.le))
    obtain ⟨-, e⟩ := h.on_slab hy ((h.sign_time hy i).mpr (ey.symm ▸ hs))
    have mz := tube_mono sub ht.right_mem
    obtain ⟨_, ho, -, iso⟩ := (h.placed i).margin
    refine ⟨r.f i (tx u z), xy.trans ?_, h.time_f mz, ?_⟩
    · have cau := ht.causal ok.good
      rw [← (physical_same _).causal_rel] at cau
      rw [e]
      exact iso.map_causal' ((tube_mono sub).trans ho)
        (fun _ hp => r.ground_mem (tube_mono sub hp)) cau
    · rw [h.radius_f mz, sp_tx]
      exact rz.trans cap_u.le
  suffices alive (t + 3 * b) from
    let ⟨y, c, e, r⟩ := this; ⟨y, c, e, r.trans_lt top⟩
  have st : t < t + 3 * b := by linarith
  have m := guard.end_lt.le
  rcases le_or_gt 0 t with hp | hn
  · exact step true _ _ le_rfl st le_rfl (Icc_subset_Icc hp m) start
  rcases le_or_gt (t + 3 * b) 0 with he | he
  · exact step false _ _ le_rfl st le_rfl (fun _ ha => ha.2.trans he) start
  exact step true 0 _ hn.le he le_rfl (Icc_subset_Icc le_rfl m)
    (step false _ _ le_rfl hn he.le (fun _ ha => ha.2) start)

end Rail.Ok

/-!
## No trapped source in a tube passing the Room test

Work on the narrow tube, not the retained development (the tube is allowed
to cross the cut determining that development). Take the highest-clock
source point and win a race to a later slice. The route is still winning
in the tube interior, with no chronological shortcut. Along the winning
route use the expansion interval within a single pane. This gives precisely
the local rising-cone test of `Index`.
-/

variable [Lor.PathTheory] [Lor.NormalAPI] [Lor.GeoAPI] [CurvatureAPI] [Lor.PushAPI]
  [ConnectAPI] [ParallelAPI] [VariationAPI] {M : Mfd 4} {G : Lor M} {U K : Set M}

/-- Obstruction inside one placement chart. The ray may go beyond
the retained development. Use `D` as open route region. -/
private lemma pane {D : Set M} {g : Met} {f : OpenPartialHomeomorph (V 4) M} {J : Set ℝ}
    (vac : G.RicciFlat 8 D) (trap : G.OuterTrapSet D K)
    (place : Placement G U g f J)
    {x y : V 4} (lt : x 0 < y 0)
    (space : Spacious g (x 0) (y 0))
    (path : (Lor.ofSlice g).Causal {p ∈ tube low high J | f p ∈ D} x y)
    (start : f x ∈ G.future D K)
    (win : f y ∉ G.chronFuture D K) :
    False := by
  have push := (vac.toRegular.of_le (by decide)).pushUp
  obtain ⟨O, ho, -, iso⟩ := place.margin
  let W := (O ∩ f ⁻¹' D) ∩ {p | Regular g p}
  have op : IsOpen W := by
    apply IsOpen.inter
    · exact iso.continuousOn.isOpen_inter_preimage iso.isOpen vac.isOpen
    · exact isOpen_iff_mem_nhds.mpr fun _ h => Regular.eventually h
  have sub : W ⊆ O := fun _ hp => hp.1.1
  have maps : MapsTo f W D := fun _ hp => hp.1.2
  have send {a b : V 4} (p : (Lor.ofSlice g).Causal W a b) :
      G.Causal D (f a) (f b) := by
    rw [← (physical_same _).causal_rel] at p
    exact iso.map_causal' sub maps p
  have nc : ¬ (Lor.ofSlice g).Chron W x y := by
    rw [← (physical_same _).chron]
    intro hc
    obtain ⟨a, ha, ax⟩ := start
    exact win ⟨a, ha, push.right ax (iso.map_chron' sub maps hc)⟩
  obtain ⟨p, c, m, rfl, rfl⟩ := path
  have intoW : MapsTo p (Icc 0 1) W := by
    intro a ha
    obtain ⟨h1, h2⟩ := m ha
    exact ⟨⟨ho h1, h2⟩, place.tube_ok.reg _ h1⟩
  have ne : p 0 ≠ p 1 := fun e => lt.ne (congrArg (· 0) e)
  obtain ⟨ξ, th, -⟩ := through_of_prompt op (fun _ hp => hp.2) zero_le_one c intoW nc ne
  have rise := space _ (th.mono (image_subset_iff.mpr fun _ ha => (m ha).1.2))
  refine index vac trap th.lives rise f ?_ ?_
  · intro u hu
    obtain ⟨a, ha, e⟩ := th.mem u (Icc_subset_uIcc (Ioo_subset_Icc_self hu))
    rw [← e]
    filter_upwards [op.mem_nhds (intoW ha),
      (place.cd _ (m ha).1).eventually (by decide)] with z hz cd
    exact ⟨(iso.cdAt (sub hz)).of_le (by decide), maps hz, iso.cone _ (sub hz), cd⟩
  · intro u hu
    obtain ⟨a, ha, e⟩ := th.mem u (Icc_subset_uIcc (Ioo_subset_Icc_self hu))
    rw [← e]
    have xa := send (c.causal_of_le intoW ha.1 (Icc_subset_Icc le_rfl ha.2))
    have ay := send (c.causal_of_le intoW ha.2 (Icc_subset_Icc ha.1 le_rfl))
    exact ⟨xa.mem_future start, fun b hb hc => win ⟨b, hb, push.left hc ay⟩⟩

variable [Lor.LimitAPI] [TubeAPI]

/-- No outer trap source contained in the guarded part of the tube. -/
public theorem Rail.Ok.no_source {r : Rail M} (h : r.Ok G U)
    (vac : G.RicciFlat 8 U)
    (strong : G.StronglyCausal U)
    (trap : G.OuterTrapSet U K)
    (inset : ∀ x ∈ K, ∃ i p, x = r.f i p ∧ p 0 ∈ side i ∧
      rad (sp p) ∈ Ioo low 0.183 ∧ ∃ b, Guard r.g r.T (p 0) b) :
    False := by
  have source {x} (hx : x ∈ K) : x ∈ interior r.ground ∧
      r.radius x ∈ Ioo low 0.183 ∧ ∃ b, Guard r.g r.T (r.time x) b := by
    obtain ⟨i, p, rfl, t, rp, b, g⟩ := inset x hx
    have ht : p 0 < r.T := by linarith [g.pos, g.end_lt]
    have hr : rad (sp p) ∈ Ioo low high := ⟨rp.1, rp.2.trans (by norm_num [high])⟩
    have hp : p ∈ slab r.T i :=
      ⟨(span_iff h.pos.le).mpr ⟨t, ht.le⟩, Ioo_subset_Icc_self hr⟩
    refine ⟨h.interior_of vac.isOpen (r.ground_mem hp) ?_ ?_, ?_⟩
    · rwa [h.time_f hp]
    · rwa [h.radius_f hp]
    · rw [h.time_f hp, h.radius_f hp]; exact ⟨rp, b, g⟩
  have inside : K ⊆ interior r.ground := fun _ hx => (source hx).1
  have sub := inside.trans interior_subset

  obtain ⟨x, hx, max⟩ := trap.compact.exists_isMaxOn trap.nonempty (h.cont_time.mono sub)
  obtain ⟨_, g⟩ := (source hx).2.2
  obtain ⟨y, xy, ey, ry⟩ := h.survive g (sub hx) rfl (source hx).2.1.2.le
  obtain ⟨z, ⟨w, hw, wz⟩, win, ez⟩ := h.winner vac.isOpen vac.toGoodOn strong trap.compact sub
    (fun _ hx => (source hx).2.1.1) ⟨x, hx, xy⟩ (ey.trans_lt g.end_lt) ry

  obtain ⟨i, s, t, hs, hst, ht, span, space⟩ := g.expansion
  have ws := (max hw).trans hs
  have tz := ht.le.trans (ez.trans ey).ge
  have ct := h.cont_time.mono interior_subset
  obtain ⟨a, rfl, wa, az⟩ := intermediate_causal wz ct ⟨ws, hst.le.trans tz⟩
  obtain ⟨b, rfl, ab, bz⟩ := intermediate_causal az ct ⟨hst.le, tz⟩
  have ha := interior_subset ab.left_mem
  have hb := interior_subset ab.right_mem
  have ia := (h.sign_time ha i).mpr (side_of_span (span (left_mem_Icc.mpr hst.le)))
  have ib := (h.sign_time hb i).mpr (side_of_span (span (right_mem_Icc.mpr hst.le)))
  have path := h.lift interior_subset ab ia ib

  have small := vac.mono isOpen_interior (interior_subset.trans h.sub)
  refine pane small { trap with subset := inside } (h.placed i) ?_ ?_ path ?_ ?_
  · exact hst
  · exact space
  · rw [← (h.on_slab ha ia).2]
    exact ⟨w, hw, wa⟩
  · rw [← (h.on_slab hb ib).2]
    rintro ⟨v, hv, vb⟩
    exact win ⟨v, hv, (small.toRegular.of_le (by decide)).pushUp.left vb bz⟩

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap
