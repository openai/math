module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc.ControlAtlasClimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.RadarGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Moving between packet and radar descriptions

For positioning the resonance windows in the interaction estimates.

* `Strip`: small lane or small vertex box belonging to an active packet.
  `Pool.exists_bag`: short packet list through the relevant times.
* `Navigate.window`: near such a strip, on power-small scales, we can
  use either a single radar box or a single leg of a lane (larger than
  the strip, but still buffered). `Navigate.sample` has similar
  coverage with slightly different widths.
* `Navigate.stability`: the key lane stability ingredient. Proof
  cuts off to a sub-aperture; then the marker has controlled jets by
  the label estimates.
* `BoxKit` and `Layout`: helpers for the fixed radar chart and echoing it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith Ultra.Grow

open Ultra Stab.Port Stab.Laser Stab.Laser.Ray Stab.Laser.Focus
open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

variable (s : Site) (b : Bool) (i : UnitID)

def Along (size age : ℝ) (x : X) : Prop :=
  ∃ p, s.way.On b i p x ∧ s.way.size i p < size ∧ i.age (x 0) < 2 * s.H i + age

def NodeRange (d : ℝ) (x : X) : Prop :=
  s.has i ∧ b = i.origin ∧ ∃ z, ‖z‖ < d ∧ x = s.way.chart i z

def Strip (x : X) : Prop :=
  Along s b i 5 0.1 x ∨ NodeRange s b i (Way.L/200) x

variable {s b i} {x : X} {d size age : ℝ}

lemma Along.has (h : Along s b i size age x) : s.has i :=
  h.choose_spec.1.has

lemma Strip.has (h : Strip s b i x) : s.has i :=
  h.elim Along.has (·.1)

lemma Along.enlarge (h : Along s b i size age x)
    {u v : ℝ} (hs : size ≤ u) (ha : age ≤ v) :
    Along s b i u v x := by
  obtain ⟨p,l,m,t⟩ := h
  exact ⟨p,l,m.trans_le hs,t.trans_le (by gcongr)⟩

lemma Along.aperture (h : Along s b i size age x)
    (hs : size ≤ 10 := by norm_num) (ha : age ≤ 2 := by norm_num) :
    Aperture s b x :=
  ⟨i, h.enlarge hs ha⟩

lemma NodeRange.enlarge {D : ℝ} (h : NodeRange s b i d x) (e : d ≤ D) :
    NodeRange s b i D x := by
  obtain ⟨h,b,z,v,k⟩ := h
  exact ⟨h,b,z,v.trans_le e,k⟩

lemma Active.strip (h : Active s b x) : ∃ i, Strip s b i x := by
  obtain ⟨i,p,u,v,e⟩ := h
  exact ⟨i,.inl ⟨p,u,v.trans (by norm_num),e.trans (lt_add_of_pos_right _ (by norm_num))⟩⟩

lemma ThinBox.range (h : ThinBox s b x) : ∃ i, NodeRange s b i (Way.L/200) x := by
  obtain ⟨i,z,h,b,v,k⟩ := h
  exact ⟨i,h,b,z,v,k⟩

lemma ThinBox.strip (h : ThinBox s b x) : ∃ i, Strip s b i x :=
  h.range.imp fun _ v => .inr v

variable (g : s.way.Good)

lemma chart_tile {z : X} (g : s.way.Good) (hi : s.has i) (hz : ‖z‖ ≤ 0.2) :
    s.way.chart i z ∈ s.way.tile i :=
  le_trans (g.chart_bound hi (hz.trans (by norm_num))) (by darith [hz])

lemma chart_left {z : X} (g : s.way.Good) (hi : s.has i) (hz : ‖z‖ ≤ 0.2) :
    s.way.loc i (s.way.chart i z) = z :=
  g.loc_chart hi (le_trans (norm_le_pi_norm z 0) (hz.trans (by norm_num)))

include g

lemma NodeRange.tile (h : NodeRange s b i d x) (hd : d ≤ 0.2) : x ∈ s.way.tile i := by
  obtain ⟨hi,_,_,hz,rfl⟩ := h
  exact chart_tile g hi (hz.le.trans hd)

lemma NodeRange.loc (h : NodeRange s b i d x) (hd : d ≤ 0.2) : ‖s.way.loc i x‖ < d := by
  obtain ⟨hi,_,_,hz,rfl⟩ := h
  rwa [chart_left g hi (hz.le.trans hd)]

lemma NodeRange.around (h : NodeRange s b i d x) (hd : d ≤ 0.2) :
    ∀ᶠ z in 𝓝 x, NodeRange s b i d z := by
  have t := lt_of_le_of_lt (g.tile_time h.1 (h.tile g hd)) (show (1:ℝ) < 1.2 by norm_num)
  have u := (g.loc_cd h.1 t.le).continuousAt.norm.eventually (gt_mem_nhds (h.loc g hd))
  have f : Continuous (fun z : X => |s.way.zoomTime i (z 0)|) := by
    unfold Way.zoomTime
    fun_prop
  have k : ∀ᶠ z in 𝓝 x, |s.way.zoomTime i (z 0)| < 1.2 := (f.tendsto x).eventually (gt_mem_nhds t)
  filter_upwards [k,u] with z t u
  exact ⟨h.1,h.2.1,s.way.loc i z,u,(g.chart_loc h.1 t.le).symm⟩

lemma Along.around (h : Along s b i size age x) :
    ∀ᶠ z in 𝓝 x, Along s b i size age z := by
  obtain ⟨p, hp,u,v⟩ := h
  rw [← g.label_eq hp] at u
  have d := (s.way.cd_size i).continuous.continuousAt.comp (g.label_cd hp.lanes).continuousAt
  have e : ContinuousAt (fun z : X => i.age (z 0)) x := by
    unfold UnitID.age
    exact (continuous_apply 0).continuousAt.sub continuousAt_const
  filter_upwards [g.near_on hp, d.eventually (gt_mem_nhds u), e.eventually (gt_mem_nhds v)]
    with z hp u v
  exact ⟨_,hp.1,u,v⟩

lemma Strip.around (h : Strip s b i x) :
    ∀ᶠ z in 𝓝 x, Strip s b i z :=
  h.elim (fun d => (d.around g).mono fun _ => Or.inl)
    (fun d => (d.around g (by norm_num [Way.L])).mono fun _ => Or.inr)

lemma Strip.field (h : Strip s b i x) : x ∈ Way.field := by
  rcases h with ⟨_,hp,_,_⟩ | d
  · exact g.on_field hp
  · exact g.tile_field d.1 (d.tile g (by norm_num [Way.L]))

lemma Strip.on_unique (h : Strip s b i x) {j p} (k : s.way.On b j p x) : i = j := by
  rcases h with ⟨_,hp,_,_⟩ | d
  · exact (g.unique hp k).1
  · exact g.tile_own d.1 d.2.1 (d.tile g (by norm_num [Way.L])) k

lemma Strip.tile_unique (h : Strip s b i x) {j} (hj : s.has j)
    (hb : b = j.origin) (ht : x ∈ s.way.tile j) : i = j := by
  rcases h with ⟨_,hp,_,_⟩ | d
  · exact (g.tile_own hj hb ht hp).symm
  · exact g.tile_unique d.1 hj (d.2.1.symm.trans hb) (d.tile g (by norm_num [Way.L])) ht

lemma Strip.unique (h : Strip s b i x) {j} (k : Strip s b j x) : i = j := by
  rcases k with ⟨_,hp,_,_⟩ | d
  · exact h.on_unique g hp
  · exact h.tile_unique g d.1 d.2.1 (d.tile g (by norm_num [Way.L]))

end

/-! ## Stability under small displacements -/

section
variable {d : Budget} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma convex_field : Convex ℝ Way.field := by
  intro x hx y hy a b ha hb h
  change rad _ < _
  rw [sp_add,sp_smul,sp_smul]
  refine lt_of_le_of_lt (rad_add_le ..) ?_
  rw [rad_smul,rad_smul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact convex_Iio _ hx hy ha hb h

lemma chord_bound {x y : Hy E} {f : Hy (E → F)}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → SmoothJetAt d 1 f z) :
    ‖f y - f x‖ ≲[d] ‖y - x‖ := by
  have k : AllJetAt d (1 * ‖x - y‖) (fun _ : ℝ => f x - f y) 0 :=
    .comp_sub_centered (f := fun _ => x) (g := fun _ => y)
      (.const .rfl) (.const (by simp only [sub_self]; vgrow []))
      (.const (by simp only [sub_self]; vgrow [])) fun z hz => (h z hz).jet
  simpa only [norm_sub_rev, one_mul] using k.val

lemma segment_small {x y z : Hy E} (hz : Ev (z ∈ segment ℝ x y)) (hs : ‖y-x‖ ≺[d] 1) :
    ‖z-x‖ ≺[d] 1 := by
  ugrow [hs, hz.mono norm_sub_le_of_mem_segment]

end

namespace Navigate

section
variable {s : Site} {b : Bool} {i : UnitID} {p : Label} {x : X} {u v : ℝ} {j : Bool}
  (g : s.way.Good)

private def taper (s : Site) (b : Bool) (i : UnitID) (u v : ℝ) (x : X) :=
  Real.smoothTransition ((v - s.way.size i (s.way.label b x)) / (v-u))

open scoped Classical in
private def marker (s : Site) (b : Bool) (i : UnitID) (u v : ℝ) (j : Bool) (x : X) :=
  if s.way.On b i (s.way.label b x) x ∧ incoming s b x = j then taper s b i u v x
  else 0

private lemma marker_on (hu : u < v) (h : marker s b i u v j x ≠ 0) :
    (∃ p, s.way.On b i p x ∧ s.way.size i p < v) ∧ incoming s b x = j := by
  unfold marker at h
  split at h
  next e =>
    refine ⟨⟨_,e.1,?_⟩,e.2⟩
    by_contra! k
    exact h (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr k) (sub_nonneg.mpr hu.le)))
  exact False.elim (h rfl)

include g

private lemma marker_one (hu : u < v) (h : s.way.On b i p x)
    (k : s.way.size i p ≤ u) :
    marker s b i u v (incoming s b x) x = 1 := by
  unfold marker taper
  have l : s.way.On b i (s.way.label b x) x := by rw [g.label_eq h]; exact h
  rw [ite_eq_left ⟨l,rfl⟩,g.label_eq h]
  exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀]; linarith; linarith)

private lemma laneside (h : s.way.On b i p x) :
    ∀ᶠ z in 𝓝 x, s.way.On b i (s.way.label b z) z ∧ incoming s b z = incoming s b x := by
  refine (g.near_on h).mono fun z l => ⟨l.1, ?_⟩
  unfold incoming
  classical
  refine if_congr ?_ rfl rfl
  rw [g.index_eq h,g.index_eq l.1,g.label_eq h]
  exact l.2

private lemma no_marker (hi : s.has i) (hx : x ∈ Way.field) (far : s.way.Far b i (x 0))
    (hu : u < v) (hv : v < 16)
    (h : ¬(s.way.On b i (s.way.label b x) x ∧ incoming s b x = j)) :
    marker s b i u v j =ᶠ[𝓝 x] 0 := by
  by_cases e : s.way.On b i (s.way.label b x) x
  · refine (laneside g e).mono fun z l => ite_eq_right ?_
    exact fun w => h ⟨e, l.2.symm.trans w.2⟩
  have away (p : Label) (hp : s.way.size i p ≤ v) (h : b = i.origin) :
      x ≠ s.way.center i p.1 := by
    intro eq
    have k := hp.trans_lt hv
    change p ∈ s.way.labels i at k
    rw [← g.vertex hi k] at eq
    have f := far h
    rw [eq, Way.place_time] at f
    exact (g.clock_zoom hi k).not_ge ((show 5 * Way.tw ≤ _ from by norm_num [Way.tw,Way.L]).trans f)
  refine (g.off hi hx hv (fun h p k => away p k h) ?_).mono fun z off => ?_
  · intro p _ on
    exact e (by rw [g.label_eq on]; exact on)
  · by_contra a
    obtain ⟨p,k,d⟩ := (marker_on hu a).1
    exact off p d.le k

end

variable {l : Loc} (g : l.Climate) {b : Bool} {i : Hy UnitID} {u v : ℝ}
  {x y : Hy X}
include g

local notation "s" => l.site
local notation "S" => l.site.way
local notation "β" => l.scale.sub

private lemma marker_jet (hi : Ev ((s).has i)) (hu : u < v) (hv : v < 16)
    (hx : Ev (x ∈ Way.field)) (far : Ev ((S).Far b i (x 0)))
    (t : Ev (i.age (x 0) ≤ 100 * (s).H i)) (j : Hy Bool) :
    SmoothJetAt β 1 (marker s b i u v j) x := by
  by_cases e : Ev ((S).On b i ((S).label b x) x ∧ incoming s b x = j)
  case neg =>
    refine JAt.zero.congr ?_
    filter_upwards [g.rig.good,hi,hx,far,ev_not.mpr e] with _ g hi hx f e
    exact no_marker g hi hx f hu hv e
  have d : SmoothJetAt β 1 ((S).label b) x := (g.rig.lane (e.mono And.left) far t).label
  have q := g.rig.fare hi
  have k := d.comp_left
    ((q.size ((Budget.level 1).of_bound (q.label (e.mono fun h => h.1.small)))).mono_budget l.level_le_sub)
  have r : SmoothJetAt β 1 (fun z => (v - (S).size i ((S).label b z)) / (v-u)) x := by
    simp only [div_eq_mul_inv]
    exact (((JAt.const (.const _)).sub k).mul (.const (.const _))).mono (by ugrow [])
  refine (sj_transition (r.sm.mono fun c => c.continuousAt) (fun _ => r)).congr ?_
  filter_upwards [g.rig.good,e] with _ g e
  exact (laneside g e.1).mono fun _ h => ite_eq_left ⟨h.1,h.2.trans e.2⟩

omit g in
lemma smaller {p : Hy ℝ} (h : p ≺[β] 1) {c : ℝ} (hc : 0 < c) : Ev (|p| < c) := by
  have k : p ≺[β] c := by ugrow [h,hc]
  simpa only [abs_of_pos hc] using k.strict.lt

omit g in
lemma age_change (d : ‖y-x‖ ≺[β] 1) (i : Hy UnitID) :
    i.age (y 0) - i.age (x 0) ≺[β] 1 := by
  simp only [UnitID.age, sub_sub_sub_cancel_right]
  change (y-x) 0 ≺[β] 1
  vgrow [d]

lemma zoomTime_change (d : ‖y-x‖ ≺[β] 1) (hi : Ev ((s).has i)) :
    (S).zoomTime i (y 0) - (S).zoomTime i (x 0) ≺[β] 1 := by
  simp only [Way.zoomTime, ← sub_div, sub_sub_sub_cancel_right]
  change (y-x) 0 / _ ≺[β] 1
  vgrow [d, ((g.rig.fare hi).span.2.mono l.level_le_sub)]

lemma stableFar (hi : Ev ((s).has i)) (d : ‖y-x‖ ≺[β] 1)
    (hx : Ev (b = i.origin → 0.002 * Way.L ≤ |(S).zoomTime i (x 0)|)) :
    Ev ((S).Far b i (y 0)) := by
  filter_upwards [hx, smaller (zoomTime_change g d hi)
    (by norm_num [Way.L] : 0 < 0.001 * Way.L)] with _ hx k e
  darith [hx e,k,(abs_le.mp (abs_abs_sub_abs_le_abs_sub
    ((S).zoomTime i (y 0)) ((S).zoomTime i (x 0)))).1]

lemma stability (hu : u < v) (hv : v < 16)
    (hx : Ev (∃ p, (S).On b i p x ∧ (S).size i p ≤ u))
    (f : Ev (b = i.origin → 0.002 * Way.L ≤ |(S).zoomTime i (x 0)|))
    (t : Ev (i.age (x 0) ≤ 90 * (s).H i))
    (d : ‖y-x‖ ≺[β] 1) (hy : Ev (y ∈ Way.field)) :
    Ev ((∃ p, (S).On b i p y ∧ (S).size i p < v) ∧ incoming s b y = incoming s b x) := by
  have hi := hx.mono fun h => h.choose_spec.1.has
  let m : Hy (X → ℝ) := marker s b i u v (incoming s b x)
  have k : m y - m x ≺[β] 1 := by
    have c : ‖m y - m x‖ ≲[β] ‖y-x‖ := by
      refine chord_bound fun z hz => marker_jet g hi hu hv ?_
        (stableFar g hi (segment_small hz d) f) ?_ _
      · filter_upwards [hx,hy,hz,g.rig.good] with _ hx hy hz g
        exact convex_field.segment_subset (g.on_field hx.choose_spec.1) hy hz
      · filter_upwards [t,(g.H_huge hi).one_lt,
          smaller (age_change (segment_small hz d) i) one_pos] with _ t a k
        rarith [t,a,(abs_lt.mp k).2]
    vgrow [c,d]
  filter_upwards [hx,smaller k one_pos,g.rig.good] with _ hx k g
  apply marker_on hu
  unfold m at k
  rw [marker_one g hu hx.choose_spec.1 hx.choose_spec.2] at k
  exact (by linarith [(abs_lt.mp k).1])

lemma zoom_change (hi : Ev ((s).has i)) (d : ‖y-x‖ ≺[β] 1) :
    ‖(S).zoom i y - (S).zoom i x‖ ≺[β] 1 := by
  simp only [Way.zoom, ← smul_sub, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right]
  have c := g.rig.fare hi
  have e : Ev (‖((S).basis i)⁻¹ *ᵥ (y-x)‖ ≤ 4 * ‖((S).basis i)⁻¹‖ * ‖y-x‖) :=
    .of_forall (fun [UIdx] => by simpa using norm_mulVec_le (((S).basis i)⁻¹) (y-x))
  simp only [norm_smul]
  ugrow [e, d, c.ζ.2.mono l.level_le_sub, c.basis_inv.mono l.level_le_sub]

private lemma loc_fare (hi : Ev ((s).has i)) (hx : Ev (‖(S).zoom i x‖ ≤ 0.4)) (d : ‖y-x‖ ≺[β] 1) :
    Ev (‖(S).zoom i y‖ ≤ 0.5) := by
  filter_upwards [smaller (zoom_change g hi d) (by norm_num : (0:ℝ) < 0.1),hx] with _ e hx
  darith [(abs_lt.mp e).2,hx,norm_sub_norm_le ((S).zoom i y) ((S).zoom i x)]

lemma loc_change (hi : Ev ((s).has i)) (hx : Ev (‖(S).zoom i x‖ ≤ 0.4)) (d : ‖y-x‖ ≺[β] 1) :
    ‖(S).loc i y - (S).loc i x‖ ≺[β] 1 := by
  have h : ‖(S).loc i y - (S).loc i x‖ ≲[β] ‖y-x‖ :=
    chord_bound fun z hz =>
      ((g.rig.fare hi).loc (loc_fare g hi hx (segment_small hz d))).mono_budget l.level_le_sub
  ugrow [h,d]

lemma range_stable (hx : Ev (NodeRange s b i u x)) (hu : u ≤ 0.2) (hv : u < v)
    (d : ‖y-x‖ ≺[β] 1) :
    Ev (NodeRange s b i v y) := by
  have hi := hx.mono (·.1)
  have h : Ev (‖(S).zoom i x‖ ≤ 0.4) := by
    filter_upwards [hx,g.rig.good] with _ hx g
    obtain ⟨h,_,z,hz,e⟩ := hx
    rw [e]
    exact (g.chart_bound h (hz.le.trans (hu.trans (by norm_num)))).trans (by darith [hz,hu])
  filter_upwards [hx,g.rig.good,loc_fare g hi h d,
    smaller (loc_change g hi h d) (sub_pos.mpr hv)] with _ hx g hy e
  have t := g.tile_time hx.1 (show y ∈ (S).tile i from hy.trans (by norm_num))
  refine ⟨hx.1,hx.2.1,(S).loc i y,?_,(g.chart_loc hx.1 (t.trans (by norm_num))).symm⟩
  rarith [hx.loc g hu,(abs_lt.mp e).2,norm_sub_norm_le ((S).loc i y) ((S).loc i x)]

end Navigate

/-! ## Window dichotomy -/

section
variable (s : Site) (b : Bool) (i : UnitID)

def Cove := NodeRange s b i (0.062 * Way.L)

structure Strait (size age : ℝ) (j : Bool) (x : X) : Prop where
  along : Along s b i size age x
  flag : incoming s b x = j
  clear : ¬NodeRange s b i (0.060 * Way.L) x

variable {s b i} {x : X} {size age : ℝ} {j : Bool}

lemma Strait.deep (g : s.way.Good) (h : Strait s b i size age j x) : ¬ThinBox s b x := by
  intro k
  obtain ⟨i',r⟩ := k.range
  have e := Strip.on_unique g (.inr r) h.along.choose_spec.1
  subst i'
  exact h.clear (r.enlarge (by norm_num [Way.L]))

private lemma Along.far (g : s.way.Good) (h : Along s b i size age x)
    (k : ¬NodeRange s b i (0.061 * Way.L) x) (he : b = i.origin) :
    0.002 * Way.L ≤ |s.way.zoomTime i (x 0)| := by
  by_contra! t
  obtain ⟨p,h,_,_⟩ := h
  subst b
  have u := g.short_bound h.has h.small (t.le.trans (by norm_num [Way.L]))
  rw [h.eq] at u
  exact k ⟨h.has,rfl,_,by darith [u,t,Way.L_pos],
    (g.chart_loc h.has (t.le.trans (by norm_num [Way.L]))).symm⟩

end

def Halo (l : Loc) (x : Hy X) (p : Hy (X → Prop)) : Prop :=
  ∀ y : Hy X, Ev (y ∈ Way.field) → ‖y-x‖ ≺[l.scale.sub] 1 → Ev (p y)

namespace Navigate

variable {l : Loc} (g : l.Climate) {b : Bool} {i : Hy UnitID} {x : Hy X}
include g

local notation "s" => l.site
local notation "β" => l.scale.sub

private lemma split {u v a c : ℝ} (hu : u < v) (hv : v < 16)
    (ha : a ≤ 1) (hc : a < c)
    (h : Ev (Along s b i u a x ∨ NodeRange s b i (Way.L/200) x)) :
    Halo l x (Cove s b i) ∨ Halo l x (Strait s b i v c (incoming s b x)) := by
  by_cases k : Ev (NodeRange s b i (0.061 * Way.L) x)
  · exact .inl fun _ _ d => range_stable g k (by norm_num [Way.L]) (by norm_num [Way.L]) d
  have w := ev_not.mpr k
  have u' : Ev (Along s b i u a x) := by
    filter_upwards [h,w] with _ h k
    exact h.resolve_right fun r => k (r.enlarge (by norm_num [Way.L]))
  right
  intro y hy d
  have t : Ev (i.age (x 0) ≤ 90 * (s).H i) := by
    filter_upwards [u',(g.H_huge (u'.mono Along.has)).one_lt] with _ h ht
    rarith [h.choose_spec.2.2,ha,ht]
  have f := ((g.rig.good.and u').and w).mono fun w => Along.far w.1.1 w.1.2 w.2
  have yn : Ev (¬NodeRange s b i (0.060 * Way.L) y) :=
    ev_not.mpr fun e => k (range_stable g e (by norm_num [Way.L]) (by norm_num [Way.L])
      (by simpa only [norm_sub_rev] using d))
  have r := stability g hu hv
    (u'.mono fun h => ⟨_, h.choose_spec.1, h.choose_spec.2.1.le⟩) f t d hy
  filter_upwards [u',r,yn, smaller (age_change d i) (sub_pos.mpr hc)] with _ h r n e
  obtain ⟨⟨p,k,u⟩,j⟩ := r
  exact ⟨⟨p,k,u,by rarith [h.choose_spec.2.2,(abs_lt.mp e).2]⟩, j, n⟩

lemma window (h : Ev (Strip s b i x)) :
    Halo l x (Cove s b i) ∨ Halo l x (Strait s b i 9 1 (incoming s b x)) :=
  split g (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

lemma sample (h : Ev (Along s b i 9 1 x)) :
    Halo l x (Cove s b i) ∨ Halo l x (Strait s b i 10 2 (incoming s b x)) :=
  split g (by norm_num) (by norm_num) (by norm_num) (by norm_num) (h.mono Or.inl)

end Navigate

/-! ## Capturing the interacting strips in a short list -/

namespace Pool

private def bag (s : Site) (K : ℤ) : Finset UnitID :=
  (s.roster ×ˢ Finset.Icc (-K) K).image fun p => {p.1 with slot := p.2}

private lemma bag_iff {s : Site} (g : s.Regular) (K : ℤ) (i : UnitID) :
    i ∈ bag s K ↔ s.has i ∧ |i.slot| ≤ K := by
  simp only [bag, Finset.mem_image, Finset.mem_product, Site.mem_roster, Finset.mem_Icc,
    Prod.exists, abs_le]
  constructor
  · rintro ⟨_,_,⟨h,v⟩,rfl⟩
    exact ⟨h.1,v⟩
  · rintro ⟨h,v⟩
    have t : 0 < (s.ticks : ℤ) := by have := g.ticks; omega
    exact ⟨{i with slot := 0},i.slot,⟨⟨h,le_rfl,t⟩,v⟩,rfl⟩

private lemma bag_card {s : Site} {K : ℤ} (h : 0 ≤ K) :
    ((bag s K).card : ℝ) ≤ s.roster.card * (K+1 - (-K : ℝ)) := by
  suffices ((bag s K).card : ℤ) ≤ s.roster.card * (K+1 - -K) by exact_mod_cast this
  rw [← Int.card_Icc_of_le (-K) K (by omega), ← Nat.cast_mul, ← Finset.card_product]
  exact Nat.cast_le.mpr Finset.card_image_le

variable {l : Loc} (g : l.Climate) {b : Bool} {i : Hy UnitID} {x : Hy X}
include g

local notation "s" => l.site
local notation "β" => l.scale.sub

lemma age (h : Ev (Strip s b i x)) : i.age (x 0) ≲[β] 1 := by
  have hi := h.mono Strip.has
  rcases ev_or.mp h with u | u
  · obtain ⟨p,hp⟩ := ev_exists.mp u
    refine (g.rig.ray_pass (hp.mono fun h => h.1.toPass) ?_).age
    filter_upwards [hp,(g.H_huge hi).one_lt] with _ hp k
    darith [hp.2.2,k]
  · have t : Ev (i.age (x 0) ∈ Ioo 0.11 (Real.log 2 - 0.11)) := by
      filter_upwards [u,g.rig.good] with _ u g
      exact g.tile_slot u.1 (u.tile g (by norm_num [Way.L]))
    ugrow [t.mono And.left, t.mono And.right]

lemma time (h : Ev (Strip s b i x)) (k : Cyl.shift i.slot ≲[β] 1) :
    x 0 ≲[β] 1 := by
  have d := age g h
  unfold UnitID.age at d
  ugrow [d,k]

private lemma slot (h : Ev (Strip s b i x))
    (k : Ev (|x 0| ≤ 2 * (s).period)) : ↑i.slot ≲[β] 1 := by
  have t : (s).period ≲[β] 1 :=
    (g.ticks.map fun n => Cyl.shift n).level_bound.mono l.level_le_sub
  have d := age g h
  unfold UnitID.age Cyl.shift at d
  ugrow [d,k,t,Real.log_pos (by norm_num : (1:ℝ) < 2)]

lemma exists_bag (b : Bool) :
    ∃ S : Hy (Finset UnitID), ↑S.card ≲[β] 1 ∧
      (∀ i : Hy UnitID, Ev (i ∈ S) → Ev ((s).has i) ∧ Cyl.shift i.slot ≲[β] 1) ∧
      Ev (∀ i x, Strip s b i x → |x 0| ≤ 2 * (s).period → i ∈ S) := by
  obtain ⟨c,u,p,r⟩ := (β).uniform
    (fun a : UnitID × X => Strip s b a.1 a.2 ∧ |a.2 0| ≤ 2 * (s).period)
    (fun a => a.1.slot) (fun _ => 1)
    (fun _ h => slot g (h.mono And.left) (h.mono And.right))
  let k : Hy ℤ := ⌈c⌉
  have n : Ev (0 ≤ k) := p.mono fun h => Int.ceil_nonneg h.le
  have m : Ev (0 ≤ (k : ℝ) ∧ (k : ℝ) < c+1) := n.mono fun h =>
    ⟨by exact_mod_cast h, Int.ceil_lt_add_one _⟩
  have small : ↑k ≲[β] 1 := by ugrow [m,((β).bound_one).mpr u]
  refine ⟨bag s k, ?_, ?_, ?_⟩
  · have v := (g.toFair.roster.map fun S => (S.card : ℝ)).level_bound.mono l.level_le_sub
    have e : Ev (0 ≤ ((bag s k).card : ℝ) ∧
        ((bag s k).card : ℝ) ≤ (s).roster.card * (k + 1 - (-k : ℝ))) :=
      n.mono fun h => ⟨by positivity,bag_card h⟩
    ugrow [small,v,e]
  · intro i hi
    have e : Ev ((s).has i ∧ |(i.slot : ℝ)| ≤ k) := by
      filter_upwards [g.regular,hi] with r g hi
      obtain ⟨h,v⟩ := (bag_iff g k i).mp hi
      exact ⟨h, by exact_mod_cast v⟩
    refine ⟨e.mono And.left, ?_⟩
    unfold Cyl.shift
    ugrow [e.mono And.right,small]
  · filter_upwards [r,g.regular] with r u g i x h v
    refine (bag_iff g k i).mpr ⟨h.has, ?_⟩
    have a : |(i.slot : ℝ)| ≤ k :=
      le_trans (show |(i.slot : ℝ)| ≤ c by simpa using u (i,x) ⟨h,v⟩) (Int.le_ceil _)
    exact_mod_cast a

end Pool

/-! ## Radar boxes
Ordinary geometry; a single event or an echo family.
-/

structure BoxKit (s : Site) (b : Bool) (i : UnitID) (r : Radar) : Prop where
  good : s.way.Good
  has : s.has i
  home : b = i.origin
  pair : r.Pair

namespace BoxKit

lemma radius_bound (z : X) : radius z ≤ 2 * ‖z‖ := by
  refine (rad_le _).trans (mul_le_mul ?_ (norm_sp_le z) (norm_nonneg _) (by norm_num))
  rw [Real.sqrt_le_iff]
  norm_num

lemma close_bound {f : X → X} (h : Radar.Close f) (z : X) : ‖f z‖ ≤ 1.002 * ‖z‖ := by
  darith [h.near z,norm_sub_norm_le (f z) z,radius_bound z]

variable {s : Site} {b : Bool} {i : UnitID} {r : Radar}
    (k : BoxKit s b i r) {y x : X}
include k

local notation "χ" => r.χ s.way i
local notation "κ" => r.κ s.way i

lemma back_small (h : ‖y‖ ≤ 0.15) : ‖r.back y‖ ≤ 0.2 := by
  darith [close_bound k.pair.back y,h]

lemma loc_back (h : ‖y‖ ≤ 0.15) : s.way.loc i (χ y) = r.back y :=
  chart_left k.good k.has (k.back_small h)

lemma tile (h : ‖y‖ ≤ 0.15) : χ y ∈ s.way.tile i :=
  chart_tile k.good k.has (k.back_small h)

lemma field (h : ‖y‖ ≤ 0.15) : χ y ∈ Way.field :=
  k.good.tile_field k.has (k.tile h)

lemma left (h : ‖y‖ ≤ 0.15) : κ (χ y) = y :=
  (congrArg _ (k.loc_back h)).trans (k.pair.right_inv y)

lemma through (h : |s.way.zoomTime i (x 0)| ≤ 1.2) : χ (κ x) = x :=
  (congrArg (s.way.chart i) (k.pair.left_inv (s.way.loc i x))).trans (k.good.chart_loc k.has h)

private lemma time (h : ‖y‖ ≤ 0.15) : |s.way.zoomTime i (χ y 0)| < 1.2 :=
  lt_of_le_of_lt (k.good.tile_time k.has (k.tile h)) (by norm_num)

lemma cd (h : ‖y‖ ≤ 0.15) : ContDiffAt ℝ ∞ χ y :=
  (k.good.chart_cd k.has ((norm_le_pi_norm (r.back y) 0).trans
    ((k.back_small h).trans (by norm_num)))).comp _ k.pair.back.cd.contDiffAt

lemma inv_cd (h : ‖y‖ ≤ 0.15) : ContDiffAt ℝ ∞ κ (χ y) :=
  k.pair.front.cd.comp_contDiffAt _ (k.good.loc_cd k.has (k.time h).le)

lemma right_germ (h : ‖y‖ ≤ 0.15) : χ ∘ κ =ᶠ[𝓝 (χ y)] id := by
  have c : Continuous (fun x : X => |s.way.zoomTime i (x 0)|) := by
    unfold Way.zoomTime; fun_prop
  have t : ∀ᶠ z in 𝓝 (χ y), |s.way.zoomTime i (z 0)| < 1.2 :=
    (c.tendsto _).eventually (gt_mem_nhds (k.time h))
  exact t.mono fun _ e => k.through e.le

lemma left_germ (h : ‖y‖ < 0.15) : κ ∘ χ =ᶠ[𝓝 y] id := by
  have u : ∀ᶠ z in 𝓝 y, ‖z‖ < 0.15 := (continuous_norm.tendsto y).eventually (gt_mem_nhds h)
  exact u.mono fun _ e => k.left e.le

lemma into {u : ℝ} (h : NodeRange s b i u x) (hu : u ≤ 0.2) :
    ‖κ x‖ < 1.002 * u ∧ χ (κ x) = x :=
  ⟨(close_bound k.pair.front _).trans_lt
      (mul_lt_mul_of_pos_left (h.loc k.good hu) (by norm_num)),
    k.through ((k.good.tile_time k.has (h.tile k.good hu)).trans (by norm_num))⟩

lemma cove (h : Cove s b i x) : ‖κ x‖ ≤ Way.L/16 ∧ χ (κ x) = x :=
  let d := k.into h (by norm_num [Way.L])
  ⟨d.1.le.trans (by norm_num [Way.L]),d.2⟩

lemma strip (h : ‖y‖ ≤ Way.L/500) : Strip s b i (χ y) :=
  Or.inr ⟨k.has,k.home,r.back y,
    by darith [Way.L_pos,h,close_bound k.pair.back y], rfl⟩

lemma thin_only (h : ‖y‖ ≤ 0.15) (t : ThinBox s b (χ y)) : ‖y‖ ≤ Way.L/100 := by
  obtain ⟨j,d⟩ := t.range
  have e := Strip.tile_unique k.good (.inr d) k.has k.home (k.tile h)
  subst j
  have a := (k.into d (by norm_num [Way.L])).1.le
  rw [k.left h] at a
  exact a.trans (by norm_num [Way.L])

lemma short_time {p : Label} (h : ‖y‖ ≤ Way.L/12) (on : s.way.On b i p (χ y))
    (hr : radius y ≤ Way.L/1000) :
    |y 0| ≤ Way.L/400 := by
  have r' := (k.pair.back.ratio y).2
  have d : χ y ∈ s.way.diamond i Way.maxT := by
    refine ⟨r.back y, ?_, rfl⟩
    change |r.back y 0| + 2 * radius (r.back y) < 16 * Way.L
    have t : |r.back y 0| ≤ 1.002 * ‖y‖ :=
      (norm_le_pi_norm _ _).trans (close_bound k.pair.back y)
    darith [t,r',hr,h,Way.L_pos]
  rw [k.home] at on
  have e := k.good.cone_width on d
  rw [k.loc_back (h.trans (by norm_num [Way.L]))] at e
  dsimp only at e
  let a := s.way.leg i.origin i p (χ y 0)
  change |r.back y 0 - a.sign * radius (r.back y)| ≤
      0.00005 * Way.L + 0.001 * radius (r.back y) at e
  have w : |r.back y 0 - y 0| ≤ 0.001 * radius y :=
    (norm_le_pi_norm (r.back y - y) 0).trans (k.pair.back.near y)
  have f : |a.sign * radius (r.back y)| ≤ radius (r.back y) := by
    rw [abs_mul,a.abs_sign,one_mul,abs_of_nonneg (radius_nonneg _)]
  rw [abs_le] at w e f ⊢
  constructor <;> darith [Way.L_pos,r',hr,w,e,f]

end BoxKit

/-! ## Echo -/

def next (s : Site) (n : ℤ) (i : UnitID) := i.shift (n * s.ticks)

def slide (s : Site) (n : ℤ) (x : X) := x + tx (n * s.period) 0

structure Layout (s : Site) (b : Bool) (d : UnitID → Radar) : Prop where
  regular : s.Regular
  good : s.way.Good
  pair (i : UnitID) : s.has i → b = i.origin → (d i).Pair
  step (i : UnitID) : s.has i → b = i.origin → d (i.shift s.ticks) = d i

lemma layout {l : Loc} (g : l.Climate) {b : Bool} {P : Hy Pattern} {d : Hy (UnitID → Radar)}
    (a : Radar.All l b P d) :
    Ev (Layout l.site b d) := by
  have e : Ev (∀ i, l.site.has i → b = i.origin → (d i).Pair) :=
    ev_forall.mpr fun i => ev_imp.mpr fun h => ev_imp.mpr fun k =>
      (a.clear i (h.and k)).globe.tuning.pair
  filter_upwards [g.regular,g.rig.good,e,a.echo] with _ r g e a
  exact ⟨r,g,e,a⟩

namespace Layout

variable {s : Site} {b : Bool} {d : UnitID → Radar} (g : Layout s b d)
  {i : UnitID}
include g

lemma kit (h : s.has i) (k : b = i.origin) : BoxKit s b i (d i) :=
  ⟨g.good, h, k, g.pair i h k⟩

lemma next_inj (i : UnitID) : Function.Injective (fun n => next s n i) := by
  intro n m e
  have e' : i.slot + n * s.ticks = i.slot + m * s.ticks :=
    congrArg (fun i : UnitID => i.slot) e
  have t : (s.ticks : ℤ) ≠ 0 := by have := g.regular.ticks; omega
  exact mul_right_cancel₀ t (add_left_cancel e')

lemma echo (h : s.has i) (k : b = i.origin) (n : ℤ) :
    d (next s n i) = d i := by
  have p : Function.Periodic (fun t => d (i.shift t)) s.ticks := by
    intro t
    dsimp only
    rw [UnitID.shift_add]
    exact g.step (i.shift t) h k
  simpa [next] using p.int_mul n 0

lemma slide_chart (h : s.has i) (k : b = i.origin) (n : ℤ) (y : X) :
    slide s n ((d i).χ s.way i y) =
      (d (next s n i)).χ s.way (next s n i) y := by
  rw [g.echo h k n]
  have e : Cyl.shift (n * s.ticks) = n * s.period := by
    simp [Site.period,Cyl.shift,mul_assoc]
  unfold slide
  rw [← e]
  exact ((g.good.repeat_echo n).chart h ((d i).back y)).symm

end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
