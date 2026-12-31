module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalHearth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitSouth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitChart
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitStack
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso

/-!
# Early manifold
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Physical
open SmoothBranching

open Set Filter SmoothBranching.Glue SmoothBranching.World SmoothBranching.World.Panel Pulse.Old
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Carrying a seat through a gauge change and an attachment
-/

section

variable {X Y : Tab} {K : Set X.N} {e : OpenPartialHomeomorph X.N Y.N}

/-- Convenient package for a reset followed by a patch. -/
def Pass (X Y : Tab) (K : Set X.N) (e : OpenPartialHomeomorph X.N Y.N) : Prop :=
  ∃ r : Reset X, r.Good K ∧ r.tab.Patch Y 40 K e

namespace Pass
variable (h : Pass X Y K e)
include h

lemma source : K ⊆ e.source :=
  let ⟨_, _, p⟩ := h; p.source

lemma closed {S : Set X.N} (hs : IsClosed S) (sub : S ⊆ K) : IsClosed (e '' S) :=
  let ⟨_, _, p⟩ := h; p.closed_of sub (inter_subset_left.trans hs.closure_subset)

lemma refit {x : X.N} (hx : x ∈ e.source) : Refit (X.h.cone x) (X.Ω x)
    ((Y.h.cone (e x)).pull (jac X.N Y.N e x)) (Y.Ω (e x)) := by
  obtain ⟨_, hr, p⟩ := h
  erw [p.iso.cone x hx, p.omega x hx]
  exact hr.refit x

variable {p : OpenPartialHomeomorph (V 4) X.N}

lemma chart (c : IsChart X.N 41 p.symm) : IsChart Y.N 41 (p.trans e).symm :=
  let ⟨_, _, pe⟩ := h
  ⟨c.cdOn.comp (pe.symm.iso.cd.mono inter_subset_left) (fun _ hy => hy.2),
   pe.iso.cd.comp (c.symm_cdOn.mono inter_subset_left) (fun _ hx => hx.2)⟩

lemma in_chart (c : IsChart X.N 41 p.symm) {z} (hz : z ∈ (p.trans e).source) :
    Refit ((X.h.inChart p.symm).cone z) (X.Ω (p z))
      ((Y.h.inChart (p.trans e).symm).cone z) (Y.Ω (e (p z))) := by
  have de : CdAt X.N Y.N 1 e (p z) :=
    let ⟨_, _, pe⟩ := h; pe.iso.cdAt_one hz.2
  change Refit _ _ ((Y.h.cone (e (p z))).pull (jac (flat 4) Y.N (e ∘ p) z)) _
  erw [jac_comp _ de ((c.of_le (by decide)).symm_cdAt hz.1), Cone.pull_mul]
  exact (h.refit hz.2).pull _

lemma iso {g : Lor (flat 4)} {S U : Set (V 4)}
    (i : g.IsoEmb X.g 40 S univ p) (pos : ∀ z ∈ S, 0 < X.Ω (p z))
    (o : IsOpen U) (sub : U ⊆ S) (maps : MapsTo p U e.source) :
    g.IsoEmb Y.g 40 U univ (p.trans e) := by
  obtain ⟨r, hr, pe⟩ := h
  have i' : g.IsoEmb r.tab.g 40 S univ p :=
    ⟨⟨i.isOpen, i.mapsTo, i.cd, fun z hz => by
        rw [hr.phys (pos z hz)]
        exact i.cone z hz, i.det⟩, i.injOn⟩
  exact (pe.phys.maps (mapsTo_univ ..)).comp (i'.mono o sub maps)
end Pass

namespace Seat
variable (s : Seat X) (a : Hearth)

def carry (Y : Tab) (e : OpenPartialHomeomorph X.N Y.N) : Seat Y :=
  ⟨s.past.trans e, s.panel.trans e, s.future.trans e⟩

lemma dawn_c : (s.carry Y e).dawn a = e '' s.dawn a := image_comp e s.past a.b.past.K
lemma chamber_c : (s.carry Y e).chamber a = e '' s.chamber a := image_comp e s.panel a.room
lemma upstairs_c : (s.carry Y e).upstairs a = e '' s.upstairs a := image_comp e s.future a.b.late.K

lemma K_c : (s.carry Y e).K a = e '' s.K a := by
  rw [Seat.K, dawn_c, chamber_c, upstairs_c, ← image_union, ← image_union]
  rfl

lemma mark_c : (s.carry Y e).mark a = e ∘ s.mark a := by
  funext x
  rw [mark, Function.comp_apply, mark]
  split <;> rfl

namespace OK
variable {s a} (hs : s.OK a) (ha : a.Valid)
include hs ha

lemma nonneg_past {z} (hz : z ∈ a.b.past.K) : 0 ≤ X.Ω (s.past z) := by
  have ht := ha.past_time hz
  have h := hs.side_past z (hs.source_past hz)
  rcases (show rad (sp z) ≤ z 0 from ha.past_cone hz).eq_or_lt with he | hl
  · exact (h.2 ⟨he, ht⟩).ge
  · exact (h.1 ⟨hl, ht⟩).le

lemma nonneg : ∀ x ∈ s.K a, 0 ≤ X.Ω x := by
  rintro _ ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
  · exact hs.nonneg_past ha hz
  · exact (hs.positive_panel z (hs.source_panel hz)).le
  · exact (hs.positive_future z (hs.source_future hz)).le

lemma carried (h : Pass X Y (s.K a) e) : (s.carry Y e).OK a := by
  have d : s.dawn a ⊆ s.K a := fun _ hd => Or.inl (Or.inl hd)
  have c : s.chamber a ⊆ s.K a := fun _ hc => Or.inl (Or.inr hc)
  have u : s.upstairs a ⊆ s.K a := subset_union_right
  have sp : a.b.past.K ⊆ (s.carry Y e).past.source := fun _ hz =>
    ⟨hs.source_past hz, h.source (d (mem_image_of_mem _ hz))⟩
  exact {
    source_past := sp
    source_panel := fun _ hz => ⟨hs.source_panel hz, h.source (c (mem_image_of_mem _ hz))⟩
    source_future := fun _ hz => ⟨hs.source_future hz, h.source (u (mem_image_of_mem _ hz))⟩
    closed_chamber := by rw [chamber_c]; exact h.closed hs.closed_chamber c
    chart_past := h.chart hs.chart_past
    chart_panel := h.chart hs.chart_panel
    chart_future := h.chart hs.chart_future
    side_past z hz :=
      ⟨fun hi => (h.refit hz.2).pos.mpr ((hs.side_past z hz.1).1 hi),
       fun hs' => (h.refit hz.2).zero.mpr ((hs.side_past z hz.1).2 hs')⟩
    local_side z hz hn := by
      filter_upwards [(s.carry Y e).past.open_source.mem_nhds (sp hz), hs.local_side z hz hn]
        with y hy he
      exact (h.refit hy.2).nonneg.trans he
    cone_past z hz := by
      obtain ⟨r, hr, -, eq⟩ := (h.in_chart hs.chart_past (sp hz)).good (hs.nonneg_past ha hz)
      obtain ⟨t, ht, eg⟩ := hs.cone_past z hz
      rw [eg, Cone.scale_scale] at eq
      exact ⟨_, mul_pos (sq_pos_of_pos hr) ht, eq⟩
    positive_panel z hz := (h.refit hz.2).pos.mpr (hs.positive_panel z hz.1)
    positive_future z hz := (h.refit hz.2).pos.mpr (hs.positive_future z hz.1)
    iso_panel := h.iso hs.iso_panel hs.positive_panel
      (s.panel.trans e).open_source inter_subset_left (fun _ hz => hz.2)
    iso_future := h.iso hs.iso_future hs.positive_future
      (s.future.trans e).open_source inter_subset_left (fun _ hz => hz.2)
    iso_past := h.iso hs.iso_past (fun z hz => (hs.side_past z hz.1).1 hz.2)
      ((s.past.trans e).open_source.inter Disk.open_inside)
      (fun _ hz => ⟨hz.1.1, hz.2⟩) (fun _ hz => hz.1.2)
    seam_launch x hx := (hs.seam_launch x hx).fun_comp e
    seam_fold x hx := by rw [mark_c]; exact (hs.seam_fold x hx).fun_comp e
    inter_launch := by
      rw [dawn_c, chamber_c, ← e.injOn.image_inter (d.trans h.source) (c.trans h.source),
        hs.inter_launch, ← image_comp]
      rfl
    inter_fold := by
      rw [mark_c, dawn_c, chamber_c, upstairs_c, ← image_union,
        ← e.injOn.image_inter ((union_subset d c).trans h.source) (u.trans h.source),
        hs.inter_fold, ← image_comp]
  }

lemma fixed_joint (h : Pass X Y (s.K a) e) :
    (s.carry Y e).Joint a (s.future.symm ∘ s.panel) := by
  intro x hx hd
  filter_upwards [(s.carry Y e).panel.open_source.mem_nhds
    ((hs.carried ha h).source_panel (ha.mark_room hx hd))] with z hz
  exact congrArg s.future.symm (e.left_inv hz.2)

end OK
end Seat

end

/-!
## Reduction to a matching AP cut chart
-/

namespace Hearth

variable {X : Tab}

structure Partner (a : Hearth) (s : Seat X)
    (Y : Tab) (pp : OpenPartialHomeomorph (V 4) Y.N)
    (p : OpenPartialHomeomorph (V 4) X.N) : Prop where
  compact : IsCompact a.b.cut
  ne : a.b.cut.Nonempty
  source : a.b.cut ⊆ p.source
  chart : IsChart X.N 41 p.symm
  maps : MapsTo p a.b.cut (s.K a)
  before : ∀ z ∈ a.b.cut, ∀ᶠ y in 𝓝 z, p y ∈ s.K a → a.b.v ≤ y 0 → y ∈ a.b.cut
  lo : ∀ z ∈ a.b.lo, s.past ∘ a.b.past.χ =ᶠ[𝓝 z] p
  hi : ∀ z ∈ a.b.hi, s.future ∘ a.b.late.χ =ᶠ[𝓝 z] p
  refit : ∀ z ∈ a.b.cut, ∀ᶠ y in 𝓝 z,
    Refit (window X p y) (X.Ω (p y)) (window Y pp y) (Y.Ω (pp y))

def CanMeet : Prop :=
  ∀ {a : Hearth} {X} {s : Seat X}, a.Valid → X.Ok 0 40 univ → s.OK a → Warm X (s.K a) →
    ∀ {Y K pp}, a.Receiver Y K pp → ∃ p, Partner a s Y pp p

variable {a : Hearth} {Y : Tab} {K : Set Y.N} {pp : OpenPartialHomeomorph (V 4) Y.N}

lemma Receiver.warm (h : a.Receiver Y K pp) : Warm Y K :=
  let ⟨_, _, reg, sub, _⟩ := h.margin
  fun _ hx => ⟨_, sub hx, reg⟩

lemma Receiver.cozy (h : a.Receiver Y K pp) {z} (hz : z ∈ a.b.cut) :
    Cozy Y (pp z) :=
  let ⟨_, ok, _, sub, _⟩ := h.margin
  Cozy.of_warm ok sub h.warm (h.maps hz)

lemma of_canMeet [SpliceAPI] [Lor.PathTheory] [Lor.PushAPI] [SurfaceAPI]
    [SecondAPI] [CurvatureAPI] (can : CanMeet) : API := by
  constructor
  intro a ha
  obtain ⟨X, s, ok, hs, w⟩ := old_stack ha
  suffices he : ∃ j, a.Works j by
    rw [joint, dite_eq_left he]; exact fun {_ _ _} h => he.choose_spec h
  refine ⟨s.future.symm ∘ s.panel, ?_⟩
  intro Y K pp hy
  obtain ⟨p, h⟩ := can ha ok hs w hy
  obtain ⟨r, hr, match_germ⟩ := Reset.patch ok.reg
    (fun x => Cozy.of_warm ok (subset_univ _) w (x := x))
    (hs.nonneg ha) h.chart h.compact h.source h.maps
    (D := window Y pp) (v := Y.Ω ∘ pp) (fun z hz => by
      filter_upwards [(hy.cozy hz).in_chart hy.chart (hy.source hz), h.refit _ hz] with y c f
      exact ⟨c.1, c.2, f⟩)
  obtain ⟨U, oy, -, sub, cl⟩ := hy.margin
  obtain ⟨Z, f, g, fx, gy, oz, reg, germ, hit⟩ := warm_stick
    (hr.margin ok (hs.closed_K ha)) ⟨U, oy, sub, cl⟩ hr.warm hy.warm h.chart hy.chart
    h.compact h.ne h.source hy.source h.maps hy.maps
    (fun z hz => (match_germ z hz).mono fun _ e => ⟨e.1.symm, e.2.symm⟩)
    (fun z hz => by
      filter_upwards [h.before z hz, hy.after_cut z hz] with y hp hq hk hl using hp hk (hq hl))
  have pass : Pass X Z (s.K a) f := ⟨r, hr, fx⟩
  exact ⟨Z, g, s.carry Z f, oz, reg, gy, hs.carried ha pass,
    ⟨by rw [Seat.K_c]; exact hit,
     fun z hz => ((h.lo z hz).fun_comp f).trans (germ z hz.1),
     fun z hz => ((h.hi z hz).fun_comp f).trans (germ z hz.1)⟩,
    hs.fixed_joint ha pass⟩

end Hearth

/-!
## Matching at the AP cut, in each slab
-/

namespace Hearth

variable {a : Hearth} {X : Tab} {s : Seat X}
variable {Y : Tab} {K : Set Y.N} {pp : OpenPartialHomeomorph (V 4) Y.N}
variable {p : V 4 → X.N} {z : V 4}

structure Partners (a : Hearth) (s : Seat X)
    (Y : Tab) (K : Set Y.N) (pp : OpenPartialHomeomorph (V 4) Y.N) : Prop where
  ha : a.Valid
  ok : X.Ok 0 40 univ
  hs : s.OK a
  warm : Warm X (s.K a)
  hy : a.Receiver Y K pp

namespace Partners

variable (h : Partners a s Y K pp)

/-- Match of a chart germ at the cut. -/
structure Fit (_h : Partners a s Y K pp) (p : V 4 → X.N) (z : V 4) : Prop where
  mem : p z ∈ s.K a
  here : Here X.N 41 p z
  refit : ∀ᶠ y in 𝓝 z, Refit (window X p y) (X.Ω (p y)) (window Y pp y) (Y.Ω (pp y))

lemma Fit.congr {h : Partners a s Y K pp} (f : h.Fit p z) {q : V 4 → X.N} (e : q =ᶠ[𝓝 z] p) :
    h.Fit q z := by
  refine ⟨by rw [e.eq_of_nhds]; exact f.mem, f.here.congr e, ?_⟩
  filter_upwards [f.refit, e.eventually_nhds] with y hy eq
  rw [window_congr eq, eq.self_of_nhds]
  exact hy

lemma closure_pos (hz : W z = 0) : z ∈ closure {y | 0 < W y} := by
  have hl : W z < 2 := by rw [hz]; norm_num
  have t := (ap_hasDerivAt (z 0) hl (rad_N hl)).continuousAt.continuousWithinAt (s := Ioi (W z))
  rw [ContinuousWithinAt, ap_WN] at t
  apply mem_closure_of_tendsto t
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [gt_mem_nhds hl] with _ h h'
  exact (W_ap _ h (rad_N hl)).symm ▸ (hz.symm.trans_lt h')

lemma here_χ {b : Part} {v : ℝ} {A : Set (V 4)} (ok : b.Ok 42 v A) (hz : z ∈ A) :
    Here (flat 4) 41 b.χ z :=
  ⟨cdAt_flat_iff.mpr ((ok.chart hz).1.of_le (by decide)), (ok.chart hz).2⟩

include h

lemma pos : 0 < a.R := div_pos h.ha.mass h.ha.eps

lemma plus (hz : z ∈ a.b.hi) : ∀ᶠ y in 𝓝 z, 0 < W y :=
  continuous_W.continuousAt.eventually (lt_mem_nhds
    ((h.ha.shape.cut.bounds (rad_N hz.1.2.1)).1.trans_le hz.2))

lemma fit (hz : z ∈ a.b.cut) (mem : p z ∈ s.K a) (here : Here X.N 41 p z)
    {τ : V 4} (t : ∀ v, (window X p z).time v → 0 ≤ τ ⬝ᵥ v) (inc : 0 < τ ⬝ᵥ inward z)
    (met : ∀ᶠ y in 𝓝 z,
      (W y < 0 → X.Ω (p y) < 0) ∧ (W y = 0 → X.Ω (p y) = 0) ∧
      (0 < W y → 0 < X.Ω (p y) ∧ (view X p y).g = ((W y / a.R) ^ 2)⁻¹ • a.f.a y)) :
    h.Fit p z := by
  have hc := (Cozy.of_warm h.ok (subset_univ _) h.warm mem).window_reg here h.ok.reg
  have hd := ((h.hy.cozy hz).in_chart h.hy.chart (h.hy.source hz)).mono fun _ => And.left
  refine ⟨mem, here, Mix.agree (u := fun y => X.Ω (p y)) (v := fun y => Y.Ω (pp y))
    (I := {y | 0 < W y}) hc hd (h.hs.nonneg h.ha _ mem) ?_ ?_
    (orient hc.self_of_nhds.good hd.self_of_nhds.good t inc (h.hy.inward z hz))⟩
  · filter_upwards [met, h.hy.omega z hz] with y m eq
    rw [eq]
    rcases lt_trichotomy (W y) 0 with n | n | n
    · exact .inl ⟨m.1 n, div_neg_of_neg_of_pos n h.pos⟩
    · exact .inr (.inl ⟨m.2.1 n, by rw [n, zero_div], closure_pos n⟩)
    · exact .inr (.inr n)
  · filter_upwards [met, h.hy.omega z hz, h.hy.metric z hz] with y m eq g (n : 0 < W y)
    obtain ⟨hp, e⟩ := m.2.2 n
    rw [eq]
    apply fit_mat hp (div_pos n h.pos)
    rw [← view_eq hp, e, ← g n.le]
    rfl

lemma here_past (hz : z ∈ s.past.source) : Here X.N 41 s.past z :=
  .chart h.hs.chart_past (by decide) hz

lemma here_future (hz : z ∈ s.future.source) : Here X.N 41 s.future z :=
  .chart h.hs.chart_future (by decide) hz

lemma lo (hz : z ∈ a.b.lo) : h.Fit (s.past ∘ a.b.past.χ) z := by
  have b := h.ha.shape.past
  obtain ⟨mem, e⟩ := b.cut.mapsTo hz
  have src := h.hs.source_past mem
  have nz : a.b.past.χ z ≠ 0 := fun he => b.vertex.2.ne (he ▸ e)
  have c := here_χ b.toOk hz
  refine h.fit hz.1 (Or.inl (.inl (mem_image_of_mem _ mem)))
    ((h.here_past src).comp (by decide) c) (τ := jacmat a.b.past.χ z 0) ?_ ?_ ?_
  · obtain ⟨r, -, er⟩ := h.hs.cone_past _ mem
    rw [window_comp (h.here_past src) c, show window X s.past _ = _ from er]
    exact fun _ hv => hv.2.le
  · change 0 < (jacmat a.b.past.χ z *ᵥ inward z) 0
    rw [jacmat_mulVec]
    exact h.ha.matchAP.early_time hz
  have t := c.cd.continuousAt
  filter_upwards [c.eventually reg_flat, t.eventually (s.past.open_source.eventually_mem src),
    ((continuous_apply 0).continuousAt.comp t).eventually (gt_mem_nhds (h.ha.past_time mem)),
    t.eventually (h.hs.local_side _ mem nz),
    b.scri_cut hz, h.ha.matchAP.early hz] with y c s' ht side scri m
  have pn := h.hs.side_past _ s'
  refine ⟨fun hw => lt_of_not_ge ((side.trans scri.1).not.mpr hw.not_ge),
    fun hw => pn.2 (scri.2.mpr hw), fun hw => ?_⟩
  have hi : a.b.past.χ y ∈ NP.inside :=
    ⟨lt_of_le_of_ne (scri.1.mpr hw.le) (fun he => hw.ne' (scri.2.mp ⟨he, ht⟩)), ht⟩
  refine ⟨pn.1 hi, ?_⟩
  rw [view_comp (h.here_past s') c,
    show view X s.past _ = _ from h.hs.iso_past.cone _ ⟨s', hi⟩, (m.2.2 hw.le).2]
  change pull ((a.oldΩ _)⁻¹ ^ 2 • _) _ = _
  rw [smul_pull, smul_smul, oldΩ, R, ← (m.2.2 hw.le).1]
  congr 1
  have := h.ha.mass
  have := h.ha.eps
  have := m.2.1
  have := pos_of_mul_pos_right ((m.2.2 hw.le).1.symm ▸ hw) m.2.1.le
  field_simp

lemma hi (hz : z ∈ a.b.hi) : h.Fit (s.future ∘ a.b.late.χ) z := by
  have b := h.ha.shape.late
  have mem := (b.cut.mapsTo hz).1
  have src := h.hs.source_future mem
  have c := here_χ b.toOk hz
  refine h.fit hz.1 (Or.inr (mem_image_of_mem _ mem))
    ((h.here_future src).comp (by decide) c) (τ := jacmat a.b.late.χ z 0) ?_ ?_ ?_
  · rw [window_comp (h.here_future src) c]
    intro v hv
    have t : (clear (window X s.future (a.b.late.χ z))
        (X.Ω (s.future (a.b.late.χ z)))).time (jacmat a.b.late.χ z *ᵥ v) := hv
    rw [← view_eq (h.hs.positive_future _ src),
      show view X s.future _ = _ from h.hs.iso_future.cone _ src] at t
    exact t.2.le
  · change 0 < (jacmat a.b.late.χ z *ᵥ inward z) 0
    rw [jacmat_mulVec]
    exact h.ha.matchAP.later_time hz
  filter_upwards [c.eventually reg_flat, h.plus hz, h.ha.matchAP.later hz,
    c.cd.continuousAt.eventually (s.future.open_source.eventually_mem src)] with y c hw m s'
  refine ⟨fun n => (hw.not_gt n).elim, fun n => (hw.ne' n).elim,
    fun _ => ⟨h.hs.positive_future _ s', ?_⟩⟩
  rw [view_comp (h.here_future s') c,
    show view X s.future _ = _ from h.hs.iso_future.cone _ s', m]
  change pull (a.M ^ 2 • _) _ = _
  rw [smul_pull, smul_smul, R]; congr 1
  have := h.ha.eps; field_simp

end Partners
end Hearth

/-!
## No monodromy at the fold/AP intersection
-/

namespace Hearth

variable {a : Hearth} {X : Tab} {s : Seat X}
variable {Y : Tab} {K : Set Y.N} {pp : OpenPartialHomeomorph (V 4) Y.N}
variable {p : V 4 → X.N} {z : V 4}

namespace Partners
open SmoothBranching.Extensions

variable (h : Partners a s Y K pp)
include h

lemma iso (f : h.Fit p z) (hz : z ∈ a.b.hi) :
    ∃ U, z ∈ U ∧ (Y.g.inChart pp.symm).LocalIso X.g 2 U (X.Region univ) p := by
  have ev : ∀ᶠ y in 𝓝 z, Here X.N 41 p y ∧ 0 < X.Ω (p y) ∧ view X p y = view Y pp y := by
    filter_upwards [f.here.eventually h.ok.reg, f.refit, h.plus hz, h.hy.omega z hz.1]
      with y c r w e
    have py := e.trans_gt (div_pos w h.pos)
    have px := r.pos.mp py
    rw [view_eq px, view_eq py]
    exact ⟨c, px, r.clear_eq px⟩
  obtain ⟨U, d, o, m⟩ := mem_nhds_iff.mp ev
  exact ⟨U, m, o, fun _ hy => ⟨trivial, (d hy).2.1⟩,
    fun _ hy => ((d hy).1.cd.of_le (by decide)).cdWithinAt,
    fun _ hy => (d hy).2.2, fun _ hy => (d hy).1.det⟩

variable [SurfaceAPI] [Lor.GeoAPI]

lemma rigid {q : V 4 → X.N} (hz : z ∈ a.b.hi)
    (f : h.Fit p z) (g : h.Fit q z) {x : V 3} {m : V 3 → V 4}
    (c : CdAt (flat 3) (flat 4) 1 m x) (mx : m x = z)
    (along : p ∘ m =ᶠ[𝓝 x] q ∘ m)
    (spc : (X.g.first (flat 3) (q ∘ m) x).PosDef) :
    p =ᶠ[𝓝 z] q := by
  subst z
  obtain ⟨U, u, i⟩ := h.iso f hz
  obtain ⟨V, v, j⟩ := h.iso g hz
  have r := h.ok.einstein.toRegular.of_le (show 2 ≤ (40 : ℕ∞ω) by decide)
  rw [j.first_comp c v] at spc
  have jac := i.jac_eq_of_slice j (r.good _ (i.mapsTo u)) c u v spc along
  have o := i.isOpen.inter j.isOpen
  have a₁ := i.restrict o inter_subset_left
  have a₂ := j.restrict o inter_subset_right
  exact (a₁.of_le (by decide)).rigid (a₂.of_le (by decide))
    (a₁.regular r reg_flat) r (singleton_subset_iff.mpr ⟨u, v⟩) isPreconnected_singleton
    (mem_singleton _) along.self_of_nhds jac (mem_singleton _)

lemma seam [SecondAPI] (lo : z ∈ a.b.lo) (hi : z ∈ a.b.hi) :
    s.past ∘ a.b.past.χ =ᶠ[𝓝 z] s.future ∘ a.b.late.χ := by
  have b := h.ha.shape.late
  have e := (b.bottom_cut hi).mpr (lo.2.antisymm hi.2)
  let x := sp (a.b.late.χ z)
  have txz : tx 0 x = a.b.late.χ z := by rw [← e]; exact tx_sp _
  have hx : x ∈ a.fold := show tx 0 x ∈ a.b.late.K by
    rw [txz]; exact (b.cut.mapsTo hi).1
  have t : CdAt (flat 3) (flat 4) 1 (tx 0) x := cdAt_flat_iff.mpr
    (contDiffAt_const.tx contDiffAt_id)
  obtain ⟨i, n, eq, ch⟩ := (here_χ b.toOk hi).realize reg_flat
  rw [← eq] at txz
  let m := i.symm ∘ tx 0
  have tg : tx 0 x ∈ i.target := txz.symm ▸ i.map_source n
  have c : CdAt (flat 3) (flat 4) 1 m x := ((ch.of_le (by decide)).cdAt tg).comp _ t
  have mx : m x = z := by dsimp only [m, Function.comp_apply]; rw [txz, i.left_inv n]
  have tm : Tendsto m (𝓝 x) (𝓝 z) := mx ▸ c.continuousAt
  have em : a.b.late.χ ∘ m =ᶠ[𝓝 x] tx 0 := by
    rw [← eq]
    filter_upwards [t.continuousAt.eventually (i.open_target.eventually_mem tg)]
      with _ hy using i.right_inv hy
  have right : (s.future ∘ a.b.late.χ) ∘ m =ᶠ[𝓝 x] s.future ∘ tx 0 := em.fun_comp _
  refine h.rigid hi (h.lo lo) (h.hi hi) c mx (EventuallyEq.trans ?_ right.symm) ?_
  · have leg : a.r.σ =ᶠ[𝓝 x] a.b.past.χ ∘ m := by
      filter_upwards [tm.eventually (h.ha.shape.seam lo hi), em] with y s (eq : a.b.late.χ (m y) = _)
      rw [eq, sp_tx] at s
      exact s.2 rfl
    have nd : x ∉ baseDisk := by
      intro xd
      have lt := h.ha.disk_safe xd
      rw [leg.eq_of_nhds, Function.comp_apply, mx, (h.ha.shape.past.cut.mapsTo lo).2] at lt
      exact lt_irrefl _ lt
    exact (leg.symm.fun_comp s.past).trans
      ((s.eventually_mark_leg a (leg_of_not_disk nd)).symm.trans (h.hs.seam_fold x hx))
  · rw [Lor.first_congr .rfl right,
      h.hs.iso_future.first_comp t (h.hs.source_future hx)]
    exact h.ha.fold_space x hx

end Partners
end Hearth

/-!
## Completion of the early manifold
-/

namespace Hearth

variable {a : Hearth} {X : Tab} {s : Seat X}
variable {Y : Tab} {K : Set Y.N} {pp : OpenPartialHomeomorph (V 4) Y.N}
variable {p : V 4 → X.N} {z : V 4}

namespace Partners

lemma split (hz : z ∈ a.b.cut) : z ∈ a.b.lo ∨ z ∈ a.b.hi :=
  (le_total _ _).imp (fun e => ⟨hz, e⟩) (fun e => ⟨hz, e⟩)

/-- Neither slab can come back to hit the chart past its cut. -/
lemma before {b : Part} {v : ℝ} {A : Set (V 4)} (ac : IsCompact A) (ok : b.Ok 42 v A)
    {f : OpenPartialHomeomorph (V 4) X.N} (src : b.K ⊆ f.source) (hz : z ∈ A)
    (e : p =ᶠ[𝓝 z] f ∘ b.χ) :
    ∀ᶠ y in 𝓝 z, p y ∈ f '' b.K → v ≤ y 0 → y ∈ A := by
  obtain ⟨i, s, eq, -⟩ := Here.compact ac reg_flat (fun _ ha => here_χ ok ha) ok.cut.injOn
  filter_upwards [e, ok.calibration hz, i.open_source.mem_nhds (s hz),
    (here_χ ok hz).cd.continuousAt.eventually
      (f.open_source.eventually_mem (src (ok.cut.mapsTo hz).1))]
    with y ey cal ys fs mem time
  rw [ey] at mem
  have hy := (f.injOn.mem_image_iff src fs).mp mem
  obtain ⟨x, hx, he⟩ := ok.cut.surjOn ⟨hy, (ok.label hy).1.antisymm
    (cal.symm ▸ sub_nonneg.mpr time)⟩
  rw [← eq] at he
  exact (i.injOn (s hx) ys he) ▸ hx

variable (h : Partners a s Y K pp)
  (L : ∀ z ∈ a.b.lo, p =ᶠ[𝓝 z] s.past ∘ a.b.past.χ)
  (H : ∀ z ∈ a.b.hi, p =ᶠ[𝓝 z] s.future ∘ a.b.late.χ)

section
include h L H

lemma both (hz : z ∈ a.b.cut) : h.Fit p z :=
  (split hz).elim (fun l => (h.lo l).congr (L z l)) fun u => (h.hi u).congr (H z u)

lemma places (hz : z ∈ a.b.cut) :
    (p z ∈ s.dawn a ↔ z ∈ a.b.lo) ∧ (p z ∈ s.upstairs a ↔ z ∈ a.b.hi) ∧
    p z ∉ s.chamber a := by
  have bl := h.ha.shape.past
  have bu := h.ha.shape.late
  have below (d : p z ∈ s.dawn a ∪ s.chamber a) : z ∈ a.b.lo := by
    rcases split hz with l | u
    · exact l
    rw [(H z u).eq_of_nhds] at d
    exact ⟨hz, ((bu.bottom_cut u).mp ((h.hs.future_below (bu.cut.mapsTo u).1).mp d)).le⟩
  refine ⟨⟨fun d => below (.inl d), fun l => by
    rw [(L z l).eq_of_nhds]; exact mem_image_of_mem _ (bl.cut.mapsTo l).1⟩, ⟨?_, fun u => by
    rw [(H z u).eq_of_nhds]; exact mem_image_of_mem _ (bu.cut.mapsTo u).1⟩, ?_⟩
  · intro d
    rcases split hz with l | u
    swap
    · exact u
    rw [(L z l).eq_of_nhds] at d
    obtain ⟨x, hx, e, -⟩ := (h.hs.past_upstairs h.ha (bl.cut.mapsTo l).1).mp d
    exact ⟨hz, ((bl.bottom_cut l).mp ((Set.ext_iff.mp h.ha.launch_image _).mp
      ⟨x, (h.ha.fold_iff.mp hx).2, e⟩).2).ge⟩
  · intro d
    have l := below (.inr d)
    rw [(L z l).eq_of_nhds] at d
    obtain ⟨m, f⟩ := bl.cut.mapsTo l
    obtain ⟨x, xd, e⟩ := ((h.hs.attached h.ha).past_chamber m).mp d
    exact (h.ha.disk_safe xd).ne (e ▸ f)

lemma inj : InjOn p a.b.cut := by
  intro x hx y hy eq
  obtain ⟨d, u, -⟩ := h.places L H hx
  rw [eq, (h.places L H hy).1] at d
  rw [eq, (h.places L H hy).2.1] at u
  rcases split hx with l | v
  · have r := d.mpr l
    rw [(L x l).eq_of_nhds, (L y r).eq_of_nhds] at eq
    have cut := h.ha.shape.past.cut
    exact cut.injOn l r ((h.hs.attached h.ha).inj_past
      (cut.mapsTo l).1 (cut.mapsTo r).1 eq)
  · have r := u.mpr v
    rw [(H x v).eq_of_nhds, (H y r).eq_of_nhds] at eq
    have cut := h.ha.shape.late.cut
    exact cut.injOn v r ((s.future.injOn.mono h.hs.source_future)
      (cut.mapsTo v).1 (cut.mapsTo r).1 eq)

lemma no_later (hz : z ∈ a.b.cut) :
    ∀ᶠ y in 𝓝 z, p y ∈ s.K a → a.b.v ≤ y 0 → y ∈ a.b.cut := by
  obtain ⟨d, u, c⟩ := h.places L H hz
  let R (A : Set X.N) := ∀ᶠ y in 𝓝 z, p y ∈ A → a.b.v ≤ y 0 → y ∈ a.b.cut
  have lift A (cl : IsClosed A) (r : p z ∈ A → R A) : R A := by
    by_cases m : p z ∈ A
    · exact r m
    exact ((h.both L H hz).here.cd.continuousAt.eventually
      (cl.isOpen_compl.eventually_mem m)).mono fun _ n k => (n k).elim
  have cut := h.ha.shape.cut
  have ld := lift _ (h.hs.compact_dawn h.ha).isClosed fun m =>
    let l := d.mp m
    (before cut.compact_lo h.ha.shape.past.toOk h.hs.source_past l (L z l)).mono
      fun _ f k t => (f k t).1
  have lu := lift _ (h.hs.compact_upstairs h.ha).isClosed fun m =>
    let v := u.mp m
    (before cut.compact_hi h.ha.shape.late.toOk h.hs.source_future v (H z v)).mono
      fun _ f k t => (f k t).1
  filter_upwards [ld, lu, lift _ h.hs.closed_chamber (fun m => (c m).elim)]
    with _ d u c k using k.elim (fun k' => k'.elim d c) u

end

end Partners

lemma canMeet [SurfaceAPI] [Lor.GeoAPI] [SecondAPI] : CanMeet := by
  intro a X s ha ok hs warm Y K pp hy
  let h : Partners a s Y K pp := ⟨ha, ok, hs, warm, hy⟩
  have cut := ha.shape.cut
  have ne : a.b.cut.Nonempty := ⟨_, (cut.ap_lo (rad_angle 0)
    ⟨le_rfl, (cut.bounds (rad_angle 0)).1.le⟩).1⟩
  have : Nonempty X.N := ⟨s.past 0⟩
  obtain ⟨p, l, u⟩ := pair_germs cut.compact_lo.isClosed cut.compact_hi.isClosed
    (fun _ m => h.seam m.1 m.2)
  obtain ⟨e, src, rfl, ch⟩ := Here.compact cut.compact ok.reg
    (fun _ hz => (h.both l u hz).here) (h.inj l u)
  exact ⟨e, cut.compact, ne, src, ch, fun _ hz => (h.both l u hz).mem,
    fun _ => h.no_later l u, fun z hz => (l z hz).symm, fun z hz => (u z hz).symm,
    fun _ hz => (h.both l u hz).refit⟩

public theorem proof [SpliceAPI] [Lor.PathTheory] [Lor.PushAPI] [SurfaceAPI]
    [SecondAPI] [CurvatureAPI] [Lor.GeoAPI] : API := of_canMeet canMeet

end Hearth

end Physical
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Hearth.proof
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
