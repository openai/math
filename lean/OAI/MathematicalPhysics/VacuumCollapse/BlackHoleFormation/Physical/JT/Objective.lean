module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.JTObjective
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Marker observation

Think of a point of `trace mark` as sitting on an incipient horizon, the cell
having been cut off there. We'll show, locally around such a base point:
if the clean markers are dense in the limit and we have a full objective
(not ending on a seam), then limit specks have to lie right there on that
incipient horizon; in fact they belong to `trace stain`.

This uses just segments in a small open set of directions that reliably
step into the timelike future. Draw one from a nearby speck. It must
hit a marker; that marker is stained. But the segment can't have any
positive length in the limit, by density of clean markers.

Only the cell, not a neighborhood of uniform size, has controlled
geometry. So it's important to draw the lines **within the cell**.
For lines ending pre, use continuous induction backwards. Approximate
marks by pre to get this for lines ending at a marker too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Objective

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Weak trapping through the microscope

We pull the trapping property back at specks. No uniform lower bound
on the radius of a pulling chart is needed: the property is local for
each geometry. What we need **uniformly** is relative closedness near
the focus, which we get through the closed cells.
-/

sb_fix_matrix

attribute [local irreducible] CdWithinAt

section
variable {F : Film} {o : Objective F}
  {side : Set (V 4)} {x : V 4} {i : ℕ}

/-- Fits extends to a uniform neighborhood. -/
public lemma Fits.near (h : o.Fits x side) :
    ∃ U ∈ 𝓝 x, ∀ᶠ i in beam, ∀ y ∈ U, y ∈ closure (o.cell i) → o.Good side i y :=
  uniform fun y hy => Ultrafilter.eventually_imp.mpr (h y hy)

lemma Good.iso (h : o.Good side i x) (hv : F.Valid) :
    ∃ U, x ∈ U ∧ (o.met i).Regular 1 U ∧
      (o.met i).LocalIso (F.S i).g 1 U ((F.S i).A ∩ (F.S i).W) (o.e i) := by
  have hr := (hv.retain i).regular
  obtain ⟨U, hu, hopen, hx⟩ := mem_nhds_iff.mp
    ((h.cd.eventually reg_flat hr.reg₂ (by decide)).and
      ((h.cd.eventually_det_ne (by decide) h.det).and
        (h.cd.continuousAt.eventually (hr.isOpen.mem_nhds h.maps))))
  have he : (o.met i).LocalIso (F.S i).g 1 U ((F.S i).A ∩ (F.S i).W) (o.e i) :=
    Lor.localIso_pullback hopen (fun _ y => (hu y).2.2)
      (fun _ y => (hu y).1.cdWithinAt) (fun _ y => (hu y).2.1)
  exact ⟨U, hx, he.regular (hr.of_le (by decide)) reg_flat, he⟩

public lemma Good.regular (h : o.Good side i x) (hv : F.Valid) :
    ∃ U, x ∈ U ∧ (o.met i).Regular 1 U :=
  let ⟨U, hx, hr, _⟩ := h.iso hv
  ⟨U, hx, hr⟩

public lemma Good.good (h : o.Good side i x) (hv : F.Valid) :
    ((o.met i).cone x).Good :=
  let ⟨_, hx, hr⟩ := h.regular hv
  hr.good _ hx

lemma christ {n : ℕ} {G : ℕ → V n → Mat n n} {g : V n → Mat n n}
    {y : ℕ → V n} {x : V n} (h : TendsJet 1 beam G y g x) (hd : (g x).det ≠ 0) :
    Tendsto (fun i => Coord.christ (G i) (y i)) beam (𝓝 (Coord.christ g x)) := by
  have hp : Tendsto (fun i j => pd j (G i) (y i)) beam (𝓝 (fun j => pd j g x)) :=
    tendsto_pi_nhds.mpr fun j =>
      ((ContinuousLinearMap.apply ℝ (Mat n n) (Pi.single j 1 : V n)).continuous.tendsto _).comp
        (h.tendsto_fderiv le_rfl)
  have hc := Coord.contDiffAt_christAlg (p := (g x, fun j => pd j g x)) (k := 0) hd
  have hq := hc.continuousAt.tendsto.comp (h.tendsto.prodMk_nhds hp)
  exact hq

/-- The barrier hypothesis in a focus with optional re-scaling.
Here convergence is needed only along specks. -/
public lemma Fits.limit [Barrier.LocalAPI] {g : Lor (flat 4)} {r : ℕ → ℝ}
    (h : o.Fits x univ) (hv : F.Valid) (hx : x ∈ trace o.speck)
    (good : (g.cone x).Good) (pos : ∀ i, 0 < r i)
    (conv : ∀ y, Tendsto y beam (𝓝 x) → (∀ᶠ i in beam, y i ∈ o.speck i) →
      Tracks (fun i => (o.met i).scale (r i)) y g x) :
    Barrier.Limit lens (fun i => (o.met i).scale (r i)) o.speck g x where
  mem := hx
  closed := by
    obtain ⟨U, hu, hh⟩ := h.near
    refine ⟨U, hu, hh.mono fun i hi => ?_⟩
    rintro p ⟨hp, hpU⟩
    have pg := hi p hpU (closure_mono (show o.speck i ⊆ o.cell i from inter_subset_left) hp)
    refine ⟨pg.here, ?_⟩
    exact (hv.compact i).isClosed.closure_subset
      (pg.cd.continuousAt.continuousWithinAt.mem_closure hp (fun _ h => h.2))
  good := good
  conv := by
    intro y hy hm
    obtain ⟨hc, hj⟩ := conv y hy hm
    refine ⟨hc, christ hj good.det_ne, ?_⟩
    filter_upwards [hm, h y hy (hm.mono fun _ m => subset_closure m.1)] with i m hg
    obtain ⟨U, hu, hr, he⟩ := hg.iso hv
    have reg := hr.scale (pos i)
    refine ⟨Barrier.LocalAPI.pull reg (pos i) (he.scale _) hu (hv.weak i _ m.2) ?_,
      U, hu, reg⟩
    have hn := hg.nbd (hv.sub i m.2)
    rw [nhdsWithin_univ] at hn
    exact mem_of_superset hn (fun _ a b => ⟨a, b⟩)

lemma Focused.limit [Barrier.LocalAPI] (h : o.Focused x univ)
    (hv : F.Valid) (hx : x ∈ trace o.speck) :
    Barrier.Limit lens o.met o.speck (o.met 0) x := by
  have he : (fun i => (o.met i).scale 1) = o.met := funext fun i => (o.met i).scale_one
  conv => arg 2; rw [← he]
  refine h.fits.limit hv hx (h.anchor.good hv) (fun _ => one_pos) ?_
  intro y hy hm
  simp only [Lor.scale_one]
  exact h.conv y hy (hm.mono fun _ m => m.1)

end

local notation "seg" => AffineMap.lineMap (k := ℝ)
variable {F : Film} {o : Objective F} {U T : Set (V 4)} {p q : V 4} {i : ℕ}

/-! ## Directed segments -/

def Aim (T : Set (V 4)) (p q : V 4) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r • (q - p) ∈ T

lemma Aim.seg {t : ℝ} (h : Aim T p q) (ht : 0 < t) : Aim T p (seg p q t) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨_, div_pos hr ht, ?_⟩
  rwa [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul,
    div_mul_cancel₀ _ ht.ne']

lemma Aim.eventually {X : Type} {l : Filter X} {a b : X → V 4}
    (h : Aim T p q) (hT : IsOpen T) (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q)) :
    ∀ᶠ x in l, Aim T (a x) (b x) := by
  obtain ⟨r, hr, hrT⟩ := h
  exact ((tendsto_const_nhds.smul (hb.sub ha)).eventually
    (hT.mem_nhds hrT)).mono fun _ hx => ⟨r, hr, hx⟩

lemma cd_seg : ContDiff ℝ 1 (seg p q) := by
  rw [show (seg p q : ℝ → V 4) = fun t => t • (q-p) + p from
    funext fun _ => AffineMap.lineMap_apply_module' ..]
  exact (contDiff_id.smul contDiff_const).add contDiff_const

/-- Local control in `U` and a set of timelike directions `T`. -/
structure Field (o : Objective F) (U T : Set (V 4)) (i : ℕ) : Prop where
  valid : F.Valid
  openU : IsOpen U
  convex : Convex ℝ U
  openT : IsOpen T
  good {p : V 4} : p ∈ U → p ∈ closure (o.cell i) → o.Good univ i p
  time {p v : V 4} : p ∈ U → p ∈ o.cell i → v ∈ T → (o.met i).time p v

namespace Field
variable [Lor.PathTheory]

lemma chron {t : ℝ} (h : Field o U T i) (hp : p ∈ U) (hq : q ∈ U)
    (aim : Aim T p q) (ht : t ∈ Ico 0 1)
    (maps : MapsTo (seg p q) (Icc t 1) (closure (o.cell i))) :
    (F.S i).h.Chron (F.S i).A (o.e i (seg p q t)) (o.e i q) := by
  have mu := (h.convex.mapsTo_lineMap hp hq).mono_left (Icc_subset_Icc_left ht.1)
  have hg {s} (hs : s ∈ Icc t 1) := h.good (mu hs) (maps hs)
  have tim : (o.met i).TimelikeOn (seg p q) (Icc t 1) := by
    refine .of_deriv (fun _ _ => cd_seg.contDiffAt) fun s hs => ?_
    obtain ⟨r, hr, aim⟩ := aim
    rw [AffineMap.hasDerivAt_lineMap.deriv]
    exact (((hg hs).good h.valid).time_smul_iff hr).mp
      (h.time (mu hs) (hg hs).here aim)
  have tim' : (F.S i).h.TimelikeOn (o.e i ∘ seg p q) (Icc t 1) := by
    refine tim.map (fun _ hs => (hg hs).cd.of_le (by decide)) fun _ _ _ hv => ?_
    rw [(h.valid.retain i).same.time]
    exact hv
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_one] using
    tim'.chron ht.2 (fun _ hs => (hg hs).maps.1)

omit [Lor.PathTheory] in
lemma backward {s : Set ℝ} (hc : IsClosed s) (hs : 1 ∈ s)
    (step : ∀ t ∈ Icc (0 : ℝ) 1, Icc t 1 ⊆ s → s ∈ 𝓝 t) : Icc (0 : ℝ) 1 ⊆ s := by
  let s' : Set ℝᵒᵈ := s
  have hc' : IsClosed s' := hc
  have sub : Icc (OrderDual.toDual 1) (OrderDual.toDual 0) ⊆ s' :=
    (hc'.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs fun t ht sub =>
      mem_nhdsWithin_of_mem_nhds (step t ⟨ht.2.le, ht.1⟩ (fun _ hu => sub ⟨hu.2, hu.1⟩))
  exact fun _ ht => sub ⟨ht.2, ht.1⟩

variable [Lor.PushAPI]

/-- A segment ending pre must be pre throughout. -/
lemma ends_pre (h : Field o U T i) (hp : p ∈ U) (hq : q ∈ U)
    (aim : Aim T p q) (pre : q ∈ o.pre i) :
    MapsTo (seg p q) (Icc (0 : ℝ) 1) (o.pre i) := by
  have mu := h.convex.mapsTo_lineMap hp hq
  let s := (seg p q) ⁻¹' closure (o.cell i)
  have physical (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (sub : Icc t 1 ⊆ s) :
      o.e i (seg p q t) ∈ (F.S i).R := by
    rcases ht.2.eq_or_lt with rfl | lt
    · rw [AffineMap.lineMap_apply_one]
      exact pre.2
    have hr := h.valid.retain i
    exact hr.pastR ((h.chron hp hq aim ⟨ht.1, lt⟩ sub).causal hr.goodOn) pre.2
  have sub : Icc (0 : ℝ) 1 ⊆ s := by
    refine backward (isClosed_closure.preimage cd_seg.continuous) ?_ (fun t ht sub => ?_)
    · rw [mem_preimage, AffineMap.lineMap_apply_one]
      exact subset_closure pre.1
    · have hg := h.good (mu ht) (sub (left_mem_Icc.mpr ht.2))
      have hn := hg.nbd (physical _ ht sub)
      rw [nhdsWithin_univ] at hn
      exact cd_seg.continuous.continuousAt (mem_of_superset hn subset_closure)
  intro t ht
  exact ⟨(h.good (mu ht) (sub ht)).here, physical _ ht ((Icc_subset_Icc_left ht.1).trans sub)⟩

lemma no_pre (h : Field o U T i) (hp : p ∈ U) (hq : q ∈ U)
    (aim : Aim T p q) (mark : p ∈ o.mark i) : q ∉ o.pre i := by
  intro pre
  have h0 := h.ends_pre hp hq aim pre (left_mem_Icc.mpr zero_le_one)
  rw [AffineMap.lineMap_apply_zero] at h0
  exact mark.2 h0.2

/-- Anything marked ahead of a speck is stained. -/
lemma stains (h : Field o U T i) (hp : p ∈ U) (hq : q ∈ U)
    (aim : Aim T p q) (speck : p ∈ o.speck i) (mark : q ∈ o.mark i) :
    q ∈ o.stain i := by
  -- The segment lands in the closed cell, by approximating with pre segments.
  have maps : MapsTo (seg p q) (Icc (0 : ℝ) 1) (closure (o.cell i)) := by
    intro t ht
    apply mem_closure_iff_frequently.mpr
    have hm : ∃ᶠ y in 𝓝 q, y ∈ o.pre i :=
      mem_closure_iff_frequently.mp (h.good hq (subset_closure mark.1)).dense
    have c : Tendsto (fun y => seg p y t) (𝓝 q) (𝓝 (seg p q t)) :=
      tendsto_const_nhds.lineMap tendsto_id tendsto_const_nhds
    apply c.frequently
    refine ((hm.and_eventually (h.openU.mem_nhds hq)).and_eventually
      (aim.eventually h.openT tendsto_const_nhds tendsto_id)).mono ?_
    rintro y ⟨⟨hy, hyU⟩, aimy⟩
    exact (h.ends_pre hp hyU aimy hy ht).1
  have c := h.chron hp hq aim ⟨le_rfl, zero_lt_one⟩ maps
  rw [AffineMap.lineMap_apply_zero] at c
  exact ⟨mark, _, speck.2, c⟩

lemma exit (h : Field o U T i) (hp : p ∈ U) (hq : q ∈ U)
    (aim : Aim T p q) (speck : p ∈ o.speck i) (not_pre : q ∉ o.pre i) :
    ∃ t ∈ Icc (0 : ℝ) 1, seg p q t ∈ o.stain i := by
  let segpq := seg p q '' Icc (0 : ℝ) 1
  have conn : IsPreconnected segpq :=
    isPreconnected_Icc.image _ cd_seg.continuous.continuousOn
  have pre : p ∈ o.pre i := ⟨speck.1, h.valid.sub i speck.2⟩
  have mp : p ∈ segpq :=
    ⟨_, left_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_zero _ _⟩
  have mq : q ∈ segpq :=
    ⟨_, right_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_one _ _⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hz, hzc⟩ :=
    isPreconnected_closed_iff.mp conn (closure (o.pre i)) (closure ((o.pre i)ᶜ))
      isClosed_closure isClosed_closure (by
        rw [← closure_union, union_compl_self, closure_univ]
        exact subset_univ _)
      ⟨p, mp, subset_closure pre⟩ ⟨q, mq, subset_closure not_pre⟩
  have zU := h.convex.mapsTo_lineMap hp hq ht
  have hg := h.good zU (closure_mono inter_subset_left hz)
  have zm : seg p q t ∈ o.mark i := by
    refine ⟨hg.here, fun phys => ?_⟩
    have hn := hg.nbd phys
    rw [nhdsWithin_univ] at hn
    have ho := hg.cd.continuousAt ((h.valid.retain i).openR.mem_nhds phys)
    obtain ⟨_, hy, hm⟩ :=
      ((mem_closure_iff_frequently.mp hzc).and_eventually (inter_mem hn ho)).exists
    exact hy hm
  rcases ht.1.eq_or_lt with rfl | lt
  · rw [AffineMap.lineMap_apply_zero] at zm
    exact (zm.2 pre.2).elim
  exact ⟨t, ht, h.stains hp zU (aim.seg lt) speck zm⟩

end Field

/-! ## Passing to limits -/

variable [Lor.PathTheory] [Lor.PushAPI]

lemma mark_with_field {x z : V 4} (field : ∀ᶠ i in beam, o.Field U T i)
    (clear : ∀ y ∈ U, y ∈ trace o.mark → y ∈ trace o.clean)
    (hx : x ∈ trace o.mark) (hq : q ∈ trace o.speck)
    (xU : x ∈ U) (qU : q ∈ U) (zU : z ∈ U)
    (xz : Aim T x z) (qz : Aim T q z) :
    q ∈ trace o.stain := by
  obtain ⟨_, h⟩ := field.exists
  obtain ⟨a, ha, am⟩ := hx
  obtain ⟨b, hb, bs⟩ := hq
  have aU := ha.eventually (h.openU.mem_nhds xU)
  have bU := hb.eventually (h.openU.mem_nhds qU)
  have exits : ∀ᶠ i in beam, ∃ t ∈ Icc (0 : ℝ) 1, seg (b i) z t ∈ o.stain i := by
    filter_upwards [field, am, bs, aU, bU, xz.eventually h.openT ha tendsto_const_nhds,
      qz.eventually h.openT hb tendsto_const_nhds] with i f am bs aU bU az bz
    exact f.exit bU zU bz bs (f.no_pre aU zU az am)
  obtain ⟨t, ht⟩ := select exits
  obtain ⟨r, hr, hrt⟩ := beam_limit isCompact_Icc (ht.mono fun _ => And.left)
  have stain : seg q z r ∈ trace o.stain :=
    ⟨_, hb.lineMap tendsto_const_nhds hrt, ht.mono fun _ => And.right⟩
  rcases hr.1.eq_or_lt with rfl | lt
  · rwa [AffineMap.lineMap_apply_zero] at stain
  exfalso
  -- A clean marker along this direction is impossible.
  have mark : seg q z r ∈ trace o.mark := by
    obtain ⟨_, hc, cm⟩ := stain
    exact ⟨_, hc, cm.mono fun _ => And.left⟩
  have rU := h.convex.mapsTo_lineMap qU zU hr
  obtain ⟨c, hc, cm⟩ := clear _ rU mark
  have cU := hc.eventually (h.openU.mem_nhds rU)
  have bc := (qz.seg lt).eventually h.openT hb hc
  obtain ⟨i, f, bs, cm, bU, cU, bc⟩ :=
    (field.and (bs.and (cm.and (bU.and (cU.and bc))))).exists
  exact cm.2 (f.stains bU cU bc bs cm.1).2

/-- Uniform-in-objective form of the marker observation.
First we specify the required tolerance on the cone (up to scaling).
Then given any neighborhood `U` where one will have this tolerance,
we can specify a smaller neighborhood `V` of validity of the conclusion. -/
public lemma marker_uniform (hv : F.Valid) (x : V 4) {c : Cone 4} (hc : c.Good) :
    ∃ C ∈ 𝓝 c, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∀ o : Objective F,
      (∀ᶠ i in beam, ∀ y ∈ U, y ∈ closure (o.cell i) →
        o.Good univ i y ∧ ∃ r : ℝ, ((o.met i).cone y).scale r ∈ C) →
      (∀ y ∈ U, y ∈ trace o.mark → y ∈ trace o.clean) →
      x ∈ trace o.mark →
      ∀ q ∈ V, q ∈ trace o.speck → q ∈ trace o.stain := by
  obtain ⟨v, ht⟩ := hc.exists_time
  obtain ⟨C, T, co, op, cc, vt, inc⟩ := isOpen_prod_iff.mp Cone.isOpen_time c v ⟨hc, ht⟩
  refine ⟨C, co.mem_nhds cc, fun U u => ?_⟩
  obtain ⟨ε, εp, sub⟩ := Metric.mem_nhds_iff.mp u
  have u' := Metric.ball_mem_nhds x εp
  have ts : Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have along := (ts.smul (tendsto_const_nhds (x := v))).add (tendsto_const_nhds (x := x))
  rw [zero_smul, zero_add] at along
  obtain ⟨t, tz, tp⟩ := ((along.eventually u').and self_mem_nhdsWithin).exists
  have aim : Aim T x (t • v + x) := by
    have tp : 0 < t := tp
    refine ⟨_, inv_pos.mpr tp, ?_⟩
    rwa [add_sub_cancel_right, inv_smul_smul₀ tp.ne']
  refine ⟨_, inter_mem u' (aim.eventually op tendsto_id tendsto_const_nhds),
    fun o good clear hx q qV hq => mark_with_field ?_ (fun y yB => clear y (sub yB))
      hx hq (Metric.mem_ball_self εp) qV.1 tz aim qV.2⟩
  filter_upwards [good] with i gi
  refine ⟨hv, Metric.isOpen_ball, convex_ball .., op, fun hy hm => (gi _ (sub hy) hm).1, ?_⟩
  intro y w hy hm wt
  obtain ⟨_, r, hr⟩ := gi _ (sub hy) (subset_closure hm)
  exact (inc (mk_mem_prod hr wt)).2

/-- Locally, limit specks are on the stained limit marking. -/
lemma Focused.marker {x : V 4} (h : o.Focused x univ) (hv : F.Valid) :
    ∀ᶠ q in 𝓝 x, q ∈ trace o.speck → q ∈ trace o.stain := by
  obtain ⟨C, c, criterion⟩ := marker_uniform hv x (h.anchor.good hv)
  have works (y) (hy : Tendsto y beam (𝓝 x)) :
      ∀ᶠ i in beam, y i ∈ closure (o.cell i) →
        o.Good univ i (y i) ∧ ∃ r : ℝ, ((o.met i).cone (y i)).scale r ∈ C := by
    refine Ultrafilter.eventually_imp.mpr fun ym => ?_
    have g := h.fits y hy ym
    have cv := (h.conv y hy (g.mono fun _ => Good.here)).1.eventually c
    exact (g.and cv).mono fun _ ⟨gi, ci⟩ => ⟨gi, 1, by rwa [Cone.scale_one]⟩
  obtain ⟨U, u, good⟩ := uniform (P := fun i y =>
    y ∈ closure (o.cell i) → o.Good univ i y ∧ ∃ r : ℝ, ((o.met i).cone y).scale r ∈ C) works
  obtain ⟨V, v, use⟩ := criterion _ (inter_mem u h.clear)
  exact mem_of_superset v (use o (good.mono fun _ g y hy => g y hy.1)
    (fun _ hy => hy.2) h.center)

/-- The speck trace can't emanate just causally from here.
This is the main local alternative for propagating backwards. -/
public lemma Focused.splay [Barrier.LocalAPI] {x : V 4}
    (h : o.Focused x univ) (hv : F.Valid) (hit : x ∈ trace o.speck) :
    ∃ U ∈ 𝓝 x, ∃ᶠ y in 𝓝 x, y ∈ trace o.speck ∧ y ∈ trace o.stain ∧
      ¬ (o.met 0).Causal U x y := by
  by_contra! no
  refine Barrier.LocalAPI.ray (h.limit hv hit) (h.anchor.regular hv) fun U u =>
    eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [no U u, h.marker hv] with y c m using fun hy => c hy (m hy)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Objective
