module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Layout.Focus
public import OAI.MathematicalPhysics.NewtonianGravity.One.Clear
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus

/-!
# Layout geometry: coarse and fine

For geometry along runs, given blueprints and pose data. Framework
as in `Focus`: large center index in a fixed design. We first work
with collinear limits, and then study transverse widths.

## Coarse geometry

We establish

* the identities of the layout references;
* coarse bounds that may be chosen before picking pose paths;
* regularity of the legs (positive duration and kinetic energy,
  twist) with margins.

These proofs need no transverse asymptotics: we just take collinear
limits. In particular we verify that the cap (`layoutCap`) works
by taking limits over `shots`—approaching collinearity by making
central rows two and three small. We do this in a design where we've
made a pose-path choice; thus compact tests are available. The
collinear data in those tests also work for all *other* pose-path choices.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Layout

open Filter Set Topology
open Three (Knobs Dim)
open scoped RealInnerProductSpace FastNormed FastBox

variable {P : Problem} {k : Knobs} {α : Type}
local notation "B" => P.blueprint k

section
variable {u : Ultrafilter α}

lemma theme_shot : ∀ᶠ x in shots P k, x.w.toTheme = P.theme k :=
  le_principal_iff.mp inf_le_right

lemma thin_shot :
    Tendsto (fun x => ((B).h x.w.c • (x.y + x.s • x.v),
      (B).h x.w.c ^ 2 • (B).z x.y x.v x.s)) (shots P k) (𝓝 (0, 0)) := by
  exact tendsto_comap.mono_left inf_le_left

/-! ### Collinear limits -/

section

variable (D : Dim)

/-- Collinear rows. -/
def col (R : SiteRow D.Ext) : Y D.Ext D.d := fun i => if i.val = 0 then R else 0

lemma col_zero (R) : col D R (i0 D) = R :=
  ite_eq_left rfl

def emb : V 1 →L[ℝ] V D.d := (EuclideanSpace.proj 0).smulRight (e0 D)

lemma norm_emb (x) : ‖emb D x‖ = ‖x‖ := by
  change ‖x 0 • e0 D‖ = _
  rw [norm_smul, norm_e0, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [Real.norm_eq_abs, sq_abs, SiteRow.norm_sq_oneDim])

lemma emb_row (x : V 1) (i) : emb D x i = if i.val = 0 then x 0 else 0 := by
  change x 0 * axis D.d 0 i = _
  simp only [axis_apply, eq_comm (a := 0) (b := i.val)]
  split
  · exact mul_one _
  exact mul_zero _

lemma col_eq (R) : col D R = Y.act (emb D) (SiteRow.oneDim R) := by
  apply Y.ext
  · intro j; ext i
    rw [Y.gap_act, emb_row, Y.gap_row, Y.gap_row, SiteRow.oneDim_apply]
    unfold col; split
    · rfl
    · exact map_zero _
  · intro j; ext i
    rw [Y.mom_act, emb_row, Y.mom_row, Y.mom_row, SiteRow.oneDim_apply]
    unfold col; split
    · rfl
    · exact map_zero _

end

structure Healthy (P : Problem) (i) (y : Y P.D.Ext P.D.d) : Prop where
  gap : Function.Injective (fun j => Y.gap j y)
  kinetic : 0 < Y.kinetic (Y.joined P.sep i) y

structure Good (P : Problem) (l : Leg P.D.p) (t : ℝ) (y : Y P.D.Ext P.D.d) : Prop where
  healthy : Healthy P l.src y
  regular : l.Regular P.sep 0 t y
  start : l.splitV P.sep t y ≠ 0
  finish : l.endV t y ≠ 0

lemma healthy_col {i R T} (h : VisitTest (Y.joined P.sep i) i R T) :
    Healthy P i (col P.D R) := by
  constructor
  · intro j k he
    apply gap_inj h
    have h' := congrArg (fun x : V P.D.d => x (i0 P.D)) he
    simpa only [Y.gap_row, col_zero] using h'
  · have hm := Y.joined_pos P.sepMass_pos i
    refine lt_of_le_of_ne (Y.kinetic_nonneg hm _) (Ne.symm ?_)
    rw [Ne, Y.kinetic_eq_zero hm]
    intro hz
    let j : P.D.Ext := ⟨0, lt_of_lt_of_le (by decide) P.hp⟩
    apply h.mom_ne j
    have h' := congrArg (fun f : StationIx P.D.p → V P.D.d => f (some j) (i0 P.D)) hz
    have hv : SiteRow.vel (Y.joined P.sep i) (some j) R = 0 := by
      simpa only [Y.vel_row, col_zero, Pi.zero_apply, PiLp.zero_apply] using h'
    simpa only [hv, mul_zero, SiteRow.mom_some] using (SiteRow.mul_vel hm (some j) R).symm

lemma good_col {l : Leg P.D.p} {t R T} (h : l.GoodTest P.sep t R T) :
    Good P l t (col P.D R) := by
  refine ⟨healthy_col h.src, ?_, ?_, ?_⟩
  · rw [col_eq]
    exact h.regular.act P.sepMass_pos (norm_emb P.D)
  · intro hz; apply h.splitVS_ne P.sepMass_pos
    rw [← col_zero P.D R, ← Leg.splitV_row, hz]; rfl
  · intro hz; apply h.endVS_ne
    rw [← col_zero P.D R, ← Leg.endV_row, hz]; rfl

public lemma tendsto_clm {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] {F : Filter α}
    {f : α → X →L[ℝ] Y} {g : α → X} {A : X →L[ℝ] Y} {x : X}
    (hf : Tendsto f F (𝓝 A)) (hg : Tendsto g F (𝓝 x)) :
    Tendsto (fun a => f a (g a)) F (𝓝 (A x)) := by
  have h := ((continuous_fst.clm_apply continuous_snd).tendsto (A, x)).comp (hf.prodMk_nhds hg)
  exact h

lemma good_limit (hk : Ready P k) {x : α → Shot P k}
    (hx : Tendsto x u (shots P k)) (e : α → Edge) :
    ∃ l t y, Good P l t y ∧
      (∀ᶠ a in u, (x a).L.leg (e a) = l) ∧
      Tendsto (fun a => (x a).L.time (e a)) u (𝓝 t) ∧
      Tendsto (fun a => (x a).L.y (e a).src) u (𝓝 y) := by
  let tapes a := (x a).w.tape
  obtain ⟨l, t, R, T, test, ll, tl⟩ := hk.test_limit (u := u) (s := fun _ => 0)
    (Eventually.of_forall fun _ => by simp) tapes e
  obtain ⟨A, hA⟩ := hk.full_limit u tapes e
  have thin := thin_shot.comp hx
  refine ⟨_, _, _, good_col test, ll, tl.fst_nhds, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [Shot.L, Blueprint.play, Edge.edge_src, Blueprint.tip, Blueprint.assemble, col]
  split
  · exact tl.snd_nhds.fst_nhds
  split
  · simpa only [Function.comp_apply, map_smul, map_zero, Prod.fst_zero] using
      (tendsto_clm hA thin.fst_nhds).fst_nhds
  · simpa only [Function.comp_apply, map_smul, map_zero, Prod.fst_zero] using
      (tendsto_clm hA thin.snd_nhds).fst_nhds

lemma healthy_limit (hk : Ready P k) {x : α → Shot P k}
    (hx : Tendsto x u (shots P k)) (j : α → ℤ) :
    ∃ i y, Healthy P i y ∧
      (∀ᶠ a in u, (x a).L.site (j a) = i) ∧
      Tendsto (fun a => (x a).L.y (j a)) u (𝓝 y) := by
  obtain ⟨l, _, y, good, hl, -, hy⟩ := good_limit hk hx fun a => edge (j a)
  simp only [src_edge] at hy
  refine ⟨_, _, good.healthy, ?_, hy⟩
  filter_upwards [hl] with a ha
  rw [← ha]
  exact (by simpa only [src_edge] using (hk.1.valid.src (edge (j a))).symm :
    (B).site (j a) = _)

lemma end_limit (hk : Ready P k) {x : α → Shot P k}
    (hx : Tendsto x u (shots P k)) (e : α → Edge) (s : Side) :
    let L a := (x a).L
    let g a := (x a).w.step (e a)
    ∃ v t w, v ≠ 0 ∧ 0 < t ∧ 0 < w ∧
      Tendsto (fun a => (L a).vel P.sep (g a) (e a) s) u (𝓝 v) ∧
      Tendsto (fun a => (L a).ownTime (g a) (e a) s) u (𝓝 t) ∧
      Tendsto (fun a => (L a).ownWind P.sep P.κ (g a) (e a) s) u (𝓝 w) := by
  intro L g
  obtain ⟨l, t, y, good, hl, ht, hy⟩ := good_limit hk hx e
  have hz := ht.prodMk_nhds hy
  have tp := good.regular.time_pos
  have kp : 0 < P.κ := P.t.k_pos P.m_pos
  have wp := good.regular.winding_pos kp
  have wind : Tendsto (fun a => (L a).winding P.sep P.κ (e a)) u
      (𝓝 (l.winding P.sep P.κ 0 t y)) := by
    have tw := tendsto_of_cd hz (fun z => l.winding P.sep P.κ 0 z.1 z.2)
      (l.cd_winding contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_fst
        contDiffAt_snd P.sepMass_pos kp tp good.regular.energy)
    apply tw.congr'
    filter_upwards [hl] with a ha
    rw [← ha]; rfl
  match s with
  | .future =>
    have tv := tendsto_of_cd hz (fun z => l.splitV P.sep z.1 z.2)
      (l.cd_splitV contDiffAt_const contDiffAt_fst contDiffAt_snd P.sepMass_pos tp)
    refine ⟨_, _, _, good.start, tp, wp, tv.congr' ?_, ht, wind⟩
    filter_upwards [hl] with a ha
    rw [← ha]; rfl
  | .past =>
    have tv := tendsto_of_cd hz (fun z => l.endV z.1 z.2)
      (l.cd_endV contDiffAt_fst contDiffAt_snd tp)
    obtain ⟨G, hp, he⟩ := gain_limit (hx.eventually theme_shot) e
    have gain (f : Gain → ℝ) : Tendsto (fun a => f (g a)) u (𝓝 (f G)) :=
      tendsto_const_nhds.congr' (he.mono fun _ h => congrArg f h.symm)
    refine ⟨_, _, _, smul_ne_zero (inv_ne_zero hp.2.ne') good.finish, div_pos tp hp.time_pos,
      div_pos wp hp.ratio_pos, ?_, ht.div (gain _) hp.time_pos.ne',
      wind.div (gain _) hp.ratio_pos.ne'⟩
    apply ((gain (·.2⁻¹)).smul tv).congr'
    filter_upwards [hl] with a ha
    rw [← ha]; rfl

/-! ### Uniform caps, including after transformations -/

lemma Healthy.transform {i y} (h : Healthy P i y) {g : Gr P.D.d} (hp : g.Positive) :
    Healthy P i (g.act y) := by
  rw [Gr.act_apply]
  have rot := g.isRot_Q P.D.hd
  constructor
  · intro j k e
    simp only [Y.gap_act, Y.gap_scale] at e
    exact h.gap (smul_right_injective _ hp.lengthFactor.ne' (rot.isOrth.injective e))
  · rw [Y.kinetic_act _ rot.norm_map, Y.kinetic_scale]
    exact mul_pos (pow_pos hp.sigma _) h.kinetic

section

variable {d : ℕ} {F : Filter α} {g : α → Gr d} {G : Gr d}
    (hg : Tendsto g F (𝓝 G)) (hp : G.Positive)

include hg

lemma lim_Q : Tendsto (fun a => (g a).Q) F (𝓝 G.Q) :=
  (analyticAt_cayleyRot G.1).continuousAt.tendsto.comp hg.fst_nhds

include hp

lemma lim_time : Tendsto (fun a => (g a).timeFactor) F (𝓝 G.timeFactor) :=
  hg.snd_nhds.snd_nhds.div (hg.snd_nhds.fst_nhds.pow _) (pow_pos hp.sigma _).ne'

lemma lim_act {κ : Type} [Fintype κ] {z : α → Y κ d} {y}
    (hz : Tendsto z F (𝓝 y)) :
    Tendsto (fun a => (g a).act (z a)) F (𝓝 (G.act y)) := by
  have s := hg.snd_nhds.fst_nhds
  have t : Tendsto (fun a => (g a).lengthFactor) F (𝓝 G.lengthFactor) :=
    hg.snd_nhds.snd_nhds.div (s.pow _) (pow_pos hp.sigma _).ne'
  have h1 := tendsto_of_cd (t.prodMk_nhds (s.prodMk_nhds hz))
    (fun x => Y.scale x.1 x.2.1 x.2.2)
    (Y.cd_scale contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd)
  simp only [Gr.act_apply]
  exact tendsto_of_cd ((lim_Q hg).prodMk_nhds h1) (fun x => Y.act x.1 x.2)
    (Y.cd_act contDiffAt_fst contDiffAt_snd)

end

lemma Healthy.cap {i y} (h : Healthy P i y)
    {F : Filter α} {C : α → ℝ} (hc : Tendsto C F atTop)
    {z : α → Y P.D.Ext P.D.d} (hz : Tendsto z F (𝓝 y))
    {v : α → V P.D.d} {v₀} (hv : Tendsto v F (𝓝 v₀)) (ne : v₀ ≠ 0)
    {t : α → ℝ} {t₀} (ht : Tendsto t F (𝓝 t₀)) (tp : 0 < t₀)
    {w : α → ℝ} {w₀} (hw : Tendsto w F (𝓝 w₀)) (wp : 0 < w₀) :
    ∀ᶠ a in F, Capped P.t P.m (C a) i (z a) (v a) (t a) (w a) := by
  let m := Y.joined P.sep i
  have hm : m.Pos := Y.joined_pos P.sepMass_pos i
  have gap j j' (ne' : j ≠ j') :=
    lower hc (((Y.gap j - Y.gap j').continuous.tendsto y).comp hz).norm
      (norm_pos_iff.mpr (sub_ne_zero.mpr (h.gap.ne ne')))
  have allgap := eventually_all.mpr fun j => eventually_all.mpr fun j' =>
    eventually_all.mpr (gap j j')
  have kin := tendsto_of_cd hz (Y.kinetic m)
    (Y.cd_kinetic contDiffAt_const contDiffAt_id hm)
  have speed := sandwich hc ((((tendsto_const_nhds (x := (2 : ℝ))).mul
    (kin.sub (tendsto_const_nhds (x := (0 : ℝ))))).div_const (m i)).sqrt)
    (Real.sqrt_pos.mpr (div_pos (mul_pos zero_lt_two (sub_pos.mpr h.kinetic)) (hm i)))
  filter_upwards [upper hc hz.norm, allgap, sandwich hc tendsto_const_nhds (hm i), speed,
    sandwich hc hv.norm (norm_pos_iff.mpr ne), sandwich hc ht tp, sandwich hc hw wp]
    with _ h1 h2 h3 h4 h5 h6 h7 using ⟨h1, fun {j j'} => h2 j j', h3, h4, h5, h6, h7⟩

lemma capped (hk : Ready P k) : ∀ᶠ x in shots P k, x.bounded (P.layoutCap k) := by
  have ev : ∀ᶠ C in atTop, ∀ᶠ x in shots P k, x.bounded C := by
    refine byLimits fun u C x hc hx => ?_
    refine anyValue fun e => eventually_all.mpr fun s => anyValue fun g =>
      given fun hg => ?_
    obtain ⟨i, y, hy, hi, hz⟩ := healthy_limit hk hx (fun a => (e a).enc s)
    obtain ⟨v, t, w, ne, tp, wp, hv, ht, hw⟩ := end_limit hk hx e s
    obtain ⟨G, hG, lg⟩ := limit_in (Gr.isCompact_box _) hg
    have hp := Gr.positive_of_mem_box hG
    have ne' : G.Q v ≠ 0 := (map_eq_zero_iff _
      (G.isRot_Q P.D.hd).isOrth.injective).not.mpr ne
    have cap := (hy.transform hp).cap hc (lim_act lg hp hz)
      (lg.snd_nhds.fst_nhds.smul (tendsto_clm (lim_Q lg) hv))
      (smul_ne_zero hp.sigma.ne' ne')
      ((lim_time lg hp).mul ht) (mul_pos hp.timeFactor tp)
      (lg.snd_nhds.snd_nhds.mul hw) (mul_pos hp.zeta wp)
    filter_upwards [hi, cap] with a hai h
    rw [hai]; exact h
  obtain ⟨C, h, hC⟩ := (ev.and (eventually_ge_atTop 1)).exists
  exact select_spec (P := fun z : Ici (1 : ℝ) => P.CapWorks k z) ⟨⟨C, hC⟩, h⟩

/-! ### Compact regularity range -/

abbrev Compacts (P : Problem) (l : Leg P.D.p) :=
  {K : Set (ℝ × Y P.D.Ext P.D.d) //
    IsCompact K ∧ K ⊆ {z | l.Regular P.sep 0 z.1 z.2}}

/-- We want a compact subset of the regular locus. Letting that subset
increase (filter `atTop`), we can argue by taking limits: a regular limit
has a compact neighborhood in this locus. -/
lemma regular_leg (P : Problem) (k : Knobs) (l : Leg P.D.p) :
    ∃ K : Compacts P l, Ready P k →
      ∀ᶠ x in shots P k, ∀ e, x.L.leg e = l → ∀ g ∈ Gr.box P.D.d,
        (g.timeFactor * x.L.time e, g.act (x.L.y e.src)) ∈ K.1 := by
  have : Nonempty (Compacts P l) := ⟨⟨∅, isCompact_empty, empty_subset _⟩⟩
  have : IsDirectedOrder (Compacts P l) :=
    ⟨fun a b => ⟨⟨a.1 ∪ b.1, a.2.1.union b.2.1, union_subset a.2.2 b.2.2⟩,
      subset_union_left, subset_union_right⟩⟩
  apply Eventually.exists (f := atTop)
  apply eventually_all.mpr
  intro hk
  refine byLimits fun u K x hK hx =>
    anyValue fun e => given fun hl => anyValue fun g => given fun hg => ?_
  obtain ⟨l', t, y, good, hl', ht, hy⟩ := good_limit hk hx e
  obtain rfl : l = l' := by
    obtain ⟨a, ha, ha'⟩ := (hl.and hl').exists
    exact ha.symm.trans ha'
  obtain ⟨G, hG, lg⟩ := limit_in (Gr.isCompact_box _) hg
  have hp := Gr.positive_of_mem_box hG
  have reg := (good.regular.scale P.sepMass_pos (hp.rescale t)).act P.sepMass_pos
    (G.isRot_Q P.D.hd).norm_map
  rw [mul_zero] at reg
  let U : Set (ℝ × Y P.D.Ext P.D.d) := {z | l.Regular P.sep 0 z.1 z.2}
  have hU : U ∈ 𝓝 (G.timeFactor * t, G.act y) :=
    reg.eventually P.sepMass_pos tendsto_const_nhds tendsto_const_nhds
      tendsto_id.fst_nhds tendsto_id.snd_nhds
  obtain ⟨K₀, ⟨h₀, c⟩, sub⟩ := (compact_basis_nhds _).mem_iff.mp hU
  have tt := ((lim_time lg hp).mul ht).prodMk_nhds (lim_act lg hp hy)
  filter_upwards [hK.eventually (eventually_ge_atTop ⟨K₀, c, sub⟩), tt.eventually
    (eventually_mem_set.mpr h₀)] with _ h hz using h hz

def actual (k : Knobs) (q : P.Query) : Shot P k :=
  ⟨(P.poseRow k).1, (P.poseRow k).2, q.x.poseVar, q.song⟩

lemma tendsto_actual (hk : Ready P k) :
    Tendsto (actual k) (focus P k) (shots P k) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · let y := (P.poseRow k).1
    let v := (P.poseRow k).2
    let f (x : ℝ × ℝ) := (x.1 • (y + x.2 • v), x.1 ^ 2 • (B).z y v x.2)
    have c : Continuous f :=
      (continuous_fst.smul (continuous_const.add (continuous_snd.smul continuous_const))).prodMk
        ((continuous_fst.pow 2).smul ((hk.continuous_z hk.2).comp continuous_snd))
    refine tendsto_def.mpr fun U hU => ?_
    have ev : ∀ᶠ h in 𝓝 0, ∀ s ∈ Icc (-1) 1, f (h, s) ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro s _
      exact c.tendsto (0, s) (by simpa [f] using hU)
    filter_upwards [focus_pair, (hk.thin.comp focus_c).eventually ev] with q h e
    exact e _ (abs_le.mp h.2)
  · exact focus_pair.mono fun _ h => congrArg P.theme h.1

public lemma regular (hb : P.Blueprints) (hp : P.Posed) :
    ∃ K : Knobs → Leg P.D.p → Set (ℝ × Y P.D.Ext P.D.d),
      (∀ k l, IsCompact (K k l)) ∧
      (∀ k l, ∀ x ∈ K k l, l.Regular P.sep 0 x.1 x.2) ∧
      ∀ᶠ q in P.queries, ∀ g ∈ Gr.box P.D.d, (g.timeFactor * q.time, g.act q.y) ∈ K q.k q.leg := by
  choose K h using regular_leg P
  refine ⟨fun k l => (K k l).1, fun k l => (K k l).2.1, fun k l _ hz => (K k l).2.2 hz, ?_⟩
  refine of_focus (p := fun _ q => ∀ g ∈ Gr.box P.D.d,
    (g.timeFactor * q.time, g.act q.y) ∈ (K q.k q.leg).1) hb hp fun k hk => ?_
  filter_upwards [focus_pair, (tendsto_actual hk).eventually
    (eventually_all.mpr fun l => h k l hk)] with q hq he g hg
  obtain ⟨rfl, -⟩ := hq
  have hx := he q.leg (edge q.i) rfl g hg
  rw [src_edge] at hx
  exact hx

/-! ### The exact transfers -/

open Problem.Query

variable {q : P.Query}

public lemma gain_pos (q : P.Query) : q.gain.Pos :=
  q.song.step_pos _

public lemma gap_start (q : P.Query) (s i) :
    Y.gap i (q.startSites s) = Y.gap (Y.collapse q.site i) q.y :=
  Y.gap_split P.sepMass_pos _ _ _ _

lemma path_zero (q : P.Query) : q.path .future 0 = q.startSites .future := by
  simp [path, Side.time]

lemma wind (q : P.Query) :
    q.x.layout.winding P.sep P.κ (edge q.i) = q.ω := by
  rw [winding, src_edge]
  rfl

namespace Ready

variable (h : Ready P q.k)
include h

lemma src : q.leg.src = q.site := by
  have e := h.1.valid.src (edge q.i)
  rw [src_edge] at e
  exact e

lemma dst : q.leg.dst = q.next.site := by
  have e := h.1.valid.dst (edge q.i)
  rw [dst_edge] at e
  exact e

lemma distinct : q.site ≠ q.next.site := by
  rw [← h.src, ← h.dst]
  exact q.leg.dst_ne_src.symm

lemma step : q.leg.step P.sep q.gain q.time q.y = q.next.y := by
  obtain ⟨_, co⟩ := h.coherent
  have e := co.transfer P.D.d (w := q.song) rfl
    (P.poseRow q.k).1 (P.poseRow q.k).2 q.x.poseVar (edge q.i)
  rw [src_edge, dst_edge] at e
  simp only [Problem.Query.leg, Problem.Query.gain, Problem.Query.time, Problem.Query.y,
    next_i, next_x, Problem.Run.layout]
  exact e

lemma time_pos : 0 < q.time := by
  obtain ⟨_, co⟩ := h.coherent
  exact co.time_pos _ _

public lemma depart : q.startSites .future = q.leg.depart P.sep q.time q.y := by
  rw [Leg.depart_apply, h.src]; rfl

lemma path_one : q.path .future 1 = q.leg.arrive P.sep q.time q.y := by
  rw [path, Problem.Query.ownTime, mul_one, h.depart, Side.time, Leg.arrive_apply]

lemma path_glue : Y.scale q.gain.1⁻¹ q.gain.2⁻¹ (q.path .future 1) =
    q.next.startSites .past := by
  rw [h.path_one, Leg.scale_arrive _ P.sepMass_pos h.time_pos, h.dst, h.step,
    startSites, Problem.Query.vel, next_prev]

public lemma reverse_path (τ : ℝ) :
    q.next.path .past τ = Y.scale q.gain.1⁻¹ q.gain.2⁻¹ (q.path .future (1 - τ)) := by
  rw [path, ← h.path_glue, Problem.Query.ownTime, next_prev, Side.time]
  have eq : -(q.time / q.gain.time * τ) * q.gain.2⁻¹ = q.gain.1⁻¹ * (-q.time * τ) := by
    rw [neg_mul, mul_right_comm, ((gain_pos q).rescale_inv _).eqn,
      mul_assoc, neg_mul, mul_neg]
  rw [Y.free_scale _ eq, path, path, Side.time, Side.time, Y.free_free, Problem.Query.ownTime,
    mul_sub, neg_mul, neg_add_eq_sub]

lemma hit (s) :
    Y.gap Y.traveler (q.path s 1) = Y.gap (Y.station (q.across s).site) (q.path s 1) := by
  match s with
  | .future =>
    rw [h.path_one, Leg.gap_arrive _ P.sepMass_pos h.time_pos,
      Leg.gap_arrive _ P.sepMass_pos h.time_pos, Y.collapse_traveler,
      Y.collapse_station, h.dst, across]
  | .past =>
    have rev := reverse_path (q := q.prev) h 1
    rw [prev_next, sub_self, path_zero] at rev
    rw [rev, Y.gap_scale, Y.gap_scale, gap_start, gap_start, Y.collapse_traveler,
      Y.collapse_station, across]

lemma exact_of (pose : |q.x.poseVar| ≤ 1)
    (cap : (actual q.k q).bounded (P.layoutCap q.k)) : q.Exact := by
  obtain ⟨_, poised⟩ := h.1.strong.poised h.2
  refine ⟨h.src, h.dst, h.step, gain_pos q, h.time_pos,
    (poised q.song rfl _ pose q.i).angular, h.path_glue, h.hit, ?_, ?_⟩
  · intro s; cases s
    · exact h.distinct
    · have h' := distinct (q := q.prev) h
      rw [prev_next] at h'
      exact h'.symm
  · intro s g hg
    have hc := cap (edgeAt q.i s) s g hg
    have ha : (actual q.k q).L = q.x.layout := rfl
    rw [ha, enc_edgeAt] at hc
    rw [q.vel_eq]
    cases s <;> rw [Problem.Query.ownWind, ← wind] <;> exact hc

end Ready

public lemma focus_exact (hk : Ready P k) :
    ∀ᶠ q in focus P k, q.Exact := by
  filter_upwards [focus_pair, (tendsto_actual hk).eventually (capped hk)] with q h cap
  obtain ⟨rfl, h⟩ := h
  exact hk.exact_of h cap

end

/-!
## Fine asymptotics

Look in the limit along one leg, with design fixed and large center
index. Ordinary limits will be collinear. Here we also divide by
the transverse width, relative to a common moving line for this leg.
Recording first coordinates and divided coordinates in the limit for
each spatial vector gives a pair of real numbers: in fact only the
second coordinate is needed for the divided data, with a zero limit
in higher dimensions.
-/

/-! ### Leading and transverse limits -/

public section

/-- A shrinking transverse scale and a leading vector (nearly axis one). -/
structure Lens (D : Dim) (F : Filter α) where
  w : α → ℝ
  line : α → V D.d
  pos : ∀ᶠ a in F, 0 < w a
  thin : Tendsto w F (𝓝 0)
  line_limit : Tendsto line F (𝓝 (e0 D))

namespace Lens

variable {D : Dim} {F : Filter α} (L : Lens D F)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Pair (x : α → Fin D.d → E) (R T : E) : Prop where
  first : Tendsto (fun a => x a (i0 D)) F (𝓝 R)
  divided (i) : Tendsto (fun a => (L.w a)⁻¹ •
    (x a i - L.line a i • x a (i0 D))) F (𝓝 (e1 D i • T))

@[expose] def Vec (x : α → V D.d) (r t : ℝ) : Prop :=
  L.Pair (fun a i => x a i) r t

variable {L} {X : α → Fin D.d → E} {R T : E}

lemma Pair.map {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : α → Fin D.d → G} (h : L.Pair X R T)
    (f : α → E →L[ℝ] G) (g : E →L[ℝ] G)
    (hf : ∀ {x : α → E} {z}, Tendsto x F (𝓝 z) →
      Tendsto (fun a => f a (x a)) F (𝓝 (g z)))
    (eq : ∀ᶠ a in F, ∀ i, Y a i = f a (X a i)) :
    L.Pair Y (g R) (g T) := by
  constructor
  · exact (hf h.first).congr' (eq.mono fun _ ha => (ha _).symm)
  · intro i
    rw [← map_smul]
    refine (hf (h.divided i)).congr' ?_
    filter_upwards [eq] with a ha
    rw [ha, ha, map_smul, map_sub, map_smul]

lemma Pair.vec {x : α → V D.d} (h : L.Pair X R T) (g : E →L[ℝ] ℝ)
    (eq : ∀ a i, x a i = g (X a i)) :
    L.Vec x (g R) (g T) :=
  h.map (fun _ => g) g (fun hx => (g.continuous.tendsto _).comp hx)
    (Eventually.of_forall eq)

@[expose] def residual (L : Lens D F) (x : α → V D.d) (a : α) :=
  (L.w a)⁻¹ • (x a - x a (i0 D) • L.line a)

variable {x y : α → V D.d} {r t : ℝ}

lemma by_coord {v : V D.d} (h : ∀ i, Tendsto (fun a => x a i) F (𝓝 (v i))) :
    Tendsto x F (𝓝 v) := by
  have t := (PiLp.continuous_toLp 2 _).tendsto v.ofLp |>.comp
    (show Tendsto (fun a => (x a).ofLp) F _ from tendsto_pi_nhds.mpr h)
  exact t

lemma decompose (L : Lens D F) (x : α → V D.d) :
    ∀ᶠ a in F, x a (i0 D) • L.line a + L.w a • L.residual x a = x a := by
  filter_upwards [L.pos] with a ha
  rw [residual, smul_inv_smul₀ ha.ne', add_sub_cancel]

namespace Vec

variable (hx : L.Vec x r t)
include hx

lemma transverse : Tendsto (L.residual x) F (𝓝 (t • e1 D)) := by
  apply by_coord
  intro i
  simp only [residual, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  simpa only [smul_eq_mul, mul_comm _ t, mul_comm ((L.line _) _)] using hx.divided i

lemma limit : Tendsto x F (𝓝 (r • e0 D)) := by
  have h := ((hx.first.smul L.line_limit).add (L.thin.smul hx.transverse)).congr'
    (L.decompose x)
  rw [zero_smul, add_zero] at h
  exact h

lemma congr (eq : x =ᶠ[F] y) : L.Vec y r t :=
  ⟨hx.first.congr' (eq.mono fun _ h => by rw [h]),
    fun i => (hx.divided i).congr' (eq.mono fun _ h => by rw [h])⟩

end Vec
end Lens
end

/-! ### Lens scales -/

lemma along_L {F : Filter α} {q : α → P.Query}
    (hc : Tendsto (fun a => (q a).x.c) F atTop) :
    Tendsto (fun a => (q a).L) F atTop := by
  have n : Tendsto (fun a => (q a).n) F atTop :=
    tendsto_atTop_mono (fun a => ((q a).c_le_h).trans (q a).h_le_n) hc
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp n

lemma relief_eq (q : P.Query) :
    q.relief = (q.L ^ (-(q.k.η / 4))) ^ 2 := by
  rw [Problem.Query.relief, Real.sqrt_eq_rpow, Problem.Query.u,
    ← Real.rpow_mul q.L_pos.le, ← Real.rpow_neg q.L_pos.le,
    ← Real.rpow_mul_natCast q.L_pos.le]
  congr 1
  ring

def width (k : Knobs) (q : P.Query) :=
  (P.blueprint k).h q.x.c * (P.blueprint k).decay (edge q.i)

lemma ratio_limit {F : Filter α} {q : α → P.Query} {w : α → ℝ}
    (hc : Tendsto (fun a => (q a).x.c) F atTop)
    (he : ∀ᶠ a in F, (q a).k = k)
    (hw : ∀ᶠ a in F, (q a).L ^ (-(k.η / 4)) ≤ w a) :
    Tendsto (fun a => (q a).relief / w a) F (𝓝 0) := by
  have rel : ∀ᶠ a in F, (q a).relief / w a ∈ Icc 0 ((q a).L ^ (-(k.η / 4))) := by
    filter_upwards [he, hw] with a ha wa
    rw [relief_eq, ha]
    have p := Real.rpow_pos_of_pos (q a).L_pos (-(k.η / 4))
    have wp := p.trans_le wa
    exact ⟨(div_pos (pow_pos p _) wp).le,
      (div_le_iff₀ wp).mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left wa p.le)⟩
  have kp : 0 < k.η / 4 := div_pos (k.lo_pos _) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop kp).comp (along_L hc))
    (rel.mono fun _ h => h.1) (rel.mono fun _ h => h.2)

namespace Ready

variable (hk : Ready P k)
include hk

lemma width_base :
    ∀ᶠ q in focus P k, q.L ^ (-(k.η / 4)) ≤ width k q := by
  filter_upwards [focus_pair] with q h
  have hx := hk.1.strong.width q.song (congrArg P.theme h.1) (edge q.i) .future
  rw [Edge.enc_future, src_edge] at hx
  exact hx

lemma width_next :
    ∀ᶠ q in focus P k, q.next.L ^ (-(k.η / 4)) ≤ width k q := by
  filter_upwards [focus_pair] with q h
  have hx := hk.1.strong.width q.song (congrArg P.theme h.1) (edge q.i) .past
  rw [Edge.enc_past, dst_edge] at hx
  exact hx

lemma width_pos : ∀ᶠ q in focus P k, 0 < width k q :=
  hk.width_base.mono fun q h => (Real.rpow_pos_of_pos q.L_pos _).trans_le h

lemma decay (n : ℕ) :
    Tendsto (fun q => (q.h : ℝ) ^ n * width k q) (focus P k) (𝓝 0) := by
  let r := (B).rate
  obtain ⟨C, _, hu⟩ := hk.1.valid.uniform
  have hr : r ∈ Ioo 0 1 := hk.1.valid.rate
  have key (q : P.Query) : width k q ≤ (C / r) * r ^ q.h := by
    let e := edge q.i
    have n' : q.h ≤ q.x.c + e.i + 1 := by
      suffices q.song.h e.src ≤ q.song.c + e.i + 1 by
        rwa [show e.src = q.i from src_edge _] at this
      unfold Edge.src; split
      · rw [Song.h_near]; exact Nat.le_succ _
      · rw [Song.h_far, Song.h_near]
    calc
      _ ≤ r ^ q.x.c * (C * r ^ e.i) :=
        mul_le_mul (hk.1.valid.width _).2 (hu.decay e).2 (hu.decay e).1
          (pow_nonneg hr.1.le _)
      _ = (C / r) * r ^ (q.x.c + e.i + 1) := by
        rw [pow_succ, mul_comm _ r, ← mul_assoc _ r, div_mul_cancel₀ _ hr.1.ne',
          pow_add, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.1.le hr.2.le n') (div_nonneg hu.coef.le hr.1.le)
  have th : Tendsto Problem.Query.h (focus P k) atTop :=
    tendsto_atTop_mono Problem.Query.c_le_h focus_c
  have t := ((tendsto_pow_const_mul_const_pow_of_lt_one n hr.1.le hr.2).comp th).const_mul (C / r)
  simp only [Function.comp_apply, mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact hk.width_pos.mono fun q h => mul_nonneg (by positivity) h.le
  · exact Eventually.of_forall fun q =>
      (mul_le_mul_of_nonneg_left (key q) (by positivity)).trans_eq (mul_left_comm ..)

end Ready

/-! ### Extracting both limits -/

/-- Fine asymptotics at departure of a (possibly varying) leg.
We get limits on axis one and divided limits on axis two.
The `relief` fields ensure the requested clearance is small compared
to the width of this leg, while `decay` says the width is small
enough for the off-line estimate. -/
public structure View (F : Filter α) (q : α → P.Query) where
  L : Lens P.D F
  l : Leg P.D.p
  t : ℝ
  R : SiteRow P.D.Ext
  T : SiteRow P.D.Ext
  test : l.GoodTest P.sep t R T
  g : Gain
  pos : g.Pos
  gain : ∀ᶠ a in F, (q a).gain = g
  leg : ∀ᶠ a in F, (q a).leg = l
  time : Tendsto (fun a => (q a).time) F (𝓝 t)
  row : L.Pair (fun a => (q a).y) R T
  ok : ∀ᶠ a in F, (q a).Exact
  ready : ∀ᶠ a in F, Ready P (q a).k
  relief : Tendsto (fun a => (q a).relief / L.w a) F (𝓝 0)
  relief' : Tendsto (fun a => (q a).next.relief / L.w a) F (𝓝 0)
  decay : Tendsto (fun a => ((q a).h : ℝ) ^ 25 * L.w a) F (𝓝 0)
  hint (f : Bool) : ∀ᶠ a in F,
    P.hint (q a).k (P.poseRow (q a).k).1 f (q a).song (q a).i =
      orderHint P.D (Y.joined P.sep l.src) l.src R T f

local notation "Y₀" => Prod.fst (P.poseRow k)
local notation "V₀" => Prod.snd (P.poseRow k)

section

variable (k) (q : P.Query)

def small := (B).h q.x.c
def x := Y₀ + q.x.poseVar • V₀
def z := (B).z Y₀ V₀ q.x.poseVar
def e := edge q.i

def data := testData B P.sep (x k q) q.song.tape (e q)
def tail := (B).tail P.sep q.song.tape (e q) .future
def main := (B).main (e q).side

/-- Line used for division, given just by the rank-one terms. -/
def line : V P.D.d := WithLp.toLp 2 fun i =>
  if i.val = 0 then 1
  else if i.val = 1 then small k q * main k q (x k q)
  else small k q ^ 2 * main k q (z k q)

variable {k q} (hk : Ready P k) (he : q.k = k)
include he

lemma first : q.y (i0 P.D) = (data k q).2.1 := by
  subst k
  simp only [Problem.Query.y, Problem.Run.layout, Blueprint.play, Blueprint.tip,
    Blueprint.assemble, i0, ↓reduceIte]
  rfl

include hk

lemma divided (hw : 0 < width k q) (i : Fin P.D.d) :
    (width k q)⁻¹ • (q.y i - line k q i • q.y (i0 P.D)) =
    if i.val = 0 then 0
    else if i.val = 1 then (data k q).2.2
    else small k q • (tail k q (z k q)).1 := by
  let M := (B).full P.sep q.song.tape (e q) .future
  have eq : q.y i = (if i.val = 0 then (data k q).2.1
      else if i.val = 1 then small k q • (M (x k q)).1
      else small k q ^ 2 • (M (z k q)).1) := by
    subst k
    unfold Problem.Query.y Problem.Run.layout Blueprint.play Blueprint.tip Blueprint.assemble
    dsimp only
    split
    · rfl
    split <;> rfl
  obtain ⟨_, hc⟩ := hk.coherent
  have splitM y : (M y).1 = main k q y • (data k q).2.1 +
      (B).decay (e q) • (tail k q y).1 :=
    congrArg Prod.fst (hc.decomp _ _ _ _)
  have w : small k q * (B).decay (e q) = width k q := rfl
  have w' : small k q ^ 2 * (B).decay (e q) = width k q * small k q := by
    rw [sq, mul_right_comm, w]
  rw [first he, eq]
  simp only [line, WithLp.ofLp_toLp]
  split
  · rw [one_smul, sub_self, smul_zero]
  split
  · rw [splitM, smul_add, smul_smul, smul_smul, add_sub_cancel_left, w,
      inv_smul_smul₀ hw.ne']
    rfl
  · rw [splitM, smul_add, smul_smul, smul_smul, add_sub_cancel_left, w', mul_smul,
      inv_smul_smul₀ hw.ne']

lemma pose (hs : |q.x.poseVar| ≤ 1) (f) :
    P.hint q.k (P.poseRow q.k).1 f q.song q.i =
      let i := ((B).leg (e q)).src
      orderHint P.D (Y.joined P.sep i) i (data k q).2.1 (data k q).2.2 f := by
  have h := ((hk.1.strong.clears hk.2).poseHint P.D hs q.song.tape (edge q.i) f).symm
  apply Eq.trans _ h
  rw [hk.1.valid.src, src_edge, he]
  rfl

end

section

variable {u : Ultrafilter α} {q : α → P.Query} (hk : Ready P k)
    (hq : Tendsto q u (focus P k))

include hk hq

lemma line_tail :
    Tendsto (fun a => line k (q a)) u (𝓝 (e0 P.D)) ∧
    Tendsto (fun a => small k (q a) • (tail k (q a) (z k (q a))).1) u (𝓝 0) := by
  have thin : Tendsto (fun a => small k (q a)) u (𝓝 0) :=
    hk.thin.comp (focus_c.comp hq)
  have seg : ∀ᶠ a in u, (q a).x.poseVar ∈ Icc (-1) 1 :=
    (hq.eventually focus_pair).mono fun _ h => abs_le.mp h.2
  obtain ⟨s, -, ts⟩ := limit_in isCompact_Icc seg
  have tx : Tendsto (fun a => x k (q a)) u (𝓝 (Y₀ + s • V₀)) :=
    tendsto_const_nhds.add (ts.smul tendsto_const_nhds)
  have tz : Tendsto (fun a => z k (q a)) u (𝓝 ((B).z Y₀ V₀ s)) :=
    ((hk.continuous_z hk.2).tendsto s).comp ts
  constructor
  · obtain ⟨side, hs⟩ := limit_finite u fun a => (e (q a)).side
    have tm : Tendsto (fun a => main k (q a)) u (𝓝 ((B).main side)) :=
      tendsto_const_nhds.congr' (hs.mono fun _ h => congrArg (B).main h.symm)
    refine Lens.by_coord fun i => ?_
    simp only [line, WithLp.ofLp_toLp, e0, axis_apply, eq_comm (a := 0) (b := i.val)]
    split
    · exact tendsto_const_nhds
    split
    · simpa only [zero_mul] using thin.mul (tendsto_clm tm tx)
    · simpa only [sq, zero_mul] using (thin.pow 2).mul (tendsto_clm tm tz)
  · obtain ⟨A, hA⟩ := hk.tail_limit u (fun a => (q a).song.tape) (fun a => e (q a))
    change Tendsto (fun a => tail k (q a)) _ _ at hA
    simpa only [zero_smul] using thin.smul (tendsto_clm hA tz).fst_nhds

/-- Leading and transverse limits with good tests, along the ultrafilter. -/
public lemma Ready.view : Nonempty (View u q) := by
  have pair := hq.eventually focus_pair
  have ke := pair.mono fun _ h => h.1
  have theme := ke.mono fun _ h => congrArg P.theme h
  obtain ⟨l, t, R, T, test, hl, tt⟩ := hk.test_limit (pair.mono fun _ h => h.2)
    (fun a => (q a).song.tape) (fun a => e (q a))
  change Tendsto (fun a => data k (q a)) _ _ at tt
  obtain ⟨g, pos, hg⟩ := gain_limit (w := fun a => (q a).song) theme (fun a => e (q a))
  obtain ⟨line_limit, tail_limit⟩ := line_tail hk hq
  have wp := hq.eventually hk.width_pos
  have thin : Tendsto (fun a => width k (q a)) u (𝓝 0) := by
    simpa only [Function.comp_def, pow_zero, one_mul] using (hk.decay 0).comp hq
  have hc := focus_c.comp hq
  have rel := ratio_limit hc ke (hq.eventually hk.width_base)
  have rel' := ratio_limit (q := fun a => (q a).next) hc ke (hq.eventually hk.width_next)
  exact ⟨{
    L := ⟨fun a => width k (q a), fun a => line k (q a), wp, thin, line_limit⟩
    l := l, t := t, R := R, T := T, test := test, g := g, pos := pos
    gain := hg
    leg := by
      filter_upwards [ke, hl] with a ha h
      subst k
      exact h
    time := tt.fst_nhds.congr' (ke.mono fun a ha => by subst k; rfl)
    row := by
      constructor
      · exact tt.snd_nhds.fst_nhds.congr' (ke.mono fun a ha => (first ha).symm)
      · intro i
        have h := (ke.and wp).mono fun a ha => (divided hk ha.1 ha.2 i).symm
        refine Tendsto.congr' h ?_
        simp only [e1, axis_apply, eq_comm (a := 1) (b := i.val)]
        split
        · rename_i hi
          rw [hi, ite_eq_right (by decide), zero_smul]
          exact tendsto_const_nhds
        split
        · rw [one_smul]
          exact tt.snd_nhds.snd_nhds
        · rw [zero_smul]
          exact tail_limit
    ok := hq.eventually (focus_exact hk)
    ready := ke.mono fun a ha => by subst k; exact hk
    relief := rel
    relief' := rel'
    decay := (hk.decay 25).comp hq
    hint f := by
      filter_upwards [pair, hl, eventually_orderHint P.D test.src tt.snd_nhds.fst_nhds
        tt.snd_nhds.snd_nhds f] with a ha hl hh
      exact Eq.trans (pose hk ha.1 ha.2 f) (by rw [hl]; exact hh)
  }⟩

end

/-! ### Consequences: both limits for the spatial vectors -/

public section

namespace View

variable {F : Filter α} {q : α → P.Query} (v : View F q)

lemma src : ∀ᶠ a in F, (q a).site = v.l.src := by
  filter_upwards [v.ok, v.leg] with a h hl
  rw [← h.src, hl]

lemma dst : ∀ᶠ a in F, (q a).next.site = v.l.dst := by
  filter_upwards [v.ok, v.leg] with a h hl
  rw [← h.dst, hl]

lemma gap (j) :
    v.L.Vec (fun a => Y.gap j (q a).y) (SiteRow.gap j v.R) (SiteRow.gap j v.T) :=
  v.row.vec _ (fun _ => Y.gap_row _ _)

lemma mom (j) :
    v.L.Vec (fun a => Y.mom j (q a).y) (SiteRow.mom j v.R) (SiteRow.mom j v.T) :=
  v.row.vec _ (fun _ => Y.mom_row _ _)

lemma split_speed :
    v.L.Vec (fun a => (q a).vel .future)
      (v.l.splitVS P.sep v.t v.R) (v.l.splitVS P.sep v.t v.T) := by
  apply v.row.map (fun a => v.l.splitVS P.sep (q a).time)
  · intro _ _ hx
    exact tendsto_of_cd (v.time.prodMk_nhds hx) (fun z => v.l.splitVS P.sep z.1 z.2)
      (v.l.cd_splitVS contDiffAt_const contDiffAt_fst contDiffAt_snd
        P.sepMass_pos v.test.time_pos)
  · filter_upwards [v.leg] with a h i
    rw [Problem.Query.vel, Leg.splitV_row, h]

lemma end_speed :
    v.L.Vec (fun a => (q a).next.vel .past)
      (v.g.2⁻¹ * v.l.endVS v.t v.R) (v.g.2⁻¹ * v.l.endVS v.t v.T) := by
  apply v.row.map (fun a => v.g.2⁻¹ • v.l.endVS (q a).time)
    (v.g.2⁻¹ • v.l.endVS v.t)
  · intro _ _ hx
    exact (tendsto_const_nhds (x := v.g.2⁻¹)).mul (tendsto_of_cd (v.time.prodMk_nhds hx)
      (fun z => v.l.endVS z.1 z.2)
      (v.l.cd_endVS contDiffAt_fst contDiffAt_snd v.test.time_pos))
  · filter_upwards [v.leg, v.gain] with a h hg i
    rw [Problem.Query.vel, Problem.Query.next_prev, PiLp.smul_apply,
      Leg.endV_row, h, hg]
    rfl

abbrev R' := v.l.departS P.sep v.t v.R
abbrev T' := v.l.departS P.sep v.t v.T

lemma start : v.L.Pair (fun a => (q a).startSites .future) v.R' v.T' := by
  apply v.row.map (fun a => v.l.departS P.sep (q a).time) (v.l.departS P.sep v.t)
  · intro _ _ hx
    exact tendsto_of_cd (v.time.prodMk_nhds hx) (fun z => v.l.departS P.sep z.1 z.2)
      (v.l.cd_departS contDiffAt_const contDiffAt_fst contDiffAt_snd
        P.sepMass_pos v.test.time_pos)
  · filter_upwards [v.ready, v.leg] with a h hl i
    rw [h.depart, hl, Leg.depart_row _ P.sepMass_pos]

lemma start_vel (i) :
    v.L.Vec (fun a => Y.vel P.sep ((q a).startSites .future) i)
      (SiteRow.vel P.sep i v.R') (SiteRow.vel P.sep i v.T') :=
  v.start.vec _ (fun _ => Y.vel_row _ _ _)

lemma start_pos (i) :
    v.L.Vec (fun a => Y.pos P.sep ((q a).startSites .future) i)
      (SiteRow.pos P.sep i v.R') (SiteRow.pos P.sep i v.T') :=
  v.start.vec _ (fun _ => Y.pos_row _ _ _)

lemma velocity (i j) :
    v.L.Vec (fun a => Y.vel P.sep ((q a).startSites .future) i -
        Y.vel P.sep ((q a).startSites .future) j)
      (SiteRow.vel P.sep i v.R' - SiteRow.vel P.sep j v.R')
      (SiteRow.vel P.sep i v.T' - SiteRow.vel P.sep j v.T') := by
  apply v.start.vec (SiteRow.vel P.sep i - SiteRow.vel P.sep j)
  intro a n
  rw [PiLp.sub_apply, Y.vel_row, Y.vel_row]
  rfl

lemma separation (i j) :
    v.L.Vec (fun a => Y.gap i ((q a).startSites .future) -
        Y.gap j ((q a).startSites .future))
      (SiteRow.gap i v.R' - SiteRow.gap j v.R')
      (SiteRow.gap i v.T' - SiteRow.gap j v.T') := by
  apply v.start.vec (SiteRow.gap i - SiteRow.gap j)
  intro a n
  rw [PiLp.sub_apply, Y.gap_row, Y.gap_row]
  rfl

lemma rel_pos (i) :
    v.L.Vec (fun a => Y.relPos (q a).site (q a).y i)
      (SiteRow.relPos v.l.src i v.R) (SiteRow.relPos v.l.src i v.T) := by
  have hx := v.row.vec _ (x := fun a => Y.relPos v.l.src (q a).y i)
    (fun _ => Y.relPos_row _ _ _)
  exact hx.congr (v.src.mono fun _ h => by dsimp only; rw [h])

abbrev joined := Y.joined P.sep v.l.src

lemma rel_vel (i) :
    v.L.Vec (fun a => Y.relVel (Y.joined P.sep (q a).site) (q a).site (q a).y i)
      (SiteRow.relVel v.joined v.l.src i v.R) (SiteRow.relVel v.joined v.l.src i v.T) := by
  have hx := v.row.vec _ (x := fun a => Y.relVel v.joined v.l.src (q a).y i)
    (fun _ => Y.relVel_row _ _ _ _)
  exact hx.congr (v.src.mono fun _ h => by dsimp only; rw [h])

end View
end
end OAI.MathematicalPhysics.NewtonianGravity.One.Layout
