module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Ride
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# The shaft: down the E side of the chamber

This stage extends arbitrarily far back. Use a shaft of strict radial
margin: the chart can see a rim too, but we don't ask for openness
at that rim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions

namespace Bridge.OK

open SmoothBranching.World

attribute [local irreducible] CdWithinAt

variable {z : Bridge} (h : z.OK) {p : V 4} {i : ℕ}
include h

lemma shaft_closed : IsClosed z.a.trim.ann :=
  (h.each 0).trim.closed_ann

lemma profile : z.a.c.h.Basic 2 (Iic 0) := (h.each 0).horizon

lemma here (i) (hp : p ∈ z.a.trim.ann) :
    z.shaft.o.e i p ∈ (z.film.S i).E ∩ (z.film.S i).W :=
  let ⟨⟨e, _⟩, w⟩ := (h.each i).incidence.roomE (Panel.switch_core hp)
  ⟨e, w⟩

lemma pre (i) : z.shaft.o.pre i = z.a.trim.phys :=
  Set.ext fun _ =>
    ⟨fun ⟨m, r⟩ => ⟨m.1, ((retained (h.here i m)).trans ((h.each i).incidence.chamber m)).mp r⟩,
      fun hp =>
        let m := z.a.trim.phys_subset hp
        ⟨m, ((retained (h.here i m)).trans ((h.each i).incidence.chamber m)).mpr hp.2⟩⟩

lemma shaft_mark (i) : z.shaft.o.mark i = Setup.horizonE z.a := by
  ext p
  constructor
  · rintro ⟨hp, no⟩
    refine ⟨hp.1, hp.2.eq_or_lt.resolve_right (fun g => ?_)⟩
    exact no (((h.pre i).symm.subset ⟨hp.1, g⟩).2)
  · rintro ⟨ht, hz⟩
    have m : p ∈ z.a.trim.ann := ⟨ht, hz.le⟩
    exact ⟨m, fun r => hz.not_lt ((h.pre i).subset ⟨m, r⟩).2⟩

omit h in lemma mid (p : V 4) (s : rad (sp p) ∈ Ioo rim stop) :
    ∀ᶠ q in 𝓝 p, rad (sp q) ∈ Ioo rim stop :=
  (continuous_rad.comp continuous_sp).continuousAt.eventually (isOpen_Ioo.mem_nhds s)

lemma dense (hp : p ∈ z.a.trim.ann) : p ∈ closure z.a.trim.phys := by
  rcases hp.2.lt_or_eq with neg | e
  · exact subset_closure ⟨hp.1, neg⟩
  have s := h.profile.inside hp.1.1 e
  let f (r : ℝ) := tx (p 0) (r • SmoothBranching.angle (sp p))
  have ct : Continuous f := continuous_const.tx (continuous_id.smul continuous_const)
  have q : f (rad (sp p)) = p := by unfold f; rw [rad_smul_angle, tx_sp]
  have hy : Tendsto f (𝓝[<] (rad (sp p))) (𝓝 (f (rad (sp p)))) :=
    (ct.tendsto _).mono_left nhdsWithin_le_nhds
  rw [q] at hy
  refine mem_closure_of_tendsto hy ?_
  filter_upwards [Ioo_mem_nhdsLT s.1, hy.eventually (mid p s)] with r hr s'
  refine ⟨⟨hp.1.1, s'.1.le, s'.2.le⟩, ?_⟩
  have pos := rim_pos.trans hr.1
  unfold f
  rw [RadGraph.gap_tx, rad_smul, rad_angle, abs_of_pos pos, mul_one,
    angle_smul pos, angle_angle]
  exact sub_neg.mpr (hr.2.trans_eq (sub_eq_zero.mp e))

/-- Each single frame: compactness prevents specks from
disappearing deeper and deeper down the shaft. -/
lemma speck_compact (i) : IsCompact (z.shaft.o.speck i) := by
  let r := h.each i
  let K := z.film.K i ∩ (z.u i).second
  let e := (z.u i).rearChart
  have eq : z.shaft.o.speck i = e.symm '' K := by
    ext p
    constructor
    · rintro ⟨m, k⟩
      exact ⟨_, ⟨k, mem_image_of_mem (z.u i).rear m⟩, e.left_inv (r.src_e m)⟩
    · rintro ⟨_, ⟨k, p, m, rfl⟩, rfl⟩
      change e.symm (e p) ∈ _
      rw [e.left_inv (r.src_e m)]
      exact ⟨m, k⟩
  rw [eq]
  have hK : IsCompact K := (h.valid.compact i).inter_right r.closed_second
  refine hK.image_of_continuousOn (e.symm.continuousOn.mono ?_)
  rintro _ ⟨_, p, m, rfl⟩
  exact e.mapsTo (r.src_e m)

variable [Lor.PathTheory]

lemma shaft_good (i) (hp : p ∈ z.a.trim.ann) (s : rad (sp p) ∈ Ioo rim stop) :
    z.shaft.o.Good z.shaft.side i p := by
  let r := h.each i
  obtain ⟨_, sub, j⟩ := r.e_margin
  obtain ⟨e, w⟩ := h.here i hp
  refine
    { here := hp
      side_mem := hp.1.1
      dense := by rw [h.pre]; exact h.dense hp
      maps := ⟨.inl e, w⟩
      cd := (j.cdAt (sub hp)).of_le (by decide)
      det := j.det p (sub hp)
      nbd := fun m => ?_ }
  have phys := r.trim.neigh_phys ((h.pre i).subset ⟨hp, m⟩)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [eventually_nhdsWithin_iff.mp phys, mid p s] with q w sq t
  exact z.a.trim.phys_subset (w ⟨t, sq.1.le, sq.2.le⟩)

lemma metric (i) (hp : p ∈ z.a.trim.ann) :
    (z.shaft.o.met i).cone =ᶠ[𝓝 p] (Lor.ofSlice z.a.c.repaired).cone :=
  let r := h.each i
  let ⟨_, sub, j⟩ := r.e_margin
  mem_of_superset (j.isOpen.mem_nhds (sub hp)) (fun _ m => j.cone _ m)

lemma shaft_cone (i) (hp : p ∈ z.a.trim.ann) :
    (z.shaft.o.met i).cone p = Cone.ofSlice (z.a.c.ge p) :=
  let ⟨_, _, c⟩ := (h.each i).cert
  (h.metric i hp).self_of_nhds.trans (congrArg Cone.ofSlice (c.agrees hp.1 hp.2))

/-! ## Riding -/

omit [Lor.PathTheory] in lemma cont {m t} (hm : rad m = 1) (ht : t ∈ z.shaft.T) :
    ContinuousAt (Function.uncurry (z.shaft.ray 0)) (m, t) :=
  (h.profile.cd_cyl ht hm).continuousAt.comp
    (f := Prod.swap) (x := (m, t)) (continuousAt_snd.prodMk continuousAt_fst)

omit [Lor.PathTheory] in lemma inside (m : p ∈ z.shaft.o.mark i) :
    rad (sp p) ∈ Ioo rim stop :=
  let ⟨t, e⟩ := (h.shaft_mark i).subset m
  h.profile.inside t.1 e

public lemma shaft_sound [Pulse.Old.AddressAPI] : z.shaft.Sound where
  interval := ordConnected_Iic
  last := ⟨le_refl (0:ℝ), fun _ m => m⟩
  unit := (h.each 0).fold_unit h.angle
  bij i := by rw [h.shaft_mark]; exact (h.each i).bijE
  cont
    | (_, _), w => (h.cont w.1 w.2).continuousWithinAt
  causal hm := by
    refine ((h.each 0).pathE hm).change ?_
    intro t ht v w
    have m := Setup.horizonE_sub ((h.each 0).bijE.mapsTo (mk_mem_prod hm ht))
    rw [Lor.causal, h.shaft_cone 0 m]
    exact w
  along a u hm ht _ := (h.cont hm ht).tendsto.comp (a.prodMk_nhds u)
  proper m t :=
    let ht := (tendsto_pi_nhds.mp t) 0
    ⟨_, isClosed_Iic.mem_of_tendsto ht (m.mono fun _ w => w.2), ht⟩
  end_val _ := rfl
  end_neg _ _ lt := lt
  cap _ := .of_forall fun _ => .rfl
  midst {m t} _ mid := by
    have ct : Tendsto (fun p : V 4 => p 0) (𝓝 (z.shaft.ray 0 m t)) (𝓝 t) :=
      (continuous_apply _).continuousAt
    exact ct (mem_interior_iff_mem_nhds.mp mid)
  good m := h.shaft_good _ m.1 (h.inside m)
  fits hp _ hy m :=
    (m.and (hy.eventually (mid _ (h.inside hp)))).mono
      fun _ w => h.shaft_good _ (h.shaft_closed.closure_subset w.1) w.2
  look hp := Objective.converges_of_fixed h.valid (h.shaft_good _ hp.1 (h.inside hp))
    (fun i _ p => (h.metric 0 p).trans (h.metric i p).symm)

end Bridge.OK

/-!
## Deep in the shaft

Suppose there are limiting specks along the bad generator at arbitrarily
deep macroscopic cuts. We run the local marker observation again, this time
in windows drifting to infinite depth. Partners are what give us cleanliness
in **all** such windows. Now the specks may occupy more than one generator;
we will finish with the sheet version of the local obstruction, using
expansion of the echo horizon. To find an earliest speck for this, we first
get an isolation estimate uniform over the drifts.
-/

open SmoothBranching.World
attribute [local irreducible] CdWithinAt
set_option genSizeOf false
set_option genInjectivity false

structure Venture where
  z : Bridge
  ok : z.OK
  ρ : ℝ
  g : V 4 → Mat 4 4
  h : Graph.Horizon
  echo : Law.Echo ρ z.a.c g h
  bad : rad z.shaft.bad = 1
  safe : z.shaft.Safe
  rolling : z.shaft.Rolling

namespace Venture
variable (v : Venture)

abbrev c := v.z.a.c
abbrev o := v.z.shaft.o

/-! ### Drifting windows -/

def shift (k : ℕ) (p : V 4) : V 4 := tx (Law.seam v.c k) 0 + p
def mag (k : ℕ) : ℝ := (Law.unit v.ρ v.c k ^ 2)⁻¹
def G (k : ℕ) := Law.gWin v.ρ v.c k
def lensAt (n : ℕ → ℕ) : Objective v.z.film where
  cell i := v.shift (n i) ⁻¹' v.o.cell i
  e i := v.o.e i ∘ v.shift (n i)

variable {p : V 4} {n : ℕ → ℕ}

lemma pos k : 0 < v.mag k := inv_pos.mpr (pow_pos (Real.exp_pos _) _)

lemma time (k p) : v.shift k p 0 = Law.seam v.c k + p 0 := rfl
lemma space (k p) : sp (v.shift k p) = sp p := by rw [shift, sp_add, sp_tx, zero_add]

lemma past (p : V 4) :
    ∀ᶠ q : ℕ × V 4 in atTop ×ˢ 𝓝 p, v.shift q.1 q.2 0 < 0 :=
  let hs : Tendsto (Law.seam v.c) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const v.echo.time)
  let ht := (continuous_apply (0 : Fin 4) (A := fun _ => ℝ)).tendsto p
  ((hs.comp tendsto_fst).atBot_add (ht.comp tendsto_snd)).eventually (eventually_lt_atBot 0)

lemma jac_shift (k p) : jac (flat 4) (flat 4) (v.shift k) p = 1 := by
  unfold shift
  rw [← jac_id (M := flat 4) (x := p), jac_flat, jac_flat, fderiv_const_add]
  rfl

lemma turn (k p) : Turn (v.shift k) p :=
  ⟨cdAt_flat_iff.mpr (contDiffAt_const.add contDiffAt_id),
   by rw [v.jac_shift, Matrix.det_one]; exact one_ne_zero⟩

/-- With a strict radial margin and below the top. -/
def Room (k : ℕ) (p : V 4) : Prop :=
  rad (sp p) ∈ Ioo rim stop ∧ v.shift k p 0 < 0

lemma Room.openAt {k} (rp : v.Room k p) : ∀ᶠ q in 𝓝 p, v.Room k q :=
  ((continuous_rad.comp continuous_sp).continuousAt.eventually (isOpen_Ioo.mem_nhds rp.1)).and
    (((continuous_apply _).continuousAt.comp (v.turn k p).cd.continuousAt).eventually
      (gt_mem_nhds rp.2))

lemma inside (m : v.h.gap p = 0) : sp p ∈ annulus :=
  let ⟨l, u⟩ := v.echo.horizon.inside (mem_univ _) m
  ⟨l.le, u.le⟩

lemma room (m : v.h.gap p = 0) :
    ∀ᶠ q : ℕ × V 4 in atTop ×ˢ 𝓝 p, v.Room q.1 q.2 :=
  (tendsto_snd.eventually ((continuous_rad.comp continuous_sp).continuousAt.eventually
    (isOpen_Ioo.mem_nhds (v.echo.horizon.inside (mem_univ _) m)))).and (v.past p)

lemma cone (p) (hp : sp p ∈ annulus) :
    Tendsto (fun q : ℕ × V 4 => Cone.ofSlice (v.G q.1 q.2)) (atTop ×ˢ 𝓝 p)
      (𝓝 (Cone.ofSlice (v.g p))) := by
  refine (v.echo.metric p hp).tendsto.cone_ofSlice (v.echo.slice p) ?_
  obtain ⟨_, _, c⟩ := (v.ok.each 0).cert
  filter_upwards [v.past p] with q t using
    ((c.reg_ge _ t.le).2.self_of_nhds.smul (v.pos q.1)).isSymm

section
variable [Lor.PathTheory]

lemma works {i} (rp : v.Room (n i) p) (hp : p ∈ closure ((v.lensAt n).cell i)) :
    (v.lensAt n).Good univ i p ∧
      (((v.lensAt n).met i).cone p).scale (v.mag (n i)) = Cone.ofSlice (v.G (n i) p) := by
  have t := v.turn (n i) p
  have m := v.ok.shaft_closed.closure_subset (t.closure.mp hp)
  have g := v.ok.shaft_good i m (by rw [v.space]; exact rp.1)
  constructor
  · obtain ⟨a, b, c, d, e, f, j⟩ := g.zoom t (small := univ) <|
      (Room.openAt v rp).mono fun _ w => iff_of_true w.2.le (mem_univ _)
    exact ⟨a, b, c, d, e, f, j⟩
  · have eq : ((v.lensAt n).met i).cone p =
        ((v.o.met i).cone (v.shift (n i) p)).pull
          (jac (flat 4) (flat 4) (v.shift (n i)) p) :=
      (g.zoom_met t).self_of_nhds
    rw [eq, v.jac_shift, Cone.pull_one, v.ok.shaft_cone i m]
    exact (Cone.ofSlice_smul (v.pos _) _).symm

lemma limit [Barrier.LocalAPI] (hn : Tendsto n beam atTop) (m : v.h.gap p = 0)
    (hit : p ∈ trace (v.lensAt n).speck) :
    Barrier.Limit lens (fun i => ((v.lensAt n).met i).scale (v.mag (n i)))
      (v.lensAt n).speck (Lor.ofSlice v.g) p := by
  have fits : (v.lensAt n).Fits p univ := fun y hy h =>
    (h.and ((hn.prodMk hy).eventually (v.room m))).mono fun _ ⟨mi, r⟩ => (v.works r mi).1
  refine fits.limit v.ok.valid hit (v.echo.slice p).good (fun _ => v.pos _) ?_
  intro y hy h
  have a := v.inside m
  have tracks : Tracks (fun i => Lor.ofSlice (v.G (n i))) y (Lor.ofSlice v.g) p :=
    let c := (v.cone p a).comp (hn.prodMk hy)
    let j := (((v.echo.metric p a).reindex hn).of_le (by decide)).tendsJet (n := 1) hy
    ⟨c, j⟩
  refine tracks.congr ?_ .rfl
  filter_upwards [h, (hn.prodMk hy).eventually (v.room m)] with i mi r
  have good := (v.works r (subset_closure mi.1)).1
  have cell := good.nbd (v.ok.valid.sub i mi.2)
  rw [nhdsWithin_univ] at cell
  filter_upwards [cell, Room.openAt v r] with q mq rq using (v.works rq (subset_closure mq)).2.symm

end

/-! ### Seeing the profile, with clean markers -/

lemma nz (a : sp p ∈ annulus) : sp p ≠ 0 :=
  rad_pos_iff.mp (rim_pos.trans_le a.1)

lemma gap_limit {y : ℕ → V 4} (hn : Tendsto n beam atTop) (hy : Tendsto y beam (𝓝 p))
    (a : sp p ∈ annulus) :
    Tendsto (fun i => v.c.h.gap (v.shift (n i) (y i))) beam (𝓝 (v.h.gap p)) := by
  have b := (RadGraph.cd_base (k := 0) (nz a)).continuousAt.tendsto.comp hy
  have r := (v.echo.radius (RadGraph.base p) (rad_angle _)).tendsto.comp (hn.prodMk b)
  refine ((((continuous_rad.comp continuous_sp).tendsto p).comp hy).sub r).congr ?_
  intro i
  rw [RadGraph.gap, RadGraph.base, v.space]
  rfl

lemma profile (hn : Tendsto n beam atTop) (m : p ∈ trace (v.lensAt n).mark) :
    v.h.gap p = 0 := by
  obtain ⟨y, hy, m⟩ := m
  have a : sp p ∈ annulus := by
    refine isCompact_annulus.isClosed.mem_of_tendsto ((continuous_sp.tendsto p).comp hy) ?_
    filter_upwards [m] with i m
    change sp (y i) ∈ _
    rw [← v.space (n i)]
    exact m.1.1.2
  exact tendsto_nhds_unique_of_eventuallyEq (v.gap_limit hn hy a) tendsto_const_nhds
    (m.mono fun _ m => ((v.ok.shaft_mark _).subset m).2)

/-- Each prescribed deep angle comes arbitrarily close to clean angles
(eventually in the sequence of scenes, simultaneously at every depth).
Follow the generator to that angle; if its label is too near the bad
point, use a separated partner. -/
lemma shadow {x : V 3} (hx : rad x = 1) (U) (u : U ∈ 𝓝 x) :
    ∀ᶠ i in beam, ∀ t ∈ Iic (0 : ℝ), ∃ y ∈ U, v.c.h.pt (t, y) ∈ v.o.clean i := by
  obtain ⟨ε, εp, sub⟩ := Metric.mem_nhds_iff.mp u
  obtain ⟨δ, δp, partners⟩ := v.ok.partners v.bad ε εp
  obtain ⟨W, w, use⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp partners
  filter_upwards [v.safe W w, v.safe _ (Metric.ball_mem_nhds _ δp)] with i outside away
  intro t ht
  let l := v.c.h.label (t, x)
  have hl : rad l = 1 := v.ok.profile.rad_label ht hx
  have e : v.c.h.flow (t, l) = x := v.ok.profile.flow_label ht hx
  by_cases too_close : l ∈ W
  · obtain ⟨j, hj, d, s⟩ := use ⟨too_close, hl⟩
    refine ⟨v.c.h.flow (t, j), sub ?_, away j hj d.not_gt t ht⟩
    rw [Metric.mem_ball, dist_comm, ← e]
    exact s t ht
  exact ⟨v.c.h.flow (t, l), by rw [e]; exact mem_of_mem_nhds u, outside l hl too_close t ht⟩

lemma clean (hn : Tendsto n beam atTop) (m : v.h.gap p = 0) :
    p ∈ trace (v.lensAt n).clean := by
  let t i := Law.seam v.c (n i) + p 0
  let x := angle (sp p)
  have hx : rad x = 1 := rad_angle _
  obtain ⟨y, hy, yc⟩ : ∃ y, Tendsto y beam (𝓝 x) ∧
      ∀ᶠ i in beam, v.c.h.pt (t i, y i) ∈ v.o.clean i :=
    select_near fun U u =>
      ((v.shadow hx U u).and ((hn.prodMk tendsto_const_nhds).eventually (v.past p))).mono
        fun i ⟨s, past⟩ => s (t i) past.le
  refine ⟨fun i => tx (p 0) (v.c.h.r (t i, y i) • y i), ?_, ?_⟩
  · have r := (v.echo.radius (p 0, x) hx).tendsto.comp
      (hn.prodMk (tendsto_const_nhds.prodMk_nhds hy))
    conv_rhs => rw [← RadGraph.proj_eq m]
    exact ((txCLE 3).continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (r.smul hy))
  filter_upwards [yc] with i yc
  change v.shift (n i) _ ∈ v.o.clean i
  rw [shift, ← tx_add, zero_add]
  exact yc

/-! ### Isolation -/

def Isolated (p : V 4) : Prop :=
  ∀ n, Tendsto n beam atTop → p ∈ trace (v.lensAt n).speck → v.h.gap p = 0

def block : Set (V 4) := Graph.chamber (Icc (-v.c.T) 0)

lemma compact : IsCompact v.block :=
  (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_annulus)

section
variable [Lor.PathTheory] [Lor.PushAPI]

lemma neighborhood (m : v.h.gap p = 0) : ∀ᶠ q in 𝓝 p, v.Isolated q := by
  obtain ⟨C, c, criterion⟩ := Objective.marker_uniform v.ok.valid p (v.echo.slice p).good
  obtain ⟨_, stages, _, u, works⟩ := eventually_prod_iff.mp
    ((v.room m).and ((v.cone p (v.inside m)).eventually c))
  obtain ⟨_, smaller, use⟩ := criterion _ u
  filter_upwards [smaller] with q hq
  intro n hn hit
  have stain : q ∈ trace (v.lensAt n).stain := by
    refine use _ ?_ (fun _ _ m => v.clean hn (v.profile hn m)) ?_ q hq hit
    · filter_upwards [hn.eventually stages] with i s y hy mc
      obtain ⟨r, tol⟩ := works s hy
      obtain ⟨g, e⟩ := v.works r mc
      exact ⟨g, _, e.symm ▸ tol⟩
    obtain ⟨_, hy, c⟩ := v.clean hn m
    exact ⟨_, hy, c.mono fun _ => And.left⟩
  obtain ⟨_, hy, s⟩ := stain
  exact v.profile hn ⟨_, hy, s.mono fun _ => And.left⟩

lemma isolation : ∃ δ > 0, ∀ p ∈ v.block, |v.h.gap p| ≤ δ → v.Isolated p := by
  have uniform : ∀ᶠ δ in 𝓝 0, ∀ p ∈ v.block, |v.h.gap p| ≤ δ → v.Isolated p := by
    refine v.compact.eventually_forall_of_forall_eventually ?_
    intro p hp
    by_cases m : v.h.gap p = 0
    · exact ((continuousAt_snd (p := ((0 : ℝ), p))).eventually (v.neighborhood m)).mono
        fun _ h _ => h
    have ct := (v.echo.horizon.reg.cd_gap (mem_univ _) (nz hp.2)).continuousAt.abs
    have lt := (continuousAt_fst (p := ((0 : ℝ), p))).eventually_lt
      (ct.comp (f := Prod.snd) (x := ((0 : ℝ), p)) continuousAt_snd) (abs_pos.mpr m)
    exact lt.mono fun _ h le => (h.not_ge le).elim
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (pos.and (uniform.filter_mono nhdsWithin_le_nhds)).exists

end

/-! ### Earliest speck in the tube -/

def tube (δ : ℝ) (i : ℕ) := {p | p ∈ v.o.speck i ∧ |v.c.h.gap p| ≤ δ}

variable {δ : ℝ}

lemma tube_compact (i) : IsCompact (v.tube δ i) := by
  have s := v.ok.speck_compact i
  refine s.of_isClosed_subset
    (s.isClosed.isClosed_le ?_ continuousOn_const) (fun _ => And.left)
  exact fun _ m =>
    (v.ok.profile.reg.cd_gap m.1.1.1 (nz m.1.1.2)).continuousAt.abs.continuousWithinAt

lemma visits (pos : 0 < δ) (t : ℝ) :
    ∀ᶠ i in beam, ∃ p ∈ v.tube δ i, p 0 ≤ t := by
  obtain ⟨s, hs⟩ := exists_lt (min t 0)
  obtain ⟨st, sn⟩ := lt_min_iff.mp hs
  obtain ⟨y, hy, m⟩ := v.rolling s sn.le sn
  let p := v.z.shaft.ray 0 v.z.shaft.bad s
  have zero : v.c.h.gap p = 0 := v.ok.profile.gap_cyl sn.le v.bad
  have ht := (tendsto_pi_nhds.mp hy) 0
  have hg : Tendsto (fun i => |v.c.h.gap (y i)|) beam (𝓝 0) := by
    have ct := (v.ok.profile.reg.cd_gap_zero sn.le zero).continuousAt
    have a := (ct.tendsto.comp hy).abs
    rwa [zero, abs_zero] at a
  filter_upwards [m, ht (ge_mem_nhds st), hg (ge_mem_nhds pos)] with i mi ti gi
  exact ⟨_, ⟨mi, gi⟩, ti⟩

lemma earliest (pos : 0 < δ) :
    ∃ q : ℕ → V 4, Tendsto (fun i => q i 0) beam atBot ∧
      ∀ᶠ i in beam, q i ∈ v.tube δ i ∧ ∀ p ∈ v.tube δ i, q i 0 ≤ p 0 := by
  obtain ⟨q, h⟩ := select (P := fun i y => y ∈ v.tube δ i ∧ IsMinOn (fun p => p 0) (v.tube δ i) y)
    ((v.visits pos 0).mono fun i ⟨_, m, _⟩ =>
      (v.tube_compact i).exists_isMinOn ⟨_, m⟩ (continuous_apply _).continuousOn)
  refine ⟨q, tendsto_atBot.mpr fun t => ?_, h.mono fun _ w => ⟨w.1, fun _ m => w.2 m⟩⟩
  filter_upwards [h, v.visits pos t] with i w vt
  obtain ⟨_, m, le⟩ := vt
  exact le_trans (w.2 m) le

lemma recenter (pos : 0 < δ) :
    ∃ n, Tendsto n beam atTop ∧ ∃ y : ℕ → V 4, ∀ᶠ i in beam,
      y i ∈ v.block ∧ v.shift (n i) (y i) ∈ v.tube δ i ∧
      ∀ p, v.shift (n i) p ∈ v.tube δ i → y i 0 ≤ p 0 := by
  obtain ⟨q, hq, first⟩ := v.earliest pos
  let n i := ⌊-q i 0 / v.c.T⌋₊
  have tp := v.echo.time
  have hn : Tendsto n beam atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_neg_atBot_atTop.comp hq).atTop_div_const tp)
  let y i := q i - tx (Law.seam v.c (n i)) 0
  refine ⟨n, hn, y, ?_⟩
  filter_upwards [first] with i fi
  have e : v.shift (n i) (y i) = q i := add_sub_cancel _ _
  refine ⟨⟨?_, ?_⟩, e.symm ▸ fi.1, ?_⟩
  · have np : q i 0 ≤ 0 := fi.1.1.1.1.1
    have hi := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one (-q i 0 / v.c.T))
    change -q i 0 < ((n i : ℝ) + 1) * _ at hi
    rw [add_mul, one_mul] at hi
    change q i 0 - -((n i : ℝ) * v.c.T) ∈ _
    rw [sub_neg_eq_add]
    constructor
    · rw [neg_le_iff_add_nonneg, add_assoc, ← neg_le_iff_add_nonneg']
      exact hi.le
    · exact le_neg_iff_add_nonpos_left.mp ((le_div_iff₀ tp).mp
        (Nat.floor_le (div_nonneg (neg_nonneg.mpr np) tp.le)))
  · rw [← v.space (n i), e]
    exact fi.1.1.1.1.2
  · intro p m
    have le := fi.2 _ m
    rw [← e, v.time, v.time] at le
    exact le_of_add_le_add_left le

lemma blocked [Lor.PathTheory] [Lor.PushAPI] [Barrier.LocalAPI] [Barrier.GlowAPI]
    (v : Venture) : False := by
  obtain ⟨δ, pos, iso⟩ := v.isolation
  obtain ⟨n, hn, y, first⟩ := v.recenter pos
  obtain ⟨p, pB, hy⟩ := beam_limit v.compact (first.mono fun _ => And.left)
  have hit : p ∈ trace (v.lensAt n).speck :=
    ⟨_, hy, first.mono fun _ w => w.2.1.1⟩
  have bound := le_of_tendsto (v.gap_limit hn hy pB.2).abs
    (first.mono fun _ w => w.2.1.2)
  have m := iso p pB bound n hn hit
  refine Barrier.LocalAPI.sheet (v.limit hn m hit) (Barrier.GlowAPI.glow v.echo _ m)
    (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [v.neighborhood m] with q iso' hit'
  have mq := iso' n hn hit'
  obtain ⟨u, hu, s⟩ := hit'
  refine ⟨mq.trans m.symm,
    le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hy 0) (tendsto_pi_nhds.mp hu 0) ?_⟩
  have g := (v.gap_limit hn hu (v.inside mq)).abs
  rw [mq, abs_zero] at g
  filter_upwards [first, s, g (ge_mem_nhds pos)] with i f s g using f.2.2 (u i) ⟨s, g⟩

end Venture

public lemma Bridge.OK.deep [Lor.PathTheory] [Lor.PushAPI] [Barrier.LocalAPI] [Barrier.GlowAPI]
    {z : Bridge} (h : z.OK) (sound : z.shaft.Sound) (safe : z.shaft.Safe)
    (rolling : z.shaft.Rolling) : False :=
  let ⟨_, _, _, e⟩ := h.echo
  Venture.blocked ⟨z, h, _, _, _, e, sound.unit, safe, rolling⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
