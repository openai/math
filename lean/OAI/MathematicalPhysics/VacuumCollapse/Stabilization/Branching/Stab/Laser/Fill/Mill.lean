module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

open scoped Names

open_stabilization_methods

/-!
# The filling step: templates and correction

This file gives convenient conventions, the hypotheses we use, and a
specification for our template strategy; see Hn2. The relevant zones are

* the old wedge of aperture approximation;
* the refined wedge (slightly lower barrier and narrower cap), where we'll
  ask for exact agreement;
* the new cap of approximation, with only a tiny patch near the tip
  added to the refined wedge.

The primary template `t` is **not** a new laser station. It has no high
frequencies of appreciable size. We solve a stable equation with exact
target error for a tiny correction to it. Then we can splice this field
into the laser approximation near the additions. Both the exact supported
target and the splice rely on having achieved exact agreement in an
upper buffer.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology SmoothBranching.FastInstances

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

variable [Keys]

/-- Configuration data for one fill. Includes the old approximation
and its helmet certificate data. -/
structure Mill (e : Cal.Env) extends Plant e.θ where
  M : Mold
  old : Arc e (Band e.θ)
  c : Hy (Cue e → View)
  d : Helmet.Data e (Ten ℝ)
  mask : Mask
  ε : ℝ

namespace Mill

/-- Main analytic work order. This is the roof for the Picard
solver; we prepare fields and errors a few derivatives higher. -/
abbrev roof (θ : Turf) := Plant.power θ + 500

abbrev helmetK (θ : Turf) := θ.S + 10500 * θ.B
abbrev oldK (θ : Turf) := θ.S + 11000 * θ.B

variable {e : Cal.Env} {θ : Turf}

section
variable (s : Mill e)

abbrev oldU := s.old.map (flatten.comp Band.u)
abbrev source := s.old.map (flatten.comp Band.source)

abbrev oldD : Hy (Cue e → Set (V 4)) := fun p => s.M.D (s.c p) 1 1
abbrev ward : Hy (Cue e → Set (V 4)) := fun p => wd s.N (s.c p) 2

abbrev yardShop : Hy (Cue e → Shop) := fun p => shop (s.ward p)

/-- The tiny patch where exact agreement will be required; we also
achieve agreement in a buffer extending to the whole latch patch. -/
abbrev stripe : Hy (Cue e → Set (V 4)) := fun p => lace s.M s.mask (s.c p)
abbrev braid : Hy (Cue e → Set (V 4)) := fun p => s.mask.middle ∩ Buffer s.M (s.c p)

end

abbrev project : Album θ →ₗ[ℝ] Field4 := flatten.comp (Band.u.comp Album.band)

section
variable [Album.Base] (e : Cal.Env)

abbrev venue := Album.Base.venue e + 4
abbrev zero := (Album.Base.zero e).band
abbrev guide := (Album.guide e).map project
abbrev beam : Cue e →ₗ[ℝ] Field4 := project.comp (Album.Base.beam e)
abbrev nil (z : ℂ) (i : OKey e) : Cx Field4 := Cx.map project (Album.Base.echo e z i)
end

/-! ## Input -/

section

variable (s : Plant θ)

/-- Extreme regularity on the reference exterior. -/
def Trim (v : Hy Field4) :=
  ∀ x : Hy (V 4), Ev (x ∈ s.porch) → JetAt .base (roof θ+16) 1 v x

/-- A guide column. -/
structure Column (v : Hy Field4) : Prop where
  low : High (θ.S/4) 1 v
  eqn : Ev (EqOn (s.τ.dF (Ground.curry v)).uncurry 0 (sp ⁻¹' ki))
  trim : Trim s v

end

variable [Album.Base]

/-- Regularity input for base field and columns. -/
structure Playbook (e : Cal.Env) (s : Plant e.θ) : Prop where
  base : (zero e).u = s.τ.u
  trim : Trim s s.b
  real (p : Hy (Cue e)) : ‖p‖ ≲ 1 → Column s (beam e p)
  loop (p : Cue e) : Function.Periodic (beam e p) (tx s.P 0)
  complex (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Column s (nil e z i w)
  twist (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (∀ w x, nil e z i w (x + tx s.P 0) = nil e z i (w*z) x)

/-- Full specification for the configuration of one fill.
All estimates in the parameter disk are on the **open** disk. -/
structure Sound [Cusp.Engine] (s : Mill e) : Prop where
  root : s.Root
  book : Playbook e s.toPlant
  lit : s.Lit
  patch : Patch s.R s.M s.N s.mask s.d.δ s.ε
  fit : Helmet.Fit s.R s.M s.oldU s.source (guide e) s.c (helmetK e.θ) s.d 6
  round : Round s.τ (venue e) s.old 6 (oldK e.θ) (fun p => s.oldD p)
  copy : Ev (Band.Copy (s.old.fn 0) (zero e) (s.oldD 0))
  away : NearAway s.R s.oldU 6 (oldK e.θ)
  velocity (p : Hy (Cue e)) (hp : Disk p) :
    Ev (s.oldU.vel p = dv s.oldU.fn p ∧ s.source.vel p = dv s.source.fn p)
  tip (p : Hy (Cue e)) (hp : Disk p) :
    Ev (∀ t, (s.c p).coord (((s.old.fn p).take s.τ).tip.tip t) = 0)
  honed (p : Hy (Cue e)) (hp : Disk p) (x : Hy (V 4)) (hx : Ev (x ∈ closure (s.oldD p))) :
    Honed s.R (s.c p) (met (s.old.fn p).u) x

/-! ## Template specification -/

/-- Data in common between padding and correction arcs: regular,
supported off the refined wedge. -/
structure Strip (s : Mill e) (v : Arc e Field4) (p : Hy (Cue e)) : Prop
    extends Cord s.P v p where
  high (x : Hy (V 4)) : JetAt pulse.poly (Plant.power e.θ) 1 (v.fn p) x
  high_var (r : Touch e) (hr : r.Good) (x : Hy (V 4)) :
    JetAt pulse.poly (Plant.power e.θ) 1 (r.read v p) x
  off : Ev (EqOn (v.fn p) 0 (s.ward p))
  off_var (r : Touch e) (hr : r.Good) : Ev (EqOn (r.read v p) 0 (s.ward p))

variable (s : Mill e)

/-- The dressed Eulerian guide. -/
abbrev plan : Arc e Field4 := (guide e).map s.coat

/-- Template properties over one parameter.
`t` is the primary template, `f` the small error to correct,
`v` the padding for the aperture approximation. -/
structure Tailored (t f v : Arc e Field4) (p : Hy (Cue e)) : Prop where
  small : Mist (Plant.power e.θ) 1 (t.fn p - s.plan.fn p)
  small_var (r : Touch e) (hr : r.Good) :
    Mist (Plant.power e.θ) 1 (r.read t p - r.read s.plan p)
  buffer : Ev (EqOn (t.fn p) (s.oldU.fn p) (s.braid p))
  strip : s.Strip v p
  pad : Ev (EqOn (s.oldU.fn p + v.fn p) (t.fn p) (s.stripe p))
  pad_var (r : Touch e) (hr : r.Good) :
    Ev (EqOn (r.read s.oldU p + r.read v p) (r.read t p) (s.stripe p))
  aim : Ev (EqOn (s.rule.eval (t.fn p) + f.fn p) (s.source.fn p) (s.stripe p))
  aim_var (r : Touch e) (hr : r.Good) :
    Ev (EqOn (s.rule.lin (t.fn p) (r.read t p) + r.read f p) (r.read s.source p) (s.stripe p))

/-- Template package for the filling argument. -/
structure Kit (t f v : Arc e Field4) : Prop where
  load : s.boiler.Load s.yardShop t f
  here (p : Hy (Cue e)) : Disk p → s.Tailored t f v p
  origin : Ev (t.fn 0 = s.a)
  jets : Ev (Jets (Gauge.ofNorm.cube (Plant.power e.θ) univ) (Metric.ball 0 6) v.fn v.vel)

/-- Construction of the templates. -/
class TemplateAPI [Cusp.Engine] : Prop where
  tailor {e : Cal.Env} {s : Mill e} : s.Sound → ∃ t f v, s.Kit t f v

/-- The filling step: grow through the cap and produce the auxiliary
model. -/
class API [Cusp.Engine] : Prop where
  grow {e : Cal.Env} {s : Mill e} : s.Sound →
    ∃ (a : Arc e (Band e.θ)) (l : Hy (Cue e → Machine SymIx)),
      Grown s.τ s.R s.M s.N s.c s.old a ∧
      ∀ p : Hy (Cue e), Disk p →
        Hearth e.θ s.P s.τ.γ (s.τ.scene.lc (a.fn p).u).uncurry
          (s.N.cap (-1)) (wd s.N (s.c p) (-1)) (l p)

end Mill

/-! ## Deck geometry and the current plant

Before delving into the templates, we work out how the zones
of old and new approximations will interact, and how to run
the artificial system under an upper buffer agreement.
-/

namespace Mill

variable {e : Cal.Env} (s : Mill e)

/-- Smaller open patch for estimates before latching. -/
abbrev band : Hy (Cue e → Set (V 4)) :=
  fun p => s.mask.middle ∩ {y | Upper s.M (s.c p) y}

/-- Certificates at one index. -/
structure Floor [Cusp.Engine] [UIdx] (p : Cue e) : Prop
    extends MapDeck s.R s.M s.N s.mask s.d.δ s.ε (s.c p) (s.d.Z p) where
  root : s.Root
  sluice_joint (y) : Sluice s.M (fun z : Cue e × V 4 => s.c z.1) Prod.snd (p,y)
  sluice_new (y) : Sluice s.N (fun z : Cue e × V 4 => s.c z.1) Prod.snd (p,y)
  locus : s.τ.setup.locus ⊆ s.N.D (s.c p) (-2) (-2)
  tip (t) : ((s.old.fn p).take s.τ).tip.tip t ∈ s.R.chamber ∧
    (s.c p).coord (((s.old.fn p).take s.τ).tip.tip t) = 0

variable [Cusp.Engine] {s}

namespace Floor

variable [UIdx] {p : Cue e} (h : s.Floor p) {x : V 4}
include h

lemma band_open : IsOpen (s.band p) :=
  h.middle.inter (isOpen_iff_mem_nhds.mpr fun y hy => (h.sluice y).upper hy)

lemma braid_open : IsOpen (s.braid p) :=
  h.middle.inter (isOpen_iff_mem_nhds.mpr fun y hy => (h.sluice y).buffer hy)

lemma stripe_joint (hx : x ∈ s.stripe p) :
    ∀ᶠ q in 𝓝 p, x ∈ s.stripe q :=
  ((continuousAt_id.prodMk continuousAt_const).eventually
    ((h.sluice_joint x).upper hx.2)).mono fun _ hy => ⟨hx.1,hy⟩

lemma ward_joint (hx : x ∈ s.ward p) :
    ∀ᶠ q in 𝓝 p, x ∈ s.ward q :=
  (continuousAt_id.prodMk continuousAt_const).eventually
    ((h.sluice_new x).wedge hx)

lemma sub_old : s.M.D (s.c p) 0 0.2 ⊆ s.oldD p :=
  wedge_mono h.fit.poised.weights (by norm_num) (by norm_num)

lemma braid_sub : s.braid p ⊆ s.oldD p :=
  fun _ hx => h.sub_old hx.2.2

lemma ward_sub : s.ward p ⊆ s.oldD p :=
  (h.wd_sub le_rfl).trans h.sub_old

lemma ward_open : IsOpen (s.ward p) := h.fit.isOpen

lemma stripe_band : s.stripe p ⊆ s.band p :=
  fun _ hx => ⟨h.core_sub hx.1,hx.2⟩

lemma audited : Audited s.τ.scene (s.ward p) :=
  ⟨h.ward_open,h.root.on.shrink,h.root.shape _, h.locus.trans (h.low_sub (by norm_num))⟩

lemma stripe_open : IsOpen (s.stripe p) := h.lace_open

lemma band_porch (hx : x ∈ s.band p) : s.d.Z p x ∈ s.porch :=
  h.apron (h.middle_sub hx.1) hx.2

lemma band_inner (hx : x ∈ closure (s.band p)) : rad (sp x) < 0.133 :=
  lt_of_le_of_lt (closure_minimal
    (fun _ hy => (h.small (h.middle_sub hy.1)).le)
    (isClosed_le (continuous_rad.comp continuous_sp) continuous_const) hx) (by norm_num)

lemma band_outer (hx : x ∈ closure (s.band p)) : x ∉ s.N.D (s.c p) (-2) (-2) :=
  closure_minimal (fun _ hy => h.not_low (h.middle_sub hy.1) hy.2)
    h.fit.isOpen.isClosed_compl hx

lemma silent (hx : x ∈ closure (s.band p)) : Silent s.τ.scene x := by
  apply silent_of_locus h.root.on.shrink _ (fun h' => h.band_outer hx (h.locus h'))
  simpa only [cube, Metric.mem_closedBall, dist_zero_right] using
    (norm_le_rad _).trans ((h.band_inner hx).le.trans (by norm_num : (0.133:ℝ) ≤ 1/2))

lemma tip_ward (t) : ((s.old.fn p).take s.τ).tip.tip t ∈ closure (s.ward p) := by
  obtain ⟨hk,hz⟩ := h.tip t
  obtain ⟨ε,f⟩ := h.fit.mold
  have hb : 0 ∈ s.N.box (s.c p) := by
    simp only [Mold.box, h.fit.poised.fixed]
    exact box_zero h.root.built
  apply (f.closed_D (by norm_num) (by norm_num) _).mpr
  refine ⟨(f.box_fits hk (hz ▸ hb)).2.le.trans (by norm_num), ?_⟩
  simp [View.v, View.ρ, hz]

lemma edge_braid {u : ℝ} (hu : u ∈ Plant.levels) (he : s.N.f x ≠ u)
    (hx : x ∈ frontier (wd s.N (s.c p) u)) :
    x ∈ closure (s.braid p) ∧ x ∈ closure (s.ward p) := by
  have hz := (h.edge (Plant.abs_level hu) hx).resolve_left he
  have sub : lace s.M s.mask (s.c p) ∩ Buffer s.M (s.c p) ⊆ s.braid p :=
    fun _ hy => ⟨h.core_sub hy.1.1, hy.2⟩
  refine ⟨closure_mono sub hz, ?_⟩
  exact closure_mono (wedge_mono h.fit.poised.weights hu.2 le_rfl) hx.1

end Floor

omit [Cusp.Engine] in
lemma braid_band [UIdx] (s : Mill e) (p : Cue e) : s.braid p ⊆ s.band p :=
  fun _ hx => ⟨hx.1,hx.2.1⟩

section
variable {θ : Turf} {s : Plant θ} (h : s.Root)
include h
omit [Keys]

lemma band_F (c : Band θ) : (c.take s.τ).F = s.τ.scene.F c.u := by
  simp [Take.F, Band.take, h.off]

lemma band_dF (c : Band θ) : (c.take s.τ).dF = s.τ.scene.dF c.u := by
  funext v
  simp [Take.dF, Band.take, h.off]

end

omit [Cusp.Engine] in
lemma readU [UIdx] (r : Touch e) (p : Hy (Cue e)) :
    r.read s.oldU p = (r.read s.old p).u.uncurry :=
  r.read_map _ _ _

omit [Cusp.Engine] in
lemma readSrc [UIdx] (r : Touch e) (p : Hy (Cue e)) :
    r.read s.source p = (r.read s.old p).source.uncurry :=
  r.read_map _ _ _

/-- Pages for arbitrary variations (determined by the old arc). -/
def pages (s : Mill e) (p : Hy (Cue e)) : Touch e → Hy (ℤ → Page)
  | .vel v => (s.old.vel p v).repeats
  | .nil z i w => Band.whirl z (s.old.nil p z i) w

namespace Sound

variable [Album.Base] (h : s.Sound) {p : Hy (Cue e)} (hp : Disk p)
include h hp

lemma station : Band.Chair s.τ (venue e) (oldK e.θ) (s.old.fn p) (s.oldD p) :=
  h.round.chair p hp

lemma follow {r : Touch e} (hr : r.Good) :
    Band.Follow ((s.old.fn p).take s.τ) (venue e) (oldK e.θ) (r.read s.old p)
      (s.pages p r) (s.oldD p) := by
  cases r with
  | vel v => exact h.round.vel p hp v hr.2
  | nil z i w => exact h.round.nil p hp z hr.1.1 i w hr.1.2

lemma law :
    Ev (EqOn (s.τ.scene.F (s.old.fn p).u).uncurry (s.source.fn p) (s.oldD p)) :=
  (h.station hp).eqn.mono fun eqn => by rw [← band_F h.root]; exact eqn

lemma linear {r : Touch e} (hr : r.Good) :
    Ev (EqOn (s.τ.scene.dF (s.old.fn p).u (r.read s.old p).u).uncurry
      (r.read s.source p) (s.oldD p)) :=
  (h.follow hp hr).eqn.mono fun eqn => by rw [← band_dF h.root, readSrc]; exact eqn

lemma here :
    Helmet.Here s.R s.M s.oldU s.source (guide e) s.c (helmetK e.θ) s.d p :=
  h.fit.here p hp

section
open scoped SmoothBranching.Ultra.UPar
omit hp

lemma helmet_room : roof e.θ + 16 ≤ helmetK e.θ := by
  have := h.root.B; unfold roof Plant.power helmetK; omega

lemma old_room : roof e.θ + 2 < oldK e.θ := by
  have := h.root.B; unfold roof Plant.power oldK; omega

lemma cusp_room : Cusp.buffer e.θ + 1 ≤ e.θ.S/4 := by
  unfold Cusp.buffer Cusp.N
  upar at h.root.valid.tower

lemma ringing_cd {b : Hy (Band e.θ)} (hb : Band.Ringing (venue e) (oldK e.θ) b) :
    Ev (ContDiff ℝ (e.θ.S/4 : ℕ) b.u.uncurry) := by
  simp only [contDiff_iff_contDiffAt]
  have le : e.θ.S/4 < e.θ.sound := by
    have := h.root.S; unfold Turf.sound; omega
  exact ev_forall.mpr fun x =>
    ((hb.u.map (.of_forall fun _ g => Ground.Iso_of_le g le)).iso_univ_jet x).cd

lemma ringing_source {b : Hy (Band e.θ)} (hb : Band.Ringing (venue e) (oldK e.θ) b) :
    High (roof e.θ+2) s.d.err b.source.uncurry := by
  obtain ⟨M,g,hM⟩ := hb.source
  have t : M ≲ pulse.σ * pulse.σ := by ugrow [hM,pulse.σ_poly]
  exact .of_iso ⟨M,g,Budget.bound_base.mpr (t.trans h.fit.sq)⟩ h.old_room

end

lemma cd : Ev (ContDiff ℝ (e.θ.S/4 : ℕ) (s.oldU.fn p)) :=
  h.ringing_cd (h.station hp).toRinging

lemma cd_read {r : Touch e} (hr : r.Good) :
    Ev (ContDiff ℝ (e.θ.S/4 : ℕ) (r.read s.oldU p)) := by
  simp only [readU]
  exact h.ringing_cd (h.follow hp hr).toRinging

lemma source_read {r : Touch e} (hr : r.Good) :
    High (roof e.θ+2) s.d.err (r.read s.source p) := by
  simp only [readSrc]
  exact h.ringing_source (h.follow hp hr).toRinging

variable [MoldAPI]

lemma floor : Ev (s.Floor p) := by
  have g := h.station hp
  filter_upwards [(h.here hp).mapDeck h.patch,
    h.fit.sluice h.patch.broad.built hp, h.fit.sluice h.root.built hp,
    h.root.locus_close (h.here hp).close, g.foot, g.reg, h.tip _ hp]
    with i d sluice new locus foot reg tip
  refine ⟨d,h.root,sluice,new,locus,fun t => ⟨?_,tip t⟩⟩
  rw [h.root.mem_chamber, Cusp.Input.tip, Frame.Slot.pt, sp_tx]
  exact (foot t trivial _ ⟨_,Metric.mem_closedBall_self reg.pos.le,rfl⟩).1.le.trans
    (by norm_num : (0.12:ℝ) ≤ 0.133)

end Sound

section
omit [Keys] [Cusp.Engine]

lemma honed_congr {a : ℕ} {R : Ref a} {c : Hy View} {x : Hy (V 4)}
    {g g' : Hy (V 4 → Mat 4 4)} (h : Honed R c g x) (e : Ev (g' x = g x)) :
    Honed R c g' x where
  close := fun b => h.close <| b.congr (.of_forall rfl) (e.mono fun e => by rw [e])
  symm := (h.symm.and e).mono fun ⟨h,e⟩ => e.symm ▸ h
  aligned tiny :=
    let ⟨s,u,i,j,k,t,l⟩ := h.aligned tiny
    ⟨s,u,i,j,k,t.congr (e.mono fun e => by rw [e]) (.of_forall rfl),l⟩

end

namespace Sound

variable [Album.Base] [MoldAPI] (h : s.Sound) {p : Hy (Cue e)} (hp : Disk p)
include h hp

/-- Any close synthetic that agrees with the upper buffer on the
refined wedge edge can be run in the reference plant. -/
theorem tested {u : Hy Field4}
    (gap : High (Plant.power e.θ) pulse.σ (u - s.a))
    (tiled : Ev (Tiled u))
    (echo : Ev (Function.Periodic u (tx s.P 0)))
    (agree : Ev (EqOn u (s.oldU.fn p) (closure (s.braid p) ∩ closure (s.ward p)))) :
    s.Tested (s.c p) u where
  close := (h.here hp).close
  poised := (h.here hp).poised h.root.ok
  tiled := tiled
  echo := echo
  gap := gap
  honed j hj x hx tiny := by
    have ne : Ev (s.N.f x ≠ j) := by
      apply ev_not.mpr
      intro e
      exact far h.root.built (h.here hp).close
        (e.mono fun e => e ▸ Plant.abs_level hj) tiny
    have floor := h.floor hp
    have z : Ev (x ∈ closure (s.braid p) ∩ closure (s.ward p)) :=
      filter_all _ => (¡floor).edge_braid hj ¡ne ¡hx
    apply honed_congr (h.honed p hp x (filter_all _ => closure_mono (¡floor).ward_sub (¡z).2))
    filter_upwards [agree,z] with i e hx
    rw [met, Ground.uncurry_curry, e hx]
    rfl

variable [StencilOuterAPI] [ClipAPI]

lemma safe {k : ℕ} {u : Hy Field4} (gap : High k pulse.σ (u - s.a)) :
    Ev (∀ x ∈ closure (s.band p), Safe s.guard (u x)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    let t := h.floor hp
    (h.root.a_guard (h.here hp).close gap
      (filter_all _ => ((¡t).band_inner ¡hx).le) (filter_all _ => (¡t).band_outer ¡hx)).1

end Sound

end Mill

lemma Disk.bound {e : Cal.Env} {p : Hy (Cue e)} (hp : Disk p) : ‖p‖ ≲ 1 :=
  bound_one_iff.mpr ⟨6, hp.mono fun h => by rw [abs_norm]; exact h.le⟩

/-! ## The columns -/

section

omit [Keys]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Joint jets of a linear family. -/
theorem joint_column (L : X →ₗ[ℝ] (V 4 → Y))
    {k : ℕ} (h : ∀ q : X, High k 1 (L q))
    (p : Hy X) (hp : ‖p‖ ≲ 1) (x : Hy (V 4)) :
    JetAt .base k 1 (fun z : X × V 4 => L z.1 z.2) (p,x) := by
  let b := Module.finBasis ℝ X
  have eq : (fun z : X × V 4 => L z.1 z.2) =
      fun z => ∑ i, b.repr z.1 i • L (b i) z.2 := by
    funext z
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] using
      congrArg (fun v => L v z.2) (b.sum_repr z.1).symm
  rw [eq]
  apply JetAt.sum
  intro i _
  have f : JetAt .base k 1 (fun z : X × V 4 => z.1) (p,x) :=
    Osc.id.fst.into (.id (Budget.bound_base.mpr hp))
  simpa only [one_mul] using!
    (f.map (b.coord i).toContinuousLinearMap).smul (Osc.id.snd.into (h (b i) x)) (.const _)

lemma push_column (L : X →ₗ[ℝ] (V 4 → Y)) (p v : X) (x : V 4)
    (a : V 4 → Y) (t : ℝ) :
    Push p v (fun q => (a + t • L q) x) ((t • L v) x) := by
  let A := ((LinearMap.proj x).comp L).toContinuousLinearMap
  have d : HasFDerivAt (fun q => (a + t • L q) x) (t • A) p :=
    (A.hasFDerivAt.const_smul t).const_add (a x)
  exact ⟨d.differentiableAt, by rw [d.fderiv]; rfl⟩

end

namespace Mill

section

omit [Keys]
variable [Cusp.Engine] [StencilOuterAPI] {θ : Turf} {s : Plant θ}

lemma Trim.high (h : s.Root) {v : Hy Field4} (hv : Trim s v) :
    High (roof θ+8) 1 (s.coat v) :=
  h.coat_high hv

variable [ClipAPI]

lemma eval_porch (h : s.Root) :
    EqOn (s.rule.eval s.a) 0 s.porch := by
  intro x hx
  have e : s.a =ᶠ[𝓝 x] s.b :=
    ((exterior_open _).eventually_mem hx).mono fun _ hy => h.coat_eq _ hy
  rw [s.rule.eval_congr e]
  exact h.ground_eq (show rad (sp x) ≤ 0.133 from le_of_lt hx.1) (fun p => hx.2 (subset_closure p))

lemma Column.lin_porch (h : s.Root) {v : Hy Field4} (hv : Column s v) :
    Ev (EqOn (s.rule.lin s.a (s.coat v)) 0 s.porch) := by
  filter_upwards [hv.eqn, (hv.trim.high h).c2 (by omega)] with i eq cd
  intro x hx
  have hk : sp x ∈ ki := show rad (sp x) ≤ 0.133 from le_of_lt hx.1
  have r := h.a_relay hk (fun p => hx.2 (subset_closure p))
  have e : WJ.j2 (s.coat v) x = WJ.j2 (Ground.curry v).uncurry x := by
    rw [Ground.uncurry_curry]
    exact WJ.j2_congr (((exterior_open _).eventually_mem hx).mono fun _ hy => h.coat_eq _ hy)
  refine (r.lin cd.contDiffAt e).trans ?_
  simpa [Take.dF, h.off] using eq hk

end

variable [Album.Base] {e : Cal.Env} (s : Mill e)

/-- Bundle real or nil column. -/
def line : Touch e → Hy Field4
  | .vel v => beam e v
  | .nil z i w => nil e z i w

abbrev beamHat := s.coat.comp (beam e)

lemma guide_read (r : Touch e) (p : Hy (Cue e)) [UIdx] :
    r.read (guide e) p = pulse.σ • line r := by
  cases r with
  | vel v => exact map_smul project _ _
  | nil z i w => exact map_smul project _ _

lemma plan_eq_read (r : Touch e) (p : Hy (Cue e)) [UIdx] :
    r.read s.plan p = s.coat (r.read (guide e) p) :=
  r.read_map _ _ _

lemma plan_read (r : Touch e) (p : Hy (Cue e)) [UIdx] :
    r.read s.plan p = pulse.σ • s.coat (line r) := by
  rw [plan_eq_read,guide_read,map_smul]

lemma plan_nil (p : Hy (Cue e)) (z : Hy ℂ) (i : OKey e) (w : Hy ℂ) [UIdx] :
    s.plan.nil p z i w = pulse.σ • s.coat (nil e z i w) :=
  s.plan_read (.nil z i w) _

namespace Sound

variable {s} [Cusp.Engine] (h : s.Sound)
include h

lemma column (r : Touch e) (hr : r.Good) : Column s.toPlant (line r) := by
  cases r with
  | vel _ => exact h.book.real _ hr.2
  | nil _ _ _ => exact h.book.complex _ hr.1.1 _ _ hr.1.2

lemma guide_eq [UIdx] (p : Cue e) : (guide e).fn p = s.b + pulse.σ • beam e p := by
  change project (_ + _ • _) = _
  rw [map_add, map_smul, Plant.b, ← h.book.base]
  rfl

lemma guide_zero [UIdx] : (guide e).fn 0 = s.b := by
  rw [h.guide_eq,map_zero,smul_zero,add_zero]

lemma plan_eq [UIdx] (p : Cue e) : s.plan.fn p = s.a + pulse.σ • s.beamHat p := by
  change s.coat _ = _
  rw [h.guide_eq,map_add,map_smul]
  rfl

lemma plan_zero [UIdx] : s.plan.fn 0 = s.a := by
  rw [h.plan_eq,map_zero,smul_zero,add_zero]

lemma plan_deriv [UIdx] (p v : Cue e) (x : V 4) :
    Push p v (fun q => s.plan.fn q x) (s.plan.vel p v x) := by
  have e : s.plan.vel p v = pulse.σ • s.beamHat v := by
    change s.coat (project (_ • _)) = _
    rw [map_smul,map_smul]
    rfl
  simp only [e,h.plan_eq]
  exact push_column ..

lemma guide_low {p : Hy (Cue e)} (hp : Disk p) : High (e.θ.S/4) 1 ((guide e).fn p) := by
  simp only [@h.guide_eq]
  exact (h.root.b_high.of_le (by omega)).add
    (((h.book.real p hp.bound).low.smul _).mono (by ugrow [σtiny]))

lemma guide_low_read (p : Hy (Cue e)) {r : Touch e} (hr : r.Good) :
    High (e.θ.S/4) 1 (r.read (guide e) p) := by
  simp only [guide_read]
  exact ((h.column _ hr).low.smul _).mono (by ugrow [σtiny])

variable [StencilOuterAPI]

lemma a_high : High (roof e.θ+8) 1 s.a :=
  h.book.trim.high h.root

lemma beam_joint (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) (x : Hy (V 4)) :
    JetAt .base (roof e.θ+8) 1 (fun z : Cue e × V 4 => s.beamHat z.1 z.2) (p,x) :=
  joint_column s.beamHat (fun q => (h.book.real q (.const _)).trim.high h.root) p hp x

lemma plan_read (p : Hy (Cue e)) {r : Touch e} (hr : r.Good) :
    High (roof e.θ+8) pulse.σ (r.read s.plan p) := by
  simp only [s.plan_read]
  simpa only [mul_one] using ((h.column _ hr).trim.high h.root).smul pulse.σ

lemma plan_joint {p : Hy (Cue e)} (hp : Disk p) (x : Hy (V 4)) :
    JetAt .base (roof e.θ+8) 1 (Function.uncurry s.plan.fn) (p,x) := by
  change JetAt _ _ _ (fun z : Cue e × V 4 => s.plan.fn z.1 z.2) _
  simp only [@h.plan_eq]
  exact (Osc.id.snd.into (h.a_high x)).add
    (((h.beam_joint p hp.bound x).const_smul (.refl _)).mono (by ugrow [σtiny]))

lemma plan_high {p : Hy (Cue e)} (hp : Disk p) :
    High (roof e.θ+8) 1 (s.plan.fn p) :=
  fun x => jet_slice (h.plan_joint hp x)

lemma plan_tiled [UIdx] (p : Cue e) : Tiled (s.plan.fn p) :=
  h.root.coat_tiled _

lemma plan_time [UIdx] (p : Cue e) : Function.Periodic (s.plan.fn p) (tx s.P 0) := by
  apply h.root.coat_echo (f := (guide e).fn p)
  rw [h.guide_eq]
  exact h.root.b_echo.add (fun _ => congrArg (pulse.σ • ·) (h.book.loop p _))

lemma plan_twist (p : Hy (Cue e)) (z : Hy ℂ) (hz : Ev (‖z‖ = 1))
    (i : OKey e) (w : Hy ℂ) :
    Ev (Tiled (s.plan.nil p z i w) ∧
      ∀ x, s.plan.nil p z i w (x + tx s.P 0) = s.plan.nil p z i (w*z) x) := by
  filter_upwards [h.book.twist z hz i] with _ twist
  refine ⟨h.root.coat_tiled _,fun x => ?_⟩
  rw [s.plan_nil p z i w, s.plan_nil p z i (w*z),Pi.smul_apply,Pi.smul_apply,h.root.coat_shift]
  rw [funext (twist w)]

lemma plan_porch [UIdx] (p : Cue e) :
    EqOn (s.plan.fn p) ((guide e).fn p) s.porch :=
  h.root.coat_eq _

lemma read_porch [UIdx] (p : Hy (Cue e)) (r : Touch e) :
    EqOn (r.read s.plan p) (r.read (guide e) p) s.porch := by
  rw [s.plan_eq_read]; exact h.root.coat_eq _

variable [MoldAPI] {p : Hy (Cue e)} (hp : Disk p)
include hp

omit [StencilOuterAPI] in
lemma porch_near {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.band p))) :
    ∃ z : Hy (V 4), Ev (z ∈ s.porch) ∧ ‖x-z‖ ≲ pulse.σ := by
  have : Ev (∃ y ∈ s.band p, dist x y < pulse.σ) :=
    filter_all _ => Metric.mem_closure_iff.mp ¡hx _ ¡pulse.σ_pos
  obtain ⟨y, hy⟩ := ev_exists.mp this
  have hyx : ‖x-y‖ ≲ pulse.σ :=
    Bound.of_le (.of_forall (norm_nonneg _)) (hy.mono fun h => by rw [← dist_eq_norm]; exact h.2.le)
  have f := h.floor hp
  refine ⟨s.d.Z p y, filter_all _ => (¡f).band_porch (¡hy).1, ?_⟩
  have hz := Budget.bound_base.mp ((h.here hp).shift y).val
  have hz' : ‖(x-y)-(s.d.Z p y-y)‖ ≲ pulse.σ :=
    (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))).trans (hyx.add hz)
  simpa only [sub_sub_sub_cancel_right] using hz'

omit [StencilOuterAPI] in
/-- Off the reference porch, all coefficients which vanish on the
porch still have quadratic smallness (through jets, at the added
points). No extension estimate for the actual differences is needed. -/
lemma flat {k : ℕ} {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.band p)))
    {f : Hy Field4} (hz : Ev (EqOn f 0 s.porch))
    (hf : High (k+2) 1 f) : JetAt .base k s.d.err f x := by
  obtain ⟨z,hz',hd⟩ := h.porch_near hp hx
  refine (jet_flat_shift ?_ (Budget.bound_base.mpr hd) (fun w _ => hf w)).mono
    (Budget.bound_base.mpr h.fit.sq)
  exact filter_all _ =>
    ((exterior_open _).eventually_mem ¡hz').mono fun _ t => (¡hz) t

lemma flat_plan {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.band p))) :
    JetAt .base (e.θ.S/20) s.d.err (s.plan.fn p - (guide e).fn p) x := by
  have := h.root.S
  exact h.flat hp hx (.of_forall fun hy => sub_eq_zero.mpr (h.plan_porch _ hy))
    (((h.plan_high hp).of_le (by unfold roof Plant.power; omega)).sub
      ((h.guide_low hp).of_le (by omega)))

lemma flat_plan_read {r : Touch e} (hr : r.Good)
    {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.band p))) :
    JetAt .base (e.θ.S/20) s.d.err (r.read s.plan p - r.read (guide e) p) x := by
  have := h.root.S
  exact h.flat hp hx (.of_forall fun hy => sub_eq_zero.mpr (h.read_porch _ r hy))
    ((((h.plan_read p hr).mono σtiny.bound).of_le (by unfold roof Plant.power; omega)).sub
      ((h.guide_low_read p hr).of_le (by omega)))

omit hp in
/-- Exact at the campaign origin, even at the red point. -/
lemma porch_origin : Ev (EqOn s.a s.b (closure (s.band 0))) := by
  filter_upwards [h.fit.origin,h.floor Disk.zero] with i ho f
  refine EqOn.closure (fun x hx => h.root.coat_eq _ ?_) h.root.a_cd.continuous h.root.b_cd.continuous
  simpa only [ho.1,id_eq] using f.band_porch hx

end Sound

end Mill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
