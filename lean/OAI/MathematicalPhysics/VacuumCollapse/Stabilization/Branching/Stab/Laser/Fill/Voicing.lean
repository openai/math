module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDetection

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Mill
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamAffordable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegLocalBoot

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Metadata
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Upper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserApertureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

open scoped Names

open_stabilization_methods

/-!
# Preparing the columns and assembling the fill

High-order exterior estimates used in Hn2. We exploit the extra
levels available at the base: with cold upgrade we have high
estimates of the remainder of each column. Away from the tape
singularity these give ordinary Eulerian estimates, first in
space (including one time derivative), then by the equation to
full order. We need these bounds up to the tip in a sector where
the tape plays nothing.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology SmoothBranching.FastInstances

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

open scoped SmoothBranching.Weyl.Fast
variable {θ : Turf}

/-! ## Body bounds and high remainder for guide songs -/

namespace Alto

abbrev high (θ : Turf) : ℝ := θ.attic - (0.01 : ℝ)

open Take
variable [Tracks] [StateAPI] [Green.Fast]
  {τ : Take θ} (v : τ.Venue θ.attic)
  {R : ℝ} {z : Hy ℂ} {p : Hy (Cx Page)} {s : Hy (Cx (Song θ))}
include v

lemma upgrade (w : Ev (τ.Wind z p s)) (hz : Ev (‖z‖ = 1)) (hR : 0 < R)
    (hp : p ≲g[(Page.ink (θ.S^4) R).cx] 1)
    (hx : τ.datum s ≲g[(stGauge θ θ.mid).cx] 1)
    (a : Hy ℂ) (ha : ‖a‖ ≲ 1) :
    Funded .base τ true univ (high θ) (s a) := by
  let d : Hy (Cx Drive) := Cx.map Song.drive s
  have echo : Ev (τ.Echo z d s) := w.mono fun h => ⟨rfl, h.2⟩
  have drive (j : ℝ) (T : Set ℝ) : d ≲g[(τ.vol j T R).cx] 1 :=
    hp.map (filter_all _ => fun _ h => by
      dsimp [d]; rw [(¡w).1]; exact (v.pitch ¡hz).vol h T)
  have top : θ.Level θ.attic θ.attic := by unfold Turf.Level; upar at v.valid.tower
  have hj : θ.Level θ.attic (high θ) := by
    unfold Turf.Level high
    upar at v.valid.tower
  have image : z • τ.datum s - Cx.map τ.A (τ.datum s) ≲g[(stGauge θ θ.attic).cx] 1 := by
    obtain ⟨K, hK⟩ := v.kick_bound top hR
    refine (drive θ.attic τ.slab).map_constant K ?_
    filter_upwards [echo] with _ hs c hd
    have f := hs.fault v (fun w => .of_ball hR (Gauge.cx_apply hd w))
    rw [Take.fault, sub_eq_zero] at f
    rw [f, add_sub_cancel_left]
    exact ((vol_valid.cx_op st_valid _).mpr hK).2 hd
  have upgraded : τ.datum s ≲g[(stGauge θ (high θ)).cx] 1 := by
    obtain ⟨C, hC⟩ := v.ice.choose_spec
    have hf : θ.frost < 0 := by upar at v.valid.tower
    obtain ⟨M, -, hx⟩ := st_valid.cx.evValid.bound_one.mp hx
    obtain ⟨N, -, him⟩ := st_valid.cx.evValid.bound_one.mp image
    exact ⟨_, filter_all _ => (hC.rise v hf (by rw [zero_mul, Real.exp_zero, ¡hz]) θ.attic
        (by upar at v.valid.tower) le_rfl).bound
        (st_valid.cx.mono (st_down_cx ¡hx θ.S_le_mid) (le_max_left M N))
        (st_valid.cx.mono ¡him (le_max_right M N)), .const _⟩
  obtain ⟨M, -, hu⟩ := st_valid.cx.evValid.bound_one.mp upgraded
  obtain ⟨N, -, hd⟩ := vol_valid.cx.evValid.bound_one.mp (drive (high θ) univ)
  have ha := Budget.base.of_bound ha
  refine ⟨.of_forall .univ, w.mono (fun h => (h.2.2 a).1),
    ⟨R, hR, ?_⟩, ?_, fun t _ => ?_⟩
  · simpa only [one_mul] using! (drive (high θ) univ).cx_apply ha
  · have t : 0 < τ.P + 2 * θ.S := add_pos_of_pos_of_nonneg v.pos (by positivity)
    obtain ⟨K, b⟩ := v.desk (fb := true) t .zero hj hR
    refine ⟨_, filter_all _ => Gauge.cx_apply
      (b.volume v ¡echo ¡hz (vol_valid.cx.mono ¡hd (le_max_right M N))
        (st_valid.cx.mono ¡hu (le_max_left M N))) a, ?_⟩
    simpa only [mul_one] using (Budget.Bound.const (K*max M N)).mul ha
  · obtain ⟨K, b⟩ := v.desk (fb := true) v.pos .zero hj hR
    obtain ⟨L, -, hl⟩ := vol_valid.cx.evValid.bound_one.mp (drive (high θ) τ.slab)
    refine ⟨_, filter_all _ => b.slices v hR ¡echo ¡hz
      (vol_valid.cx.mono ¡hl (le_max_right M L)) (st_valid.cx.mono ¡hu (le_max_left M L))
      a t, ?_⟩
    simpa only [mul_one] using (Budget.Bound.const K).mul ((Budget.Bound.const (max M L)).mul ha)

omit v [Green.Fast] [StateAPI] in
lemma ink {c : Hy (Band θ)} {u : Hy (Song θ)} (h : Band.Melody τ R c u) :
    c.tape ≲g[Page.ink (θ.S^4) R] 1 :=
  ⟨_, h.box.mono (fun g => ⟨fun _ hx => (Band.tsupport_tape g (subset_closure hx)).1, le_rfl⟩),
   h.tape _⟩

lemma voice {c : Hy (Band θ)} (h : Band.Voice τ R c) (hR : 0 < R) :
    Funded .base τ true univ (high θ) c.song := by
  have ht : τ.datum (Cx.single c.song) ≲g[(stGauge θ θ.mid).cx] 1 := by
    exact (st_valid.evValid.cx_single h.melody.slice).congr (.of_forall (Cx.ext fun _ => by
      simp [datum, Cx.single_apply]))
  simpa using upgrade v (h.loop.mono Loop.single) (.of_forall norm_one) hR
    ((Page.ink_valid ..).evValid.cx_single (ink h.melody)) ht 1 (.const _)

lemma choir {c : Hy (Cx (Band θ))} (h : Band.Choir τ R z c) (hR : 0 < R)
    {a : Hy ℂ} (ha : ‖a‖ ≲ 1) :
    Funded .base τ true univ (high θ) (Band.wind z c a) :=
  upgrade v h.turns h.unit hR
    ((Page.ink_valid ..).evValid.cx_iff.mpr
      ⟨ink (h.melody 1 (.const _)), ink (h.melody _ (.const _))⟩)
    (st_valid.evValid.cx_iff.mpr
      ⟨(h.melody 1 (.const _)).slice, (h.melody _ (.const _)).slice⟩) a ha

end Alto

/-! ## The local bootstrap -/

namespace Alto

open Branching.Ground SmoothBranching.Ground

@[upar_def] def pitch (θ : Turf) : ℕ := Plant.power θ + 520

/-- Local product patch in the exterior. -/
structure Patch (s : Plant θ) (t : Set ℝ) (x : Set (V 3)) : Prop where
  openT : IsOpen t
  time : Span t
  space : IsOpen x
  convex : Convex ℝ x
  sub : slabOn t x ⊆ s.porch

/-- Spatial high estimates, here restricted to product patches. -/
structure Seed (θ : Turf) (t : Hy (Set ℝ)) (x : Hy (Set (V 3))) (u : Hy (Ground (Ten ℝ))) : Prop where
  val : u ≲g[RgOn (pitch θ+2) 0 t x] 1
  vel : u.dt ≲g[RgOn (pitch θ+1) 0 t x] 1

variable {s : Plant θ} {t : Hy (Set ℝ)} {x : Hy (Set (V 3))}

local notation "U" => Ground (Ten ℝ)

/-- Spatial seeds on the exterior. -/
def Stage (s : Plant θ) (u : Hy U) :=
  ∀ (t : Hy (Set ℝ)) (x : Hy (Set (V 3))), Ev (Patch s t x) → Seed θ t x u

lemma patch_exists {y : V 4} (hy : y ∈ s.porch) :
    ∃ t x, Patch s t x ∧ y ∈ slabOn t x := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (exterior_open _) y hy
  refine ⟨Metric.ball (y 0) r, Metric.ball (sp y) r, ⟨Metric.isOpen_ball,
      ⟨convex_ball .., by
        rw [Real.ball_eq_Ioo]
        exact (Ioo_infinite (by linarith)).nontrivial⟩,
      Metric.isOpen_ball, convex_ball .., fun z hz => h ?_⟩,
    Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  rw [Metric.mem_ball, dist_eq_norm]
  -- decompose norm
  rw [← tx_sp (z-y), norm_tx]
  exact max_lt (by simpa [dist_eq_norm] using hz.1) (by simpa [dist_eq_norm] using! hz.2)

lemma trim {u : Hy U}
    (h : ∀ (t : Hy (Set ℝ)) (x : Hy (Set (V 3))), Ev (Patch s t x) →
      u ≲g[IsoOn (pitch θ + 2) t x] 1) :
    Mill.Trim s u.uncurry := by
  intro y hy
  obtain ⟨t, h'⟩ := ev_exists.mp (hy.mono patch_exists)
  obtain ⟨x, h'⟩ := ev_exists.mp h'
  obtain ⟨p, y⟩ := ev_and.mp h'
  exact ((h t x p).isoOn_jet (p.mono Patch.openT) (p.mono Patch.space) y).of_le
    (.of_forall (by unfold Mill.roof pitch; omega))

lemma compact_range {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : V 4 → E} {k : ℕ} (h : High k 1 f) :
    ∃ K, IsCompact K ∧ ∀ z, f z ∈ K := by
  have g : f ≲g[Gauge.ofNorm.cube k univ] 1 := GBound.cube_univ_of_jet h
  obtain ⟨C, -, g⟩ := (Gauge.ofNorm_valid.cube k univ).evValid.bound_one.mp g
  exact ⟨_, isCompact_closedBall 0 C, fun z => mem_closedBall_zero_iff.mpr
    (Gauge.cube_apply (ev_const.mp g) (mem_univ z))⟩

lemma Patch.here {t : Set ℝ} {x : Set (V 3)} (p : Patch s t x)
    {a : ℝ} {y : V 3} (ha : a ∈ t) (hy : y ∈ x) :
    sp (tx a y) ∈ ki ∧ tx a y ∉ s.low :=
  have h := p.sub (a := tx a y) ⟨ha, by simpa⟩
  ⟨show rad _ ≤ 0.133 from le_of_lt h.1, fun k => h.2 (subset_closure k)⟩

section

abbrev form (s : Plant θ) := (clip s.guard).form
abbrev wire (s : Plant θ) := s.τ.scene.envBase

lemma jet_tx (f : U) (a : ℝ) (y : V 3) :
    WJ.j2 f.uncurry (tx a y) = f.j2 a y := by
  rw [← uncurry_j2, uncurry_tx]

lemma state_tx (s : Plant θ) (a : ℝ) (y : V 3) :
    s.rule.state s.b (tx a y) = (wire s a y, s.τ.u.j2 a y) :=
  Prod.ext (uncurry_tx (wire s) a y) (jet_tx s.τ.u a y)

variable [Cusp.Engine] [ClipAPI] (h : s.Root)
include h

lemma wire_iso : wire s ≲g[IsoOn (pitch θ) t x] 1 := by
  have g : wire s ≲g[IsoOn (pitch θ) univ univ] 1 := by
    rw [IsoOn_univ]
    exact GBound.iso_univ_of_jet (h.quiet_rule _).high
  exact g.isoOn_mono (.of_forall fun _ => trivial) (.of_forall fun _ => trivial)

lemma room :
    ∃ K, IsCompact K ∧ ∀ a y, (wire s a y, s.τ.u a y) ∈ K := by
  obtain ⟨_, p, q⟩ := compact_range (f := (wire s).uncurry) (h.quiet_rule 0).high
  obtain ⟨_, b, g⟩ := compact_range h.b_high
  refine ⟨_, p.prod b, fun a y => ?_⟩
  rw [← uncurry_tx (wire s), ← uncurry_tx s.τ.u]
  exact ⟨q _, g _⟩

omit [ClipAPI] in
lemma bc : Ev (s.τ.u.ClassOn 2 t x) :=
  .of_forall fun _ _ _ _ => h.b_cd.contDiffAt.of_le (by norm_num)

variable [RegAPI] (hs : Stage s s.τ.u)
include hs

lemma boot (p : Ev (Patch s t x)) : s.τ.u ≲g[IsoOn (pitch θ+2) t x] 1 := by
  obtain ⟨_, cp, m⟩ := room h
  refine (hs _ _ p).val.local_boot_form (hs _ _ p).vel (bc h)
    (p.mono Patch.time) (p.mono Patch.space) (ClipAPI.regular s.guard)
    cp (.of_forall fun _ _ _ _ => m _ _) (wire_iso h)
    (IsoOn_evValid.zero.isoOn_congr ?_)
  filter_upwards [p] with _ p a ha y hy
  obtain ⟨k, d⟩ := p.here ha hy
  change 0 = (form s).resid (wire s a y, _)
  rw [← state_tx]
  exact (h.ground_eq k d).symm

lemma base_trim : Mill.Trim s s.b :=
  trim (fun _ _ => boot h hs)

set_option synthInstance.maxSize 1024

lemma localData (p : Ev (Patch s t x)) :
    (form s).IsoData .base (Ultra.Box.unit ∅) (pitch θ) t x (wire s) s.τ.u :=
  let ⟨_, cp, m⟩ := room h
  ⟨ClipAPI.regular _, ⟨_, .of_forall le_rfl⟩,
    (wire_iso h).const_box IsoOn_evValid _,
    ((boot h hs p).isoOn_j2 (bc h) (p.mono Patch.time) (p.mono Patch.space)
      (p.mono Patch.convex)).const_box IsoOn_evValid _,
    ⟨_, cp, .of_forall fun _ _ _ _ _ => m _ _⟩⟩

lemma column {v : Hy U} (g : Stage s v) (low : High (θ.S/4) 1 v.uncurry)
    (law : Ev (EqOn (s.τ.dF v).uncurry 0 (sp ⁻¹' ki))) :
    Mill.Column s v.uncurry := by
  refine ⟨low, by simpa only [Ground.curry_uncurry], trim (fun t x p => ?_)⟩
  have c2 := low.c2 (by have := h.S; omega)
  have z : (form s).deval (wire s) s.τ.u 0 v ≲g[IsoOn (pitch θ) t x] 1 := by
    refine IsoOn_evValid.zero.isoOn_congr ?_
    filter_upwards [p, c2, law] with i p c2 law a ha y hy
    obtain ⟨k, d⟩ := p.here ha hy
    change 0 = fderiv ℝ (form s).resid (wire s a y, _) (0, v.j2 a y)
    rw [← state_tx, ← jet_tx]
    symm
    refine ((s.rule.lin_eq c2.contDiffAt).symm.trans ?_)
    rw [(Relay.refl (v := s.τ.u) (h.silent k d) (h.ready _ _ k)).lin (w := v) c2.contDiffAt rfl]
    simpa [Take.dF, h.off] using law k
  have c : Ev (v.ClassOn 2 t x) := c2.mono fun cd _ _ _ _ => cd.contDiffAt
  exact ((localData h hs p).boot_variation
    ((g _ _ p).val.localSeed (g _ _ p).vel c (p.mono Patch.time) (p.mono Patch.space))
    (IsoOn_evValid.box _).zero (z.const_box IsoOn_evValid _)).of_const_box

end

/-! ## Splitting into remainder and playback -/

lemma stage [RegAPI] {u c : Hy U} (hc : Stage s c)
    (cd : Ev (u.Class 1 univ))
    {j : ℝ} (rem : u-c ≲g[Wave j univ] 1) (hj : pitch θ + 4 ≤ j) :
    Stage s u := by
  have f : u-c ≲g[WS j 0 univ] 1 :=
    rem.map (.of_forall fun _ h => Gauge.cube_zero_iff.mpr
      ⟨h.nonneg, fun t ht => (h.pair _ ht).1⟩)
  have g : (u-c).dt ≲g[WS (j-1) 0 univ] 1 :=
    rem.map (.of_forall fun _ h => Gauge.cube_zero_iff.mpr
      ⟨h.nonneg, fun t ht => (h.pair _ ht).2⟩)
  have f : u-c ≲g[Rg (pitch θ + 2) 0 univ] 1 :=
    (f.ws_of_le (by push_cast; linarith) le_rfl).ws_rg
  have g : (u-c).dt ≲g[Rg (pitch θ + 1) 0 univ] 1 :=
    (g.ws_of_le (by push_cast; linarith) le_rfl).ws_rg
  intro t x p
  have ht : Ev (t ⊆ univ) := .of_forall fun _ => trivial
  have hx : Ev (x ⊆ univ) := .of_forall fun _ => trivial
  refine ⟨(RgOn_evValid.add (hc _ _ p).val (f.rgOn_mono ht hx)).congr (.of_forall (by simp)),
    (RgOn_evValid.add (hc _ _ p).vel (g.rgOn_mono ht hx)).congr ?_⟩
  filter_upwards [cd, rem.mem] with _ cd ⟨_, w⟩
  have e := cd.dt_sub w.smooth
  rw [sub_sub_cancel, eqOn_univ] at e
  rw [e, sub_add_cancel]

/-- Spatial jets of both Cauchy data. -/
def RimJet (θ : Turf) (f : Hy U) (a : Hy ℝ) (y : Hy (V 3)) :=
  JetAt .base (pitch θ+2) 1 (f a) y ∧ JetAt .base (pitch θ+1) 1 (f.dt a) y

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma osc_map {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : Hy E} {f : Hy (E → F)} {k : ℕ} (L : F →L[ℝ] G)
    (h : Osc .base k f x) : Osc .base k (fun y => L (f y)) x := by
  simpa only [Osc, map_sub] using h.map L

/-- Chain rule through anisotropic inputs: one time derivative on
the view is enough to bound both high spatial jets. -/
lemma rimJet {w : Hy (ℝ → E)} {L : Hy (V 4 × E → Ten ℝ)} {a : Hy ℝ} {y : Hy (V 3)}
    (h : JetAt .base (pitch θ+2) 1 L (tx a y, w a))
    (g : JetAt .base 1 1 w a) :
    RimJet θ (fun t x => L (tx t x, w t)) a y := by
  have o (k : ℕ) : Osc .base k (fun x => (tx a x, w a)) y :=
    (osc_map (txCLE 3).toContinuousLinearMap ((Osc.const (c := a)).pair Osc.id)).pair .const
  refine ⟨(o _).into h, ?_⟩
  have v := ((g.fderiv (k := 0)).map (ContinuousLinearMap.apply ℝ E (1 : ℝ))).val
  have j : JetAt .base (pitch θ+1) 1 (fun _ => (tx 1 (0 : V 3), fderiv ℝ w a 1)) y :=
    (.prodMk (.const (.const _)) (.const v))
  have d := ((o (pitch θ+1)).into h.fderiv).clm_apply j (.const _)
  simp only [mul_one] at d
  apply d.congr
  filter_upwards [h.cd, g.cd, (o 0).cont] with i h g o
  filter_upwards [o.eventually (h.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _)))] with x hx
  have k : HasDerivAt (fun t => tx t x) (tx 1 0) a :=
    (txCLE 3).hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id _).prodMk (hasDerivAt_const _ x))
  have l := k.prodMk (g.differentiableAt (by simp)).hasDerivAt
  exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a l).deriv

end

lemma rim_zero {a : Hy ℝ} {y : Hy (V 3)} {f : Hy U}
    (h : Ev (f.uncurry =ᶠ[𝓝 (tx a y)] 0)) :
    RimJet θ f a y := by
  constructor <;> apply JetAt.zero.congr <;> filter_upwards [h] with i h
  · have c : ContinuousAt (tx a) y :=
      (txCLE 3).continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact (c.eventually h).mono fun _ hx => by simpa using hx
  · have c : ContinuousAt (tx a) y :=
      (txCLE 3).continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [c.eventually h.eventually_nhds] with x hx
    have c' : ContinuousAt (tx · x) a :=
      (txCLE 3).continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
    have e : (fun b => f b x) =ᶠ[𝓝 a] 0 :=
      (c'.eventually hx).mono fun _ g => by simpa using g
    simpa [dt] using e.deriv_eq

variable [Cusp.Engine]

lemma hush {f : U} (h : s.Root) (g : s.N.Hushed s.ref f)
    {z : V 4} (hz : z ∈ s.porch) (hc : s.N.f z < -2) :
    f.uncurry =ᶠ[𝓝 z] 0 := by
  filter_upwards [(exterior_open _).eventually_mem hz,
    h.built.smooth.continuous.continuousAt.eventually (gt_mem_nhds hc)] with x hx cap
  have hl : x ∉ s.low := fun k => hx.2 (subset_closure k)
  rw [Plant.low, Mold.mem_D] at hl
  obtain ⟨b, c⟩ := Classical.not_imp.mp (fun k => hl ⟨cap, k⟩)
  have t : rad (sp x) < 0.133 := hx.1
  exact g.above ((norm_le_rad _).trans (t.le.trans (by norm_num)))
    (δ_pos h.built).le (h.built.patch_small b).2.le (by
      rw [sub_eq_add_neg s.N.hi]; exact le_of_not_gt c)

/-- The porch outside this cap is a uniformly positive distance
from the singularity. -/
lemma away (h : s.Root) {z : Hy (V 4)} (hz : Ev (z ∈ s.porch))
    (hc : Ev (-2 ≤ s.N.f z)) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (δ ≤ dist (sp z) ((s.τ.frame (z 0)).X 0)) := by
  by_contra! hsmall
  obtain ⟨x, e⟩ := echo (show 0 < s.R.P by rw [h.period]; exact h.pos) (x := z)
    (bound_one_iff.mpr ⟨0.133, hz.mono fun hz => by
      rw [abs_norm]; exact (norm_le_rad _).trans (le_of_lt hz.1)⟩)
  let t : Hy (V 4) := s.τ.tip.tip (z 0)
  have g : Near (𝓝 0) (t-z) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [ev_not.mpr (hsmall δ hd)] with i hi
    change dist (tx (z 0) ((s.τ.frame (z 0)).X 0) - z) 0 < δ
    conv_lhs => lhs; rhs; rw [← tx_sp z]
    rwa [dist_zero_right, ← tx_sub, norm_tx, sub_self, norm_zero, max_eq_right (norm_nonneg _),
      ← dist_eq_norm, dist_comm, ← not_le]
  have e' : Echo s.R.P t x := by simpa using e.add g
  have zero : s.ref.coord x = 0 :=
    (e'.map h.poised.periodic h.poised.continuous.continuousAt).unique
      (by simp only [t, h.coord_tip]; exact tendsto_const_nhds)
  have lim := e.map h.built.periodic h.built.smooth.continuous.continuousAt
  exact ev_not.mp (hc.mono fun hc => not_lt.mpr hc)
    (lim.mem (gt_mem_nhds (h.built.box_fits x (zero ▸ box_zero h.built)).2))

omit [Cusp.Engine] in
lemma stage_of_rim {u : Hy U}
    (h : ∀ (a : Hy ℝ) (y : Hy (V 3)), Ev (tx a y ∈ s.porch) → RimJet θ u a y) :
    Stage s u := by
  intro t x p
  have ht (a : Hy ℝ) (ha : Ev (a ∈ t)) (y : Hy (V 3)) (hy : Ev (y ∈ x)) :
      RimJet θ u a y :=
    h a y (filter_all _ => (¡p).sub ⟨¡ha, by simpa using ¡hy⟩)
  have lift {k : ℕ} {f : Hy U} (g : ∀ (a : Hy ℝ), Ev (a ∈ t) →
      ∀ y : Hy (V 3), Ev (y ∈ x) → JetAt .base k 1 (f a) y) :
      f ≲g[RgOn k 0 t x] 1 :=
    let ⟨r, hr, hp, h⟩ := (Gauge.ofNorm_valid.evValid.cube k x).uniform_const (· ∈ t) f 1
      (fun a ha => GBound.cube_of_jet (p.mono Patch.space) (p.mono Patch.convex) (g a ha))
    ⟨r, filter_all _ => Gauge.cube_zero_iff.mpr ⟨¡hp, ¡h⟩, hr⟩
  exact ⟨lift (fun _ ha _ hy => (ht _ ha _ hy).1), lift (fun _ ha _ hy => (ht _ ha _ hy).2)⟩

/-! ## Playback estimates -/

omit [Cusp.Engine] in
lemma slot {f : Hy (ℝ → Cusp.Slots θ)} {k : ℕ}
    (g : f ≲g[Gauge.ofNorm.cube k univ] 1) (hk : 2 ≤ k) (a : Hy ℝ) :
    JetAt .base 1 1 f a := by
  have g : f ≲g[Gauge.ofNorm.cube 2 univ] 1 :=
    g.map (.of_forall fun _ h => Gauge.cube_of_le h hk)
  exact g.cube_jet (.of_forall isOpen_univ) (.of_forall (mem_univ _))

section
variable (h : s.Root)
include h

lemma slotRef (a : Hy ℝ) : JetAt .base 1 1 s.τ.slots a :=
  slot ((Gauge.ofNorm_valid.cube _ _).bound_const h.on.pitch)
    (by unfold Turf.pitch Turf.sound Turf.cash; upar at h.valid.tower) a

lemma osc_tip (a : Hy ℝ) : Osc .base 1 s.τ.tip.tip a :=
  let X := ((Frame.Slot.lin_X (a := θ.a) 0).mk' _).toContinuousLinearMap
  osc_map (txCLE 3).toContinuousLinearMap
    (Osc.id.pair (.of_jet ((slotRef h a).fst.map X)))

lemma view_jet (a : Hy ℝ) : JetAt .base 1 1 s.τ.tip.view a :=
  (.prodMk (.const (.const _)) (.prodMk (slotRef h a)
    ((osc_tip h a).into ((h.b_high.of_le (by have := h.S; omega)) _))))

lemma view_loop : Function.Periodic s.τ.tip.view s.P := by
  intro a
  change (_, s.τ.slots _, s.b (tx _ ((s.τ.slots _).frame.X 0))) =
    (_, s.τ.slots _, s.b (tx _ ((s.τ.slots _).frame.X 0)))
  rw [h.on.period_slots, Plant.b, uncurry_tx, uncurry_tx, h.on.period]

lemma view_compact : IsCompact (range s.τ.tip.view) := by
  rw [← (view_loop h).image_Icc h.pos 0]
  exact isCompact_Icc.image (continuous_iff_continuousAt.mpr fun a =>
    (ev_const.mp (view_jet h a).cd).continuousAt)

lemma well (a) : (s.τ.tip.view a).Well s.τ.cut :=
  h.on.reg.toWell.view (mem_univ a)

end

/-- Clean bound on a unit-twist or ordinary tape. -/
def Choir (s : Plant θ) (dp : Hy (ℤ → Page)) :=
  ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, Ev (Cusp.tape θ s.P 0 R dp C)

lemma choir_base (h : s.Root) :
    Choir s (fun _ => s.τ.tape) := by
  obtain ⟨R, hR, h⟩ := h.on.tape
  exact ⟨_, hR, Weyl.size (θ.S^4) s.τ.tape, .of_forall fun _ => ⟨h, by simp⟩⟩

omit [Cusp.Engine] in
lemma choir_note {r : Hy Frame.Rates} {l : Hy ℝ} {dp : Hy (ℤ → Page)} (n : Taped .base r l 1 dp) :
    Choir s dp := by
  obtain ⟨Q, hQ, h⟩ := n.box
  obtain ⟨M, hM, -, b⟩ := Budget.base.uniform (fun _ => True) (fun j => Weyl.size (θ.S^4) (dp j))
    (fun _ => 1) (fun _ _ => n.size (θ.S^4) _ 0)
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp (Budget.base.bound_one.mpr hM))
  refine ⟨_, hQ, C, ?_⟩
  filter_upwards [h, hC, b] with _ h hC b j
  refine ⟨fun _ g => (h j (subset_closure g)).1, ?_⟩
  simpa using (le_abs_self _).trans ((b j trivial).trans
    (by simpa using (le_abs_self _).trans hC : _ ≤ C))

variable [Cusp.EmitAPI]

lemma emit (h : s.Root) {dp : Hy (ℤ → Page)} (hp : Choir s dp)
    {a : Hy ℝ} {y : Hy (V 3)} (hy : Ev (tx a y ∈ s.porch))
    (hc : Ev (-2 ≤ s.N.f (tx a y))) :
    JetAt .base (pitch θ+3) 1 (Cusp.emit θ s.τ.cut s.P dp) (tx a y, s.τ.tip.view a) := by
  obtain ⟨δ, hd, d⟩ := away h hy hc
  obtain ⟨R, hR, C, hC⟩ := hp
  obtain ⟨K, off⟩ := Cusp.EmitAPI.off h.valid h.pos hR (view_compact h)
    (by rintro _ ⟨a, rfl⟩; exact well h a) hd le_rfl (by norm_num)
  have e : Ev (ContDiffAt ℝ ↑(pitch θ+3 : ℕ) (Cusp.emit θ s.τ.cut s.P dp)
      (tx a y, s.τ.tip.view a) ∧
      jnorm (pitch θ+3) (Cusp.emit θ s.τ.cut s.P dp) (tx a y, s.τ.tip.view a) ≤ K * C) := by
    have l : pitch θ+3 ≤ θ.S^2 := by upar at h.valid.tower
    filter_upwards [hy, d, hC] with _ hy d c
    have t := off _ (mem_range_self a) (tx a y)
      ((norm_le_rad _).trans ((le_of_lt hy.1).trans (by norm_num))) d _ _ c
    refine ⟨(t _ l).1, jnorm_le_iff.mpr fun j hj => ?_⟩
    simpa only [zero_mul, Real.exp_zero, mul_one] using (t j (hj.trans l)).2
  exact ⟨e.mono And.left,
    .trans (.of_le (.of_forall (jnorm_nonneg ..)) (e.mono And.right)) (.const _)⟩

lemma play (h : s.Root) (g : s.N.Hushed s.ref s.τ.cusp) :
    Stage s s.τ.cusp := by
  refine stage_of_rim fun a y hy => ?_
  by_cases c : Ev (-2 ≤ s.N.f (tx a y))
  · have eq : s.τ.cusp =
        fun t x => Cusp.emit θ s.τ.cut s.P (fun _ => s.τ.tape) (tx t x, s.τ.tip.view t) :=
      funext fun _ => funext fun _ => Cusp.EmitAPI.play ..
    rw [eq]
    exact rimJet ((emit h (choir_base h) hy c).of_le (.of_forall (by omega))) (view_jet h a)
  · exact rim_zero (filter_all _ => hush h g ¡hy (not_le.mp ¡(ev_not.mpr c)))

lemma dplay (h : s.Root) (v : Hy (Cusp.Input θ)) (dp : Hy (ℤ → Page)) (q : Choir s dp)
    (view : ∀ a : Hy ℝ, JetAt .base 1 1 (s.τ.tip.dview v) a)
    (g : Ev (s.N.Hushed s.ref
      (s.τ.tip.dplay v s.τ.cut s.P (fun _ => s.τ.tape) dp))) :
    Stage s (s.τ.tip.dplay v s.τ.cut s.P (fun _ => s.τ.tape) dp) := by
  let L := V 4 × (Cusp.View θ × Cusp.View θ)
  let f : Hy (L → Ten ℝ) := fun z =>
    fderiv ℝ (Cusp.emit θ s.τ.cut s.P (fun _ => s.τ.tape)) (z.1, z.2.1) (0, z.2.2) +
    Cusp.emit θ s.τ.cut s.P dp (z.1, z.2.1)
  have eq [UIdx] : s.τ.tip.dplay v s.τ.cut s.P (fun _ => s.τ.tape) dp =
      fun t x => f (tx t x, s.τ.tip.view t, s.τ.tip.dview v t) :=
    funext fun t => funext fun x => Cusp.EmitAPI.dplay h.valid h.pos _ _ (well h t) x
  refine stage_of_rim fun a y hy => ?_
  by_cases c : Ev (-2 ≤ s.N.f (tx a y))
  · simp only [@eq]
    refine rimJet (L := f) ?_ ((view_jet h a).prodMk (view a))
    have X : Osc .base (pitch θ+2) (fun z : L => (z.1, z.2.1))
        (tx a y, s.τ.tip.view a, s.τ.tip.dview v a) :=
      Osc.id.fst.pair Osc.id.snd.fst
    have B : JetAt .base (pitch θ+2) 1 (fun z : L => z.2.2)
        (tx a y, s.τ.tip.view a, s.τ.tip.dview v a) :=
      Osc.id.snd.snd.into (.id (view a).val)
    refine JetAt.add ?_ (X.into ((emit h q hy c).of_le (.of_forall (by omega))))
    simpa only [mul_one] using!
      (X.into ((emit h (choir_base h) hy c).fderiv)).clm_apply (.prodMk .zero B) (.const _)
  · exact rim_zero (filter_all _ => hush h ¡g ¡hy (not_le.mp ¡(ev_not.mpr c)))

/-! ## From songs to trim -/

variable [Tracks] [ClipAPI] [RegAPI] [Cusp.FlashAPI]

structure Tuned (s : Plant θ) : Prop where
  root : s.Root
  gold : s.τ.Golden
  venue : s.τ.Venue θ.attic
  cone : tsupport s.τ.tape ⊆ s.N.cone s.τ.rates

omit [Cusp.EmitAPI] [Cusp.FlashAPI] [Tracks] [ClipAPI] [RegAPI] in
lemma current (h : s.Root) : s.ref = s.τ.view := by
  simp [Plant.ref, Ref.view, h.rates, h.frame, Take.view]
  rfl

namespace Tuned

variable (h : Tuned s)
include h

omit [ClipAPI] in
lemma baseStage : Stage s s.τ.u := by
  have g : s.N.Hushed s.ref s.τ.cusp := by
    rw [current h.root]
    exact Mold.hushed_cusp h.root.on h.cone
  exact stage (play h.root g) (.of_forall fun _ _ _ =>
    h.root.b_cd.contDiffAt.of_le (by norm_num))
    (Wave_valid.bound_const h.gold.high) (by upar at h.root.valid.tower)

lemma trim : Mill.Trim s s.b :=
  base_trim h.root h.baseStage

variable [LawAPI] [StateAPI]

lemma song {w : Hy (Song θ)}
    (f : Take.Funded .base s.τ true univ (high θ) w)
    (n : Note s.τ s.N w) (hr : Ev (w.rates = 0)) (hf : Ev (w.force = 0)) :
    Mill.Column s w.u.uncurry := by
  have b : Ev s.τ.Basic := .of_forall h.root.on.toBasic
  have := h.root.S
  have low : High (θ.S/4) 1 w.u.uncurry :=
    .of_iso f.iso (by omega)
  have law : Ev (EqOn (s.τ.dF w.u).uncurry 0 (sp ⁻¹' ki)) := by
    filter_upwards [f.tune b, hf] with i t hz x hx
    exact (t.eqn (x 0) trivial hx).trans (by rw [hz]; rfl)
  refine column h.root h.baseStage ?_ low law
  have cd := low.c2 (by omega)
  refine stage (c := songCusp s.τ w) ?_
    (cd.mono fun g _ _ _ => g.contDiffAt.of_le (by norm_num))
    (f.wave b Span.univ) (by unfold high; upar at h.root.valid.tower)
  refine dplay h.root (songTip w) w.tape (choir_note n.tape) ?_ ?_
  · intro a
    have o := osc_tip h.root a
    have r := slot f.slots (by omega) a
    have v := r.fst.map ((Cusp.Input.lin_pt (θ := θ)).mk' _).toContinuousLinearMap
    have x := o.into ((low.of_le (by omega)) _)
    have y := o.into (((h.root.b_high.of_le (by omega)) _).fderiv)
    refine .prodMk (.const (show ‖w.rates‖ ≲[Budget.base] 1 from
      .of_le (.of_forall (norm_nonneg _)) (hr.mono fun hr => by simp [hr]))) (.prodMk r (x.add ?_))
    simpa only [mul_one] using! y.clm_apply v (.const _)
  · rw [current h.root]
    exact n.hushed h.root.on h.cone

omit [ClipAPI] [RegAPI] [Cusp.EmitAPI] [Cusp.FlashAPI] [LawAPI] [StateAPI] in
lemma kappa : 0 ≤ s.τ.rates.κ := by
  rw [← h.root.rates]
  exact h.root.poised.weights.κ_pos.le

variable [Green.Fast] {R : ℝ} (hR : 0 < R) (hb : Page.box R ⊆ s.N.cone s.τ.rates)
include hR hb

lemma real {c : Hy (Band θ)} (g : Band.Voice s.τ R c) :
    Mill.Column s c.u.uncurry :=
  h.song (voice h.venue g hR) (g.note h.kappa hR hb) (.of_forall rfl) g.unforced

lemma complex {z : Hy ℂ} {c : Hy (Cx (Band θ))} (g : Band.Choir s.τ R z c)
    {a : Hy ℂ} (ha : ‖a‖ ≲ 1) :
    Mill.Column s (c a).u.uncurry :=
  h.song (choir h.venue g hR ha) (g.note st_valid h.kappa hR hb ha)
    (.of_forall rfl) (g.unforced.mono fun h => h a)

end Tuned

omit [ClipAPI] [RegAPI] [Cusp.Engine] [Cusp.EmitAPI] [Cusp.FlashAPI]

lemma real_loop {R : ℝ} {τ : Take θ} {c : Band θ} (g : Band.Voice τ R c) :
    Function.Periodic c.u.uncurry (tx τ.P 0) := by
  apply periodic_uncurry.mpr
  intro t
  have d := congrArg (fun w : Song θ => w.body.u t) (ev_const.mp g.loop).2.1
  change c.u (t + ((1 : ℤ) : ℝ)*_) = _ at d
  simpa using! d

lemma twist {τ : Take θ} {R : ℝ} {z : Hy ℂ} {c : Hy (Cx (Band θ))}
    (g : Band.Choir τ R z c) :
    Ev (∀ w x, (c w).u.uncurry (x + tx τ.P 0) = (c (w*z)).u.uncurry x) := by
  filter_upwards [g.turns] with i h w x
  have e : Song.shift τ.P 1 _ = Band.wind z c (w*z) :=
    congrArg (· w) h.2.1
  have d := congrArg (fun u : Song θ => u.body.u (x 0) (sp x)) e
  change (c w).u (x 0 + ((1 : ℤ) : ℝ)*_) _ = (c (w*z)).u _ _ at d
  simpa only [uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, Int.cast_one, one_mul]
    using d

end Alto

/-! ## Starting at a given show -/

open Port.Control
open Port.Control.Base (show0)

/-- Plant on the campaign reference. -/
def basePlant [Base] (e : Cal.Env) (N : Mold) (guard : ℕ) (width : ℝ) : Plant e.θ :=
  ⟨(show0 e).toTake, (show0 e).ref, N, guard, width⟩

namespace Alto

variable [Keys] [Album.Base] [Base] [Ray.Layout] [Cusp.Engine] [Tracks]
  {e : Cal.Env} {M N : Mold} {guard : ℕ} {width : ℝ}

variable [ClipAPI] [Ground.RegAPI] [Cusp.EmitAPI] [Cusp.FlashAPI] [LawAPI]
  [StateAPI] [Green.Fast]

lemma book (g : Album.Good e) (p : Plan.Fits e M) (n : N.Refines M)
    (gold : (show0 e).Golden) (venue : (show0 e).Venue e.θ.attic)
    (h : (basePlant e N guard width).Root) :
    Mill.Playbook e (basePlant e N guard width) := by
  have b : Page.box (Album.Base.venue e) ⊆ N.cone (show0 e).rates := by
    simpa only [Mold.cone, n.hi, n.lo] using p.box_venue
  have k : Tuned (basePlant e N guard width) :=
    ⟨h, gold, venue, p.tape.trans b⟩
  exact {
    base := congrArg (fun s => s.toTake.u) g.base
    trim := k.trim
    real := fun a ha => k.real p.venue_pos b (g.real a ha)
    loop := fun a => real_loop (g.real a (.const _))
    complex := fun z hz i _ hw => k.complex p.venue_pos b (g.nil z hz i) hw
    twist := fun z hz i => twist (g.nil z hz i)
  }

end Alto

/-! ## Putting it together -/

lemma column_tone {b : Hy (Band θ)} {s : Plant θ}
    (h : Mill.Column s b.u.uncurry) : Tone s.τ b where
  field := by simpa only [Ground.curry_uncurry] using h.low.iso
  eqn := by simpa only [Ground.curry_uncurry] using h.eqn

@[expose] public section

section
open Branching.Stab.Laser.Exterior (Mount)
variable [Keys] [Album.Base] [Base] [Plan] [Ray.Layout] [Mount]

/-- The tighter cap is chosen from the geometric window width,
without using upper compatibility yet. -/
@[instance_reducible] def makeRim : Rim where
  rim e :=
    have : Nonempty Mold := ⟨Plan.mold e⟩
    Classical.epsilon fun N =>
      ∃ W ε, Patch (show0 e).ref (Plan.mold e) N W (Exterior.Wrap.windowWidth e) ε

private lemma rim_spec [Mold.ConstructionAPI] {e : Cal.Env} {δ : ℝ}
    (s : Sheltered (show0 e).ref (Plan.mold e)) (eq : δ = Exterior.Wrap.windowWidth e) (h : 0 < δ) :
    ∃ W ε, Patch (show0 e).ref (Plan.mold e) (@rim makeRim e) W δ ε := by
  have : Nonempty Mold := ⟨Plan.mold e⟩
  subst δ
  exact Classical.epsilon_spec (prepare s h)

end

namespace Pack

variable [Keys]

structure Output (e : Cal.Env) where
  arc : Arc e (Band e.θ)
  hearth : Hy (Cue e → Machine SymIx)

variable [Album.Base] [Base] [Plan] [Aperture.Data] [Cusp.Engine] {e : Cal.Env}

structure Success [Rim] (o : Output e) : Prop where
  grown : Grown (show0 e).toTake (show0 e).ref (Plan.mold e) (rim e)
    (Aperture.view e) (Aperture.band e) o.arc
  warm (p : Hy (Cue e)) (hp : Disk p) :
    Hearth e.θ (show0 e).P (show0 e).toTake.γ
      ((show0 e).scene.lc (o.arc.fn p).u).uncurry
      ((rim e).cap (-1)) (wd (rim e) (Aperture.view e p) (-1)) (o.hearth p)
  beam (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) :
    Tone (show0 e).toTake (Album.Base.beam e p).band
  echo (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    Tone (show0 e).toTake (Album.Base.echo e z i w).band

variable [Requested]

class Existence [Rim] : Prop where
  success {e : Cal.Env} : Requested.valid e → ∃ o : Output e, Success o

open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

variable [Ray.Layout] [Mount] [Wrap.Data]

omit [Requested] in
private lemma tip {N : Mold} {γ : ℕ} {r : ℝ} (root : (basePlant e N γ r).Root)
    {β} (md : Wrap.Metadata e (Exterior.board e) (show0 e).ref β)
    (p : Hy (Cue e)) (hp : Disk p) :
    Ev (∀ t, (Aperture.view e p).coord
      ((((Aperture.band e).fn p).take (show0 e).toTake).tip.tip t) = 0) := by
  obtain ⟨δ, hδ, a⟩ := md.align
  have g := (md.pose p hp).reg
  filter_upwards [a p hp, g.left, g.coord] with _ a left coord t
  have eq := a (tx t 0) (by simpa)
  rw [Board.X, Wrap.X, Frame.chart_tx, Frame.chart_tx] at eq
  rw [coord]
  change (Exterior.board e).tag.coord (Wrap.Z e p (tx t ((Wrap.frame e p t).X 0))) = 0
  rw [← eq, left]
  exact root.coord_tip t

variable [Tracks] [Gear.Climate] [Stage] [Cal.SiteCore] [Cal.SiteData]
  [RenderBaseAPI] [StoryAPI] [LatchAPI] [PaletteAPI] [PaletteGearAPI]
  [LoaderAPI] [Take.Loom] [Plan.API] [Album.Media]
  [ClipAPI] [Ground.RegAPI] [Cusp.EmitAPI] [Cusp.FlashAPI] [LawAPI] [StateAPI] [Green.Fast]
  [MoldAPI] [StencilOuterAPI] [Plant.API]

omit [Mount] [Wrap.Data] [Aperture.Data] in
private lemma reference (g : Requested.valid e) (N : Mold)
    (n : Sheltered (show0 e).ref N) (nr : N.Refines (Plan.mold e)) :
    ∃ γ r, (basePlant e N γ r).Root ∧
      Mill.Playbook e (basePlant e N γ r) ∧ (basePlant e N γ r).Lit := by
  have h := (RenderBaseAPI.rendered g).bare
  obtain ⟨rack, t⟩ := h.exists_tuned
  obtain ⟨p, _, ok⟩ := t.toMellow.exists_loaded (t.toLive.of_le le_top)
  obtain ⟨r, f⟩ := n.at_ref.mold
  have root : (basePlant e N p.γ r).Root :=
    ⟨n, t.toPlaying, t.off, rfl, rfl, h.story.mantle.i, rfl, rfl,
     h.hem.laid.inside, ok.base.ready, f⟩
  have venue := Take.Loom.attic h.golden (p := p) ⟨_, ok.base⟩
  have book := Alto.book (Album.Media.good g) (Plan.good g) nr h.golden venue root
  exact ⟨_, _, root, book, Plant.lit root ⟨h.ready, rack, t.toMellow⟩
    ((book.trim.high root).of_le (Nat.le_add_right ..))⟩

attribute [local instance] makeRim

theorem makeExistence [Ray.Layout.Suit] [Wrap.API] [Wrap.Upper] [Aperture.API]
    [Mold.ConstructionAPI] [Mill.API] : Existence where
  success {e} g := by
    have plan := Plan.good g
    obtain ⟨d, fit, eq⟩ := Wrap.Upper.helmet g
    let N := rim e
    obtain ⟨W, ε, b⟩ := rim_spec (e := e) ⟨plan.built, plan.cap⟩ eq fit.small
    obtain ⟨γ, r, root, book, lit⟩ := reference g N b.rim b.refines
    let s : Mill e := ⟨basePlant e N γ r, Plan.mold e, Aperture.band e,
      Aperture.view e, d, W, ε⟩
    have old := Aperture.good g
    have md := Wrap.API.metadata g
    have sound : s.Sound := {
      root := root
      book := book
      lit := lit
      patch := b
      fit := fit
      round := old.round
      copy := old.copy
      away := old.away
      velocity p hp := by
        filter_upwards [hp, old.recorded] with _ hp vel
        exact ⟨funext fun v => funext (vel p hp v).u,
          funext fun v => funext (vel p hp v).source⟩
      tip := tip root md
      honed p hp := (md.pose p hp).honed
    }
    obtain ⟨a, l, grown, warm⟩ := Mill.API.grow sound
    exact ⟨⟨a, l⟩, grown, warm,
      fun p hp => column_tone (s := s.toPlant) (book.real p hp),
      fun z hz i w hw => column_tone (s := s.toPlant) (book.complex z hz i w hw)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Fill.Pack.makeExistence

end Pack

variable [Keys] [Album.Base] [Base] [Plan] [Aperture.Data] [Cusp.Engine] [Rim]

def selection (e : Cal.Env) : Pack.Output e :=
  have : Nonempty (Pack.Output e) := ⟨⟨Aperture.band e, default⟩⟩
  Classical.epsilon Pack.Success

@[instance_reducible] def makeData : Data := ⟨fun e => (selection e).arc⟩

@[instance_reducible] def makeAux : Aux := ⟨fun e => (selection e).hearth⟩

variable [Requested] [Pack.Existence]

lemma success {e : Cal.Env} (g : Requested.valid e) : Pack.Success (selection e) :=
  Classical.epsilon_spec (Pack.Existence.success g)

theorem makeAPI : @API _ _ _ _ _ _ _ _ makeData makeAux := by
  let := makeData
  let := makeAux
  exact ⟨fun g => (success g).grown, fun g => (success g).warm,
    fun g => (success g).beam, fun g => (success g).echo⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Fill.makeRim
  Stabilization.Branching.Stab.Laser.Fill.makeData Stabilization.Branching.Stab.Laser.Fill.makeAux Stabilization.Branching.Stab.Laser.Fill.makeAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
