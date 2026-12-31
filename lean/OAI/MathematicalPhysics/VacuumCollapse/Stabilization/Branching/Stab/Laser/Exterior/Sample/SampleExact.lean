module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.StabPlayTailTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserExteriorPacketIO
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample

/-!
# Exact profiles for WKB sensors

The input to all the channels is a field of pairs `Atom`. The map from
this field to actuation is called `respond`. For the constraint channel
the input is the angle average of a constraint of modulated jet data,
*not* in general the constraint of the slow field; they do agree at zero
wavelength parameter (`report_zero`), by affinity in the gradient slot.

We also establish uniform response estimates.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Set Filter
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "J" => Jet1 G

variable {s : Scene} {P : ℝ} (a : OK s P)

abbrev Atom := G × Vec ℝ
abbrev Data := Reduced.Param × J

section
variable (s) (p : ℝ) (r d : Rep) (u v : TenField)

def respond (f : Sp → Atom) : Panel :=
  (s.act (s.collect (Ground.curry fun x => (f x).1) (Ground.curry fun x => (f x).2))).uncurry

def report (x : Sp) : Atom :=
  (r.g x, hoop (constraint s p r) x)

def dreport (x : Sp) : Atom :=
  (d.g x, hoop (dconstraint s p r d) x)

def raw (x : Sp) : Atom := (u x, Reduced.C (s.envBase.uncurry x, j1 u x))

def draw (x : Sp) : Atom :=
  (v x, fderiv ℝ Reduced.C (s.envBase.uncurry x, j1 u x) (0, j1 v x))

def Seen (f : Sp → Atom) : Prop := ∀ x ∈ s.setup.sensors, ContinuousAt f x

end

variable {p : ℝ} {r d : Rep} {x : Sp}

namespace OK

include a

lemma shape : Ha.Shape ⊤ s := by rw [a.shrink]; exact a.right.shape

lemma per : s.Periodic P := by rw [a.shrink]; exact a.right.periodic.shrink

lemma base : Profile ⊤ s.envBase := Scene.Smooth.envBase (by simpa using a.shape.smooth)

lemma probe {n} : s.probe n ⊆ s.setup.sensors := by
  rw [a.shrink]; intro y hy
  change y ∈ s.setup.sensors
  simpa only [Setup.shrink_sensors] using hy.2

lemma env_eq : env s p r = s.envBase.uncurry + respond s (report s p r) := by
  have hξ : s.xi = 0 := by rw [a.shrink]; rfl
  have hb : s.paint.bias = 0 := by rw [a.shrink]; rfl
  simp only [env, Exterior.sample, Scene.output, hξ, hb, add_zero, sub_zero]
  rfl

lemma actual_eq {u} : actual s u = s.envBase.uncurry + respond s (raw s u) := by
  have ho : s.offset = 0 := by
    rw [a.shrink]
    simp [Scene.offset, Setup.shrink, Paint.basic]
  have hr : orthodox.localC s (Ground.curry u) = Ground.curry fun x => (raw s u x).2 := by
    funext t x
    simp [raw, Doctrine.localC, orthodox, Ground.j1, Ground.curry_apply, j1]
  unfold actual Scene.env Doctrine.env
  rw [Doctrine.signals_eq, ho, add_zero, hr]; rfl

variable {f g : Sp → Atom}

lemma congr (h : EqOn f g s.setup.sensors) : respond s f = respond s g := by
  unfold respond
  refine congrArg (fun m => (s.act m).uncurry) (Signals.at_ext fun n => s.collect_congr ?_ ?_)
  all_goals simp only [Ground.uncurry_curry]; intro x hx; simp only [h (a.probe hx)]

lemma add (hf : Seen s f) (hg : Seen s g) :
    respond s (f + g) = respond s f + respond s g := by
  let b (k : Sp → Atom) := Ground.curry fun x => (k x).1
  let c (k : Sp → Atom) := Ground.curry fun x => (k x).2
  have h : s.collect (b f + b g) (c f + c g) =
      s.collect (b f) (c f) + s.collect (b g) (c g) := by
    refine Signals.at_ext fun n => ?_
    rw [Signals.at_add]
    apply a.shape.smooth.collect_add
    all_goals intro x hx
    · simpa [b] using (hf x (a.probe hx)).fst
    · simpa [b] using (hg x (a.probe hx)).fst
    · simpa [c] using (hf x (a.probe hx)).snd
    · simpa [c] using (hg x (a.probe hx)).snd
  change (s.act (s.collect (b f + b g) (c f + c g))).uncurry = _
  rw [h, s.act_add]; rfl
omit a in
private lemma sp_shift (x : Sp) (p : ℝ) : sp (x + tx p 0) = sp x := by ext; simp [sp]

lemma per_base : Function.Periodic s.envBase.uncurry (tx P 0) := by
  intro x; simp [Ground.uncurry_apply, sp_shift, a.per.envBase (x 0)]

lemma shift (f : Sp → Atom) (x) :
    respond s f (x + tx P 0) = respond s (fun y => f (y + tx P 0)) x := by
  unfold respond
  simp only [Ground.uncurry_apply]
  have h := a.per.collect_shift (Ground.curry fun z => (f z).1)
    (Ground.curry fun z => (f z).2) 1
  have e := a.per.act_shift 1 h (x 0)
  have sh {E : Type} (k : Sp → E) :
      (fun r => Ground.curry k (r + P)) = Ground.curry fun x => k (x + tx P 0) := by
    funext r y; simp only [Ground.curry_apply]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  simpa [sp_shift, sh] using congrFun e (sp x)

lemma off (hf : sp x ∈ cube) (hn : x ∉ s.setup.senders) (f) :
    respond s f =ᶠ[𝓝 x] 0 := by
  have h : s.senders = s.setup.senders := by rw [a.shrink, Setup.shrink_senders]; rfl
  apply notMem_tsupport_iff_eventuallyEq.mp
  exact fun hm => hn (h ▸ s.footprint_act _ ⟨hm, hf⟩)

end OK

lemma respond_smul (s : Scene) (c : ℝ) (f : Sp → Atom) :
    respond s (c • f) = c • respond s f := by
  change (s.act (s.collect (c • Ground.curry fun x => (f x).1)
    (c • Ground.curry fun x => (f x).2))).uncurry = _
  rw [s.collect_smul, s.act_smul]; rfl

lemma Seen.smul {f} (h : Seen s f) (c : ℝ) : Seen s (c • f) :=
  fun x hx => continuousAt_const.smul (h x hx)

include a in
lemma OK.sub {f g} (hf : Seen s f) (hg : Seen s g) :
    respond s (f - g) = respond s f - respond s g := by
  have e := a.add hf (hg.smul (-1))
  rw [respond_smul, neg_one_smul, neg_one_smul] at e
  simpa only [sub_eq_add_neg] using e

lemma denv_eq : denv s p r d = respond s (dreport s p r d) := rfl

lemma dactual_eq {u v} : dactual s u v = respond s (draw s u v) := by
  have e : orthodox.dlocalC s (Ground.curry u) (Ground.curry v) =
      Ground.curry fun x => (draw s u v x).2 := by
    funext t x
    simp [draw, Doctrine.dlocalC, orthodox, Ground.j1, Ground.curry_apply, j1]
  change (s.act (orthodox.dsignals _ _ _)).uncurry = _
  rw [Doctrine.dsignals_eq, e]
  rfl

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- C¹ jointly with correct derivative at center. -/
def Tick (y : E) (f : ℝ → E → F) (v : F) : Prop :=
  ContDiffAt ℝ 1 (Function.uncurry f) (0, y) ∧ HasDerivAt (fun t => f t y) v 0

variable {y : E} {f : ℝ → E → F} {g : E → F}

lemma Dot.tick (h : Dot y f g) : Tick y f (g y) :=
  ⟨h.1.of_le (by decide), h.2.self_of_nhds⟩

lemma Dot.diff (h : Dot y f g) (v : E) :
    Tick y (fun t z => fderiv ℝ (f t) z v) (fderiv ℝ g y v) := by
  have c := Wedge.cd_fderiv (m := 1) h.1 le_rfl
  refine ⟨c.clm_apply contDiffAt_const, ?_⟩
  have e : Wedge.delta f =ᶠ[𝓝 y] g := h.2.mono fun _ hv => hv.deriv
  have d := Wedge.hasDerivAt_delta c.differentiableAt_one
  rw [Wedge.delta_fderiv h.1, e.fderiv_eq] at d
  simpa using d.clm_apply (hasDerivAt_const _ v)

lemma Dot.line {u v : E → F} (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y) :
    Dot y (fun t => u + t • v) v := by
  refine ⟨(hu.comp _ contDiffAt_snd).add
    (contDiffAt_fst.smul (hv.comp _ contDiffAt_snd)), ?_⟩
  refine .of_forall fun z => ?_
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (v z)).const_add (u z))

lemma Tick.hoop {b : ℝ → Pad → F} {w : Pad → F}
    (h : ∀ θ, Tick (x, θ) b (w (x, θ))) :
    Tick x (fun t => hoop (b t)) (hoop w x) := by

  have c (θ) : ContDiffAt ℝ 1 (Function.uncurry fun y : ℝ × Sp => fun t => b y.1 (y.2, t))
      ((0, x), θ) :=
    (h θ).1.comp ((0, x), θ) (f := fun y => (y.1.1, y.1.2, y.2)) (by fun_prop)
  have d := contDiffAt_circleMean (by decide) c
  refine ⟨d, ?_⟩
  have f (θ) : ContDiffAt ℝ 1 (Function.uncurry fun t => fun a => b t (x, a)) (0, θ) :=
    (h θ).1.comp (0, θ) (f := fun y => (y.1, x, y.2)) (by fun_prop)
  have g := (contDiffAt_circleMean (by decide) f).differentiableAt_one.hasFDerivAt.hasDerivAt
  rw [fderiv_circleMean_apply f] at g
  convert g using 1
  · rfl
  exact circleMean_congr fun θ => (h θ).2.deriv.symm

private def speed (f : ℝ → Sp → F) (t : ℝ) (x : Sp) : F :=
  fderiv ℝ (Function.uncurry f) (t, x) (1, 0)

private lemma Tick.speed {f : ℝ → Sp → F} {v : F} (h : Tick x f v) :
    PathNear (fun t => Ground.curry (f t)) (fun t => Ground.curry (speed f t)) 0 x ∧
      speed f 0 x = v := by
  refine ⟨?_, (Wedge.delta_eq h.1.differentiableAt_one).symm.trans h.2.deriv⟩
  unfold PathNear
  simp only [Ground.uncurry_curry]
  filter_upwards [h.1.eventually (by decide)] with q c
  exact ⟨c.continuousAt,
    ((c.fderiv_right (m := 0) le_rfl).clm_apply contDiffAt_const).continuousAt,
    c.differentiableAt_one.hasFDerivAt.comp_hasDerivAt q.1 (f := fun t => (t, q.2))
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))⟩

end

include a in
lemma OK.tick {f : ℝ → Sp → Atom} {v : Sp → Atom}
    (h : ∀ x ∈ s.setup.sensors, Tick x f (v x)) (x) :
    HasDerivAt (fun t => respond s (f t) x) (respond s v x) 0 := by
  have g (y) (hy : y ∈ s.setup.sensors) : Tick y (fun t z => (f t z).1) (v y).1 :=
    ⟨(h y hy).1.fst, (h y hy).2.fst⟩
  have k (y) (hy : y ∈ s.setup.sensors) : Tick y (fun t z => (f t z).2) (v y).2 :=
    ⟨(h y hy).1.snd, (h y hy).2.snd⟩

  let w (y) := (speed (fun t z => (f t z).1) 0 y, speed (fun t z => (f t z).2) 0 y)
  have e : respond s w = respond s v := a.congr fun y hy =>
    Prod.ext (g y hy).speed.2 (k y hy).speed.2
  rw [← e]
  exact (a.shape.smooth.hasSlope_collect (fun y hy => (g y (a.probe hy)).speed.1)
    (fun y hy => (k y (a.probe hy)).speed.1)).act _

/-! ## Local calculus -/

structure At (r : Rep) (x : Sp) : Prop where
  g : ContDiffAt ℝ 2 r.g x
  φ : ContDiffAt ℝ 2 r.φ x
  amp (θ : ℝ) : ContDiffAt ℝ 2 r.amp (x, θ)

structure Ready (p : ℝ) (r : Rep) (x : Sp) : Prop extends At r x where
  good (θ : ℝ) : Reduced.Good (r.g x + p • r.amp (x, θ))

lemma Reg.here (h : Reg s r) (hx : x ∈ s.setup.sensors) : At r x :=
  ⟨h.g x hx, h.φ x hx, h.amp x hx⟩

lemma Proper.ready (h : Proper s p r) (hx : x ∈ s.setup.sensors) : Ready p r x :=
  ⟨h.toReg.here hx, h.good x hx⟩

lemma C_cd {n : ℕ∞ω} {z : Data} (h : Reduced.Good z.2.1) :
    ContDiffAt ℝ n Reduced.C z :=
  Reduced.C_cd contDiffAt_id h

section
variable {b : ℝ → Rep}

lemma tick_mod (g : Dot x (fun t => (b t).g) d.g)
    (f : Dot x (fun t => (b t).φ) d.φ)
    {θ} (e : Dot (x, θ) (fun t => (b t).amp) d.amp) :
    Tick (x, θ) (fun t => mod1 p (b t)) (dmod1 p (b 0) d (x, θ)) := by
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ × Sp → E}
      (c : ContDiffAt ℝ 1 k (0, x)) :
      ContDiffAt ℝ 1 (fun y : ℝ × Pad => k (y.1, y.2.1)) (0, x, θ) :=
    c.comp (0, x, θ) (f := fun y => (y.1, y.2.1)) (by fun_prop)
  constructor
  · refine ((lift g.tick.1).add (e.tick.1.const_smul p)).prodMk
      (contDiffAt_pi.mpr fun i => ?_)
    exact (((lift (g.diff _).1).add ((e.diff _).1.const_smul p)).add
      ((lift (f.diff _).1).smul (e.diff _).1))
  · refine (g.tick.2.add (e.tick.2.const_smul p)).prodMk (hasDerivAt_pi.mpr fun i => ?_)
    rw [add_comm (pd i d.φ _ • _)]
    exact
      (((g.diff _).2.add ((e.diff _).2.const_smul p)).add ((f.diff _).2.smul (e.diff _).2))

include a

lemma OK.tick_constraint (g : Dot x (fun t => (b t).g) d.g)
    (f : Dot x (fun t => (b t).φ) d.φ)
    {θ} (e : Dot (x, θ) (fun t => (b t).amp) d.amp)
    (h : Reduced.Good ((b 0).g x + p • (b 0).amp (x, θ))) :
    Tick (x, θ) (fun t => constraint s p (b t)) (dconstraint s p (b 0) d (x, θ)) := by
  have c := tick_mod (p := p) g f e
  refine ⟨Reduced.C_cd (((a.base.cd.of_le (by simp)).contDiffAt.comp _
    contDiffAt_snd.fst).prodMk c.1) h, ?_⟩
  exact (C_cd (n := 1) h).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ _).prodMk c.2)

lemma OK.tick_report (g : Dot x (fun t => (b t).g) d.g)
    (f : Dot x (fun t => (b t).φ) d.φ)
    (e : ∀ θ, Dot (x, θ) (fun t => (b t).amp) d.amp)
    (h : ∀ θ, Reduced.Good ((b 0).g x + p • (b 0).amp (x, θ))) :
    Tick x (fun t => report s p (b t)) (dreport s p (b 0) d x) := by
  have c := Tick.hoop fun θ => a.tick_constraint g f (e θ) (h θ)
  exact ⟨g.tick.1.prodMk c.1, g.tick.2.prodMk c.2⟩

end

section
variable (h : At r x) (j : At d x)
include h

omit h in
private lemma cd_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sp → E} (c : ContDiffAt ℝ 2 f x) (i : Fin 4) (θ : ℝ) :
    ContDiffAt ℝ 1 (fun z : Pad => pd i f z.1) (x, θ) :=
  ((c.fderiv_right le_rfl).comp _ contDiffAt_fst).clm_apply contDiffAt_const

private lemma At.cd_damp (v : Pad) (θ) :
    ContDiffAt ℝ 1 (fun z => fderiv ℝ r.amp z v) (x, θ) :=
  ((h.amp θ).fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma At.cd_val (θ) :
    ContDiffAt ℝ 1 (fun z : Pad => r.g z.1 + p • r.amp z) (x, θ) :=
  ((h.g.comp _ contDiffAt_fst).add ((h.amp θ).const_smul p)).of_le (by decide)

lemma At.cd_mod (θ) : ContDiffAt ℝ 1 (mod1 p r) (x, θ) :=
  (h.cd_val θ).prodMk (contDiffAt_pi.mpr fun i =>
    ((cd_pd h.g i θ).add ((h.cd_damp _ θ).const_smul p)).add
      ((cd_pd h.φ i θ).smul (h.cd_damp _ θ)))

include j

lemma At.cd_dmod (θ) : ContDiffAt ℝ 1 (dmod1 p r d) (x, θ) :=
  (j.cd_val θ).prodMk (contDiffAt_pi.mpr fun i =>
    ((cd_pd j.g i θ).add ((j.cd_damp _ θ).const_smul p)).add
      (((cd_pd j.φ i θ).smul (h.cd_damp _ θ)).add
        ((cd_pd h.φ i θ).smul (j.cd_damp _ θ))))

end

namespace OK

include a

lemma addr (h : At r x) (θ) : ContDiffAt ℝ 1
    (fun z => (s.envBase.uncurry z.1, mod1 p r z)) (x, θ) :=
  (((a.base.cd.of_le (by simp)).contDiffAt.comp _ contDiffAt_fst).prodMk (h.cd_mod θ))

lemma constraint_cd (h : Ready p r x) (θ) :
    ContDiffAt ℝ 1 (constraint s p r) (x, θ) :=
  Reduced.C_cd (a.addr h.toAt θ) (h.good θ)

lemma dconstraint_cd (h : Ready p r x) (j : At d x) (θ) :
    ContDiffAt ℝ 1 (dconstraint s p r d) (x, θ) :=
  (((C_cd (h.good θ)).fderiv_right le_rfl).comp _ (a.addr h.toAt θ)).clm_apply
    (contDiffAt_const.prodMk (h.cd_dmod j θ))

lemma seen_dreport (h : Proper s p r) (j : Reg s d) : Seen s (dreport s p r d) := by
  intro y hy
  have c : ContDiffAt ℝ 1 (hoop (dconstraint s p r d)) y :=
    contDiffAt_circleMean (by decide) (a.dconstraint_cd (h.ready hy) (j.here hy))
  exact (j.g _ hy).continuousAt.prodMk c.continuousAt

end OK

lemma continuous_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pad → E} (h : ∀ θ, ContDiffAt ℝ 1 f (x, θ)) :
    Continuous (fun θ => f (x, θ)) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (h θ).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

/-! ## Variation arithmetic -/

lemma dreport_smul (c : ℝ) :
    dreport s p r (c • d) = c • dreport s p r d := by
  have e (z) : dconstraint s p r (c • d) z = c • dconstraint s p r d z := by
    have k : dmod1 p r (c • d) z = c • dmod1 p r d z := by
      simp only [dmod1, show (c • d).g = c • d.g from rfl,
        show (c • d).φ = c • d.φ from rfl, show (c • d).amp = c • d.amp from rfl,
        dSpace, dTheta, pd, fderiv_const_smul_field]
      apply Prod.ext
      · simp; module
      · funext i; simp; module
    unfold dconstraint
    rw [k, ← map_smul]
    congr 1; simp
  funext x
  refine Prod.ext rfl ?_
  simp only [Pi.smul_apply, Prod.smul_snd, dreport, hoop, e, circleMean_smul]

lemma denv_smul (c : ℝ) : denv s p r (c • d) = c • denv s p r d := by
  rw [denv_eq, denv_eq, dreport_smul, respond_smul]

lemma Reg.smul (h : Reg s d) (c : ℝ) : Reg s (c • d) :=
  ⟨fun x hx => (h.g x hx).const_smul c, fun x hx => (h.φ x hx).const_smul c,
    fun x hx θ => (h.amp x hx θ).const_smul c⟩

lemma At.dmod_add {b : Rep} (h : At d x) (g : At b x) (θ) :
    dmod1 p r (d+b) (x, θ) = dmod1 p r d (x, θ) + dmod1 p r b (x, θ) := by
  simp only [dmod1, show (d+b).g = d.g+b.g from rfl,
    show (d+b).φ = d.φ+b.φ from rfl, show (d+b).amp = d.amp+b.amp from rfl, dSpace, dTheta, pd,
    fderiv_add (h.g.differentiableAt (by decide)) (g.g.differentiableAt (by decide)),
    fderiv_add (h.φ.differentiableAt (by decide)) (g.φ.differentiableAt (by decide)),
    fderiv_add ((h.amp θ).differentiableAt (by decide)) ((g.amp θ).differentiableAt (by decide))]
  apply Prod.ext
  · simp; module
  · funext i; simp; module

include a in
lemma OK.dadd {b : Rep} (h : Proper s p r) (i : Reg s d) (j : Reg s b) :
    denv s p r (d+b) = denv s p r d + denv s p r b := by
  rw [denv_eq, denv_eq, denv_eq, ← a.add (a.seen_dreport h i) (a.seen_dreport h j)]
  refine a.congr fun x hx => Prod.ext rfl (Eq.trans ?_ (circleMean_add
    (continuous_slice (a.dconstraint_cd (h.ready hx) (i.here hx)))
    (continuous_slice (a.dconstraint_cd (h.ready hx) (j.here hx)))))
  refine circleMean_congr fun θ => ?_
  unfold dconstraint
  rw [← map_add, (i.here hx).dmod_add (j.here hx)]
  congr 1; simp

/-! ## Translation laws -/

/-- The profiles agree to translation. -/
def Slides (x : Sp) (r r' : Rep) (v : Sp) (c : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, r'.g (y + v) = r.g y ∧ r'.φ (y + v) = r.φ y ∧
    ∀ θ, r'.amp (y + v, θ) = r.amp (y, θ + c)

def RoundAt (x : Sp) (r : Rep) : Prop :=
  ∀ᶠ y in 𝓝 x, Function.Periodic (fun θ => r.amp (y, θ)) (2 * π)

lemma RoundAt.slide (h : RoundAt x r) : Slides x r r 0 (2 * π) := by
  refine h.mono fun y hy => ?_
  rw [add_zero]; exact ⟨rfl, rfl, fun θ => (hy θ).symm⟩

section
variable {c : ℝ} {v : Sp} {r' d' : Rep} (h : Slides x r r' v c)
include h

lemma Slides.current : r'.g (x + v) = r.g x ∧ r'.φ (x + v) = r.φ x ∧
    ∀ θ, r'.amp (x + v, θ) = r.amp (x, θ + c) := h.self_of_nhds

lemma Slides.grad : fderiv ℝ r'.g (x + v) = fderiv ℝ r.g x := by
  rw [← fderiv_comp_add_right]
  exact EventuallyEq.fderiv_eq (h.mono fun _ hy => hy.1)

lemma Slides.φ : fderiv ℝ r'.φ (x + v) = fderiv ℝ r.φ x := by
  rw [← fderiv_comp_add_right]
  exact EventuallyEq.fderiv_eq (h.mono fun _ hy => hy.2.1)

lemma Slides.amp (θ) :
    fderiv ℝ r'.amp (x + v, θ) = fderiv ℝ r.amp (x, θ + c) := by
  have e : (fun y => r'.amp (y + (v, 0))) =ᶠ[𝓝 (x, θ)] fun y => r.amp (y + (0, c)) := by
    filter_upwards [(continuousAt_fst (p := (x, θ))).eventually h] with ⟨y, t⟩ hy
    simpa using hy.2.2 t
  simpa [fderiv_comp_add_right] using e.fderiv_eq (𝕜 := ℝ)

lemma Slides.mod (θ) : mod1 p r' (x + v, θ) = mod1 p r (x, θ + c) := by
  simp only [mod1, h.current.1, h.current.2.2, pd, dSpace, dTheta, h.grad, h.φ, h.amp]

lemma Slides.dmod (g : Slides x d d' v c) (θ) :
    dmod1 p r' d' (x + v, θ) = dmod1 p r d (x, θ + c) := by
  simp only [dmod1, g.current.1, g.current.2.2, pd, dSpace, dTheta, g.grad, g.φ, g.amp,
    h.φ, h.amp]

variable (e : s.envBase.uncurry (x + v) = s.envBase.uncurry x)
include e

lemma Slides.con (θ) :
    constraint s p r' (x + v, θ) = constraint s p r (x, θ + c) := by
  rw [constraint, constraint, h.mod, e]

lemma Slides.dcon (g : Slides x d d' v c) (θ) :
    dconstraint s p r' d' (x + v, θ) = dconstraint s p r d (x, θ + c) := by
  rw [dconstraint, dconstraint, h.mod, h.dmod g, e]

end

lemma RoundAt.con (h : RoundAt x r) :
    Function.Periodic (fun θ => constraint s p r (x, θ)) (2 * π) := by
  intro θ; simpa using (h.slide.con (s := s) (p := p) (by simp) θ).symm

lemma RoundAt.dcon (h : RoundAt x r) (g : RoundAt x d) :
    Function.Periodic (fun θ => dconstraint s p r d (x, θ)) (2 * π) := by
  intro θ; simpa using (h.slide.dcon (s := s) (p := p) (by simp) g.slide θ).symm

lemma Spin.slide {c r'} (h : Spin s c r r') (hx : x ∈ s.setup.sensors) :
    Slides x r r' 0 c := by simpa [Slides] using h x hx

lemma Echo.slide (h : Echo s P r) (hx : x ∈ s.setup.sensors) : Slides x r r (tx P 0) 0 := by
  simpa [Slides] using h x hx

namespace OK

include a

lemma spin {r' c} (g : Round s r) (h : Spin s c r r') :
    env s p r' = env s p r := by
  rw [a.env_eq, a.env_eq]
  refine congrArg (_ + ·) (a.congr fun x hx => Prod.ext ((h x hx).self_of_nhds.1) ?_)
  refine Eq.trans ?_ (circleMean_add_right (RoundAt.con (p := p) (s := s) (g x hx)) c)
  refine circleMean_congr fun θ => ?_
  simpa using (h.slide hx).con (p := p) (s := s) (by simp) θ

lemma dspin {r' c d'} (g : Round s r) (h : Spin s c r r')
    (i : Round s d) (j : Spin s c d d') : denv s p r' d' = denv s p r d := by
  rw [denv_eq, denv_eq]
  refine a.congr fun x hx => Prod.ext ((j x hx).self_of_nhds.1) ?_
  refine Eq.trans ?_ (circleMean_add_right
    (RoundAt.dcon (p := p) (s := s) (g x hx) (i x hx)) c)
  refine circleMean_congr fun θ => ?_
  simpa using (h.slide hx).dcon (p := p) (s := s) (by simp) (j.slide hx) θ

lemma echo (h : Echo s P r) : Function.Periodic (env s p r) (tx P 0) := by
  rw [a.env_eq]
  refine a.per_base.add fun x => ?_
  rw [a.shift]
  refine congrFun (a.congr fun y hy => Prod.ext (h.slide hy).current.1
    (circleMean_congr fun θ => ?_)) x
  simpa using (h.slide hy).con (p := p) (a.per_base y) θ

lemma decho (g : Proper s p r) (h : Echo s P r) {z dr}
    (i : ∀ j, Reg s (dr j)) (e : DEcho s P z dr) (x : Sp) :
    Turns z (fun j => denv s p r (dr j) x) (fun j => denv s p r (dr j) (x + tx P 0)) := by
  intro j
  let w := Duo.key j * z
  let v := w.re • dr false + (-w.im) • dr true
  have hv : denv s p r v x = zMix z j (fun j => denv s p r (dr j) x) := by
    rw [zMix_def, show v = _ from rfl, a.dadd g ((i false).smul w.re) ((i true).smul (-w.im)),
      denv_smul, denv_smul]
    rw [sub_eq_add_neg, neg_smul]; rfl
  beta_reduce
  rw [← hv, denv_eq, denv_eq, a.shift]
  refine congrFun (a.congr fun y hy => ?_) x
  have k : Slides y v (dr j) (tx P 0) 0 := by
    refine (e y hy).mono fun u hu => ⟨?_, ?_, fun θ => ?_⟩
    · refine (hu.1 j).trans ?_; rw [zMix_def, sub_eq_add_neg, ← neg_smul]; rfl
    · refine (hu.2.1 j).trans ?_; rw [zMix_def, sub_eq_add_neg, ← neg_smul]; rfl
    · refine (hu.2.2 θ j).trans ?_; rw [zMix_def, sub_eq_add_neg, ← neg_smul, add_zero]; rfl
  refine Prod.ext k.current.1 (circleMean_congr fun θ => ?_)
  simpa using (h.slide hy).dcon (p := p) (a.per_base y) k θ

end OK

/-! ## Reduction to actual readings -/

namespace QuietAt

variable (h : QuietAt r x)
include h

lemma pad (θ) : r.amp =ᶠ[𝓝 (x, θ)] 0 := by
  filter_upwards [continuousAt_fst.eventually h] with ⟨y, t⟩ hy
  exact hy t

lemma grad (θ) : fderiv ℝ r.amp (x, θ) = 0 := by rw [(h.pad θ).fderiv_eq]; simp

lemma mod (θ) : mod1 p r (x, θ) = j1 r.g x := by
  simp [mod1, j1, dSpace, dTheta, h.grad, h.self_of_nhds]
  rfl

lemma dmod (i : QuietAt d x) (θ) : dmod1 p r d (x, θ) = j1 d.g x := by
  simp [dmod1, j1, dSpace, dTheta, h.grad, i.grad, i.self_of_nhds]
  rfl

lemma quiet : report s p r x = raw s r.g x := by
  simp [report, hoop, constraint, h.mod, circleMean_const, raw]

lemma dquiet (i : QuietAt d x) : dreport s p r d x = draw s r.g d.g x := by
  simp [dreport, hoop, dconstraint, h.mod, h.dmod i, circleMean_const, draw]

end QuietAt

lemma Ready.zero (h : Ready 0 r x) : Reduced.Good (r.g x) := by simpa using h.good 0

lemma hasDerivAt_theta {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pad → E} {θ} (h : DifferentiableAt ℝ f (x, θ)) :
    HasDerivAt (fun t => f (x, t)) (dTheta f (x, θ)) θ :=
  h.hasFDerivAt.comp_hasDerivAt θ (f := fun t => (x, t))
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' θ))

include a in
lemma OK.report_zero (h : Ready 0 r x) (g : RoundAt x r) :
    report s 0 r x = raw s r.g x := by
  let z : Data := (s.envBase.uncurry x, j1 r.g x)
  let L := fderiv ℝ Reduced.C z
  let v (w : G) : Data := (0, 0, fun i => pd i r.φ x • w)
  have pr : Function.Periodic (fun θ => L (v (r.amp (x, θ)))) (2 * π) :=
    g.self_of_nhds.comp (fun w => L (v w))
  refine Prod.ext rfl ?_
  have c := continuous_slice (a.constraint_cd h)
  have k : circleMean (fun θ => constraint s 0 r (x, θ) - Reduced.C z) = 0 := by
    refine circleMean_zero_of_hasDerivAt pr (c.sub continuous_const) fun θ => ?_
    have e : constraint s 0 r (x, θ) - Reduced.C z = L (v (dTheta r.amp (x, θ))) := by
      have hz : Reduced.Good z.2.1 := h.zero
      rw [constraint, Reduced.C_sum hz, Reduced.C_sum (h.good θ), Reduced.fderiv_C hz]
      simp [z, j1, grad, mod1, Matrix.mulVec_add, Finset.sum_add_distrib]
    have dr := hasDerivAt_theta ((h.amp θ).differentiableAt (by decide))
    rw [e]
    exact L.hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        (hasDerivAt_pi.mpr fun i => dr.const_smul (pd i r.φ x))))
  rw [circleMean_sub c continuous_const, circleMean_const] at k
  exact sub_eq_zero.mp k

lemma Dot.j1 {u : ℝ → TenField} {v} (h : Dot x u v) :
    HasDerivAt (fun t => WJ.j1 (u t) x) (WJ.j1 v x) 0 :=
  h.tick.2.prodMk (hasDerivAt_pi.mpr fun _ => (h.diff _).2)

lemma Dot.raw {u : ℝ → TenField} {v} (h : Dot x u v) (k : Reduced.Good (u 0 x)) :
    HasDerivAt (fun t => raw s (u t) x) (draw s (u 0) v x) 0 :=
  h.tick.2.prodMk ((C_cd k).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ _).prodMk h.j1))

def line (r d : Rep) (t : ℝ) : Rep := r + t • d

lemma line_zero : line r d 0 = r := by simp [line]

lemma At.line (h : At r x) (i : At d x) (t) : At (line r d t) x :=
  ⟨h.g.add (i.g.const_smul t), h.φ.add (i.φ.const_smul t),
    fun θ => (h.amp θ).add ((i.amp θ).const_smul t)⟩

lemma RoundAt.line (h : RoundAt x r) (i : RoundAt x d) (t) : RoundAt x (line r d t) :=
  (h.and i).mono fun _ hk => hk.1.add (hk.2.comp (t • ·))

include a in
lemma OK.dreport_zero (h : Ready 0 r x) (g : RoundAt x r)
    (i : At d x) (j : RoundAt x d) :
    dreport s 0 r d x = draw s r.g d.g x := by
  let b := line r d
  have f : Dot x (fun t => (b t).g) d.g := Dot.line h.g i.g
  have hb : b 0 = r := line_zero
  have k : Ready 0 (b 0) x := hb.symm ▸ h
  have dr := (a.tick_report (b := b) (d := d) f (Dot.line h.φ i.φ)
    (fun θ => Dot.line (h.amp θ) (i.amp θ)) k.good).2
  have dv := f.raw (s := s) k.zero
  rw [hb] at dr dv
  refine dr.unique (dv.congr_of_eventuallyEq ?_)
  filter_upwards [f.tick.2.continuousAt.eventually (Reduced.isOpen_good.mem_nhds k.zero)] with t ht
  exact a.report_zero ⟨h.line i t, fun θ => by rw [zero_smul, add_zero]; exact ht⟩ (g.line j t)

include a in
theorem OK.exact : Exact s P where
  zero {p r} := by simpa using denv_smul (s := s) (p := p) (r := r) (d := 0) 0
  smul := denv_smul
  add := a.dadd
  quiet h := by
    rw [a.env_eq, a.actual_eq]
    exact congrArg (_ + ·) (a.congr fun x hx => QuietAt.quiet (h x hx))
  dquiet h i := by
    rw [denv_eq, dactual_eq]
    exact a.congr fun x hx => QuietAt.dquiet (h x hx) (i x hx)
  at_zero h g := by
    rw [a.env_eq, a.actual_eq]
    exact congrArg (_ + ·) (a.congr fun x hx => a.report_zero (h.ready hx) (g x hx))
  dat_zero h g i j := by
    rw [denv_eq, dactual_eq]
    exact a.congr fun x hx => a.dreport_zero (h.ready hx) (g x hx) (i.here hx) (j x hx)
  spin _ := a.spin
  dspin _ g h _ := a.dspin g h
  echo _ := a.echo
  decho h g := a.decho h g
  dots h g x := by
    simp only [a.env_eq, denv_eq, Pi.add_apply]
    exact (a.tick (fun y hy => a.tick_report (g.g y hy) (g.φ y hy)
      (g.amp y hy) (h.good y hy)) x).const_add _
  off g h := by
    rw [a.env_eq]
    exact (a.off g h _).mono fun y e => by simpa [e]
  doff g h := by rw [denv_eq]; exact a.off g h _

end

/-!
## Uniform response estimates

We reduce the apparatus to one channel: a compactly supported reading
on each slab, coupled to a late wire. Joint smoothness through slab
interfaces follows particularly easily from the late-wire gap.

This proves Sample.Super via estimates of the averaged fields report
and dreport.
-/

open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Set Filter
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "J" => Jet1 G

variable {s : Scene} {P : ℝ} (a : OK s P)

open MeasureTheory

def slab (s : Scene) (t : ℝ) := window s.setup.span (slabNo s.setup.span t)

structure Channel (s : Scene) where
  recv : Sp → Atom →L[ℝ] ℝ
  hear (x : Hy Sp) : AllJetAt .base 1 recv x
  sens : (tsupport recv) ∩ (sp ⁻¹' cube) ⊆ s.setup.sensors
  send : Panel
  sing (x : Hy Sp) : AllJetAt .base 1 send x
  flip (x : Sp) : ∀ᶠ y in 𝓝 x, send y ≠ 0 →
    slabNo s.setup.span (y 0) = slabNo s.setup.span (x 0)

namespace Channel

variable (c : Channel s)

def input (f : Sp → Atom) (x : Sp) := c.recv x (f x)

def read (f : Sp → Atom) (t : ℝ) :=
  Ha.sample s.setup.span (slabNo s.setup.span t) (Ground.curry (c.input f))

def act (f : Sp → Atom) (x : Sp) :=
  c.read f (x 0) • c.send x

end Channel

section
variable {I : Type} [Fintype I]

private def sensorMap (L : Atom →L[ℝ] (I → ℝ)) : (I → ℝ) →L[ℝ] Atom →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => LinearMap.toContinuousLinearMap
        { toFun := fun x => r ⬝ᵥ L x
          map_add' := by intros; rw [map_add, dotProduct_add]
          map_smul' := by intros; rw [map_smul, dotProduct_smul]; rfl }
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => add_dotProduct ..
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => smul_dotProduct .. }

include a in
private lemma OK.has_channel (L : Atom →L[ℝ] (I → ℝ)) {r : Ground (I → ℝ)}
    {v : Ground Reduced.Param} {pad}
    (hr : Profile ⊤ r) (hp : Function.Periodic r P) (hs : footprint r ⊆ s.setup.sensors)
    (hv : Profile ⊤ v) (hq : Function.Periodic v P) (hpad : 0 < pad)
    (hk : Late s.setup.span pad v) :
    ∃ c : Channel s, ∀ (f : Sp → Atom) x,
      c.act f x = Ha.sample s.setup.span (slabNo s.setup.span (x 0))
        (fun t y => r t y ⬝ᵥ L (f (tx t y))) • v.uncurry x := by

  let recv := fun x => sensorMap L (r.uncurry x)
  have sup : tsupport recv ⊆ tsupport r.uncurry := by
    refine closure_mono fun x hx => ?_
    exact fun e => hx (by change sensorMap L _ = 0; rw [e, map_zero])
  let c : Channel s :=
    { recv := recv
      hear := fun x => (hr.allJet hp a.per.setup.pos _ x).map (sensorMap L)
      sens := fun _ hx => hs ⟨sup hx.1, hx.2⟩
      send := v.uncurry
      sing := hv.allJet hq a.per.setup.pos _
      flip := fun x => by
        have h0 := a.per.setup.span_pos
        by_cases hd : x ∈ tsupport v.uncurry
        · have hlo : _ ≤ _ := (hk.tsupport h0 hpad hd).1
          filter_upwards [(continuous_apply 0).continuousAt.eventually
            (eventually_slabNo h0 (t := x 0) (by linarith))] with _ e _
          exact e
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hd] with _ e hn
          exact (hn e).elim }
  refine ⟨c, fun f x => ?_⟩
  have e : Ground.curry (c.input f) = fun t y => r t y ⬝ᵥ L (f (tx t y)) := by
    funext t y
    change r.uncurry (tx t y) ⬝ᵥ _ = _
    simp [Ground.uncurry_apply]
  rw [Channel.act, Channel.read, e]

end

include a in
private lemma OK.channels : ∃ c d : ℕ → Channel s, ∀ f x,
    respond s f x = (∑ i ∈ Finset.range s.setup.nx, (c i).act f x)
      + ∑ i ∈ Finset.range s.setup.nc, (d i).act f x := by
  obtain ⟨pad, hp, hk⟩ := a.shape.timed
  have g : s.Smooth (⊤ + 1) := by simpa using a.shape.smooth
  choose c hc using fun i => a.has_channel (ContinuousLinearMap.fst ℝ _ _)
    (a.shape.smooth.setup.recvX i) (a.per.setup.recvX i) (s.setup.recvX_subset i)
    (g.XWire i) (a.per.XWire i) hp (hk.XWire a.per.setup.span_pos hp i)
  choose d hd using fun i => a.has_channel (ContinuousLinearMap.snd ℝ _ _)
    (a.shape.smooth.setup.recvC i) (a.per.setup.recvC i) (s.setup.recvC_subset i)
    (a.shape.smooth.CWire i) (a.per.CWire i) hp (hk.CWire i)
  refine ⟨c, d, fun f x => ?_⟩
  have h : s.scaleWire = 0 := by
    have e : s.paint.send = 0 := by rw [a.shrink]; rfl
    funext t y
    simp [Scene.scaleWire, e, Ground.j1]
    funext i; change fderiv ℝ (fun _ : Sp => (0 : Vec ℝ)) _ _ = 0; simp
  simp only [respond, Ground.uncurry_apply, Scene.act, a.right.no_alloc, push, h, Pi.zero_apply,
    smul_zero, Finset.range_zero, Finset.sum_empty, Pi.add_apply, add_zero, hc, hd]
  rfl

/-! ## Joint jet helpers -/

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {A : Hy ℝ}

section
variable {q : Hy X} {x : Hy Y} {f : Hy (X → E)}

lemma axCtr : AllJetAt b 1 (fun y => y - q) q := by
  have h : AllJetAt b 1 (fun y : X => y) (-q + q) := .id (by simp; ugrow [])
  exact (h.comp_add_left (-q)).congr (.of_forall (.of_forall (by simp [sub_eq_add_neg, add_comm])))

lemma axL (h : AllJetAt b A f q) (x : Hy Y) :
    AllJetAt b A (fun y => f y.1) (q, x) :=
  .comp_centered (f := Prod.fst) h axCtr.fst

lemma axR (h : AllJetAt b A f q) (x : Hy Y) :
    AllJetAt b A (fun y => f y.2) (x, q) :=
  .comp_centered (f := Prod.snd) h axCtr.snd

lemma axSm {g : Hy (X → ℝ)} (hg : AllJetAt b 1 g q) (hf : AllJetAt b A f q) :
    AllJetAt b A (fun y => g y • f y) q :=
  (hg.smul hf).mono (by ugrow [])

lemma axMs {g : Hy (X → ℝ)} (hg : AllJetAt b A g q) (hf : AllJetAt b 1 f q) :
    AllJetAt b A (fun y => g y • f y) q :=
  (hg.smul hf).mono (by ugrow [])

lemma axB (h : AllJetAt .base A f q) (b : Budget) : AllJetAt b A f q :=
  h.mono_budget (Budget.base_le _)

lemma axCd (h : AllJetAt b A f q) : Ev (ContDiffAt ℝ 1 f q) := (h 1).cd

lemma axCd2 (h : AllJetAt b A f q) : Ev (ContDiffAt ℝ 2 f q) := (h 2).cd

variable {g : Hy (X → Y → E)}

lemma axDiff (h : AllJetAt b A (fun y => g y.1 y.2) (q, x)) (v : Y) :
    AllJetAt b A (fun y => fderiv ℝ (g y.1) y.2 v) (q, x) := by
  refine (h.fderiv.map (ContinuousLinearMap.apply ℝ E ((0 : X), v))).congr ?_
  filter_upwards [axCd h] with i hi
  filter_upwards [hi.eventually (by decide)] with y hy
  have c := hy.differentiableAt_one.hasFDerivAt.comp y.2 (f := fun z => (y.1, z))
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun c.fderiv v

lemma axSlice (h : AllJetAt b A (fun y => g y.1 y.2) (q, x)) :
    AllJetAt b A (g q) x :=
  .comp_centered (f := fun y => (q, y)) h
    ((show AllJetAt b 1 (fun _ => q - q) x from .const (by simp; ugrow [])).prodMk axCtr)

lemma axPad {g : Hy (X × Sp → E)} {x : Hy Sp} (h : AllJetAt b A g (q, x)) (θ : Hy ℝ) :
    AllJetAt b A (fun y => g (y.1, y.2.1)) (q, x, θ) :=
  .comp_centered (f := fun y : X × Pad => (y.1, y.2.1)) h
    ((axCtr (q := (q, x, θ))).fst.prodMk (axCtr (q := (q, x, θ))).snd.fst)

end

/-! ## Slabwise channel estimates -/

lemma slab_compact (s : Scene) (t) : IsCompact (slab s t) := isCompact_window

private lemma slab_vol (s : Scene) (t) :
    volume.real (slab s t) = (ENNReal.ofReal (s.setup.span / 2)).toReal * volume.real cube := by
  rw [← (volume_tx 3).measureReal_preimage (slab_compact s t).measurableSet.nullMeasurableSet,
    show slab s t = txProd (Ha.first s.setup.span (slabNo s.setup.span t)) cube from rfl,
    preimage_txProd]
  simp [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Ha.first, Real.volume_Icc]

lemma slab_bound (s : Scene) (t : Hy ℝ) : volume.real (slab s t) ≲ 1 := by
  simp only [slab_vol]
  exact .const _

include a in
lemma OK.close {t : Hy ℝ} {x : Hy Sp} (hx : Ev (x ∈ slab s t)) : x 0 - t ≲ 1 := by
  have h := a.per.setup.span_pos
  refine bound_one_iff.mpr ⟨s.setup.span, hx.mono ?_⟩
  intro i hi
  obtain ⟨hl, hr⟩ := hi.1
  exact abs_le.mpr (by constructor <;> linarith [slabNo_le h t, lt_slabNo_add h t])

namespace Channel

variable (c : Channel s)

lemma as_integral {f : Sp → Atom} {t} (h : ContinuousOn (c.input f) (slab s t)) :
    c.read f t = ∫ x in slab s t, c.input f x := by
  have k : sampleCont s.setup.span (slabNo s.setup.span t) (Ground.curry (c.input f)) := by
    unfold sampleCont; rw [Ground.uncurry_curry]; exact h
  rw [read, sample_prod k, ← (volume_tx 3).setIntegral_preimage_emb
      (txCLE 3).toHomeomorph.measurableEmbedding,
    show slab s t = txProd (Ha.first s.setup.span (slabNo s.setup.span t)) cube from rfl,
    preimage_txProd]
  rfl

private lemma integral_germ {f : X → Sp → Atom} {t} {q : X}
    (h : ∀ x ∈ slab s t, ContDiffAt ℝ 1 (fun y : X × Sp => c.input (f y.1) y.2) (q, x)) :
    (fun u => c.read (f u) t) =ᶠ[𝓝 q] fun u => ∫ x in slab s t, c.input (f u) x := by
  have k : ∀ᶠ u in 𝓝 q, ∀ x ∈ slab s t,
      ContDiffAt ℝ 1 (fun y : X × Sp => c.input (f y.1) y.2) (u, x) :=
    (slab_compact s t).eventually_forall_of_forall_eventually
    (fun x hx => (h x hx).eventually (by decide))
  filter_upwards [k] with u hu
  exact c.as_integral fun x hx =>
    ((hu x hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

variable {f : Hy (X → Sp → Atom)} {q : Hy X}

lemma read_jet (t : Hy ℝ)
    (h : ∀ x : Hy Sp, Ev (x ∈ slab s t) → Ev (x ∈ s.setup.sensors) →
      AllJetAt b A (fun y => f y.1 y.2) (q, x)) :
    AllJetAt b A (fun u => c.read (f u) t) q := by
  have g (x : Hy Sp) (hx : Ev (x ∈ slab s t)) :
      AllJetAt b A (fun y => c.input (f y.1) y.2) (q, x) := by
    by_cases hs : Ev (x ∈ tsupport c.recv)
    · exact ((axR (axB (c.hear x) b) q).clm_apply
        (h x hx ((hx.and hs).mono fun hi => c.sens ⟨hi.2, hi.1.2⟩))).mono (by ugrow [])
    · refine AllJetAt.zero.congr ?_
      filter_upwards [ev_not.mpr hs] with i hi
      filter_upwards [continuousAt_snd.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hi)] with y hy
      rw [input, hy]; rfl

  refine ((AllJetAt.setIntegral_compact (μ := volume) (f := fun u => c.input (f u))
    (.of_forall (fun [_] => slab_compact s t)) g).mono (by ugrow [slab_bound s t])).congr ?_
  have k : Ev (∀ x ∈ slab s t,
      ContDiffAt ℝ 1 (fun y : X × Sp => c.input (f y.1) y.2) (q, x)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => axCd (g x hx)
  exact k.mono fun hi => c.integral_germ hi

lemma act_jet (x : Hy Sp) (h : AllJetAt b A (fun u => c.read (f u) (x 0)) q) :
    AllJetAt b A (fun y => c.act (f y.1) y.2) (q, x) := by
  refine (axMs (axL h x) (axR (axB (c.sing x) b) q)).congr ?_
  apply Eventually.of_forall; intro i
  filter_upwards [continuousAt_snd.eventually (c.flip x)] with y hy
  by_cases hz : c.send y.2 = 0
  · simp [act, hz]
  · simp only [act, read, hy hz]

end Channel

def Mild (w : Hy (ℝ → ℝ)) := ∀ {t u : Hy ℝ}, t - u ≲ 1 → w t ≲ w u

lemma mild_const {A : Hy ℝ} : Mild (fun _ => A) := fun _ => .refl _

lemma mild_fare {z : Hy ℂ} (h : rate P z ≲ 1) :
    Mild (fun t => A * fare P z t) :=
  fun htu => .mul (.refl _) (fare_comparable_of_rate h htu).1

variable {U : Hy (Set X)} {w : Hy (ℝ → ℝ)}

namespace OK

include a

lemma bounded_of_read {f : Hy (X → Sp → Atom)}
    (h : ∀ (c : Channel s) (q : Hy X), Ev (q ∈ U) → ∀ t : Hy ℝ,
      AllJetAt b (w t) (fun u => c.read (f u) t) q) :
    Bounded U b w (fun q => respond s (f q)) := by
  obtain ⟨c, d, e⟩ := a.channels
  intro q hq x
  simp only [e]
  exact (AllJetAt.sum fun i _ => (c i).act_jet x (h (c i) q hq _)).add
    (AllJetAt.sum fun i _ => (d i).act_jet x (h (d i) q hq _))

lemma bound {f : Hy (X → Sp → Atom)} (m : Mild w) (h : Near s U b w f) :
    Bounded U b w (fun q => respond s (f q)) :=
  a.bounded_of_read fun c q hq t => c.read_jet t fun x hx hs =>
    (h q hq x hs).mono (by ugrow [m (a.close hx)])

end OK

/-! ## Pointwise smooth calculus on profiles -/

variable {q : Hy X} {x : Hy Sp} {r d : Hy (X → Rep)} {p : Hy (X → ℝ)}

lemma axHoop {f : Hy (X → Pad → E)}
    (h : ∀ θ : Hy ℝ, AllJetAt b A (fun y => f y.1 y.2) (q, x, θ)) :
    AllJetAt b A (fun y => hoop (f y.1) y.2) (q, x) := by
  refine allJetAt_circleMean (f := fun (y : X × Sp) θ => f y.1 (y.2, θ)) fun θ => ?_
  have g := axCtr (q := ((q, x), θ)) (b := b)
  exact AllJetAt.comp_centered (f := fun y : (X × Sp) × ℝ => (y.1.1, y.1.2, y.2))
    (g := fun y => f y.1 y.2) (x := ((q, x), θ)) (h θ)
    (g.fst.fst.prodMk (g.fst.snd.prodMk g.snd))

def Safe (g : Hy G) : Prop := ∃ v, Reduced.Good v ∧ Ultra.Near (𝓝 v) g

lemma Safe.good {g : Hy G} (h : Safe g) : Ev (Reduced.Good g) := by
  obtain ⟨_, hk, hm⟩ := h
  exact hm.mem (Reduced.isOpen_good.mem_nhds hk)

lemma Safe.addr {z : Hy Data} (h : Safe z.2.1) (hz : ‖z‖ ≲ 1) :
    ∃ u : Data, Reduced.Good u.2.1 ∧ Ultra.Near (𝓝 u) z := by
  obtain ⟨v, hv, h'⟩ := h
  obtain ⟨_, hC⟩ := bound_one_iff.mp hz
  obtain ⟨u, hu⟩ := exists_near_of_norm_le (x := z)
    (hC.mono fun hi => (le_abs_self _).trans hi)
  exact ⟨u, (h'.unique hu.snd.fst) ▸ hv, hu⟩

structure FieldAt (b : Budget) (A : Hy ℝ) (r : Hy (X → Rep)) (q : Hy X) (x : Hy Sp) : Prop where
  g : AllJetAt b A (fun y => (r y.1).g y.2) (q, x)
  φ : AllJetAt b A (fun y => (r y.1).φ y.2) (q, x)
  amp (θ : Hy ℝ) : AllJetAt b A (fun y => (r y.1).amp y.2) (q, x, θ)

structure Valid (p : Hy (X → ℝ)) (r : Hy (X → Rep)) (q : Hy X) (x : Hy Sp) : Prop
    extends FieldAt .base 1 r q x where
  wave : AllJetAt .base 1 p q
  safe (θ : Hy ℝ) : Safe ((r q).g x + p q • (r q).amp (x, θ))

lemma Nearby.field (h : Nearby s U b w r) (hq : Ev (q ∈ U))
    (hx : Ev (x ∈ s.setup.sensors)) : FieldAt b (w (x 0)) r q x :=
  ⟨h.g q hq x hx, h.φ q hq x hx, h.amp q hq x hx⟩

lemma Pack.valid (h : Pack s U p r) (hq : Ev (q ∈ U)) (hx : Ev (x ∈ s.setup.sensors)) :
    Valid p r q x := by
  refine ⟨h.field hq hx, h.wave q hq, fun θ => ?_⟩
  obtain ⟨c, hc, g, m⟩ := h.good
  obtain ⟨v, hv, h'⟩ := hc.exists_near ((m.and (hq.and hx)).mono fun hi => hi.1 q hi.2.1 x hi.2.2 θ)
  exact ⟨v, g v hv, h'⟩

namespace FieldAt

variable (h : FieldAt b A r q x)
include h

lemma ordinary : Ev (At (r q) x) := by
  have k : Ev (∀ θ, ContDiffAt ℝ 2 (r q).amp (x, θ)) :=
    ev_forall.mpr fun θ => axCd2 (axSlice (g := fun y => (r y).amp) (h.amp θ))
  filter_upwards [axCd2 (axSlice (g := fun y => (r y).g) h.g),
    axCd2 (axSlice (g := fun y => (r y).φ) h.φ), k] with i hi gi bi using ⟨hi, gi, bi⟩

lemma theta (θ : Hy ℝ) : AllJetAt b A (fun y => dTheta (r y.1).amp y.2) (q, x, θ) :=
  axDiff (g := fun y => (r y).amp) (h.amp θ) _

lemma space (i) (θ : Hy ℝ) : AllJetAt b A (fun y => dSpace i (r y.1).amp y.2) (q, x, θ) :=
  axDiff (g := fun y => (r y).amp) (h.amp θ) _

lemma pg (i) : AllJetAt b A (fun y => pd i (r y.1).g y.2) (q, x) :=
  axDiff (g := fun y => (r y).g) h.g _

lemma pφ (i) : AllJetAt b A (fun y => pd i (r y.1).φ y.2) (q, x) :=
  axDiff (g := fun y => (r y).φ) h.φ _

end FieldAt

namespace Valid

variable (h : Valid p r q x)
include h

lemma ready : Ev (Ready (p q) (r q) x) := by
  have e : Ev (∀ θ, Reduced.Good ((r q).g x + p q • (r q).amp (x, θ))) :=
    ev_forall.mpr fun θ => (h.safe θ).good
  exact (h.ordinary.and e).mono fun hi => ⟨hi.1, hi.2⟩

lemma mod (θ : Hy ℝ) : AllJetAt .base 1 (fun y => mod1 (p y.1) (r y.1) y.2) (q, x, θ) := by
  have k := axL h.wave (x, θ)
  unfold mod1
  exact ((axPad h.g θ).add (axSm k (h.amp θ))).prodMk (.pi fun i =>
    ((axPad (h.pg i) θ).add (axSm k (h.space i θ))).add
      (axSm (axPad (h.pφ i) θ) (h.theta θ)))

lemma dmod (j : FieldAt b A d q x) (θ : Hy ℝ) :
    AllJetAt b A (fun y => dmod1 (p y.1) (r y.1) (d y.1) y.2) (q, x, θ) := by
  have k := axL (axB h.wave b) (x, θ)
  unfold dmod1
  exact ((axPad j.g θ).add (axSm k (j.amp θ))).prodMk (.pi fun i =>
    ((axPad (j.pg i) θ).add (axSm k (j.space i θ))).add
      ((axMs (axPad (j.pφ i) θ) (axB (h.theta θ) _)).add
        (axSm (axPad (axB (h.pφ i) _) θ) (j.theta θ))))

end Valid

namespace OK

include a

lemma setting : AllJetAt .base 1 (fun y => s.envBase.uncurry y.2) (q, x) :=
  axR (a.base.allJet a.per.envBase a.per.setup.pos _ x) q

variable (h : Valid p r q x)
include h

def addrOf (s : Scene) (p : ℝ) (r : Rep) (z : Pad) : Data :=
  (s.envBase.uncurry z.1, mod1 p r z)

lemma address (θ : Hy ℝ) :
    AllJetAt .base 1 (fun y => addrOf s (p y.1) (r y.1) y.2) (q, x, θ) :=
  (axPad a.setting θ).prodMk (h.mod θ)

lemma safe_addr (θ : Hy ℝ) :
    ∃ u : Data, Reduced.Good u.2.1 ∧ Ultra.Near (𝓝 u) (addrOf s (p q) (r q) (x, θ)) :=
  Safe.addr (h.safe θ) (by ugrow [(a.address h θ).val])

lemma con (θ : Hy ℝ) :
    AllJetAt .base 1 (fun y => constraint s (p y.1) (r y.1) y.2) (q, x, θ) := by
  obtain ⟨_, hv, hn⟩ := a.safe_addr h θ
  exact (a.address h θ).comp_left (.of_near (C_cd hv) hn)

lemma mat (θ : Hy ℝ) :
    AllJetAt .base 1 (fun y => fderiv ℝ Reduced.C (addrOf s (p y.1) (r y.1) y.2)) (q, x, θ) := by
  obtain ⟨_, hv, hn⟩ := a.safe_addr h θ
  exact (a.address h θ).comp_left (AllJetAt.of_near (C_cd hv) hn).fderiv

lemma dcon (j : FieldAt b A d q x) (θ : Hy ℝ) :
    AllJetAt b A (fun y => dconstraint s (p y.1) (r y.1) (d y.1) y.2) (q, x, θ) :=
  ((axB (a.mat h θ) b).clm_apply (AllJetAt.zero.prodMk (h.dmod j θ))).mono (by ugrow [])

lemma report_bound :
    AllJetAt .base 1 (fun y => report s (p y.1) (r y.1) y.2) (q, x) :=
  h.g.prodMk (axHoop (f := fun t => constraint s (p t) (r t)) (a.con h))

lemma dreport_bound (j : FieldAt b A d q x) :
    AllJetAt b A (fun y => dreport s (p y.1) (r y.1) (d y.1) y.2) (q, x) :=
  j.g.prodMk (axHoop (f := fun t => dconstraint s (p t) (r t) (d t)) (a.dcon h j))

omit h

lemma super : Super s P U where
  env {p r} g q hq x := by
    simp only [a.env_eq, Pi.add_apply]
    exact a.setting.add (a.bound (f := fun y => report s (p y) (r y))
      (w := fun _ => 1) mild_const
      (fun _ hy _ hz => a.report_bound (g.valid hy hz)) q hq x)
  denv g i := by
    simp only [denv_eq]
    exact a.bound (mild_fare i.cost)
      (fun _ hy _ hz => a.dreport_bound (g.valid hy hz) (i.field hy hz))

end OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample
