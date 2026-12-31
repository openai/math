module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Mill
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

open scoped Names

open_stabilization_methods

/-!
# The synthetic field for filling

Here we prove both `Mill.TemplateAPI` and `Mill.API`. We first
construct the primary template field and study its residual. We
use the dressed Eulerian guide, plus a correction on
a patch. In the exact buffer the new formula uses aperture data
in the moving frame, but the helmet certificate makes its difference
from the Eulerian guide very small, also extending it (with that
smallness) to the whole patch.

To organize parameters, everything is constructed with nilpotent
responses too. Real velocities use genuine differentiation with
joint estimates (no such estimates are needed in the nilpotent
channel).

Then we apply the shoreline gluing lemmas to construct both:
* a padding term to meet the primary template;
* a small improvement term to meet the desired residual.
This gives the package of `Mill.TemplateAPI`.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology SmoothBranching.FastInstances

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

/-! ## Fields with nilpotent channel -/

variable [Keys] {e : Cal.Env}

/-- A single nilpotent test. -/
structure Sample (e : Cal.Env) where
  z : Hy ℂ
  hz : Ev (‖z‖ = 1)
  i : OKey e
  w : Hy ℂ
  hw : ‖w‖ ≲ 1

namespace Sample

variable (r : Sample e)

abbrev touch := Touch.nil r.z r.i r.w

lemma good : r.touch.Good := ⟨⟨r.hz, r.hw⟩, .refl _⟩

abbrev val (a : Arc e Field4) (p : Hy (Cue e)) : Hy Field4 := r.touch.read a p

def after : Sample e where
  z := r.z
  hz := r.hz
  i := r.i
  w := r.w * r.z
  hw := r.good.1.after.2

end Sample

/-- Form an arc with true real velocity. -/
def roll (f : Hy (Cue e → Field4))
    (d : Hy (Cue e) → Hy ℂ → OKey e → Hy (Cx Field4)) : Arc e Field4 where
  fn := f
  vel := dv f
  nil := d

def Turns (a : Arc e Field4) := Ev (a.vel = dv a.fn)

lemma Disk.germ {p : Hy (Cue e)} (hp : Disk p)
    (P : Hy (Cue e → Prop)) (h : ∀ q : Hy (Cue e), Disk q → Ev (P q)) :
    Ev (∀ᶠ q in 𝓝 p, P q) := hp.near h

lemma Disk.segment {p : Hy (Cue e)} (hp : Disk p) {x y : Hy (V 4)}
    {w : Hy (Cue e × V 4)} (hw : Ev (w ∈ segment ℝ (p, x) (p, y))) : Disk w.1 :=
  (hw.and hp).mono fun ⟨⟨_, _, _, _, s, h⟩, hp⟩ => by
    change ‖w.1‖ < 6
    rw [← h, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, ← add_smul, s, one_smul]
    exact hp

/-- Periodicity through a nilpotent test. -/
def Spins (P : ℝ) (a : Arc e Field4) (p : Hy (Cue e)) (r : Sample e) :=
  Ev (Tiled (r.val a p) ∧ ∀ x, r.val a p (x + tx P 0) = r.after.val a p x)

def Reels (P : ℝ) (f : Field4) :=
  Tiled f ∧ Function.Periodic f (tx P 0)

namespace Turns
open scoped SmoothBranching.FilterAll

variable {a : Arc e Field4} {p : Hy (Cue e)}
variable (h : Turns a)
include h

lemma cord (hp : Disk p) {P : ℝ}
    (time : ∀ q : Hy (Cue e), Disk q → Ev (Reels P (a.fn q)))
    (spins : ∀ r, Spins P a p r) :
    Cord P a p :=
  .of_dv (fun _ t => (time _ t).left) (fun _ t => (time _ t).right) h hp
    (fun z hz i w hw =>
      let g := spins ⟨z, hz, i, w, hw⟩
      ⟨g.left, g.right⟩)

variable {b : Budget} {k : ℕ} {A B : Hy ℝ}

lemma jet_velocity (v : Hy (Cue e)) (hv : ‖v‖ ≲[b] B)
    {x : Hy (V 4)} (hj : JetAt b (k+1) A (Function.uncurry a.fn) (p, x)) :
    JetAt b k (B*A) (a.vel p v) x :=
  (jet_dv hj hv).congr (filter_all _ => by rw [¡h])

lemma spaced
    (hj : ∀ p : Hy (Cue e), Disk p → ∀ x : Hy (V 4),
      JetAt .base (k+2) 1 (Function.uncurry a.fn) (p, x)) :
    Furnace.Spaced k a := Furnace.Spaced.joint hj h

lemma push
    (hj : ∀ x : Hy (V 4), JetAt b (k+1) A (Function.uncurry a.fn) (p, x)) :
    Ev (∀ x v, Push p v (fun q => a.fn q x) (a.vel p v x)) := by
  refine ev_forall.mpr fun x => ?_
  filter_upwards [h, (hj x).cd] with _ t j
  rw [t]
  intro v
  rw [dv_eq (j.differentiableAt (by simp))]
  exact Push.restrict_left ⟨j.differentiableAt (by simp), rfl⟩

end Turns

namespace Push

variable {p v : Cue e} {f g : Cue e → Ten ℝ} {a c : Ten ℝ}

lemma sub (h : Push p v f a) (h' : Push p v g c) :
    Push p v (fun x => f x - g x) (a-c) :=
  ⟨h.dif.sub h'.dif, by rw [fderiv_fun_sub h.dif h'.dif, ← h.val, ← h'.val]; rfl⟩

end Push

/-! ## The primary template -/

namespace Mill

variable [Album.Base]

/-- Nilpotent data picked from the helmet. -/
structure Thread where
  cost : Hy ℝ
  H : Hy (Cx Field4)
  proxy : Hy (Cx Field4)

instance : Nonempty Thread := ⟨0, 0, 0⟩

variable (s : Mill e)

def thread (p : Hy (Cue e)) (z : Hy ℂ) (i : OKey e) : Thread :=
  Classical.epsilon fun t =>
    Helmet.Nil s.R s.M s.oldU (guide e) s.c (helmetK e.θ) s.d p z i t.cost t.H t.proxy

abbrev item (p : Hy (Cue e)) (r : Sample e) := s.thread p r.z r.i

abbrev cost (p : Hy (Cue e)) (r : Sample e) : Hy ℝ := (s.item p r).cost

/-- Local adjustment to the dressed field. -/
def tune : Hy (Cue e → Field4) := fun p x =>
  s.d.H p x + s.plan.fn p (s.d.Z p x) + fderiv ℝ s.a (s.d.Z p x) (s.d.ξ p x) -
    s.plan.fn p x

def through : Hy (Cue e → Field4 →ₗ[ℝ] Field4) :=
  fun p => LinearMap.pi fun x => LinearMap.proj (s.d.Z p x)

/-- Primary template, an upper construction extended globally.
The glazing goes right through the red barrier (no gate). -/
def primary : Arc e Field4 :=
  roll (fun p => s.plan.fn p + glaze s.mask.χ (s.tune p))
    (fun p z i =>
      let v := s.plan.nil p z i
      v + Cx.map (glaze s.mask.χ) ((s.thread p z i).H + Cx.map (s.through p) v - v))

def ntune (p : Hy (Cue e)) (r : Sample e) : Hy Field4 := fun x =>
  (s.item p r).H r.w x + r.val s.plan p (s.d.Z p x) - r.val s.plan p x

lemma primary_eq [UIdx] (p : Cue e) :
    s.primary.fn p = s.plan.fn p + glaze s.mask.χ (s.tune p) := rfl

lemma primary_nil [UIdx] (p : Hy (Cue e)) (r : Sample e) :
    r.val s.primary p = r.val s.plan p + glaze s.mask.χ (s.ntune p r) := rfl

lemma primary_turns : Turns s.primary := Ev.of_forall rfl

namespace Sound

variable [Cusp.Engine] {s} (h : s.Sound) {p : Hy (Cue e)} (hp : Disk p)
include h hp

lemma thread (r : Sample e) :
    Helmet.Nil s.R s.M s.oldU (guide e) s.c (helmetK e.θ) s.d p r.z r.i
      (s.cost p r) (s.item p r).H (s.item p r).proxy := by
  obtain ⟨d, H, v, b⟩ := (h.here hp).nil _ r.hz r.i
  exact Classical.epsilon_spec (p := fun t : Thread =>
    Helmet.Nil s.R s.M s.oldU (guide e) s.c (helmetK e.θ) s.d p r.z r.i t.cost t.H t.proxy)
    ⟨⟨d, H, v⟩, b⟩

section
open scoped SmoothBranching.Ultra.Grow
omit hp

lemma tiny : s.d.err ≲[Budget.base] 1 := by ugrow [h.fit.lt, σtiny]

def step : Spacing .base where
  t := pulse.σ
  v := 1
  a := pulse.σ
  r := s.d.err
  vel := by simp only [mul_one]; exact .refl _
  sq := Budget.bound_base.mpr h.fit.sq
  thin := Budget.bound_base.mpr h.fit.lt.bound
  small := by ugrow [σtiny]

lemma room : roof e.θ+6 ≤ helmetK e.θ := (by omega : _ ≤ _+16).trans h.helmet_room

lemma per_pos : 0 < s.R.P := h.root.period.symm ▸ h.root.pos

lemma screen_χ : Function.Periodic s.mask.χ (tx s.P 0) :=
  h.root.period ▸ h.patch.χ.periodic

end

lemma shift (x : Hy (V 4)) :
    JetAt .base (roof e.θ+6) pulse.σ
      (fun z : Cue e × V 4 => s.d.Z z.1 z.2 - z.2) (p, x) :=
  ((h.here hp).shift x).of_le (.of_forall h.room)

lemma motion (x : Hy (V 4)) :
    Osc .base (roof e.θ+6) (Function.uncurry s.d.Z) (p, x) :=
  Osc.id.snd.diff ((h.shift hp x).mono h.step.small)

lemma patch_loc [MoldAPI] {x : Hy (V 4)} (hx : Ev (x ∈ s.mask.work)) :
    Ev (‖(s.c p).coord x‖ < s.d.δ) :=
  (h.floor hp).mp (hx.mono fun hx f => f.helmet hx)

omit hp in
lemma primary_origin : Ev (s.primary.fn 0 = s.a) := by
  filter_upwards [h.fit.origin] with i o
  have e : s.tune 0 = 0 := by funext x; simp [tune, o.1, o.2.1, o.2.2]
  rw [primary_eq, e, map_zero, add_zero, h.plan_zero]

variable [StencilOuterAPI]

lemma primary_reels : Ev (Reels s.P (s.primary.fn p)) := by
  have g := h.here hp
  filter_upwards [g.timeZ, g.timeH, g.timeξ] with i tz th te
  rw [h.root.period] at tz th te
  rw [primary_eq]
  refine ⟨fun j => (h.plan_tiled _ j).add (glaze_tiled j),
    (h.plan_time _).add (glaze_periodic h.screen_χ (fun x => ?_))⟩
  unfold tune
  rw [th x, tz, te x, h.plan_time p _, h.plan_time p _,
    ← fderiv_comp_add_right, funext h.root.a_echo]

omit hp in
lemma plan_spins (r : Sample e) : Spins s.P s.plan p r :=
  h.plan_twist _ _ r.hz _ _

lemma primary_spins (r : Sample e) : Spins s.P s.primary p r := by
  filter_upwards [h.plan_spins (p := p) r, (h.here hp).timeZ, (h.thread hp r).twist] with i v tz th
  rw [h.root.period] at tz th
  rw [primary_nil, primary_nil]
  refine ⟨fun j => (v.1 j).add (glaze_tiled j), fun x =>
    congrArg₂ (· + ·) (v.2 x) (glaze_shift h.screen_χ (fun y => ?_) x)⟩
  unfold ntune
  rw [th, tz, v.2, v.2]; rfl

lemma primary_cord : Cord s.P s.primary p :=
  s.primary_turns.cord hp (fun _ hp => h.primary_reels hp) (h.primary_spins hp)

variable [MoldAPI]

/-- Exact buffer agreement. Once here, dressed fields on transported
points are the actual fields. -/
lemma braid : Ev (EqOn (s.primary.fn p) (s.oldU.fn p) (s.braid p)) := by
  filter_upwards [h.floor hp, (h.here hp).upper] with i f eq
  intro x hx
  have hz := f.band_porch (s.braid_band _ hx)
  have de : s.a =ᶠ[𝓝 (s.d.Z p x)] (guide e).fn 0 := by
    rw [← h.plan_zero]
    exact ((exterior_open _).eventually_mem hz).mono fun _ hy => h.plan_porch _ hy
  rw [primary_eq, Pi.add_apply, h.patch.glaze_eq hx.1, tune, add_sub_cancel, h.plan_porch _ hz,
    de.fderiv_eq]
  exact ((eq x (f.helmet (f.middle_sub hx.1)) hx.2.1).2 hx.2.2).symm

lemma braid_nil (r : Sample e) : Ev (EqOn (r.val s.primary p) (r.val s.oldU p) (s.braid p)) := by
  filter_upwards [h.floor hp, (h.thread hp r).upper] with i f eq
  intro x hx
  have hz := f.band_porch (s.braid_band _ hx)
  rw [primary_nil, Pi.add_apply, h.patch.glaze_eq hx.1, ntune, add_sub_cancel,
    Sample.val, h.read_porch p r.touch hz]
  exact ((eq r.w x (f.helmet (f.middle_sub hx.1)) hx.2.1).2 hx.2.2).symm

/-! ## Size of the adjustment -/

omit [MoldAPI] in
lemma motion_plan (x : Hy (V 4)) :
    JetAt .base (roof e.θ+6) pulse.σ
      (fun z : Cue e × V 4 => s.beamHat z.1 (s.d.Z z.1 z.2) - s.beamHat z.1 z.2) (p, x) := by
  have o := Osc.id.fst.pair (h.motion hp x)
  let v : Cue e × V 4 → Ten ℝ := fun z => s.beamHat z.1 z.2
  suffices JetAt .base (roof e.θ+6) (1*pulse.σ)
      (fun z : Cue e × V 4 => v (z.1, s.d.Z z.1 z.2) - v z) (p, x) from
    this.mono (.mul_left (.refl _) (.refl _))
  refine o.comp_sub (r := v) Osc.id ?_ (fun w hw => ?_)
  swap
  · exact (h.beam_joint _ (hp.segment hw).bound w.2).of_le (.of_forall (Nat.le_succ _))
  have : JetAt .base (roof e.θ+6) pulse.σ (fun z : Cue e × V 4 => z.1 - z.1) (p, x) := by
    simp only [sub_self]
    exact .zero
  exact this.prodMk (h.shift hp x)

lemma tune_small {x : Hy (V 4)} (hx : Ev (x ∈ s.mask.work)) :
    JetAt .base (roof e.θ+6) s.d.err (Function.uncurry s.tune) (p, x) := by
  have g := (h.here hp).patch _ (h.patch_loc hp hx)
  have dx : JetAt .base (roof e.θ+6) pulse.σ
      (fun z : Cue e × V 4 => z.2 - s.d.Z z.1 z.2) (p, x) := by
    simpa only [neg_sub] using! (h.shift hp x).neg
  have j := Osc.id.snd.taylor (h.motion hp x) dx
    (g.2.1.of_le (.of_forall h.room)) h.step.sq (fun _ _ => h.a_high _)
  have k := ((h.motion_plan hp x).const_smul (.refl pulse.σ)).mono h.step.sq
  apply (((g.1.of_le (.of_forall h.room)).sub j).add k).congr
  apply Ev.of_forall
  intro i
  apply Eventually.of_forall
  intro z
  simp only [Function.uncurry, tune, h.plan_eq, Pi.add_apply, Pi.smul_apply, smul_sub]
  abel

lemma deviation (x : Hy (V 4)) :
    JetAt .base (roof e.θ+6) s.d.err (Function.uncurry (s.primary.fn - s.plan.fn)) (p, x) := by
  unfold Function.uncurry
  simp only [Pi.sub_apply, primary_eq, Pi.add_apply, add_sub_cancel_left]
  exact h.patch.χ.jet h.per_pos (fun _ => h.patch.space) (fun _ hx => h.tune_small hp hx)

lemma form (x : Hy (V 4)) :
    Fit h.step (roof e.θ+6)
      (fun z : Cue e × V 4 => s.a z.2)
      (Function.uncurry s.primary.fn)
      (fun z => s.beamHat z.1 z.2) (p, x) := by
  have r := Nat.le_add_right (roof e.θ+6) 2
  refine ⟨Osc.id.snd.into (h.a_high.of_le r _),
    (h.beam_joint _ hp.bound x).of_le (.of_forall r),
    (h.deviation hp x).congr ?_⟩
  apply Ev.of_forall
  intro i
  exact .of_forall fun z => by
    simp only [Function.uncurry, Pi.sub_apply, h.plan_eq, Pi.add_apply, Pi.smul_apply, sub_sub]
    rfl

lemma primary_high : High (roof e.θ+6) 1 (s.primary.fn p) :=
  fun x => jet_slice (h.form hp x).finish

lemma primary_gap : High (roof e.θ+6) pulse.σ (s.primary.fn p - s.a) :=
  fun x => jet_slice (h.form hp x).gap

lemma ntune_small (r : Sample e) {x : Hy (V 4)} (hx : Ev (x ∈ s.mask.work)) :
    JetAt .base (roof e.θ+6) (s.cost p r) (s.ntune p r) x := by
  have th := h.thread hp r
  have gap := jet_slice (h.shift hp x)
  have plan : High (roof e.θ+7) pulse.σ (r.val s.plan p) :=
    (h.plan_read p r.good).of_le (Nat.le_succ _)
  have motion := Osc.id.diff (gap.mono h.step.small)
  unfold ntune
  simp only [add_sub_assoc]
  exact ((th.patch _ r.hw _ (h.patch_loc hp hx)).1.of_le (.of_forall h.room)).add
    ((motion.comp_sub Osc.id gap (fun y _ => plan y)).mono
      (Budget.bound_base.mpr (h.fit.sq.trans th.le)))

lemma deviation_nil (r : Sample e) :
    High (roof e.θ+6) (s.cost p r) (r.val s.primary p - r.val s.plan p) := by
  simp only [primary_nil, add_sub_cancel_left]
  exact fun _ => h.patch.χ.jet_at h.per_pos (fun _ => h.patch.space)
    (fun _ hx => h.ntune_small hp r hx)

lemma primary_nil_high (r : Sample e) :
    High (roof e.θ+6) pulse.σ (r.val s.primary p) :=
  ((h.plan_read p r.good).of_le (by omega)).of_gap
    ((h.deviation_nil hp r).mono (h.thread hp r).lt.bound)

/-! ### Arc consequences -/

omit hp in
lemma primary_spaced : Furnace.Spaced (roof e.θ) s.primary :=
  s.primary_turns.spaced fun _ hp x =>
    (h.form hp x).finish.of_le (.of_forall (Nat.le_add_right _ 4))

lemma primary_var (r : Touch e) (hr : r.Allowed) :
    High (roof e.θ) r.speed (r.read s.primary p) := by
  cases r with
  | nil z i w => exact ((h.primary_nil_high hp ⟨z, hr.1, i, w, hr.2⟩).mono σtiny.bound).of_le (by omega)
  | vel v =>
    intro x
    simpa only [mul_one] using! s.primary_turns.jet_velocity v (.refl _)
      ((h.form hp x).finish.of_le (.of_forall (Nat.le_add_right (roof e.θ+1) 5)))

lemma primary_push :
    Ev (∀ x v, Push p v (fun q => s.primary.fn q x) (s.primary.vel p v x)) :=
  s.primary_turns.push fun x => (h.form hp x).finish

lemma small :
    Mist (Plant.power e.θ) 1 (s.primary.fn p - s.plan.fn p) := by
  refine ⟨_, h.fit.lt, ?_⟩
  simp only [one_mul]
  exact fun x => (jet_slice (h.deviation hp x)).of_le (.of_forall (by unfold roof; omega))

lemma small_var (r : Touch e) (hr : r.Good) :
    Mist (Plant.power e.θ) 1 (r.read s.primary p - r.read s.plan p) := by
  cases r with
  | nil z i w =>
    let r : Sample e := ⟨z, hr.1.1, i, w, hr.1.2⟩
    refine ⟨_, (h.thread hp r).lt, ?_⟩
    simp only [one_mul]
    exact (h.deviation_nil hp r).of_le (by unfold roof; omega)
  | vel v =>
    have hv : ‖v‖ ≲[Budget.base] 1 := Budget.bound_base.mpr hr.2
    refine ⟨_, h.fit.lt, fun x =>
      ((jet_dv (h.deviation hp x) hv).of_le (.of_forall (by unfold roof; omega))).congr ?_⟩
    filter_upwards [h.primary_push hp] with i e
    exact .of_forall fun y => ((e y v).sub (h.plan_deriv p v y)).val.symm

/-! ## The residual -/

variable [ClipAPI]

lemma law_form (x : Hy (V 4)) :
    Fit h.step (roof e.θ+4)
      (fun z : Cue e × V 4 => s.rule.eval s.a z.2)
      (fun z => s.rule.eval (s.primary.fn z.1) z.2)
      (fun z => s.rule.lin s.a (s.beamHat z.1) z.2) (p, x) :=
  (h.root.quiet_rule (roof e.θ+4)).fit_joint
    (f := fun _ => s.a) (g := s.primary.fn) (r := fun p => s.beamHat p) (h.form hp x)

omit [StencilOuterAPI] [ClipAPI] in
lemma flat_joint {k : ℕ} {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.band p)))
    {f : Hy (Cue e → Field4)}
    (hz : ∀ q : Hy (Cue e), Disk q → Ev (EqOn (f q) 0 s.porch))
    (hf : ∀ q : Hy (Cue e), Disk q → ∀ y : Hy (V 4),
      JetAt .base (k+2) 1 (Function.uncurry f) (q, y)) :
    JetAt .base k s.d.err (Function.uncurry f) (p, x) := by
  obtain ⟨z, hz', hd⟩ := h.porch_near hp hx
  have hd' : ‖(p, x)-(p, z)‖ ≲ pulse.σ := by simpa using hd
  refine (jet_flat_shift ?_ (Budget.bound_base.mpr hd')
    (fun w hw => hf _ (hp.segment hw) w.2)).mono (Budget.bound_base.mpr h.fit.sq)
  filter_upwards [hp.germ (fun q => EqOn (f q) 0 s.porch) hz, hz'] with i g hz
  filter_upwards [continuousAt_fst.eventually g,
    continuousAt_snd.eventually ((exterior_open _).eventually_mem hz)] with w gw hw
  exact gw hw

/-- The residual on the upper side is small (through joint
jets), because the base residual and the linear coefficient
vanish on the reference side, also jointly. -/
lemma law_small {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.band p))) :
    JetAt .base (roof e.θ+2) s.d.err
      (fun z : Cue e × V 4 => s.rule.eval (s.primary.fn z.1) z.2) (p, x) := by
  have drift := h.flat_joint (f := fun q => s.rule.eval s.a +
    h.step.t • s.rule.lin s.a (s.beamHat q)) (k := roof e.θ+2) hp hx
    (fun q hq =>
      ((h.book.real q hq.bound).lin_porch h.root).mono fun v y hy => by
        have he : s.rule.lin s.a (s.beamHat q) y = 0 := v hy
        rw [Pi.add_apply, eval_porch h.root hy, Pi.smul_apply, he, smul_zero, add_zero])
    (fun q hq y =>
      let g := h.law_form hq y
      (Fit.drift (d := h.step) g.start g.vel).finish)
  unfold Function.uncurry at drift
  have err := (h.law_form hp x).err.of_le (.of_forall (Nat.le_add_right (roof e.θ+2) 2))
  simpa only [Pi.add_apply, Pi.smul_apply, sub_sub, sub_add_cancel] using! err.add drift

lemma law_nil_high (r : Sample e) :
    High (roof e.θ+4) pulse.σ (s.rule.lin (s.primary.fn p) (r.val s.primary p)) :=
  fun x => (h.root.quiet_rule _).lin_jet (h.primary_high hp x) (h.primary_nil_high hp r x)

lemma law_nil_small (r : Sample e) {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.band p))) :
    JetAt .base (roof e.θ+2) (s.cost p r) (s.rule.lin (s.primary.fn p) (r.val s.primary p)) x := by
  -- At the base field, this is small by linearity and
  -- flatness as before. Switching to the actual coefficients
  -- adds only an error of quadratic size.
  have c := h.column r.touch r.good
  have n := h.root.quiet_rule (roof e.θ+4)
  have a := h.a_high.of_le (Nat.le_add_right (roof e.θ+6) 2)
  have vel : High (roof e.θ+6) 1 (r.val s.plan p) :=
    ((h.plan_read p r.good).of_le (by omega)).mono σtiny.bound
  have por : Ev (EqOn (s.rule.lin s.a (r.val s.plan p)) 0 s.porch) :=
    (c.lin_porch h.root).mono fun e y hy => by
      rw [Sample.val, s.plan_read, map_smul, Pi.smul_apply, e hy]
      exact smul_zero _
  have base := h.flat (k := roof e.θ+2) hp hx por (fun y => n.lin_jet (a y) (vel y))
  have err := n.lin_jet (a x) (h.deviation_nil hp r x)
  have move := n.dlin_jet (h.primary_high hp x) (a x) (h.primary_gap hp x)
    (h.primary_nil_high hp r x)
  have le : Ev (roof e.θ+2 ≤ roof e.θ+4) := .of_forall (by omega)
  have ec := Budget.bound_base.mpr (h.thread hp r).le
  have add := ((move.of_le le).mono ((Budget.bound_base.mpr h.fit.sq).trans ec)).add
    ((err.of_le le).add (base.mono ec))
  simpa only [map_sub, Pi.sub_apply, sub_add_cancel] using! add

omit hp in
lemma law_origin : Ev (EqOn (s.rule.eval (s.primary.fn 0)) 0 (s.band 0)) := by
  filter_upwards [h.primary_origin, h.floor Disk.zero, h.fit.origin] with i e f o x hx
  rw [e]
  exact eval_porch h.root (by simpa only [o.1, id_eq] using f.band_porch hx)

lemma braid_relay : Ev (∀ x ∈ s.braid p,
    Relay s.τ.scene s.guard (s.primary.fn p) (s.old.fn p).u x) := by
  filter_upwards [h.braid hp, h.floor hp, h.safe hp (h.primary_gap hp)] with i b f g x hx
  have in_band := subset_closure (s.braid_band _ hx)
  exact ⟨f.silent in_band, g _ in_band, WJ.j2_congr
    ((f.braid_open.eventually_mem hx).mono fun _ hy => b hy)⟩

lemma law_braid : Ev (EqOn (s.rule.eval (s.primary.fn p)) (s.source.fn p) (s.braid p)) := by
  filter_upwards [h.braid_relay hp, h.floor hp, h.law hp] with i r f e x hx
  exact (r _ hx).eval.trans (e (f.braid_sub hx))

lemma law_braid_nil (r : Sample e) : Ev (EqOn (s.rule.lin (s.primary.fn p) (r.val s.primary p))
    (r.val s.source p) (s.braid p)) := by
  filter_upwards [h.braid_relay hp, h.floor hp, h.linear hp r.good, h.braid_nil hp r,
    (h.primary_nil_high hp r).c2 (by omega)] with i g f e b cd x hx
  refine ((g _ hx).lin cd.contDiffAt ?_).trans (e (f.braid_sub hx))
  rw [← readU]
  exact WJ.j2_congr ((f.braid_open.eventually_mem hx).mono fun _ hy => b hy)

omit [ClipAPI] in
lemma primary_vel_cd :
    Ev (∀ v, ContDiff ℝ 2 (s.primary.vel p v)) :=
  ev_forall.mpr fun v => (h.primary_var hp (.vel v) trivial).c2 (by unfold roof; omega)

lemma law_push : Ev (∀ x v, Push p v (fun q => s.rule.eval (s.primary.fn q) x)
    (s.rule.lin (s.primary.fn p) (s.primary.vel p v) x)) := by
  refine ev_forall.mpr fun x => ?_
  filter_upwards [(h.form hp x).finish.cd, h.primary_vel_cd hp, s.primary_turns] with i cd cv e v
  rw [s.rule.lin_eq (cv v).contDiffAt, e,
    WJ.j2_congr (dv_germ (cd.of_le (by norm_cast; omega)))]
  have pj := (push_pj (cd.of_le (by norm_cast; omega)) v).restrict_left
  exact ((Push.const (s.rule.env x)).pair pj).comp
    (h.root.quiet_rule 0 |>.smooth.differentiable (by simp) _)

/-! ## Preparation for latching

Two terms to latch: the field jump for padding the old construction,
and the residual jump to feed the solver. We use the old construction
literally on top, not its proxy. The proxies matter only for estimating
the gated field jump.
-/

end Sound

structure Lip (e : Cal.Env) where
  jump : Hy (Cue e → Field4)
  nil : Hy (Cue e) → Hy ℂ → OKey e → Hy (Cx Field4)

namespace Lip

abbrev test (j : Lip e) (p : Hy (Cue e)) (r : Sample e) : Hy Field4 :=
  j.nil p r.z r.i r.w

end Lip

omit [Album.Base] in section

abbrev gate : Hy (Cue e → (Field4 →ₗ[ℝ] Field4)) :=
  fun p => latch s.M s.mask (s.c p)

def catchLip (j : Lip e) : Arc e Field4 :=
  roll (fun p => s.gate p (j.jump p))
    (fun p z i => Cx.map (s.gate p) (j.nil p z i))

lemma catch_turns (j : Lip e) : Turns (s.catchLip j) := Ev.of_forall rfl

lemma catch_nil [UIdx] (j : Lip e) (p : Hy (Cue e)) (r : Sample e) :
    r.val (s.catchLip j) p = s.gate p (j.test p r) := rfl

/-- Timing and braid compatibility conditions for latching. -/
structure Seals [Cusp.Engine] (j : Lip e) : Prop where
  floor (p : Hy (Cue e)) (hp : Disk p) : Ev (s.Floor p)
  time (p : Hy (Cue e)) (hp : Disk p) :
    Ev (Function.Periodic (j.jump p) (tx s.P 0))
  spin (p : Hy (Cue e)) (hp : Disk p) (r : Sample e) :
    Ev (∀ x, j.test p r (x + tx s.P 0) = j.test p r.after x)
  zero (p : Hy (Cue e)) (hp : Disk p) :
    Ev (EqOn (j.jump p) 0 (s.braid p))
  zero_nil (p : Hy (Cue e)) (hp : Disk p) (r : Sample e) :
    Ev (EqOn (j.test p r) 0 (s.braid p))

namespace Seals

variable {s} [Cusp.Engine] {j : Lip e} (h : s.Seals j) {p : Hy (Cue e)} (hp : Disk p)
include h hp

lemma cord : Cord s.P (s.catchLip j) p := by
  apply (s.catch_turns j).cord hp
  · intro q hq
    filter_upwards [h.floor _ hq, h.time _ hq] with i f t
    exact ⟨glaze_tiled, glaze_periodic (f.root.period ▸ f.gate_periodic) t⟩
  · intro r
    filter_upwards [h.floor _ hp, h.spin _ hp r] with i f t
    rw [catch_nil, catch_nil]
    exact ⟨glaze_tiled, glaze_shift (f.root.period ▸ f.gate_periodic) t⟩

lemma off : Ev (EqOn ((s.catchLip j).fn p) 0 (s.ward p)) := by
  filter_upwards [h.floor _ hp, h.zero _ hp] with i f z
  exact f.latch_wd (fun _ hm hb => z ⟨hm, hb⟩)

lemma off_var (r : Touch e) (hr : r.Allowed) :
    Ev (EqOn (r.read (s.catchLip j) p) 0 (s.ward p)) := by
  cases r with
  | vel v =>
    filter_upwards [h.floor _ hp,
      hp.germ (fun q => EqOn ((s.catchLip j).fn q) 0 (s.ward q)) (fun _ => h.off)]
      with i f o x hx
    exact ((Push.const 0).congr ((o.and (f.ward_joint hx)).mono fun _ g => g.1 g.2)).val
  | nil z i w =>
    filter_upwards [h.floor _ hp, h.zero_nil _ hp ⟨z, hr.1, i, w, hr.2⟩] with i f z
    exact f.latch_wd (fun _ hm hb => z ⟨hm, hb⟩)

variable {b : Budget} {k : ℕ} {A : Hy ℝ}

omit hp in
lemma patch : Patch s.R s.M s.N s.mask s.d.δ s.ε :=
  ev_const.mp ((h.floor _ Disk.zero).mono fun f => f.toPatch)

/-- Joint estimates by reading a proxy extended through
the red barrier; gluing costs only upper estimates. -/
lemma joint (x : Hy (V 4)) (g : Hy (Cue e → Field4))
    (e : ∀ q : Hy (Cue e), Disk q → Ev (EqOn (j.jump q) (g q) (s.band q)))
    (c : ∀ y : Hy (V 4), Ev (y ∈ s.mask.middle) →
      Ev (ContDiffAt ℝ k (Function.uncurry g) (p, y)))
    (t : ∀ y : Hy (V 4), Ev (y ∈ s.band p) → JetAt b k A (Function.uncurry g) (p, y)) :
    JetAt b k A (Function.uncurry (s.catchLip j).fn) (p, x) := by
  apply (h.patch.latch_jet ?_ ?_ c (fun y ym yu => t y (ym.and yu))).congr
  · filter_upwards [hp.germ (fun q => EqOn (j.jump q) (g q) (s.band q)) e] with i e
    filter_upwards [continuousAt_fst.eventually e] with z eq
    exact congrFun (h.patch.latch_congr (fun _ hm hu => eq ⟨hm, hu⟩)) _
  · exact (hp.germ _ h.floor).mono fun f => f.mono fun _ f => f.sluice_joint
  apply hp.germ
  intro q hq
  filter_upwards [e q hq, h.zero _ hq] with i e z y hm hb
  exact (e ⟨hm, hb.1⟩).symm.trans (z ⟨hm, hb⟩)

lemma sample (r : Sample e) (x : Hy (V 4)) (g : Hy Field4)
    (e : Ev (EqOn (j.test p r) g (s.band p)))
    (c : ∀ y : Hy (V 4), Ev (y ∈ s.mask.middle) → Ev (ContDiffAt ℝ k g y))
    (t : ∀ y : Hy (V 4), Ev (y ∈ s.band p) → JetAt b k A g y) :
    JetAt b k A (r.val (s.catchLip j) p) x := by
  have d := (h.floor _ hp).mono fun f => f.toDeck
  apply (h.patch.latch_jet_at d ?_ c (fun y ym yu => t y (ym.and yu))).congr
  · exact e.mono fun e => .of_forall fun _ =>
      congrFun (h.patch.latch_congr (fun _ hm hu => e ⟨hm, hu⟩)) _
  filter_upwards [e, h.zero_nil _ hp r] with i e z y hm hb
  exact (e ⟨hm, hb.1⟩).symm.trans (z ⟨hm, hb⟩)

end Seals
end

def fieldLip : Lip e where
  jump p := s.primary.fn p - s.oldU.fn p
  nil p z i := s.primary.nil p z i - s.oldU.nil p z i

def waste : Lip e where
  jump p := s.source.fn p - s.rule.eval (s.primary.fn p)
  nil p z i := s.source.nil p z i -
    Cx.map (s.rule.lin (s.primary.fn p)) (s.primary.nil p z i)

/-- Padding. -/
abbrev pad := s.catchLip s.fieldLip
/-- Improvement to feed to solver. -/
abbrev target := s.catchLip s.waste

lemma waste_nil [UIdx] (p : Hy (Cue e)) (r : Sample e) :
    s.waste.test p r = r.val s.source p - s.rule.lin (s.primary.fn p) (r.val s.primary p) := rfl

lemma field_nil [UIdx] (p : Hy (Cue e)) (r : Sample e) :
    s.fieldLip.test p r = r.val s.primary p - r.val s.oldU p := rfl

namespace Sound

variable [Cusp.Engine] [MoldAPI] [StencilOuterAPI] {s}
variable (h : s.Sound)
include h

lemma seals_field : s.Seals s.fieldLip where
  floor _ hp := h.floor hp
  time _ hp := by
    filter_upwards [(h.primary_cord hp).time, h.round.time _ hp] with i a b
    exact a.sub (periodic_uncurry.mpr b.u)
  spin p hp r := by
    filter_upwards [h.primary_spins hp r, h.round.twist _ hp _ r.hz r.i] with i a b x
    rw [field_nil, field_nil]
    exact congrArg₂ (· - ·) (a.2 x) ((shift_iff _ _ _).mpr (b.u r.w) x)
  zero _ hp := (h.braid hp).mono fun e _ hx => sub_eq_zero.mpr (e hx)
  zero_nil _ hp r := (h.braid_nil hp r).mono fun e _ hx => sub_eq_zero.mpr (e hx)

lemma seals_waste [ClipAPI] : s.Seals s.waste where
  floor _ hp := h.floor hp
  time _ hp := by
    filter_upwards [(h.primary_cord hp).time, h.round.time _ hp] with i a b
    exact (periodic_uncurry.mpr b.source).sub
      (s.rule.eval_period (h.root.quiet_rule 0).time a)
  spin p hp r := by
    filter_upwards [(h.primary_cord hp).time, h.primary_spins hp r, h.round.twist _ hp _ r.hz r.i]
      with i t a b x
    rw [waste_nil, waste_nil]
    refine congrArg₂ (· - ·) ((shift_iff _ _ _).mpr (b.source r.w) x) ?_
    rw [s.rule.lin_shift (h.root.quiet_rule 0).time t, funext a.2]
  zero _ hp := (h.law_braid hp).mono fun e _ hx => sub_eq_zero.mpr (e hx).symm
  zero_nil _ hp r := (h.law_braid_nil hp r).mono fun e _ hx => sub_eq_zero.mpr (e hx).symm

/-! ## Padding -/

variable {p : Hy (Cue e)} (hp : Disk p)
include hp

lemma pad_joint (x : Hy (V 4)) :
    JetAt pulse.poly (roof e.θ+6) 1 (Function.uncurry s.pad.fn) (p, x) := by
  have jet (y : Hy (V 4)) (hm : Ev (y ∈ s.mask.middle)) :
      JetAt pulse.poly (roof e.θ+6) 1 (Function.uncurry (s.primary.fn - s.d.proxy)) (p, y) :=
    ((h.form hp y).finish.mono_budget (Budget.base_le _)).sub
      (((h.here hp).patch y (h.patch_loc hp (hm.mono fun t => h.patch.middle_sub t))).2.2.of_le
        (.of_forall h.room))
  refine h.seals_field.joint hp x (s.primary.fn - s.d.proxy) ?_ (fun y hm => (jet y hm).cd)
    (fun y hy => jet y hy.left)
  intro q hq
  filter_upwards [h.floor hq, (h.here hq).upper] with i f g y hy
  exact congrArg (_ - ·) (g y (f.helmet (f.middle_sub hy.1)) hy.2).1

lemma pad_nil (r : Sample e) (x : Hy (V 4)) :
    JetAt pulse.poly (roof e.θ+6) 1 (r.val s.pad p) x := by
  have jet (y : Hy (V 4)) (hm : Ev (y ∈ s.mask.middle)) :
      JetAt pulse.poly (roof e.θ+6) 1 (r.val s.primary p - (s.item p r).proxy r.w) y :=
    (((h.primary_nil_high hp r).mono σtiny.bound y).mono_budget (Budget.base_le _)).sub
      (((h.thread hp r).patch _ r.hw y (h.patch_loc hp (hm.mono fun t => h.patch.middle_sub t))).2.of_le
        (.of_forall h.room))
  refine h.seals_field.sample hp r x _ ?_ (fun y hm => (jet y hm).cd) (fun y hy => jet y hy.left)
  filter_upwards [h.floor hp, (h.thread hp r).upper] with i f g y hy
  exact congrArg (_ - ·) (g _ y (f.helmet (f.middle_sub hy.1)) hy.2).1

lemma pad_strip : s.Strip s.pad p := by
  have b := h.seals_field
  have n : Plant.power e.θ+1 ≤ roof e.θ+6 := by unfold roof; omega
  refine ⟨b.cord hp, fun x => (jet_slice (h.pad_joint hp x)).of_le (.of_forall (by omega)), ?_,
    b.off hp, fun r hr => b.off_var hp r hr.1⟩
  intro r hr x
  cases r with
  | vel v =>
    simpa only [mul_one] using! (s.catch_turns _).jet_velocity v (pulse.poly.of_bound hr.2)
      ((h.pad_joint hp x).of_le (.of_forall n))
  | nil z i w =>
    exact (h.pad_nil hp ⟨z, hr.1.1, i, w, hr.1.2⟩ x).of_le (.of_forall (by omega))

omit hp in
lemma pad_jets : Ev (Jets (Gauge.ofNorm.cube (Plant.power e.θ) univ) (Metric.ball 0 6)
    s.pad.fn s.pad.vel) :=
  ev_jets_cube fun _ hp x => (h.pad_joint hp x).of_le (.of_forall (by unfold roof; omega))

omit [StencilOuterAPI] [MoldAPI] hp in
lemma latch_eq [UIdx] (q : Cue e) (u v : Field4) :
    EqOn (u + s.gate q (v-u)) v (s.stripe q) := by
  intro x hx
  rw [Pi.add_apply, gate, h.patch.latch_eq hx, Pi.sub_apply, add_sub_cancel]

omit [StencilOuterAPI] [MoldAPI] hp in
lemma pad_eq : Ev (EqOn (s.oldU.fn p + s.pad.fn p) (s.primary.fn p) (s.stripe p)) :=
  .of_forall (fun [_] => h.latch_eq _ _ _)

lemma pad_eq_var (r : Touch e) :
    Ev (EqOn (r.read s.oldU p + r.read s.pad p) (r.read s.primary p) (s.stripe p)) := by
  cases r with
  | nil z i w =>
    exact .of_forall (fun [_] => h.latch_eq _ _ _)
  | vel v =>
    filter_upwards [h.velocity p hp, h.floor hp, h.primary_push hp,
      (s.catch_turns _).push (h.pad_joint hp)] with i vel f pt pp x hx
    rw [Pi.add_apply, ← eq_sub_iff_add_eq]
    change s.oldU.vel p v x = _
    rw [vel.1]
    refine (((pt x v).sub (pp x v)).congr ?_).val
    exact (f.stripe_joint hx).mono fun q hx => eq_sub_iff_add_eq.mpr (h.latch_eq _ _ _ hx)

/-! ## Target residual -/

omit [MoldAPI] [StencilOuterAPI] hp in
lemma aim :
    Ev (EqOn (s.rule.eval (s.primary.fn p) + s.target.fn p) (s.source.fn p) (s.stripe p)) :=
  .of_forall (fun [_] => h.latch_eq _ _ _)

variable [ClipAPI]

lemma target_joint (x : Hy (V 4)) :
    JetAt .base (roof e.θ+2) s.d.err (Function.uncurry s.target.fn) (p, x) := by
  refine h.seals_waste.joint hp x s.waste.jump (fun _ _ => .of_forall fun _ => rfl) ?_ ?_
  · intro y _
    have s := ((h.here hp).source y).of_le (.of_forall ((Nat.le_add_right _ 4).trans h.room))
    exact ((s.mono h.tiny).sub
      ((h.law_form hp y).finish.of_le (.of_forall (by omega)))).cd
  · intro y hy
    exact (((h.here hp).source y).of_le (.of_forall ((Nat.le_add_right _ 4).trans h.room))).sub
      (h.law_small hp (hy.mono fun t => subset_closure t))

lemma aim_var (r : Touch e) :
    Ev (EqOn (s.rule.lin (s.primary.fn p) (r.read s.primary p) + r.read s.target p)
      (r.read s.source p) (s.stripe p)) := by
  cases r with
  | nil z i w => exact .of_forall (fun [_] => h.latch_eq _ _ _)
  | vel v =>
    filter_upwards [h.velocity p hp, h.floor hp, h.law_push hp,
      (s.catch_turns _).push (h.target_joint hp)] with i vel f l t x hx
    symm
    change s.source.vel p v x = _
    rw [vel.2]
    refine (((l x v).add (t x v)).congr ?_).val
    exact (f.stripe_joint hx).mono fun q hx => (h.latch_eq _ _ _ hx).symm

lemma target_nil (r : Sample e) :
    High (roof e.θ+2) (s.cost p r) (r.val s.target p) := by
  have src := h.source_read hp r.good
  have g : High (roof e.θ+2) pulse.σ (s.waste.test p r) :=
    (src.mono h.fit.lt.bound).sub ((h.law_nil_high hp r).of_le (by omega))
  exact fun x => h.seals_waste.sample hp r x _ (.of_forall fun _ => rfl)
    (fun y _ => (g y).cd)
    (fun y hy => (src.mono (h.thread hp r).le y).sub
      (h.law_nil_small hp r (hy.mono fun t => subset_closure t)))

omit hp in
lemma target_origin : Ev (s.target.fn 0 = 0) := by
  filter_upwards [h.copy, h.law_origin] with i c e
  have z : s.source.fn 0 = 0 := by
    change (s.old.fn 0).source.uncurry = _
    rw [c.source]
    rfl
  exact h.patch.latch_zero fun x hm hu => sub_eq_zero.mpr ((congrFun z x).trans (e ⟨hm, hu⟩).symm)

lemma faint : Furnace.Faint (roof e.θ) (s.yardShop p) s.target p := by
  have t := h.seals_waste
  have c := t.cord hp
  refine ⟨⟨_, h.fit.lt, ?_⟩, ?_, ?_, ?_⟩
  · simp only [one_mul]
    exact fun x => (jet_slice (h.target_joint hp x)).of_le (.of_forall (by omega))
  · exact (c.tiled.and (t.off hp)).mono fun ⟨t, z⟩ => inner_eq t z
  · intro r hr
    cases r with
    | vel v =>
      exact ⟨_, h.fit.lt, fun x => (s.catch_turns _).jet_velocity v (.refl _)
        ((h.target_joint hp x).of_le (.of_forall (by omega)))⟩
    | nil z i w =>
      let r : Sample e := ⟨z, hr.1, i, w, hr.2⟩
      refine ⟨_, (h.thread hp r).lt, ?_⟩
      simp only [Touch.speed, one_mul]
      exact (h.target_nil hp r).of_le (by omega)
  · exact fun r hr => ((c.variation r hr).and (t.off_var hp r hr)).mono fun ⟨t, z⟩ => inner_eq t z

/-! ## The template package -/

lemma tailored : s.Tailored s.primary s.target s.pad p :=
  ⟨h.small hp, h.small_var hp, h.braid hp, h.pad_strip hp, h.pad_eq,
    fun r _ => h.pad_eq_var hp r, h.aim, fun r _ => h.aim_var hp r⟩

lemma charge : s.boiler.Charge (s.yardShop p) s.primary s.target p :=
  ⟨h.primary_cord hp, h.seals_waste.cord hp,
    (h.primary_gap hp).of_le (Nat.le_add_right _ 6), h.primary_var hp, h.faint hp⟩

omit hp in
lemma kit : s.Kit s.primary s.target s.pad :=
  ⟨⟨fun _ hp => h.charge hp, h.primary_spaced,
      (s.catch_turns _).spaced fun _ hp x => (h.target_joint hp x).mono h.tiny, h.target_origin⟩,
    fun _ hp => h.tailored hp, h.primary_origin, h.pad_jets⟩

end Sound

public theorem makeTemplateAPI [Cusp.Engine] [MoldAPI] [StencilOuterAPI] [ClipAPI] :
    TemplateAPI :=
  ⟨fun h => ⟨_, _, _, h.kit⟩⟩

end Mill

/-!
# Finishing the filling step

We finish the argument proving `Mill.API`. The kit provided by
the primary template construction is in precisely the regularity
range needed by the furnace solver. The reference plant can be run
because the primary has an exact buffer-agreement constraint.

Add the resulting correction both to the primary (giving now
our *final synthetic field*) and to a padding term. Add this corrected
padding to the actual aperture stations. This gives our new laser
stations. The resulting fields are completely unchanged in the
refined wedge, and in the added region agree exactly with the final
synthetic field. This gives the exact station equation in the larger
cap, at no cost in the source. It also gives the synthetic stable
model using that same field.
-/

omit [Keys] in
lemma Mist.add {k : ℕ} {u v : Hy Field4}
    (hu : Mist k 1 u) (hv : Mist k 1 v) : Mist k 1 (u + v) := by
  obtain ⟨a, ha, u'⟩ := hu
  obtain ⟨b, hb, v'⟩ := hv
  rcases bound_total a b with h|h
  · exact ⟨_, hb, (u'.mono (.mul (.refl _) h)).add v'⟩
  · exact ⟨_, ha, u'.add (v'.mono (.mul (.refl _) h))⟩

namespace Mill

/-! ## Applying the solver -/

variable {s : Mill e} {p : Hy (Cue e)} {u v t w f : Arc e Field4}

lemma Strip.plus (hu : s.Strip u p) (hv : s.Strip v p) : s.Strip (plus u v) p where
  toCord := hu.toCord.add hv.toCord
  high x := (hu.high x).add (hv.high x)
  high_var r hr x := by
    simp only [Touch.read_plus]
    exact (hu.high_var r hr x).add (hv.high_var r hr x)
  off := (hu.off.and hv.off).mono fun ⟨a, b⟩ _ hx => by
    change u.fn p _ + v.fn p _ = _
    rw [a hx, b hx]
    exact add_zero _
  off_var r hr := ((hu.off_var r hr).and (hv.off_var r hr)).mono fun ⟨a, b⟩ _ hx => by
    rw [Touch.read_plus, Pi.add_apply, a hx, b hx]
    exact add_zero _

lemma Strip.spark (g : s.boiler.Spark (s.yardShop p) t f w p) : s.Strip w p where
  toCord := g.cord
  high x := (g.tiny.small.finite x).mono_budget (Budget.base_le _)
  high_var r hr x := (((g.tiny.small_var r hr.1).mono hr.2).finite x).mono_budget (Budget.base_le _)
  off := g.tiny.zero.mono fun z => z.mono inner_subset
  off_var r hr := (g.tiny.zero_var r hr.1).mono fun z => z.mono inner_subset

section Apply
variable [Album.Base] [Cusp.Engine]

/-- Final templates at a parameter. -/
structure Brew (s : Mill e) (u v : Arc e Field4) (p : Hy (Cue e)) : Prop where
  test : s.Tested (s.c p) (u.fn p)
  small : Mist (Plant.power e.θ) 1 (u.fn p - s.plan.fn p)
  small_var (r : Touch e) (hr : r.Good) :
    Mist (Plant.power e.θ) 1 (r.read u p - r.read s.plan p)
  strip : s.Strip v p
  pad : Ev (EqOn (s.oldU.fn p + v.fn p) (u.fn p) (s.stripe p))
  pad_var (r : Touch e) (hr : r.Good) :
    Ev (EqOn (r.read s.oldU p + r.read v p) (r.read u p) (s.stripe p))
  aim : Ev (EqOn (s.rule.eval (u.fn p)) (s.source.fn p) (s.stripe p))
  aim_var (r : Touch e) (hr : r.Good) :
    Ev (EqOn (s.rule.lin (u.fn p) (r.read u p)) (r.read s.source p) (s.stripe p))

structure Batch (s : Mill e) (u v : Arc e Field4) : Prop where
  sound : s.Sound
  brew (p : Hy (Cue e)) : Disk p → s.Brew u v p
  origin : Ev (u.fn 0 = s.a)
  jets : Ev (Jets (Gauge.ofNorm.cube (Plant.power e.θ) univ) (Metric.ball 0 6) v.fn v.vel)

omit [Album.Base] in
lemma Floor.stripe_sub [UIdx] {p : Cue e} (g : s.Floor p) :
    s.stripe p ⊆ sp ⁻¹' (s.yardShop p).out :=
  fun _ hx => ⟨0, by
    rw [show Micro.grid 0 = (0: V 3) by funext j; simp [Micro.grid], add_zero]
    exact g.band_inner (subset_closure (g.stripe_band hx))⟩

namespace Kit

variable (k : s.Kit t f v) (h : s.Sound) (hp : Disk p)
include k hp

omit [Cusp.Engine] in
lemma gap : High (Plant.power e.θ) pulse.σ (t.fn p - s.a) :=
  (k.load.charge p hp).gap.of_le (Nat.le_add_right ..)

include h

lemma agree : Ev (EqOn (t.fn p) (s.oldU.fn p) (closure (s.braid p))) := by
  have c : High (Plant.power e.θ) 1 (t.fn p) :=
    (h.lit.hot.high.of_le (Nat.le_add_right ..)).of_gap ((k.gap hp).mono σtiny.bound)
  filter_upwards [(k.here _ hp).buffer, h.cd hp, c.cd] with i b o t
  exact b.closure t.continuous o.continuous

variable [MoldAPI]

lemma test : s.Tested (s.c p) (t.fn p) :=
  let c := (k.load.charge _ hp).field
  h.tested hp (k.gap hp) c.tiled c.time ((k.agree h hp).mono fun e => e.mono inter_subset_left)

lemma retest (g : s.boiler.Spark (s.yardShop p) t f w p) :
    s.Tested (s.c p) ((plus t w).fn p) := by
  have c := (k.load.charge _ hp).field.add g.cord
  apply h.tested hp _ c.tiled c.time
  · filter_upwards [k.agree h hp, (Strip.spark g).off, g.tiny.small.one.cd] with i e off cd x hx
    exact (congrArg₂ (· + ·) (e hx.1) (off.closure cd.continuous continuous_const hx.2)).trans
      (add_zero _)
  · exact ((k.gap hp).add g.tiny.small.one).congr (.of_forall (add_sub_right_comm ..))

lemma brew (g : s.boiler.Spark (s.yardShop p) t f w p) :
    s.Brew (plus t w) (plus v w) p := by
  have b := k.here _ hp
  refine ⟨k.retest h hp g, ?_, fun r hr => ?_, b.strip.plus (Strip.spark g),
    ?_, fun r hr => ?_, ?_, fun r hr => ?_⟩
  · change Mist _ _ (t.fn p + w.fn p - _)
    simp only [add_sub_right_comm]
    exact b.small.add g.tiny.small
  · simp only [Touch.read_plus, add_sub_right_comm]
    exact (b.small_var r hr).add ((g.tiny.small_var r hr.1).mono hr.2)
  · filter_upwards [b.pad] with i e
    change EqOn (_ + (_ + _)) (t.fn p + w.fn p) _
    rw [← add_assoc]
    exact fun _ hx => congrArg (· + _) (e hx)
  · filter_upwards [b.pad_var r hr] with i e
    rw [Touch.read_plus, Touch.read_plus, ← add_assoc]
    exact fun _ hx => congrArg (· + _) (e hx)
  · filter_upwards [h.floor hp, g.eqn, b.aim] with i d e o x hx
    exact (sub_eq_iff_eq_add'.mp (e (d.stripe_sub hx))).trans (o hx)
  · filter_upwards [h.floor hp, g.var r hr.1, b.aim_var r hr] with i d e o x hx
    rw [Touch.read_plus]
    exact (sub_eq_iff_eq_add'.mp (e (d.stripe_sub hx))).trans (o hx)

omit hp in
lemma batch (g : s.boiler.Fire s.yardShop t f w) :
    s.Batch (plus t w) (plus v w) := by
  refine ⟨h, fun _ hp => k.brew h hp (g.spark _ hp), ?_, ?_⟩
  · filter_upwards [k.origin, g.origin] with i e z
    exact (congrArg₂ (· + ·) e z).trans (add_zero _)
  · filter_upwards [k.jets, g.jets] with i a b
    exact a.add_gauge b (Gauge.ofNorm_valid.cube ..)

end Kit

lemma Sound.correct [TemplateAPI] [Furnace.API] [MoldAPI]
    (h : s.Sound) : ∃ u v, s.Batch u v := by
  obtain ⟨t, f, v, k⟩ := TemplateAPI.tailor h
  obtain ⟨_, g⟩ := Furnace.API.ignite h.lit.hot k.load
    (fun _ hp => h.lit.sleeve (k.test h hp))
  exact ⟨_, _, k.batch h g⟩

end Apply

/-! ## Corrected bands

A band change of this kind updates only the field, leaving all
other data literally unchanged.
-/

section
open SmoothBranching.Extensions
omit [Keys]

def pack : Field4 →ₗ[ℝ] Ground (Ten ℝ) where
  toFun := Ground.curry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cube_iso {k : ℕ} {x : Field4} {r : ℝ} (h : Gauge.ofNorm.cube k univ x r) :
    Ground.Iso k univ (pack x) r := by
  change Gauge.ofNorm.cube k univ (Ground.curry x).uncurry _
  rw [Ground.uncurry_curry]
  exact h

variable {θ : Turf} {P : ℝ}

def addTo (b : Band θ) (d : Field4) : Band θ :=
  Band.mk b.source b.page (Body.mk (b.u + pack d) b.slots)

def insert : Band θ × Field4 →ₗ[ℝ] Band θ where
  toFun x := addTo x.1 x.2
  map_add' x y :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (add_add_add_comm x.1.u y.1.u (pack x.2) (pack y.2)) rfl))
  map_smul' r x :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (smul_add r x.1.u (pack x.2)).symm rfl))

lemma addTo_field (b : Band θ) (d : Field4) :
    (addTo b d).u.uncurry = b.u.uncurry + d := by
  change b.u.uncurry + (Ground.curry d).uncurry = _
  rw [Ground.uncurry_curry]

lemma addTo_time {b : Band θ} (h : Band.Time P b)
    {d : Field4} (hd : Function.Periodic d (tx P 0)) :
    Band.Time P (addTo b d) :=
  ⟨h.source, h.u.add (periodic_curry.mpr hd), h.slots⟩

lemma addTo_twist {z : ℂ} {b : Cx (Band θ)} (h : Band.Twist P z b)
    {d : Cx Field4} (hd : ∀ w x, d w (x + tx P 0) = d (w*z) x) :
    Band.Twist P z (Cx.map insert (LinearMap.prod b d)) := by
  refine ⟨h.source, fun w t => ?_, h.slots⟩
  have g : ∀ t, (Ground.curry (d w)) (t+P) = (Ground.curry (d (w*z))) t :=
    (shift_iff ..).mp (by rw [Ground.uncurry_curry, Ground.uncurry_curry]; exact hd w)
  exact congrArg₂ (· + ·) (h.u w t) (g t)

lemma iterated_closure {k : ℕ} {u v : Field4} {D : Set (V 4)}
    (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) (ho : IsOpen D) (h : EqOn u v D) :
    EqOn (iteratedFDeriv ℝ k u) (iteratedFDeriv ℝ k v) (closure D) :=
  EqOn.closure
    (fun _ hx => (EventuallyEq.iteratedFDeriv ℝ ((ho.eventually_mem hx).mono fun _ t => h t)
      k).self_of_nhds)
    (hu.continuous_iteratedFDeriv le_rfl) (hv.continuous_iteratedFDeriv le_rfl)

lemma jnorm_closure {k : ℕ} {u v : Field4} {D : Set (V 4)} {x : SmoothBranching.V 4}
    (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x)
    (ho : IsOpen D) (h : EqOn u v D) (hx : x ∈ closure D) :
    jnorm k u x = jnorm k v x :=
  eq_closure hx hu.continuousAt_jnorm hv.continuousAt_jnorm
    fun _ hy => jnorm_congr ((ho.eventually_mem hy).mono fun _ t => h t)

end

/-- Pad the old laser arc. -/
def press (s : Mill e) (v : Arc e Field4) : Arc e (Band e.θ) where
  fn p := addTo (s.old.fn p) (v.fn p)
  vel p z := addTo (s.old.vel p z) (v.vel p z)
  nil p z i := Cx.map insert (LinearMap.prod (s.old.nil p z i) (v.nil p z i))

lemma press_read [UIdx] (r : Touch e) :
    r.read (s.press v) p = addTo (r.read s.old p) (r.read v p) := by cases r <;> rfl

variable [Album.Base] [Cusp.Engine]

section
omit [Keys] [Album.Base] [Cusp.Engine]
variable {θ : Turf}

lemma sound_order : θ.sound ≤ order θ := by unfold Turf.sound order; omega
lemma orderPower : order θ ≤ Plant.power θ := by unfold Plant.power order; omega
lemma orderOld : order θ ≤ oldK θ := by unfold oldK order; omega
lemma lowPower : θ.S/4 ≤ Plant.power θ := by unfold Plant.power; omega

end

lemma Sound.low2 (h : s.Sound) : (2 : ℕ∞ω) ≤ ↑(e.θ.S/4) := by
  have := h.root.S
  norm_cast
  omega

/-- Patch status at a station or variation. Here `a` denotes the
synthetic, which we allow to differ from the new field outside
the stripe. -/
structure Cut (s : Mill e) (p : Hy (Cue e)) (b c : Hy (Band e.θ)) (d a : Hy Field4) : Prop where
  sound : s.Sound
  disk : Disk p
  ring : Band.Ringing (venue e) (oldK e.θ) b
  high (x : Hy (V 4)) : JetAt pulse.poly (Plant.power e.θ) 1 d x
  tiled : Ev (Tiled d)
  off : Ev (EqOn d 0 (s.ward p))
  exact_patch : Ev (EqOn (b.u.uncurry + d) a (s.stripe p))
  syn : High (Plant.power e.θ) 1 a
  insert : Ev (c = addTo b d)

namespace Cut

variable {b c : Hy (Band e.θ)} {d a : Hy Field4} (h : s.Cut p b c d a)
include h

lemma field : Ev (c.u.uncurry = b.u.uncurry + d) :=
  h.insert.mono fun e => by rw [e, addTo_field]

lemma cd : Ev (ContDiff ℝ (e.θ.S/4 : ℕ) c.u.uncurry) := by
  have hd : Ev (ContDiff ℝ (e.θ.S/4 : ℕ) d) := by
    simp only [contDiff_iff_contDiffAt]
    exact ev_forall.mpr fun x => ((h.high x).of_le (.of_forall lowPower)).cd
  filter_upwards [h.field, hd, h.sound.ringing_cd h.ring] with i e hd hb
  rw [e]
  exact hb.add hd

lemma syn2 : Ev (ContDiff ℝ 2 a) :=
  (h.syn.of_le lowPower).cd.mono fun c => c.of_le h.sound.low2

lemma same : Ev (Same (s.ward p) c b) := by
  filter_upwards [h.insert, h.off] with i e z
  rw [e]
  refine ⟨fun x hx => ?_, rfl, rfl, rfl⟩
  rw [addTo_field, Pi.add_apply, z hx]
  exact add_zero _

lemma source : Ev (c.source = b.source) := h.same.mono Same.source

lemma source_cont : Ev (Continuous b.source.uncurry) :=
  (h.sound.ringing_source h.ring).cd.mono ContDiff.continuous

lemma exact_field : Ev (EqOn a c.u.uncurry (s.stripe p)) := by
  filter_upwards [h.field, h.exact_patch] with i e g
  rw [e]
  exact g.symm

lemma away {x : Hy (V 4)} (hx : JetAt pulse.poly (oldK e.θ) 1 b.u.uncurry x) :
    JetAt pulse.poly (order e.θ) 1 c.u.uncurry x :=
  ((hx.of_le (.of_forall orderOld)).add
    ((h.high x).of_le (.of_forall orderPower))).congr (h.field.mono fun e => .of_forall (congrFun e))

variable [MoldAPI]

lemma floor : Ev (s.Floor p) := h.sound.floor h.disk

lemma exact_jet : Ev (EqOn (WJ.j2 a) (WJ.j2 c.u.uncurry) (closure (s.stripe p))) := by
  filter_upwards [h.floor, h.exact_field, h.cd, h.syn2] with i f e c t x hx
  exact j2_closure f.stripe_open hx t.contDiffAt (c.of_le h.sound.low2).contDiffAt e

lemma patch : Band.Patch ((s.old.fn p).take s.τ) (order e.θ) b c where
  page := h.same.mono Same.page
  slots := h.same.mono Same.slots
  tip := by
    filter_upwards [h.floor, h.cd, h.sound.ringing_cd h.ring, h.same] with i f hc hb same y k hk
    have hk' : (k : ℕ∞ω) ≤ ↑(e.θ.S/4) :=
      by exact_mod_cast hk.trans ((Nat.le_succ _).trans h.sound.cusp_room)
    exact iterated_closure (hc.of_le hk') (hb.of_le hk') f.ward_open same.u (f.tip_ward y)
  diff := .iso_univ_of_jet fun x =>
    ((h.high x).of_le (.of_forall orderPower)).congr (h.field.mono fun e => by
      change c.u.uncurry - b.u.uncurry =ᶠ[_] _
      rw [e, add_sub_cancel_left])
  source := by
    obtain ⟨r, g, t⟩ := h.ring.source
    refine ⟨r, ?_, t⟩
    filter_upwards [g, h.source] with i g z
    rw [z]
    exact Ground.Iso_of_le g orderOld
  per := by
    filter_upwards [h.field, h.ring.per, h.tiled] with i e t d
    rw [← tiled_uncurry, e]
    exact fun j => (tiled_uncurry.mpr t j).add (d j)
  per_source := by
    filter_upwards [h.source, h.ring.per_source] with i e t
    rw [e]
    exact t

lemma leading (g : Hy (Album e.θ)) (r : Hy Field4)
    {x : Hy (V 4)} (hx : Ev (x ∈ closure (s.stripe p)))
    (m : Mist (Plant.power e.θ) 1 (a - r))
    (t : JetAt .base (e.θ.S/20) s.d.err (r - project g) x) :
    Leading c g x := by
  have le : e.θ.S/20 ≤ e.θ.S/4 := by omega
  obtain ⟨w, tw, j⟩ := m.of_le (le.trans lowPower)
  simp only [one_mul] at j
  -- Work at a common smaller-than-modulation scale.
  obtain ⟨q, hq, qw, qt⟩ :
      ∃ q : Hy ℝ, q ≺ pulse.σ ∧ w ≲ q ∧ s.d.err ≲ q := by
    rcases bound_total w s.d.err with h'|h'
    · exact ⟨_, h.sound.fit.lt, h', .refl _⟩
    · exact ⟨_, tw, .refl _, h'⟩
  have v : JetAt .base (e.θ.S/20) q (a - project g) x := by
    refine ((j.mono qw x).add (t.mono (Budget.bound_base.mpr qt))).congr ?_
    exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)
  have u : JetAt .base (e.θ.S/20) q (c.u.uncurry - project g) x := by
    apply JetAt.of_bound v.bound
    filter_upwards [h.cd, (h.syn.of_le (le.trans lowPower)).cd, h.exact_field,
        h.floor, hx, v.cd] with i hc ha e' f hx hv
    have hg : ContDiffAt ℝ ↑(e.θ.S/20) (project g) x := by
      simpa only [Pi.sub_apply, sub_sub_cancel] using ha.contDiffAt.sub hv
    have hu := (hc.of_le (by exact_mod_cast le)).contDiffAt.sub hg
    exact ⟨hu, (jnorm_closure hu hv f.stripe_open
      (fun _ hy => congrArg (· - _) (e'.symm hy)) hx).le⟩
  exact ⟨u.cd, (Budget.bound_base.mp u.bound).trans_strict hq⟩

end Cut

/-! ## The batch -/

namespace Batch

variable (g : s.Batch u v) (hp : Disk p)
include g hp

lemma high : High (Plant.power e.θ) 1 (u.fn p) :=
  (g.sound.lit.hot.high.of_le (Nat.le_add_right ..)).of_gap
    ((g.brew _ hp).test.gap.mono σtiny.bound)

lemma cut : s.Cut p (s.old.fn p) ((s.press v).fn p) (v.fn p) (u.fn p) :=
  let a := g.brew _ hp
  ⟨g.sound, hp, (g.sound.station hp).toRinging,
    a.strip.high, a.strip.tiled, a.strip.off, a.pad, g.high hp, .of_forall rfl⟩

variable [StencilOuterAPI] {r : Touch e}

lemma var (hr : r.Good) :
    s.Cut p (r.read s.old p) (r.read (s.press v) p) (r.read v p) (r.read u p) := by
  have a := g.brew _ hp
  refine ⟨g.sound, hp, (g.sound.follow hp hr).toRinging,
    a.strip.high_var r hr, a.strip.variation r hr.1, a.strip.off_var r hr, ?_,
    ?_, .of_forall (press_read r)⟩
  · simp only [← readU]
    exact a.pad_var r hr
  · exact (((g.sound.plan_read p hr).mono σtiny.bound).of_le (by unfold roof; omega)).of_gap
      (a.small_var r hr).finite

omit hp in
lemma away : NearAway s.R ((s.press v).map (flatten.comp Band.u)) 6 (order e.θ) := by
  intro p hp x hx hn
  have t := g.sound.away _ hp _ hx hn
  refine ⟨(g.cut hp).away t.1, fun w hw => ?_⟩
  have h := t.2 w hw
  simp only [← Touch.read_sting w, readU] at h
  simp only [← Touch.read_sting w, Touch.read_map]
  exact (g.var hp (Touch.good_sting hw)).away h

variable [MoldAPI]

lemma extension : Extension s.τ s.N (s.c p) s.old (s.press v) p := by
  have floor := g.sound.floor hp
  have c := g.cut hp
  have b := g.brew _ hp
  have added (x : Hy (V 4)) (hx : Ev (x ∈ s.N.cap 2 \ s.N.D (s.c p) 2 0)) :
      Ev (x ∈ closure (s.stripe p) ∧ x ∈ closure (s.band p)) := by
    filter_upwards [hx, floor] with i hx f
    have z := f.added le_rfl hx
    exact ⟨z, closure_mono f.stripe_band z⟩
  refine ⟨c.same, (c.same.and floor).mono (fun ⟨t, f⟩ => f.audited.env t.u),
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [← Touch.read_sting w]
    exact (g.var hp (Touch.good_sting hw)).same
  · intro w hw
    simp only [← Touch.read_sting w]
    filter_upwards [floor, c.same, (g.var hp (Touch.good_sting hw)).same] with i f a b
    exact f.audited.denv a.u b.u
  · exact fun x hx => c.leading _ _ (added x hx).left b.small (g.sound.flat_plan hp (added x hx).right)
  · intro w hw x hx
    simp only [← Touch.read_sting w]
    have y := Touch.good_sting hw
    refine (g.var hp y).leading _ _ (added x hx).left (b.small_var _ y) ?_
    simpa only [guide, Touch.read_map] using g.sound.flat_plan_read hp y (added x hx).right

omit hp in
lemma copy : Ev (Band.Copy ((s.press v).fn 0) (zero e) (s.N.cap 2)) := by
  have a := g.cut Disk.zero
  filter_upwards [a.floor, a.same, a.exact_jet, g.sound.copy, g.origin, g.sound.porch_origin]
    with i f t j old o e'
  refine ⟨t.source.trans old.source, t.page.trans old.page, t.slots.trans old.slots, fun x hx => ?_⟩
  by_cases hw : x ∈ s.ward 0
  · exact (t.u hw).trans (old.u (f.ward_sub hw))
  have xs := f.added le_rfl ⟨hx, hw⟩
  rw [g.sound.book.base]
  rw [o] at j
  exact (congrArg (fun a => a.1.1) (j xs).symm).trans (e' (closure_mono f.stripe_band xs))

variable [ClipAPI]

lemma relay :
    Ev (∀ x ∈ closure (s.stripe p), Relay s.τ.scene s.guard (u.fn p) ((s.press v).fn p).u x) := by
  have c := g.cut hp
  filter_upwards [c.floor, c.exact_jet, g.sound.safe hp (g.brew _ hp).test.gap] with i f j t x hx
  have xb := closure_mono f.stripe_band hx
  exact ⟨f.silent xb, t x xb, j hx⟩

lemma model :
    Hearth e.θ s.P s.τ.γ (s.τ.scene.lc ((s.press v).fn p).u).uncurry
      (s.N.cap (-1)) (wd s.N (s.c p) (-1)) (s.engine (u.fn p)) :=
  { g.sound.lit.hearth (g.brew _ hp).test with
    agrees := by
      filter_upwards [g.relay hp, g.sound.floor hp] with i a f x hx
      rw [Plant.engine_lc]
      exact (a x (f.added (by norm_num) hx)).lc }

/-! ### Equations on the cap -/

lemma eqn :
    Ev (EqOn (((s.press v).fn p).take s.τ).F.uncurry
      ((s.press v).fn p).source.uncurry (s.N.cap 2)) := by
  have c := g.cut hp
  have t : High 0 1 (s.rule.eval (u.fn p)) := fun _ =>
    (g.sound.root.quiet_rule _).eval_jet (((g.high hp).of_le lowPower).of_le
      (by have := g.sound.root.S; omega) _)
  filter_upwards [g.relay hp, c.floor, c.same, g.sound.law hp, (g.brew _ hp).aim,
    t.cd, c.source_cont] with i a f d l aim t ct
  rw [d.source, band_F g.sound.root]
  intro x hx
  by_cases hw : x ∈ s.ward p
  · exact (f.audited.eval d.u hw).trans (l (f.ward_sub hw))
  have xs := f.added le_rfl ⟨hx, hw⟩
  exact (a x xs).eval.symm.trans (aim.closure t.continuous ct xs)

lemma linear (hr : r.Good) :
    Ev (EqOn ((((s.press v).fn p).take s.τ).dF (r.read (s.press v) p).u).uncurry
      (r.read (s.press v) p).source.uncurry (s.N.cap 2)) := by
  have c := g.cut hp
  have b := g.var hp hr
  have le : 0+2 ≤ Plant.power e.θ := by have := g.sound.root.S; unfold Plant.power; omega
  have t : High 0 1 (s.rule.lin (u.fn p) (r.read u p)) := fun _ =>
    (g.sound.root.quiet_rule _).lin_jet ((g.high hp).of_le le _) (b.syn.of_le le _)
  filter_upwards [g.relay hp, c.floor, c.same, b.same, b.syn2, b.exact_jet, g.sound.linear hp hr,
    (g.brew _ hp).aim_var _ hr, t.cd, b.source_cont] with i a f d b cd j l aim t ct
  rw [b.source, band_dF g.sound.root]
  rw [readSrc] at l aim
  intro x hx
  by_cases hw : x ∈ s.ward p
  · exact (f.audited.dF d.u b.u hw).trans (l (f.ward_sub hw))
  have xs := f.added le_rfl ⟨hx, hw⟩
  exact ((a x xs).lin cd.contDiffAt (j xs)).symm.trans (aim.closure t.continuous ct xs)

variable [Band.ChangeAPI]

lemma chair :
    Band.Chair s.τ (venue e) (order e.θ) ((s.press v).fn p) (s.N.cap 2) :=
  Band.chair_change (g.sound.station hp) g.sound.root.valid g.sound.root.pos sound_order
    orderOld (g.cut hp).patch (g.eqn hp)

lemma follow (hr : r.Good) :
    Band.Follow (((s.press v).fn p).take s.τ) (venue e) (order e.θ)
      (r.read (s.press v) p) (s.pages p r) (s.N.cap 2) :=
  Band.follow_change (g.sound.station hp) (g.sound.follow hp hr)
    g.sound.root.valid g.sound.root.pos sound_order orderOld
    (g.cut hp).patch (g.var hp hr).patch (.of_forall rfl) (g.linear hp hr)

omit hp

lemma round : Round s.τ (venue e) (s.press v) 6 (order e.θ) (fun _ => s.N.cap 2) where
  u_jets := by
    filter_upwards [g.sound.round.u_jets, g.jets] with i a b
    exact a.add_gauge (b.map_gauge pack one_pos (fun hx => by
      rw [mul_one]; exact Ground.Iso_of_le (cube_iso hx) (sound_order.trans orderPower)))
      Ground.Iso_valid
  slots_jets := g.sound.round.slots_jets
  page_jets := g.sound.round.page_jets
  source_jets := g.sound.round.source_jets.mono fun t =>
    t.mono_gauge fun hx => Ground.Iso_of_le hx orderOld
  chair _ hp := g.chair hp
  time _ hp :=
    ((g.sound.round.time _ hp).and (g.brew _ hp).strip.time).mono fun ⟨a, b⟩ => addTo_time a b
  vel _ hp w hw := g.follow hp (r := .vel w) ⟨trivial, hw⟩
  vel_time _ hp w hw :=
    ((g.sound.round.vel_time _ hp w hw).and ((g.brew _ hp).strip.toCord.vel_time w)).mono
      fun ⟨a, b⟩ => addTo_time a b
  nil _ hp z hz i w hw := g.follow hp (r := .nil z i w) ⟨⟨hz, hw⟩, .refl _⟩
  twist _ hp z hz i :=
    ((g.sound.round.twist _ hp z hz i).and ((g.brew _ hp).strip.toCord.twist_nil z hz i)).mono
      fun ⟨a, b⟩ => addTo_twist a b

lemma grown : Grown s.τ s.R s.M s.N s.c s.old (s.press v) where
  built := g.sound.root.built
  refines := g.sound.patch.refines
  small := g.sound.root.small
  locus := g.sound.root.locus
  locus_current _ hp := (g.sound.floor hp).mono Floor.locus
  round := g.round
  copy := g.copy
  away := g.away
  extension _ hp := g.extension hp

end Batch

public theorem makeAPI [StencilOuterAPI] [MoldAPI] [ClipAPI] [Band.ChangeAPI]
    [TemplateAPI] [Furnace.API] : API := by
  constructor
  intro e s h
  obtain ⟨u, v, g⟩ := h.correct
  exact ⟨s.press v, fun p => s.engine (u.fn p), g.grown, fun _ hp => g.model hp⟩

end Mill

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Fill.Mill.makeTemplateAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Fill.Mill.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
