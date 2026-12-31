module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Locality
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.FillVelocity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Inlay

open scoped Names

open_stabilization_methods

/-!
# Inlay

We overwrite exterior solutions by evaluated interior solutions,
both in the nonlinear path and in the responses to linearized
requests. We can overwrite both fields and sources; in this way
we retain global control of the acceleration defect.

The fields already agree exactly on the overlapping collar. Thus
we need no additional cutoff for the corrections; the `Paint`
operators do the echoing and tiling. In the response case we're
painting with a pair of fields and a twist multiplier on each echo.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.WJ SmoothBranching.WJ

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Port.Control.Base (count show0)
open Color (u s du ds)
open Ray.Layout (fleet)
open Outer (patch path outside response Due)
open Paint (Coat safe)
open Locality

lemma sound_le (θ : Turf) : θ.sound ≤ order θ := by
  unfold Turf.sound order; omega

private lemma per_add {v w : Field} (h : v.Per univ) (l : w.Per univ) : (v+w).Per univ :=
  fun _ ht => (h _ ht).add (l _ ht)

variable [Keys]

lemma Disk.nearby {e : Cal.Env} {p : Hy (Cue e)} (hp : Disk p)
    {P : Hy (Cue e → Prop)}
    (h : ∀ q : Hy (Cue e), Disk q → Ev (P q)) :
    Ev (∀ᶠ t in 𝓝 p, P t) := by
  have a : Ev (∀ q, ‖q‖ < 6 → P q) :=
    ev_forall.mpr fun q => ev_imp.mpr (h q)
  filter_upwards [a,hp] with _ a hp
  exact (continuous_norm.continuousAt.eventually (gt_mem_nhds hp)).mono a

variable [Base] [Layout] [Color] [Outer]

def pull (e : Cal.Env) : Field →ₗ[ℝ] Jar e where
  toFun f := fun _ => f.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section

variable (e : Cal.Env)

def added : Hy (Cue e → Jar e) :=
  fun p => u e p - pull e (path e p).u

def fault : Hy (Cue e → Jar e) :=
  fun p => s e p - pull e (path e p).source

def field : Hy (Cue e → Field) :=
  fun p => Paint.plain (fleet e) (added e p)

def source : Hy (Cue e → Field) :=
  fun p => Paint.plain (fleet e) (fault e p)

/-- Overwritten path. -/
def world : Hy (Cue e → Band e.θ) := fun p =>
  Band.mk ((path e p).source + source e p) (path e p).page
    (Body.mk ((path e p).u + field e p) (path e p).slots)

end

def edit {θ : Turf} : Band θ × Field × Field →ₗ[ℝ] Band θ where
  toFun a := Band.mk a.2.2 a.1.page (Body.mk a.2.1 a.1.slots)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {e : Cal.Env}

def dadded (r : Request e) : Hy (Cx (Jar e)) :=
  du r - Cx.map (pull e) (Cx.map Band.u (response r))

def dfault (r : Request e) : Hy (Cx (Jar e)) :=
  ds r - Cx.map (pull e) (Cx.map Band.source (response r))

def dfield (r : Request e) : Hy (Cx Field) :=
  Paint.tint (fleet e) r.twist (dadded r)

def dsource (r : Request e) : Hy (Cx Field) :=
  Paint.tint (fleet e) r.twist (dfault r)

/-- Overwritten linear response. -/
def delta (r : Request e) : Hy (Cx (Band e.θ)) :=
  Cx.map edit ((response r).prod
    ((Cx.map Band.u (response r) + dfield r).prod
      (Cx.map Band.source (response r) + dsource r)))

section
variable [UIdx]

lemma world_u (p : Cue e) :
    (world e p).u = (path e p).u + field e p := rfl

lemma world_source (p : Cue e) :
    (world e p).source = (path e p).source + source e p := rfl

lemma world_slots (p : Cue e) :
    (world e p).slots = (path e p).slots := rfl

lemma world_page (p : Cue e) :
    (world e p).page = (path e p).page := rfl

lemma delta_u (r : Request e) (w : ℂ) :
    (delta r w).u = (response r w).u + dfield r w := rfl

lemma delta_source (r : Request e) (w : ℂ) :
    (delta r w).source = (response r w).source + dsource r w := rfl

lemma delta_slots (r : Request e) (w : ℂ) :
    (delta r w).slots = (response r w).slots := rfl

lemma delta_page (r : Request e) (w : ℂ) :
    (delta r w).page = (response r w).page := rfl

end

namespace Workplace

variable [Plan] [Album.Base] [Cusp.Engine] (g : Workplace e)
include g
variable {p : Hy (Cue e)}

/-! ### The nonlinear path -/

private lemma rinse (hp : Disk p) :
    Ev (Paint.Wash (fleet e) (added e p)) :=
  (g.wet hp).align.mono fun h i _ hx hs => sub_eq_zero.mpr (h i ⟨hx,hs⟩)

private lemma rinse_s (hp : Disk p) :
    Ev (Paint.Wash (fleet e) (fault e p)) :=
  (g.edge_source hp).mono fun h i _ hx hs => sub_eq_zero.mpr (h i ⟨hx,hs⟩)

lemma coherent (hp : Disk p) : Coherent p (world e p) where
  time := (g.table.cradle.time _ hp).mono fun h =>
    ⟨h.source.add (g.frame.plain_time _), h.u.add (g.frame.plain_time _), h.slots⟩
  u_patch := by
    refine .of_forall fun i x hx => ?_
    change (path e p).u.uncurry x + (Paint.plain _ (added e p)).uncurry x = _
    rw [g.frame.plain_central _ hx]
    exact add_sub_cancel ..  -- x + (y - x)
  s_patch := by
    refine .of_forall fun i x hx => ?_
    change (path e p).source.uncurry x + (Paint.plain _ (fault e p)).uncurry x = _
    rw [g.frame.plain_central _ hx]
    exact add_sub_cancel ..
  u_safe := by
    filter_upwards [g.rinse hp] with _ h x hx
    exact (congrArg ((path e p).u.uncurry x + ·) (g.frame.plain_safe h hx)).trans (add_zero _)
  s_safe := by
    filter_upwards [g.rinse_s hp] with _ h x hx
    exact (congrArg ((path e p).source.uncurry x + ·) (g.frame.plain_safe h hx)).trans (add_zero _)

private lemma coat (hp : Disk p) (x : Hy (V 4)) :
    Coat pulse.poly.Bound (order e.θ + 20)
      (fun (q,y) => (field e q).uncurry y) (p,x) :=
  g.frame.plain_joint (hp.nearby (fun _ h => g.rinse h))
    (fun i z hz => ((g.wet hp).field i z hz).sub (.big ((g.site hp).spot i z hz))) x

private lemma outer_s (hp : Disk p) (x : Hy (V 4)) :
    Coat pulse.poly.Little (order e.θ + 20)
      (fun (q,y) => (path e q).source.uncurry y) (p,x) :=
  ⟨((g.table.cradle.high _ hp).source x).cd, (g.table.cradle.high _ hp).negligible x⟩

private lemma coat_s (hp : Disk p) (x : Hy (V 4)) :
    Coat pulse.poly.Little (order e.θ + 20)
      (fun (q,y) => (world e q).source.uncurry y) (p,x) :=
  (g.outer_s hp x).add
    (g.frame.plain_joint (hp.nearby (fun _ h => g.rinse_s h))
      (fun i z hz => ((g.wet hp).source i z hz).sub (g.outer_s hp z)) x)

private lemma tip_eq {v w : Hy Field} (hp : Disk p)
    (safe : Ev (EqOn v.uncurry w.uncurry (safe (fleet e)))) :
    Ev (∀ t : ℝ, ∀ k ≤ Cusp.buffer e.θ,
      iteratedFDeriv ℝ k v.uncurry (((path e p).take (seat e)).tip.tip t) =
      iteratedFDeriv ℝ k w.uncurry (((path e p).take (seat e)).tip.tip t)) := by
  filter_upwards [(g.site hp).tip,safe] with _ tip safe t k _
  have h := Paint.safe_of_visible _ (tip t).1 (tip t).2
  exact (EventuallyEq.iteratedFDeriv ℝ
    (safe.eventuallyEq_of_mem (g.frame.safe_open.mem_nhds h)) k).eq_of_nhds

lemma patch (hp : Disk p) :
    Band.Patch ((path e p).take (seat e)) (order e.θ) (path e p) (world e p) where
  page := .of_forall rfl
  slots := .of_forall rfl
  tip := g.tip_eq hp (g.coherent hp).u_safe
  diff := by
    simp only [world_u, add_sub_cancel_left]
    exact Coat.iso_univ fun x => ((g.coat hp x).slice.lower (Nat.le_add_right ..))
  source := Coat.iso_univ fun x => ((g.coat_s hp x).slice.lower (Nat.le_add_right ..))
  per := (g.chair hp).per.mono fun h => per_add h (g.frame.plain_per _)
  per_source := (g.chair hp).per_source.mono fun h => per_add h (g.frame.plain_per _)

lemma copy : Ev (Band.Copy (world e 0) (Album.Base.zero e).band (Outer.zone e 0)) := by
  filter_upwards [g.table.copy,g.s_zero,g.origin (g.coherent (disk_zero _))]
    with _ old zero copy
  refine ⟨?_,old.page,old.slots,copy⟩
  have f (i) {x} (hx : x ∈ Outer.patch e i) : fault e 0 i x = 0 :=
    sub_eq_zero.mpr ((zero i hx).trans
      (congrArg (fun f : Field => f.uncurry x) old.source.symm))
  rw [world_source, old.source, zero_add]
  funext t x
  change Paint.paint (fleet e) (fun _ => fault e 0) (tx t x) = 0
  unfold Paint.paint
  split
  · rename_i h
    exact f _ h.choose_spec
  · rfl

section

variable [Band.StintAPI]

lemma cusp (hp : Disk p) :
    Ev (((world e p).take (seat e)).cusp = ((path e p).take (seat e)).cusp) :=
  Band.chair_cusp (g.chair hp) g.model.valid g.model.pos (sound_le _) le_rfl (g.patch hp)

private lemma high (hp : Disk p) : High (seat e) (world e) p := by
  let h := g.table.cradle.high _ hp
  exact {
    u x := (h.u x).add ((g.coat hp x).jet.of_le (.of_forall (by unfold order; omega)))
    slots := h.slots
    page := h.page
    page_smooth := h.page_smooth
    source x := (g.coat_s hp x).jet
    negligible x := (g.coat_s hp x).bound
    rem x := by
      refine ((h.rem x).add (g.coat hp x).jet).congr ?_
      have near : Ev (∀ᶠ q in 𝓝 p,
          ((world e q).take (seat e)).cusp = ((path e q).take (seat e)).cusp) :=
        hp.nearby fun _ h => g.cusp h
      filter_upwards [near] with _ near
      filter_upwards [(continuous_fst.tendsto (p,x)).eventually near] with ⟨q,y⟩ h
      change (world e q).u.uncurry y - ((world e q).take (seat e)).cusp.uncurry y =
        (path e q).u.uncurry y - ((path e q).take (seat e)).cusp.uncurry y + _
      rw [world_u, h, sub_add_eq_add_sub]
      rfl }

lemma cradle [Band.ChangeAPI] : Cradle (seat e) (Album.Base.venue e + 4)
    (world e) 6 (Outer.zone e) where
  chair _ hp := Band.chair_change (g.chair hp) g.model.valid g.model.pos
    (sound_le _) le_rfl (g.patch hp) (g.equation hp (g.coherent hp))
  time _ hp := (g.coherent hp).time
  high _ hp := g.high hp
  persists _ hp := g.persists hp
  good _ hp := g.good hp (g.coherent hp)
  locus _ hp := (g.table.cradle.locus _ hp).mono fun h _ hx => (h hx).1

end

/-! ### The linear responses -/

variable {r : Request e} {w : Hy ℂ}

private lemma rinse_var (hr : Due r) :
    Ev (∀ w, Paint.Wash (fleet e) (dadded r w)) :=
  (g.tint hr).align.mono fun h w i _ hx hs => sub_eq_zero.mpr (h w i ⟨hx,hs⟩)

private lemma rinse_var_s (hr : Due r) :
    Ev (∀ w, Paint.Wash (fleet e) (dfault r w)) :=
  (g.edge_variation hr).mono fun h w i _ hx hs => sub_eq_zero.mpr (h w i ⟨hx,hs⟩)

lemma twists (hr : Due r) : Twists r (delta r) where
  twist := by
    filter_upwards [(g.table.answer _ hr).twist,twist_ne hr] with _ h hz
    constructor
    · intro w t
      simp only [delta_source, Pi.add_apply]
      exact congrArg₂ (· + ·) (h.source w t) (g.frame.tint_time _ hz w t)
    · intro w t
      simp only [delta_u, Pi.add_apply]
      exact congrArg₂ (· + ·) (h.u w t) (g.frame.tint_time _ hz w t)
    · exact h.slots
  u_patch := by
    refine .of_forall fun w i x hx => ?_
    rw [delta_u]
    change (response r w).u.uncurry x + (Paint.tint _ _ (dadded r) w).uncurry x = _
    rw [g.frame.tint_central _ _ hx]
    exact add_sub_cancel ..
  s_patch := by
    refine .of_forall fun w i x hx => ?_
    rw [delta_source]
    change (response r w).source.uncurry x + (Paint.tint _ _ (dfault r) w).uncurry x = _
    rw [g.frame.tint_central _ _ hx]
    exact add_sub_cancel ..
  u_safe := by
    filter_upwards [g.rinse_var hr] with _ h w x hx
    rw [delta_u]
    exact (congrArg ((response r w).u.uncurry x + ·)
      (g.frame.tint_safe h w hx)).trans (add_zero _)
  s_safe := by
    filter_upwards [g.rinse_var_s hr] with _ h w x hx
    rw [delta_source]
    exact (congrArg ((response r w).source.uncurry x + ·)
      (g.frame.tint_safe h w hx)).trans (add_zero _)

private lemma local_coat (hr : Due r) (w : Hy ℂ) (hw : ‖w‖ ≲ 1)
    (i) (x : Hy (V 4)) (hx : Ev (x ∈ Outer.patch e i)) :
    Coat pulse.poly.Bound (order e.θ) (dadded r w i) x :=
  ((g.tint hr).field w hw i x hx).sub
    ((Coat.big (g.table.spot r hr w hw i x hx)).lower (Nat.le_add_right ..))

lemma coat_var (hr : Due r) (hw : ‖w‖ ≲ 1) {x : Hy (V 4)}
    (hx : Ev (‖r.twist‖ = 1) ∨ ∃ M : ℝ, Ev (|x 0| ≤ M)) :
    Coat pulse.poly.Bound (order e.θ) (dfield r w).uncurry x :=
  g.frame.tint_coat (g.rinse_var hr) (g.local_coat hr) hw
    (hx.imp_right fun h => ⟨twist_pow hr,h⟩)

private lemma coat_var_s (hr : Due r) (hw : ‖w‖ ≲ 1) {x : Hy (V 4)}
    (hx : Ev (‖r.twist‖ = 1) ∨ ∃ M : ℝ, Ev (|x 0| ≤ M)) :
    Coat pulse.poly.Little (order e.θ) (dsource r w).uncurry x := by
  refine g.frame.tint_coat (g.rinse_var_s hr) ?_ hw
    (hx.imp_right fun h => ⟨twist_pow hr,h⟩)
  intro v hv i y hy
  obtain ⟨c,l⟩ := g.table.source _ hr v hv i y hy
  exact ((g.tint hr).source v hv i y hy).sub ⟨c,l⟩

private lemma regular_var (hr : Due r) :
    Ev ((dfield r w).Class (e.θ.sound - 1) univ) := by
  refine (g.frame.tint_regular (z := r.twist) (w := w)
    (g.rinse_var hr) (g.local_coat hr)).mono fun h => ?_
  intro t ht x
  exact (h t ht x).of_le (by exact_mod_cast (Nat.sub_le _ _).trans (sound_le _))

private lemma patch_var (hr : Due r) (hw : ‖w‖ ≲ 1) (hn : r.kind ≠ .pin) :
    Band.Patch ((path e r.point).take (seat e)) (order e.θ)
      (response r w) (delta r w) := by
  let h := (g.table.answer _ hr).follow w hw hn
  have hz := hr.good.unit hn
  exact {
    page := .of_forall (delta_page ..)
    slots := .of_forall (delta_slots ..)
    tip := g.tip_eq hr.disk ((g.twists hr).u_safe.mono fun h => h w)
    diff := by
      simp only [delta_u, add_sub_cancel_left]
      exact Coat.iso_univ fun _ => g.coat_var hr hw (.inl hz)
    source := by
      simp only [delta_source]
      exact EvValid.add (Ev.of_forall Ground.Iso_valid) h.source
        (Coat.iso_univ fun _ => g.coat_var_s hr hw (.inl hz))
    per := by
      simp only [delta_u]
      exact h.per.mono fun h => per_add h (g.frame.tint_per _ _)
    per_source := by
      simp only [delta_source]
      exact h.per_source.mono fun h => per_add h (g.frame.tint_per _ _) }

private lemma patch_stint (hr : Due r) (hw : ‖w‖ ≲ 1) (hp : r.kind = .pin) :
    Band.PatchStint ((path e r.point).take (seat e)) (order e.θ)
      (response r w) (delta r w) := by
  let h := (g.table.answer _ hr).stint w hw hp
  exact {
    page := .of_forall (delta_page ..)
    slots := .of_forall (delta_slots ..)
    tip := g.tip_eq hr.disk ((g.twists hr).u_safe.mono fun h => h w)
    diff M := by
      simp only [delta_u, add_sub_cancel_left]
      exact Coat.iso_stint (fun _ h => g.coat_var hr hw (.inr h)) M
    source M := by
      simp only [delta_source]
      exact EvValid.add (Ev.of_forall Ground.Iso_valid) (h.source M)
        (Coat.iso_stint (fun _ h => g.coat_var_s hr hw (.inr h)) M)
    per := by
      simp only [delta_u]
      exact h.per.mono fun h => per_add h (g.frame.tint_per _ _)
    per_source := by
      simp only [delta_source]
      exact h.per_source.mono fun h => per_add h (g.frame.tint_per _ _)
    reg := by
      simp only [delta_u]
      filter_upwards [h.reg,g.regular_var (w := w) hr] with _ h k
      exact h.add k }

lemma answer [Band.ChangeAPI] [Band.StintAPI] (hr : Due r) :
    Answer ((world e r.point).take (seat e)) (Album.Base.venue e + 4)
      (Outer.zone e r.point) r.kind r.twist (Outer.paid r) r.act (delta r) := by
  let a := g.table.answer _ hr
  let wp := g.patch hr.disk
  let c := g.chair hr.disk
  have page (w : Hy ℂ) : Ev (Band.whirl r.twist (delta r) w =
      Band.whirl r.twist (response r) w) := by
    apply Ev.of_forall
    intro
    funext k
    simp only [Band.whirl, Band.tape_apply, delta_page]
  exact {
    twist := (g.twists hr).twist
    page h := by simpa only [delta_page] using a.page h
    follow w hw h :=
      Band.follow_change c (a.follow w hw h) g.model.valid g.model.pos
        (sound_le _) le_rfl wp (g.patch_var hr hw h) (page w) (.of_forall fun hx => False.elim hx)
    stint w hw h :=
      Band.stint_change c (a.stint w hw h) g.model.valid g.model.pos
        (sound_le _) le_rfl wp (g.patch_stint hr hw h) (page w) (.of_forall fun hx => False.elim hx)
    eqn _ hw := g.response_eq hr hw (g.coherent hr.disk) (g.twists hr) }

end Workplace

/-! ### Completing the path -/

variable [Plan] [Album.Base] [Cusp.Engine]

abbrev Speed (e : Cal.Env) := Hy (Cue e → Cue e → Band e.θ)

def play (v : Speed e) : Arc e (Band e.θ) where
  fn := world e
  vel := v
  nil p z i := delta (.nil p z i)

def Ready (v : Speed e) : Prop :=
  Recorded (seat e) (play v) 6 ∧
  Round (seat e) (Album.Base.venue e + 4) (play v) 6 (order e.θ)
    (fun p => Outer.zone e p)

@[instance_reducible]
def makeData : Data where
  band e := play (@Classical.epsilon (Speed e) _ Ready)
  view := Outer.view

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Aperture.Inlay.makeData

attribute [local instance] makeData

variable {p : Hy (Cue e)} {z : Hy ℂ}

omit [Layout] [Plan] [Cusp.Engine] [Outer] [Color] in
lemma due_nil (hp : Disk p) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Due (.nil p z i) := ⟨.of_nil (limited hp) hz i, (by intro h; cases h), hp⟩

namespace Workplace

variable (g : Workplace e)
include g

section
open scoped SmoothBranching.Ultra.Grow
variable [Band.ChangeAPI] [Band.StintAPI]

private lemma voices (v : Speed e) :
    Voices (seat e) (Album.Base.venue e + 4) (play v) 6 (Outer.zone e) where
  nil _ hp _ hz i w hw := (g.answer (due_nil hp hz i)).homogeneous w hw (by intro h; cases h)
  twist _ hp _ hz i := (g.answer (due_nil hp hz i)).twist

variable [VelocityAPI]

private lemma done :
    Recorded (seat e) (band e) 6 ∧
    Round (seat e) (Album.Base.venue e + 4) (band e) 6 (order e.θ) (fun p => zone e p) :=
  Classical.epsilon_spec (p := Ready)
    (velocity (a := play (e := e) 0) g.model g.service.off g.size g.cradle (g.voices 0))

private lemma away :
    Fill.NearAway (show0 e).ref
      ((band e).map (Fill.flatten.comp Band.u)) 6 (order e.θ) := by
  intro p hp x hx hd
  obtain ⟨h,k⟩ := g.table.away p hp x hx hd
  let f : Hy (Cue e → MeanFn) := fun q => ((band e).fn q).u.uncurry
  have c : Coat pulse.poly.Bound (order e.θ + 1) (Function.uncurry f) (p,x) :=
    (Coat.big h).add ((g.coat hp x).lower (by omega))
  refine ⟨(c.slice.lower (Nat.le_succ _)).jet, ?_⟩
  intro s hs
  cases s with
  | tangent v =>
      change ‖v‖ ≲ 1 at hs
      have a := Fill.jet_dv (v := v) (B := 1) c.jet (by ugrow [hs])
      rw [mul_one] at a
      refine a.congr ?_
      filter_upwards [g.done.left,hp] with _ act hp
      exact .of_forall ((act p hp v).u)
  | nil z i part =>
      have t := k z hs i (probe part) (.const _)
      have r := t.add (g.coat_var (w := probe part) (due_nil hp hs i) (.const _) (.inl hs)).jet
      cases part <;> exact r

lemma complete : Good e where
  round := g.done.right
  recorded := g.done.left
  copy := g.copy
  cradle := g.cradle
  away := g.away
  control {p z q m} hp hz ht := ⟨_,g.answer (r := .target .control p z q m false 0)
    ⟨.control (limited hp) hz ht,(by intro h; cases h),hp⟩⟩
  pin {p z q m} hp hz ht := ⟨_,g.answer (r := .target .pin p z q m false 0)
    ⟨.of_pin (limited hp) hz ht,(by intro h; cases h),hp⟩⟩

end

omit [Keys] [Plan] [Album.Base] [Cusp.Engine] [Outer] [Color] g in
private lemma safe_visible : Outer.visible e ⊆ safe (fleet e) :=
  fun _ hx => Paint.safe_of_visible _ hx.1 hx.2

lemma agree {r : Request e}
    (hr : Due r) (w : Hy ℂ) : Ev (Outer.Agree e (delta r w) (response r w)) := by
  let h := g.twists hr
  filter_upwards [h.u_safe,h.s_safe] with _ u s
  exact ⟨rfl,rfl,(u w).mono safe_visible,(s w).mono safe_visible⟩

lemma tie [Band.StintAPI] (hp : Disk p) : Outer.Tie p where
  fn := by
    let h := g.coherent hp
    filter_upwards [h.u_safe,h.s_safe] with _ u s
    exact ⟨rfl,rfl,u.mono safe_visible,s.mono safe_visible⟩
  env := g.env_eq (g.coherent hp)
  cusp := g.cusp hp
  nil _ hz i w _ := g.agree (due_nil hp hz i) w
  denv z hz i w _ := (g.denv_eq (g.coherent hp) (g.twists (due_nil hp hz i))).mono fun h => h w
  close i x hx := by
    refine Bound.trans_strict (.of_ev_eq ?_) ((g.wet hp).close i x hx)
    filter_upwards [(g.coherent hp).u_patch,hx] with _ u hx
    rw [← u i hx]
    rfl

end Workplace

variable [Requested] [Layout.Basic] [Layout.Suit] [Optics.Threats] [Layout.World]
variable [TableAPI] [Tracks] [Album.Media] [Spot]
variable [Color.API] [Outer.API]

lemma ready (he : Requested.valid e) : Workplace e := by
  have frame : Paint.Frame (fleet e) :=
    ⟨(Layout.Basic.geometry he).toLocalOK,Layout.Basic.framed he,
      (show (0.134:ℝ) ≤ 1/4 by norm_num)⟩
  let h := Spot.on he
  exact {
    service := ⟨Spot.off he,h.shrink,h.studio.periodic⟩
    frame
    distant hx := Set.disjoint_left.mp (Layout.World.valid he).locus
      (subset_closure (Fleet.mem_collision (frame.patch_max _ hx)))
    core := core he
    model := h.toBasic
    base := congrArg (fun r => r.toTake.u) (Album.good he).base
    size := by linarith [(Album.good he).roomy, Layout.Basic.cost_pos he]
    table := Outer.good he
    inter := Color.API.sample he }

theorem makeLine : Color.Line where
  patchwise he p hp := by
    have g := ready he
    filter_upwards [(g.coherent hp).u_patch,g.patch_env (world _ p)] with _ u v
    exact fun i => ⟨u i,v i⟩

theorem makeLink [Band.ChangeAPI] [Band.StintAPI] : Outer.Link where
  view_eq _ := rfl
  tie he _ hp := (ready he).tie hp
  answer he _ hr := ⟨_, (ready he).answer hr, fun w _ => (ready he).agree hr w⟩

theorem makeAPI [Band.ChangeAPI] [Band.StintAPI] [VelocityAPI] : API where
  good he := (ready he).complete

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Aperture.Inlay.makeLine
  Stabilization.Branching.Stab.Laser.Aperture.Inlay.makeLink
  Stabilization.Branching.Stab.Laser.Aperture.Inlay.makeAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Inlay
