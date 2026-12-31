module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board.InsideSolo

/-!
# Linear mean and phase operators in exterior profiles; completing mean corrections

This file is the local computation of the engine differential on its
slow/phase inputs. Besides the obvious reduced Jacobi equation there
are two ingredients:

* the sensor-local wire derivative, and
* the eikonal phase correction for the change of moving chart.

Both corrections appear in both branches (a straight path calculation
on nonlinear profile data, and an exact test on tangent profiles).

After these calculations we apply them directly to inserting slow
solutions in raw corrections. Key steps:

* `Backing`, `Amplifier.voicing`, `Amplifier.walk`: we can
  rely on sufficient regularity of insertable variations, for interpreting
  both types of differential.
* `Amplifier.alto_hit`: engine differential on these slow and phase
  inputs.
* `Refrain`: drifted phase source, with estimates available via
  tangent calculation in either mode.
* `Cantabile`: requirement on slow solve. Under this requirement
  the above and a valid phase solve suffice to hit (`Revue.coda`).
* `Revue.free`, `Revue.pin`: also applying the phase solver. This
  leaves pure slow requirements. For pinning see `DuetPlan`: get
  a provisional slow contribution and have a strategy for completing
  the slow solution with anything broadcast.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances FastInstances.Normed
set_option genInjectivity false
set_option genSizeOf false

open GlobalK Engine Next EAlg WJ Ray
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

section

variable {θ : Turf}

/-- Physical slow variation and the slots it drives. -/
abbrev Vox (θ : Turf) := TenField × SlotsFn θ

def Vox.frame (v : Vox θ) : ℝ → Frame.Slot θ.a :=
  fun t => (v.2 t).frame

def vox (l : Lilt θ) : Vox θ := (l.g,l.slots)

variable (B : Board θ) (φ : Scalar)

/-- Linearized mean operator, including sampled wires. -/
def hum (g : TenField) : TenField :=
  dRess B.key.param (Sample.dactual B.τ.scene B.key.base g) B.key.base g

def slip (v : Vox θ) : Scalar :=
  fun x => fderiv ℝ φ x (B.move v.frame x)

def swell (v : Vox θ) (q : Scalar) : Scalar :=
  B.drift φ v.1 v.frame + B.key.D φ q

def chord (v : Vox θ) (q : Scalar) : View :=
  B.closeView (B.hum v.1,B.swell φ v q,0)

variable {B} {g h : TenField} {x : Sp}

lemma chart_j2_scale (r : ℝ) :
    j2 (r • g) x = r • j2 g x := by
  refine Prod.ext (Prod.ext rfl (funext fun _ => pd_const_smul r))
    (funext fun i => funext fun j => ?_)
  change pd i (pd j (r • g)) x = _
  rw [show pd j (r • g) = r • pd j g from funext (fun _ => pd_const_smul r)]
  exact pd_const_smul r

section
variable (B) {v w : Vox θ} {q p : Scalar}

lemma slip_add : B.slip φ (v+w) = B.slip φ v + B.slip φ w := by
  funext x
  change fderiv ℝ φ x (B.move (v.frame + w.frame) x) = _
  rw [B.linear_move.map_add,Pi.add_apply,map_add]
  rfl

lemma slip_scale (r : ℝ) : B.slip φ (r • v) = r • B.slip φ v := by
  funext x
  change fderiv ℝ φ x (B.move (r • v.frame) x) = _
  rw [B.linear_move.map_smul,Pi.smul_apply,map_smul]
  rfl

lemma D_add (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    B.key.D φ (p + q) x = B.key.D φ p x + B.key.D φ q x := by
  unfold Key.D
  rw [show grad (p+q) x = grad p x + grad q x from funext fun _ => pd_add hp hq,
    dotProduct_add,neg_add]

lemma D_scale (r : ℝ) : B.key.D φ (r • q) = r • B.key.D φ q := by
  funext x
  rw [Pi.smul_apply,Key.D,Key.D,
    show grad (r • q) x = r • grad q x from funext fun _ => pd_const_smul r,
    dotProduct_smul,smul_neg]

lemma D_sub (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    B.key.D φ (p - q) x = B.key.D φ p x - B.key.D φ q x := by
  rw [eq_sub_iff_add_eq,← B.D_add φ (hp.sub hq) hq,sub_add_cancel]

lemma h_add : B.key.h φ (g+h) = B.key.h φ g + B.key.h φ h := by
  funext x
  rw [Pi.add_apply, ← sub_eq_iff_eq_add]
  unfold Key.h
  rw [← symb_sub, ← map_sub, Pi.add_apply, add_sub_cancel_right]

lemma h_scale (r : ℝ) : B.key.h φ (r • g) = r • B.key.h φ g := by
  funext x
  rw [Key.h,Pi.smul_apply, map_smul,symb_smul]
  rfl

def tiltV (v : Vox θ) := B.key.h φ v.1 - B.key.D φ (B.slip φ v)

lemma tiltV_add (hv : DifferentiableAt ℝ (B.slip φ v) x)
    (hw : DifferentiableAt ℝ (B.slip φ w) x) :
    B.tiltV φ (v+w) x = B.tiltV φ v x + B.tiltV φ w x := by
  rw [tiltV,Pi.sub_apply,Prod.fst_add,B.slip_add,B.D_add φ hv hw,B.h_add,Pi.add_apply,
    add_sub_add_comm]
  rfl

lemma tiltV_scale (r : ℝ) : B.tiltV φ (r • v) = r • B.tiltV φ v := by
  rw [tiltV,Prod.smul_fst,B.h_scale,B.slip_scale,B.D_scale, ← smul_sub]
  rfl

lemma swell_scale (r : ℝ) : B.swell φ (r • v) (r • q) = r • B.swell φ v q := by
  change B.tiltV φ _ + _ = _
  rw [tiltV_scale,D_scale,← smul_add]
  rfl

end

abbrev Speaks (B : Board θ) (g : TenField) :=
  ∀ x ∈ B.E, ContDiffAt ℝ ∞ g x

structure VocalRange (B : Board θ) (v : Vox θ) : Prop where
  speaks : B.Speaks v.1
  frame : ContDiff ℝ ∞ v.frame

namespace Theatre

variable [Sample.API] (k : B.Theatre)
include k

lemma hum_scale (r : ℝ) : B.hum (r • g) = r • B.hum g := by
  funext x
  rw [hum,k.scale_panel,dRess,chart_j2_scale,Pi.smul_apply,
    ← Prod.smul_mk,map_smul]
  rfl

lemma chord_scale (v : Vox θ) (q : Scalar) (r : ℝ) :
    B.chord φ (r • v) (r • q) = r • B.chord φ v q := by
  change B.closeViewL (B.hum (r • _),B.swell _ _ _,_) = r • B.closeViewL _
  rw [k.hum_scale,B.swell_scale, ← map_smul]
  exact congrArg _ (Prod.ext rfl (Prod.ext rfl (smul_zero ..).symm))

lemma hum_congr (hg : B.Speaks g) (hh : Set.EqOn h g B.E) :
    Set.EqOn (B.hum h) (B.hum g) B.E := by
  intro x hx
  have e := k.speaker (fun _ _ => rfl) (k.heard hg) (k.heardEq hh)
  rw [hum,e,dRess,j2_congr (hh.eventuallyEq_of_mem (k.toAxle.isOpen_E.mem_nhds hx))]
  rfl

lemma plain_den (g : TenField) :
    denv B.τ.scene 0 (plainRep B.key.base) (plainRep g) =
    Sample.dactual B.τ.scene B.key.base g :=
  (Sample.API.exact k.sample).dquiet plain_quiet plain_quiet

lemma panel_sum (hg : B.Speaks g) (hh : B.Speaks h) :
    let f := Sample.dactual B.τ.scene B.key.base
    f (g+h) = f g + f h := by
  have d := Sample.API.exact k.sample
  have e := d.add k.plain (k.heard hg).reg (k.heard hh).reg
  have he : plainRep g + plainRep h = plainRep (g+h) :=
    Prod.ext rfl (Prod.ext (add_zero _) (add_zero _))
  rw [he,k.plain_den,k.plain_den,k.plain_den] at e
  exact e

lemma hum_add (hg : B.Speaks g) (hh : B.Speaks h)
    (gy : ContDiffAt ℝ ∞ g x) (hy : ContDiffAt ℝ ∞ h x) :
    B.hum (g+h) x = B.hum g x + B.hum h x := by
  rw [hum,k.panel_sum hg hh,dRess,Pi.add_apply,
    reads_j2.add (gy.of_le (by decide)) (hy.of_le (by decide)), ← Prod.mk_add_mk,map_add]
  rfl

end Theatre

/-! ## The common tangent formula -/

variable {φ}

abbrev verse (B : Board θ) (r : Scroll θ) :=
  r.ink 0 (env B.τ.scene 0 r.rep)

abbrev variationInk (B : Board θ) (r d : Scroll θ) :=
  r.dink d 0 (env B.τ.scene 0 r.rep) (denv B.τ.scene 0 r.rep d.rep) 0

/-- Tangent at rest. `v` is allowed to present the tangent
field by a representative (e.g., a global song). -/
structure Pant (B : Board θ) (φ : Scalar) (r d : Scroll θ)
    (v : Vox θ) (q : Scalar) : Prop where
  bed : B.Bedrock r.l
  phase : r.rep.φ = φ
  quiet : r.rep.amp = 0
  dphase : d.rep.φ = q - B.slip φ v
  mute : d.rep.amp = 0
  field : Set.EqOn d.rep.g v.1 B.E
  speaks : B.Speaks v.1
  tick {x : Sp} : x ∈ B.rays 10 → DifferentiableAt ℝ q x ∧
    DifferentiableAt ℝ (B.slip φ v) x

variable {r d : Scroll θ} {v : Vox θ} {q : Scalar}

lemma render_mean (B : Board θ) (g : TenField) (q : Scalar) :
    B.render (g ∘ Prod.fst,q) = B.closeView (g,q,0) := by
  unfold render
  dsimp only
  simp only [Function.comp_apply,circleMean_const, sub_self]

lemma render_verse [Reduced.ReducedAPI] (hq : r.rep.amp = 0) :
    B.render (B.verse r) = B.closeView
      ((fun x => (B.verse r).1 (x,0)), (B.verse r).2, 0) := by
  rw [← render_mean]
  refine congrArg _ (Prod.ext ?_ rfl)
  unfold verse Scroll.ink
  rw [quiet_del hq]
  rfl

lemma quiet_sample (B : Board θ) {r : Rep} (ha : r.amp = 0) :
    Sample.Quiet B.τ.scene r :=
  fun _ _ => by rw [ha]; exact .of_forall fun _ _ => rfl

namespace Pant

variable (k : B.Seating φ) (p : B.Pant φ r d v q)
include k p

lemma phase_note (hx : x ∈ B.rays 10) :
    (B.variationInk r d).2 x = B.swell φ v q x := by
  have e : Exterior.eik r.rep =ᶠ[𝓝 x] 0 := by
    filter_upwards [k.toAxle.rays_open.mem_nhds hx] using
      fun _ hz => k.rest_eik p.bed.field p.phase hz
  change Exterior.dEik r.rep d.rep (r.l.Y x) + fderiv ℝ (Exterior.eik r.rep) (r.l.Y x)
    (d.l.ξ x) = _
  have ex : r.rep.g x = _ := p.bed.field hx.1
  rw [p.bed.Y,id_eq,e.fderiv_eq,fderiv_zero,Pi.zero_apply,zero_apply,add_zero,
    Exterior.dEik,eikArgs,eikArgs,p.phase,p.dphase,ex,p.field hx.1,k.core.dEik_origin hx.1.1,
    B.D_sub φ (p.tick hx).1 (p.tick hx).2,sub_add_eq_add_sub,add_comm,add_sub_right_comm]
  rfl

variable [Sample.API]

lemma env_base : env B.τ.scene 0 r.rep = B.key.param :=
  ((Sample.API.exact k.sample).quiet (B.quiet_sample p.quiet)).trans
    (k.toTheatre.panel p.bed.field)

lemma env_base_d :
    denv B.τ.scene 0 r.rep d.rep = Sample.dactual B.τ.scene B.key.base v.1 :=
  ((Sample.API.exact k.sample).dquiet (B.quiet_sample p.quiet) (B.quiet_sample p.mute)).trans
    (k.toTheatre.speaker p.bed.field (k.toTheatre.heard p.speaks)
      (k.toTheatre.heardEq p.field))

variable [Reduced.ReducedAPI]

lemma mean_note {y : Pad} (hx : y.1 ∈ B.E) :
    (B.variationInk r d).1 y = B.hum v.1 y.1 := by
  unfold variationInk Scroll.dink Lilt.followA along
  rw [p.env_base k, p.env_base_d k]
  have e : del 0 B.key.param r.rep =ᶠ[𝓝 y] 0 := by
    rw [quiet_del p.quiet]
    exact (continuousAt_fst.eventually (k.toAxle.isOpen_E.mem_nhds hx)).mono
      fun _ hz => k.rest_ress p.bed.field hz
  have he : Set.EqOn r.rep.g B.key.base B.E := p.bed.field
  have ya : r.l.YA y = y := by rw [Lilt.YA,p.bed.Y]; rfl
  have nh := k.toAxle.isOpen_E.mem_nhds hx
  dsimp only [Pi.sub_apply,Function.comp_apply,Pi.zero_apply]
  rw [ya,sub_zero,e.fderiv_eq,fderiv_zero,Pi.zero_apply,zero_apply,add_zero,
    quiet_dDel p.quiet p.mute,dRess,j2_congr (he.eventuallyEq_of_mem nh),
    j2_congr (p.field.eventuallyEq_of_mem nh)]
  · rfl
  · rw [he hx]
    exact k.core.base_good hx.1

lemma render_eq : B.render (B.variationInk r d) = B.chord φ v q := by
  rw [chord, ← render_mean]
  exact render_congr (fun _ => p.phase_note k) (fun _ => p.mean_note k)

end Pant

/-- Path regularity and dotting data in a quiet passage. -/
structure Passage (B : Board θ) (φ : Scalar) (s : ℝ → Scroll θ)
    (d : Scroll θ) (v : Vox θ) (q : Scalar) : Prop
    extends B.Pant φ (s 0) d v q where
  mute_path (y) : (s y).rep.amp = 0
  field_var (x : Sp) : x ∈ B.E → Varies x (fun y => (s y).rep.g) d.rep.g
  phase_var (x : Sp) : x ∈ B.E → Varies x (fun y => (s y).rep.φ) d.rep.φ
  walk (x : Sp) : HasDerivAt (fun y => (s y).l.Y x) (d.l.ξ x) 0
  m_cd (x : Sp) : ContDiffAt ℝ ∞ (fun w => env B.τ.scene 0 (s w.1).rep w.2) (0,x)

lemma varies_dot {R X : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f : ℝ → X → R} {g : X → R} (h : Varies x f g) : Sample.Dot x f g :=
  ⟨h.cd.of_le (by decide), h.line⟩

namespace Passage

variable {s : ℝ → Scroll θ} (k : B.Seating φ) (p : B.Passage φ s d v q)
include p

lemma amp (y : Pad) : Varies y (fun z => (s z).rep.amp) d.rep.amp := by
  rw [funext p.mute_path, p.mute]
  exact .still contDiffAt_const

include k

lemma good (hx : x ∈ B.E) : Reduced.Good ((s 0).rep.g x) := by
  rw [show (s 0).rep.g x = _ from p.bed.field hx]
  exact k.core.base_good hx.1

lemma proper : Sample.Proper B.τ.scene 0 (s 0).rep where
  g x hx := ((p.field_var x (k.toAxle.sensor_flat hx).1).center).of_le (by decide)
  φ x hx := ((p.phase_var x (k.toAxle.sensor_flat hx).1).center).of_le (by decide)
  amp _ _ _ := (p.amp _).center.of_le (by decide)
  good x hx _ := by rw [zero_smul,add_zero]; exact p.good k (k.toAxle.sensor_flat hx).1

lemma dots : Sample.Dots B.τ.scene (fun z => (s z).rep) d.rep where
  g x hx := varies_dot (p.field_var x (k.toAxle.sensor_flat hx).1)
  φ x hx := varies_dot (p.phase_var x (k.toAxle.sensor_flat hx).1)
  amp _ _ _ := varies_dot (p.amp _)

variable [Sample.API]

lemma performs {y : Pad} (hx : y.1 ∈ B.E) :
    Performs y (fun z => env B.τ.scene 0 (s z).rep)
      (denv B.τ.scene 0 (s 0).rep d.rep) (fun z => (s z).rep) d.rep where
  settings := ⟨p.m_cd _, .of_forall ((Sample.API.exact k.sample).dots
    (p.proper k) (p.dots k))⟩
  field := p.field_var _ hx
  phase := p.phase_var _ hx
  amp := p.amp _

lemma phase_verse (hx : x ∈ B.E) :
    HasDerivAt (fun z => (B.verse (s z)).2 x) ((B.variationInk (s 0) d).2 x) 0 := by
  have e : (s 0).l.Y x ∈ B.E := by rw [p.bed.Y]; exact hx
  exact ((p.performs k (y := ((s 0).l.Y x,0)) e).eik (p.good k e)).walk (p.walk _)

lemma mean_verse {y : Pad} (hx : y.1 ∈ B.E) :
    HasDerivAt (fun z => (B.verse (s z)).1 y) ((B.variationInk (s 0) d).1 y) 0 := by
  let f := fun z => (s z).l.YA y
  have e : (f 0).1 ∈ B.E := by change (s 0).l.Y y.1 ∈ B.E; rw [p.bed.Y]; exact hx
  have g := p.good k e
  have v := (p.performs k e).del 0 g (by simpa using g)
  have z : (0 : TenField) ∘ Prod.fst = (0 : Carrier) := rfl
  unfold verse Scroll.ink variationInk Scroll.dink
  rw [z,sub_zero]
  exact v.walk (show HasDerivAt f (d.l.ξA y) 0 from
    (p.walk _).prodMk (hasDerivAt_const _ _))

end Passage

lemma deriv_trim {X R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] {D : Set X}
    {f : ℝ → X → R} {g : X → R} (h : ∀ y ∈ D, HasDerivAt (fun z => f z y) (g y) 0) :
    (fun x => deriv (fun z => D.indicator (f z) x) 0) = D.indicator g := by
  funext x
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx]
    exact (h x hx).deriv
  · simp only [Set.indicator_of_notMem hx, deriv_const']

lemma Passage.direct [Sample.API] [Reduced.ReducedAPI] (k : B.Seating φ)
    {s : ℝ → Scroll θ} (p : B.Passage φ s d v q) (i : Bool) :
    Rig.diff (fun z _ => B.render (B.verse (s z))) i = B.chord φ v q := by
  simp only [render_verse (p.mute_path _)]
  unfold Rig.diff
  refine Prod.ext (deriv_trim (fun x hx => ?_)) (Prod.ext
    (deriv_trim (fun x hx => ?_)) (deriv_trim (fun y _ => hasDerivAt_const ..)))
  · dsimp only
    rw [← p.toPant.mean_note k (y := (x,0)) hx]
    exact p.mean_verse k hx
  · dsimp only
    rw [← p.toPant.phase_note k hx]
    exact p.phase_verse k hx.1

/-! ## Regularity of a played slow input -/

variable {o : Organ θ} {z : ℂ} {s : Duo (Slow θ)} {w : Duo (Vox θ)}
  {p : Duo (PhRaw B.count)}

def major (B : Board θ) (s : Duo (Slow θ)) (p : Duo (PhRaw B.count)) : Duo B.Ink :=
  fun i => Ink.mk (s i) (p i,0)

def Voiced (B : Board θ) (o : Organ θ) (z : ℂ)
    (s : Duo (Slow θ)) (w : Duo (Vox θ)) : Prop :=
  ∀ i, B.Reads (w i) (o.drun z 0 s i)

lemma Reads.add {v w : Vox θ} {l l' : Lilt θ} (h : B.Reads v l) (k : B.Reads w l') :
    B.Reads (v+w) (l+l') :=
  ⟨fun _ hx => congrArg₂ (· + ·) (h.field hx) (k.field hx), congrArg₂ (· + ·) h.slots k.slots⟩

lemma Reads.smul {l : Lilt θ} (h : B.Reads v l) (b : ℝ) : B.Reads (b • v) (b • l) :=
  ⟨fun _ hx => congrArg (b • ·) (h.field hx), congrArg (b • ·) h.slots⟩

lemma Voiced.add {s' w'} (h : B.Voiced o z s w) (k : B.Voiced o z s' w') :
    B.Voiced o z (s+s') (w+w') := by
  intro i
  rw [map_add]
  exact (h i).add (k i)

lemma Voiced.smul (h : B.Voiced o z s w) (b : ℝ) : B.Voiced o z (b • s) (b • w) := by
  intro i
  rw [map_smul]
  exact (h i).smul _

lemma VocalRange.smul (h : B.VocalRange v) (b : ℝ) : B.VocalRange (b • v) :=
  ⟨fun x hx => (h.speaks x hx).const_smul b,h.frame.const_smul b⟩

def ClearAir (B : Board θ) (q : Scalar) := ∀ x ∈ B.E, ContDiffAt ℝ ∞ q x

lemma ClearAir.slip (h : B.ClearAir φ) (k : B.Axle) (r : B.VocalRange v) :
    B.ClearAir (B.slip φ v) :=
  fun x hx => ((h x hx).fderiv_right (by simp)).clm_apply ((k.move_cd r.frame).contDiffAt)

/-- The regularity needed for the differential calculation on an input. -/
structure Voicing (B : Board θ) (o : Organ θ) (φ : Scalar) (z : ℂ)
    (s : Duo (Slow θ)) (w : Duo (Vox θ)) (p : Duo (PhRaw B.count)) : Prop where
  bed : B.Bedrock (o.run 0)
  voiced : B.Voiced o z s w
  clear : B.ClearAir φ
  range (i) : B.VocalRange (w i)
  move (i) : (o.drun z 0 s i).ξ = B.move (w i).frame
  input (i) : B.ClearAir (p i).1

lemma Voicing.smul (h : B.Voicing o φ z s w p) (b : ℝ) :
    B.Voicing o φ z (b • s) (b • w) (b • p) := by
  refine ⟨h.bed,h.voiced.smul _,h.clear,fun i => (h.range i).smul _,fun i => ?_,
    fun i x hx => (h.input i x hx).const_smul b⟩
  rw [map_smul]
  change b • (o.drun z 0 s i).ξ = B.move (b • (w i).frame)
  rw [B.linear_move.map_smul,h.move]

def guest (B : Board θ) (o : Organ θ) (φ : Scalar) (z : ℂ)
    (s : Duo (Slow θ)) (p : Duo (PhRaw B.count)) (i : Bool) : Scroll θ :=
  B.dscroll o φ z 0 (B.major s p) i

lemma guest_phase (h : B.Bedrock (o.run 0)) {i}
    (e : (o.drun z 0 s i).ξ = B.move v.frame) :
    (B.guest o φ z s p i).rep.φ = (p i).1 - B.slip φ v := by
  funext x
  change (p i).1 ((o.run 0).Z x) - fderiv ℝ (B.scroll o φ 0).rep.φ x
    ((o.drun z 0 s i).ξ ((o.run 0).Z x)) = _
  rw [zero_scroll_phase h,e,h.Z]
  rfl

lemma Voicing.pant (h : B.Voicing o φ z s w p) (k : B.Axle) (i) :
    B.Pant φ (B.scroll o φ 0) (B.guest o φ z s p i) (w i) (p i).1 :=
  ⟨h.bed,zero_scroll_phase h.bed,zero_scroll_amp, guest_phase h.bed (h.move i),
    dReveal_mute (f := 0) (df := (p i,0)) rfl rfl, (h.voiced i).field, (h.range i).speaks,
    fun hx => ⟨(h.input i _ hx.1).differentiableAt (by decide),
      (h.clear.slip k (h.range i) _ hx.1).differentiableAt (by decide)⟩⟩

lemma voiced_record (k : B.Axle) (h : B.Bedrock (o.run 0))
    (hv : B.Voiced o z s w)
    (hl : (B.record o φ z 0 0 0 0 (B.major s p)).Legal B z) :
    B.Voicing o φ z s w p := by
  have sc : B.ScrollProper (B.scroll o φ 0) := hl.scroll
  have pair : B.ScrollPair (o.run 0) z (B.guest o φ z s p) := hl.pair
  have n {x} (hx : x ∈ B.E) : x ∈ B.now (o.run 0) := ⟨x,hx,by rw [h.Y];rfl⟩
  have c : B.ClearAir φ := by
    rw [← zero_scroll_phase (φ := φ) h]
    exact fun x hx => sc.flash.φ x (n hx)
  have fr (i) : (o.drun z 0 s i).frame = (w i).frame :=
    congrArg (fun e : SlotsFn θ => fun t => (e t).frame) (hv i).slots
  have r (i) : B.VocalRange (w i) := by
    constructor
    · intro x hx
      have d : ContDiffAt ℝ ∞ (o.drun z 0 s i).g x := (pair.lilt.lit i).g x (n hx)
      exact d.congr_of_eventuallyEq ((hv i).field.eventuallyEq_of_mem
        (k.isOpen_E.mem_nhds hx)).symm
    · rw [← fr]
      exact (pair.lilt.fit i).frame_cd
  have m (i) : (o.drun z 0 s i).ξ = B.move (w i).frame := by
    rw [← fr]
    exact (pair.lilt.fit i).coord
  refine ⟨h,hv,c,r,m,fun i x hx => ?_⟩
  rw [← sub_add_cancel (p i).1 (B.slip φ (w i)), ← guest_phase h (m i)]
  exact ((pair.flash i).φ x (n hx)).add (c.slip k (r i) x hx)

lemma major_smul (B : Board θ) (s p) (b : ℝ) :
    B.major (b • s) (b • p) = b • B.major s p :=
  funext fun _ => Prod.ext rfl (Prod.ext rfl (smul_zero ..).symm)

def link (B : Board θ) (o : Organ θ) (φ : Scalar) (τ : Bool) (z : ℂ)
    (D : Duo B.Ink) :=
  B.views τ (B.recordTest o φ τ z 0 D)

lemma Voicing.tangent [Sample.API] [Reduced.ReducedAPI]
    (h : B.Voicing o φ z s w p) (k : B.Seating φ) (i) :
    B.link o φ true z (B.major s p) i = B.chord φ (w i) (p i).1 := by
  refine Eq.trans ?_ ((h.pant k.toAxle i).render_eq k)
  simp only [link,views,Folio.front,recordTest,record,Board.bed,part,↓reduceIte,mark,
    Pi.zero_apply,add_zero,guest,variationInk]

def leadTest (B : Board θ) (o : Organ θ) (φ : Scalar) (τ : Bool) (z : ℂ)
    (D : Duo B.Ink) := Rig.diff (fun y => B.link o φ τ z (y • D))

lemma Voicing.tangent_lead [Sample.API] [Reduced.ReducedAPI]
    (h : B.Voicing o φ z s w p) (k : B.Seating φ) :
    B.leadTest o φ true z (B.major s p) =
    fun i => B.chord φ (w i) (p i).1 := by
  refine diff_lin (b := 0) (.of_forall fun y => ?_)
  rw [smul_zero,add_zero, ← major_smul]
  exact funext fun i => ((h.smul y).tangent k i).trans (k.toTheatre.chord_scale ..)

private lemma pace_deriv {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f : ℝ → R} (b : ℝ) :
    deriv (fun y => f (y * b)) 0 = b • deriv f 0 := by
  rw [show (fun y => f (y*b)) = fun y => f (b*y) from funext fun _ => by rw [mul_comm],
    deriv_comp_mul_left,mul_zero]

lemma leadTest_scale {τ : Bool} (D : Duo B.Ink) (b : ℝ) :
    B.leadTest o φ τ z (b • D) = b • B.leadTest o φ τ z D := by
  simp only [leadTest, smul_smul]
  let f := fun y : ℝ => B.link o φ τ z (y • D)
  change Rig.diff (fun y => f (y*b)) = b • Rig.diff f
  funext i
  exact Prod.ext (funext fun x => pace_deriv (f := fun y => (f y i).1 x) b)
    (Prod.ext (funext fun x => pace_deriv (f := fun y => (f y i).2.1 x) b)
      (funext fun x => pace_deriv (f := fun y => (f y i).2.2 x) b))

/-! ## The straight calculation -/

private lemma fixed_of_tracked {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f : ℝ → Sp → R} {g : Sp → R} {Y : ℝ → Sp} {a : Sp}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,Y 0))
    (hy : HasDerivAt Y a 0)
    (ht : HasDerivAt (fun y => f y (Y y))
      (g (Y 0) + fderiv ℝ (f 0) (Y 0) a) 0) :
    HasDerivAt (fun y => f y (Y 0)) (g (Y 0)) 0 := by
  have hf := h.differentiableAt (by decide)
  have hf' : DifferentiableAt ℝ (fun y => f y (Y 0)) 0 :=
    hf.comp 0 (f := fun y => (y,Y 0)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have u := Wedge.delta_apply hf hy.differentiableAt
  rw [hy.deriv] at u
  rw [← add_right_cancel (u.unique ht)]
  exact hf'.hasDerivAt

def stroll (B : Board θ) (o : Organ θ) (φ : Scalar)
    (s : Duo (Slow θ)) (p : Duo (PhRaw B.count)) (y : ℝ) :=
  B.scroll o φ ((y • B.major s p) false)

lemma stroll_zero : B.stroll o φ s p 0 = B.scroll o φ 0 := by
  rw [stroll,zero_smul]; rfl

structure Walking (B : Board θ) (o : Organ θ) (φ : Scalar)
    (s : Duo (Slow θ)) (p : Duo (PhRaw B.count)) : Prop where
  line : B.Line (fun y => ((B.stroll o φ s p y).l).film) ((o.run 0).dfilm (o.drun 1 0 s false))
  fitted : ∀ᶠ y in 𝓝 0, B.Fitted (B.stroll o φ s p y).l
  g (x : Sp) : x ∈ B.E → ContDiffAt ℝ ∞ (fun r => (B.stroll o φ s p r.1).l.g r.2) (0,x)
  phase (x : Sp) : x ∈ B.E → ContDiffAt ℝ ∞ (fun r => (B.stroll o φ s p r.1).rep.φ r.2) (0,x)
  m (x : Sp) : ContDiffAt ℝ ∞ (fun r => env B.τ.scene 0 (B.stroll o φ s p r.1).rep r.2) (0,x)

namespace Walking
variable (u : B.Walking o φ s p)
include u

local notation "r" => (B.stroll o φ s p)
local notation "dr" => (B.guest o φ 1 s p false)

lemma walk (x : Sp) : HasDerivAt (fun y => (r y).l.Y x) ((dr).l.ξ x) 0 :=
  (u.line.ξ x).const_add _

variable (k : B.Axle) (hw : B.Voicing o φ 1 s w p)
include hw

omit u in
lemma baseY (x : Sp) : (r 0).l.Y x = x := by
  rw [stroll_zero]
  exact congrFun hw.bed.Y x

lemma g_dot (hx : x ∈ B.E) :
    HasDerivAt (fun y => (r y).l.g x) ((dr).l.g x) 0 := by
  rw [← baseY hw x]
  refine fixed_of_tracked (f := fun y => (r y).l.g) (u.g _ (by rwa [baseY hw]))
    (u.walk x) ?_
  rw [stroll_zero]
  exact u.line.g x hx

lemma phase_dot (hx : x ∈ B.E) :
    HasDerivAt (fun y => (r y).rep.φ x) ((dr).rep.φ x) 0 := by
  rw [← baseY hw x]
  refine fixed_of_tracked (f := fun y => (r y).rep.φ) (u.phase _ (by rwa [baseY hw]))
    (u.walk x) ?_
  rw [baseY hw,stroll_zero,zero_scroll_phase hw.bed,guest_phase hw.bed (hw.move _)]
  rw [show (dr).l.ξ = _ from hw.move _, Pi.sub_apply,slip,sub_add_cancel]
  have d : HasDerivAt (fun y : ℝ => φ x + y • (p false).1 x) ((p false).1 x) 0 :=
    by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((p false).1 x)).const_add (φ x)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [u.fitted] with y hy
  change (φ + (y • (p false).1)) ((r y).l.Z ((r y).l.Y x)) = _
  rw [hy.left x]
  rfl

include k
lemma passage : B.Passage φ r dr (w false) (p false).1 where
  toPant := by rw [stroll_zero]; exact hw.pant k _
  mute_path y := by
    rw [stroll, ← major_smul]
    exact reveal_mute (φ := φ) (f := (_,0)) rfl
  field_var x hx := ⟨u.g x hx,
    (eventually_mem_set.mpr (k.isOpen_E.mem_nhds hx)).mono fun _ => u.g_dot hw⟩
  phase_var x hx := ⟨u.phase x hx,
    (eventually_mem_set.mpr (k.isOpen_E.mem_nhds hx)).mono fun _ => u.phase_dot hw⟩
  walk := u.walk
  m_cd := u.m

omit k
lemma straight_lead [Sample.API] [Reduced.ReducedAPI] (e : B.Seating φ) :
    B.leadTest o φ false 1 (B.major s p) =
    fun _ => B.chord φ (w false) (p false).1 :=
  funext ((u.passage e.toAxle hw).direct e)

end Walking

variable [Cusp.Engine]

lemma Live.reg {S : ℝ → Folio θ} {U : Set ℝ} (k : B.Axle) (h0 : (0:ℝ) ∈ U)
    (h : B.Live z U S) (hx : x ∈ B.E) :
    ContDiffAt ℝ ∞ (fun r => (S r.1).r.l.g r.2) (0,(S 0).r.l.Y x) ∧
    ContDiffAt ℝ ∞ (fun r => (S r.1).r.w.φ r.2) (0,(S 0).r.l.Y x) := by
  obtain ⟨ℓ,hu,rfl⟩ := exists_uses hx
  have m := h.medium.mic k h.pair false (.of_forall h0) (.of_forall hu)
  constructor
  · refine contDiffAt_infty.mpr fun n => ?_
    have a := h.medium.j2_g k h.pair false (.of_forall h0) (.of_forall hu)
    have b := ev_const.mp (m.warp.raw a n).1.cd
    simp only [zero_smul,add_zero,Lens.ride_zero] at b
    exact b.fst.fst
  · refine contDiffAt_infty.mpr fun n => ?_
    have a := m.sound (f := fun y => (S y).r.w.φ) (df := fun y => ((S y).dr false).w.φ)
      h.spark.phase (h.sparkPair.phase false)
    have b := ev_const.mp (m.warp.raw a n).1.cd
    simp only [zero_smul,add_zero,Lens.ride_zero] at b
    exact b

lemma walking_straight {U : Set ℝ} (hu : U ∈ 𝓝 0) (k : B.Axle) (hr : B.Bedrock (o.run 0))
    (h : B.Live 1 U (fun y => B.recordTest o φ false 1 0 (y • B.major s p)))
    (line : B.Line (fun y => (o.run (y • s false)).film)
      ((o.run 0).dfilm (o.drun 1 0 s false))) :
    B.Walking o φ s p := by
  have h0 := mem_of_mem_nhds hu
  have e (y) : (B.recordTest o φ false 1 0 (y • B.major s p)).r = B.stroll o φ s p y := rfl
  have e' (y) : (B.recordTest o φ false 1 0 (y • B.major s p)).m =
      env B.τ.scene 0 (B.stroll o φ s p y).rep := rfl
  have reg (x) (hx : x ∈ B.E) :
      ContDiffAt ℝ ∞ (fun r => (B.stroll o φ s p r.1).l.g r.2) (0,x) ∧
      ContDiffAt ℝ ∞ (fun r => (B.stroll o φ s p r.1).w.φ r.2) (0,x) := by
    have hy : (B.stroll o φ s p 0).l.Y x = x := by
      rw [stroll_zero]; exact congrFun hr.Y x
    rw [← hy]
    simpa only [e] using h.reg k h0 hx
  refine ⟨line,?_,fun x hx => (reg x hx).1,fun x hx => (reg x hx).2,?_⟩
  · filter_upwards [hu] using fun y hy => (ev_const.mp h.legal _ hy).scroll.lilt.fit
  · intro x
    simpa only [e'] using! aj_cd (h.m 0 (.of_forall h0) x)

end

section
open scoped Ultra.Grow

variable {θ : Turf} {B : Board θ} {o : Organ θ}
variable {φ : Scalar} {m : Mode} {L : Rates}
open Metric

/-- Insertable slow variation with the raw variation realizing it. -/
structure Backing (B : Board θ) (o : Organ θ) (m : Mode) (β : Budget)
    (w : Hy (Duo (Vox θ))) (s : Hy (Duo (Slow θ))) : Prop where
  ok : (B.slowSource m).Ok β 1 s
  voiced : Ev (B.Voiced o m.z s w)

variable {w : Hy (Duo (Vox θ))} {s : Hy (Duo (Slow θ))}
variable {p : Hy (Duo (PhRaw B.count))}

namespace Backing

variable {β γ : Budget}

lemma add {w' : Hy (Duo (Vox θ))} {s' : Hy (Duo (Slow θ))}
    (h : B.Backing o m β w s) (k : B.Backing o m β w' s') :
    B.Backing o m β (w+w') (s+s') where
  ok := (B.slow_valid m).add h.ok k.ok
  voiced := by filter_upwards [h.voiced, k.voiced] using fun _ hw hk => hw.add hk

lemma scale (h : B.Backing o m β w s) {c : Hy ℝ}
    (hc : (B.slowSource m).Ok γ 1 (c • s)) : B.Backing o m γ (c • w) (c • s) :=
  ⟨hc, h.voiced.mono fun hw => hw.smul _⟩

lemma smul (h : B.Backing o m β w s) {c : Hy ℝ} (hc : c ≲[β] 1) :
    B.Backing o m β (c • w) (c • s) :=
  h.scale ((B.slow_valid m).smul_one h.ok hc)

lemma mono (h : B.Backing o m β w s) (hb : β ≤ γ) : B.Backing o m γ w s :=
  ⟨(B.slow_valid m).mono h.ok hb .rfl, h.voiced⟩

end Backing

lemma normalize_screen {R : Type} [AddCommGroup R] [Module ℝ R]
    {G : Screen R} {β : Budget} {v : Hy R}
    (k : G.Valid) (h : G.Ok β 1 v) (lo : Screen.Loose β) :
    ∃ c : Hy ℝ, Ev (0 < c) ∧ c⁻¹ ≲[β] 1 ∧ G.Ok .base 1 (c • v) := by
  obtain ⟨M,hb,h1,h⟩ := k.tight h lo
  have hp := h1.mono fun hm => lt_of_lt_of_le zero_lt_one hm
  exact ⟨M⁻¹, hp.mono fun hm => inv_pos.mpr hm,
    by ugrow [hb], k.mono (k.smul h .rfl) le_rfl (by ugrow [])⟩

lemma Backing.normalize (h : B.Backing o m B.ω.sub w s)
    (hp : (B.phaseSource m).Ok B.ω.sub 1 p) :
    ∃ c : Hy ℝ, Ev (0 < c) ∧ c⁻¹ ≲[B.ω.sub] 1 ∧
      B.Backing o m .base (c • w) (c • s) ∧
      (B.phaseSource m).Ok .base 1 (c • p) := by
  have hs : ((B.slowSource m).prod (B.phaseSource m)).Ok B.ω.sub 1 (s,p) :=
    Screen.ok_prod.mpr ⟨h.ok,hp⟩
  obtain ⟨c,hc,hb,k⟩ := normalize_screen ((B.slow_valid m).prod (B.phase_valid m)) hs
    (wide_sub B.ω).loose
  obtain ⟨ks,kp⟩ := Screen.ok_prod.mp k
  exact ⟨c,hc,hb,h.scale ks,kp⟩

lemma major_rehearsal (hs : (B.slowSource m).Ok .base 1 s)
    (hp : (B.phaseSource m).Ok .base 1 p) :
    B.Rehearsal m 1 (fun (_ : ℝ) => 0) (fun _ => B.major s p) where
  base := ⟨B.ω.a,B.ω.a_pos, by ugrow [B.ω.a_sub], (B.slow_valid _).fzero⟩
  tangent := (B.slow_valid _).family hs
  fast := (B.fast_valid _).fzero
  variation :=
    have h : (B.fastSource m).Ok .base 1 (fun i => (p i,0)) :=
      flashRaw_ok.mpr ⟨hp,(B.amp_valid m).zero⟩
    (B.fast_valid m).family h

variable [Tracks] [Cusp.Engine] [Sample.API]

lemma Amplifier.sing {x : Hy (ℝ → B.Ink)} {v : Hy (ℝ → Duo B.Ink)}
    (k : B.Amplifier o φ m L) (h : B.Rehearsal m 1 x v) :
    B.StageShow m.z (ball 0 1) (fun y => B.record o φ m.z 0 0 0 (x y) (v y)) := by
  have cheap : Cheap L 1 (fun (_ : ℝ) => 0) :=
    ⟨B.ω.a,B.ω.a_pos, by ugrow [B.ω.a_sub], twin_scalar _ (by ugrow [])⟩
  have g := k.run zero_lt_one h cheap
  unfold showpiece at g
  simpa only [zero_smul] using g

namespace Amplifier
variable (k : B.Amplifier o φ m L)
include k

lemma voicing_base (h : B.Backing o m .base w s)
    (hp : (B.phaseSource m).Ok .base 1 p) :
    Ev (B.Voicing o φ m.z s w p) := by
  filter_upwards [h.voiced, (k.sing (major_rehearsal h.ok hp)).hi.legal] with _ hv hl
  exact voiced_record k.theatre.toAxle k.bedrock hv (hl 0 (mem_ball_self zero_lt_one))

lemma voicing (h : B.Backing o m B.ω.sub w s)
    (hp : (B.phaseSource m).Ok B.ω.sub 1 p) :
    Ev (B.Voicing o φ m.z s w p) := by
  obtain ⟨c,hc,-,hs,hp⟩ := h.normalize hp
  filter_upwards [hc, k.voicing_base hs hp] with _ hc hv
  simpa only [inv_smul_smul₀ hc.ne'] using hv.smul c⁻¹

lemma backing_range (h : B.Backing o m B.ω.sub w s) :
    Ev (∀ i, B.VocalRange (w i)) :=
  (k.voicing h (B.phase_valid m).zero).mono fun v => v.range

omit [Sample.API] in
lemma backing_edge_base (h : B.Backing o m .base w s) :
    Ev (∀ i, Set.EqOn (s i).field (w i).1 (B.E \ B.chip)) := by
  obtain ⟨_, ho⟩ := k.tuned
  have d := (major_rehearsal h.ok (B.phase_valid m).zero).dispatch ho k.decodes
    zero_lt_one k.admits.allowed
  filter_upwards [h.voiced, d.pair.off] with _ hv he i x hx
  exact (he 0 (mem_ball_self zero_lt_one) i hx).symm.trans ((hv i).field hx.1)

omit [Sample.API] in
lemma backing_edge (h : B.Backing o m B.ω.sub w s) :
    Ev (∀ i, Set.EqOn (s i).field (w i).1 (B.E \ B.chip)) := by
  obtain ⟨c,hc,-,hs,-⟩ := h.normalize (B.phase_valid m).zero
  filter_upwards [hc, k.backing_edge_base hs] with _ hc he i x hx
  exact smul_right_injective _ hc.ne' (he i hx)

end Amplifier

variable [Reduced.ReducedAPI]

omit [Tracks] [Sample.API] [Reduced.ReducedAPI] [Cusp.Engine] in
lemma swell_zero (B : Board θ) (φ) (v) : B.swell φ v 0 = B.tiltV φ v := by
  have hh := B.D_scale φ (q := 0) 0
  rw [zero_smul,zero_smul] at hh
  rw [swell, hh, add_zero]
  rfl

omit [Tracks] [Cusp.Engine] in
lemma drift_phase {z : ℂ} {s : Duo (Slow θ)} {w : Duo (Vox θ)}
    (a : B.Seating φ) (hv : B.Voicing o φ z s w 0) (i) :
    Set.EqOn ((B.record o φ z 0 0 0 0 (B.major s 0)).phase true i)
      (B.tiltV φ (w i)) (B.rays 10) := by
  intro x hx
  have h : (B.link o φ true z (B.major s 0) i).2.1 x = B.swell φ (w i) 0 x := by
    rw [hv.tangent a]
    exact Set.indicator_of_mem hx _
  rw [swell_zero] at h
  exact (B.views_phase true _ i hx).symm.trans h

section
variable [Wedge.Capsule.ForwardAPI]

omit [Tracks] [Sample.API] in
lemma StageShow.phase_sample {z : Hy ℂ} {S : Hy (ℝ → Folio θ)}
    (k : B.StageShow z (ball 0 1) S) (ha : B.Boxoffice) :
    (B.phaseScreen z).Ok .base 1 ((S 0).phase true) := by
  have h := k.encore (τ := true) ha (.of_forall (by simp))
  have hu := (B.pageScreen_valid ..).slice h.page (.of_forall (mem_ball_self zero_lt_one))
  rw [pageScreen, Screen.ok_prod, Screen.ok_prod] at hu
  exact hu.2.1

/-- Phase drift has tip gain even on a nonlinear stage. Extend and estimate by
using the decoder tangent and the rig's ordinary defect calculations. -/
theorem Amplifier.drift_source (k : B.Amplifier o φ m L)
    (a : B.Seating φ) (h : B.Backing o m B.ω.sub w s) :
    ∃ f : Hy (Duo PhaseFn), B.PhaseSource m.z f ∧
      Ev (∀ i, Set.EqOn (f i) (B.tiltV φ (w i)) (B.rays 10)) := by
  obtain ⟨c,hc,hb,hs,-⟩ := h.normalize (B.phase_valid m).zero
  have j := k.sing (major_rehearsal hs.ok (B.phase_valid m).zero)
  have hp := j.phase_sample k.theatre.toBoxoffice
  have v := B.phaseScreen_valid m.z
  refine ⟨_, v.smul_one (v.mono hp (Budget.base_le _) .rfl) hb, ?_⟩
  filter_upwards [hc,k.voicing_base hs (B.phase_valid m).zero] with _ hc hv i x hx
  exact (congrArg (c⁻¹ • ·) (drift_phase a hv i hx)).trans (by
    rw [Pi.smul_apply, tiltV_scale, Pi.smul_apply, inv_smul_smul₀ hc.ne'])

end

omit [Tracks] [Cusp.Engine] [Sample.API] [Reduced.ReducedAPI] in
lemma test_on_line {R : Type} [AddCommGroup R] [Module ℝ R]
    {G : Screen R} {v : Hy R} {A : Hy ℝ}
    (k : G.Valid) (h : G.Ok .base A v) :
    G.FamilyOk .base A (ball 0 1) (fun y : ℝ => y • v) := by
  have e : Tests.Std (.unit (ball 0 1)) (fun y : ℝ => y) := by
    refine tests_unit.mpr fun y hy => .id (.trans ?_ (.const 1))
    simp only [mem_ball, dist_zero_right] at hy
    exact .of_le (.of_forall (norm_nonneg _)) (hy.mono fun h => h.le)
  have f : Twin (.unit (ball 0 1)) .base 1 (fun y : ℝ => y) :=
    ⟨e, .of_forall e⟩
  simpa only [one_mul] using k.fsmul (k.family h) f

omit [Reduced.ReducedAPI] in
lemma Amplifier.walk (k : B.Amplifier o φ .straight L)
    (hs : (B.slowSource .straight).Ok .base B.ω.a s)
    (hp : (B.phaseSource .straight).Ok .base B.ω.a p) :
    Ev (B.Walking o φ s p) := by
  have t : B.ω.a ≺ 1 := by ugrow [B.ω.a_sub]
  have v := (B.space_ok .straight).valid
  have g := rehearsal k.admits B.ω.a_pos t v.fzero <|
    test_on_line v (k.admits.alto_ok hs hp)
  obtain ⟨_,ho⟩ := k.tuned
  filter_upwards [(k.sing g).lo, ho.line B.ω.a_pos t hs] with _ h hl
  exact walking_straight (ball_mem_nhds _ zero_lt_one) k.theatre.toAxle k.bedrock h (hl false)

theorem Amplifier.straight_hit (k : B.Amplifier o φ .straight L)
    (a : B.Seating φ)
    (h : B.Backing o .straight B.ω.sub w s)
    (hp : (B.phaseSource .straight).Ok B.ω.sub 1 p) :
    Ev (B.leadTest o φ false 1 (B.major s p) =
      fun _ => B.chord φ (w false) (p false).1) := by
  let c : Hy ℝ := B.ω.a ^ 2
  have ht : Ev (|c| ≤ B.ω.a ^ 2) := .of_forall (abs_of_nonneg (sq_nonneg _)).le
  filter_upwards [k.voicing h hp, k.walk (tiny_test (B.slow_valid _) h.ok ht)
    (tiny_test (B.phase_valid _) hp ht), B.ω.a_pos] with _ hv hu hc
  have e := hu.straight_lead (hv.smul c) a
  rw [major_smul, leadTest_scale] at e
  refine smul_right_injective _ (show c ≠ 0 from pow_ne_zero _ hc.ne') (e.trans ?_)
  funext _
  exact k.theatre.chord_scale _ _ _ _

omit [Tracks] [Cusp.Engine] [Sample.API] [Reduced.ReducedAPI] in
lemma alto_major {s p} [UIdx] :
    B.leadTest o φ m.tangent m.z (B.alto m s p) =
      B.leadTest o φ m.tangent m.z (B.major s p) := by
  cases m with
  | mk τ pin z =>
    cases τ <;> rfl

/-- Effect of a backed mean together with a phase correction.
In nonlinear mode we use channel 0 twice. -/
theorem Amplifier.alto_hit (k : B.Amplifier o φ m L)
    (a : B.Seating φ)
    (h : B.Backing o m B.ω.sub w s)
    (hp : (B.phaseSource m).Ok B.ω.sub 1 p) :
    Ev (Rig.diff (fun y => (B.rig o φ m L).F 0 0 (y • B.alto m s p)) =
      fun i => B.chord φ (w (m.channel i)) (p (m.channel i)).1) := by
  suffices Ev (B.leadTest o φ m.tangent m.z (B.major s p) =
      fun i => B.chord φ (w (m.channel i)) (p (m.channel i)).1) by
    filter_upwards [this] with _ e
    simp only [F_zero]
    exact alto_major.trans e
  cases ht : m.tangent
  · have he := k.admits.straight ht
    subst m
    exact k.straight_hit a h hp
  · filter_upwards [k.voicing h hp] with _ hv
    simpa only [Mode.channel, ht, ↓reduceIte] using hv.tangent_lead a

end

/-! ## Completing mean corrections with phase -/

variable {θ : Turf}

/-- Effect of a mean correction on the phase equation. -/
structure Refrain (B : Board θ) (φ : Scalar) (z : Hy ℂ)
    (t : Hy Timbre) (w : Hy (Duo (Vox θ))) (e : Hy (Duo PhaseFn)) : Prop where
  source : B.PhaseSource z e
  equation : Ev (∀ i, ∀ x ∈ B.rays 10, e i x = t.2.1 i x + B.tiltV φ (w i) x)

def Shares (B : Board θ) (T : ℝ)
    (w : Hy (Duo (Vox θ))) (g : Slot B.key → Hy MeanFn) : Prop :=
  ∀ q, Ev (Set.EqOn (w q.2).1 (g q) (B.key.overlap q.1 T))

def Registers (B : Board θ) (m : Mode) (n : ℕ) (J : Badge B.Ink)
    (s : Hy (Duo (Slow θ))) : Prop :=
  n = 2 → ∀ p : Hy (Duo (PhRaw B.count)),
    (B.space m).slow.Ok B.ω.slim 1 (B.alto m s p - B.ω.L • J.col)

/-- Slow requirement. Y is the stress incurred by the shift. -/
def Cantabile (B : Board θ) (o : Organ θ) (m : Mode) (n : ℕ)
    (t : Hy Timbre) (J : Badge B.Ink) (Y : Hy (Duo TenField)) (w : Hy (Duo (Vox θ))) : Prop :=
  (∃ s : Hy (Duo (Slow θ)), B.Backing o m B.ω.sub w s ∧ B.Registers m n J s) ∧
    Ev (∀ i, ∀ x ∈ B.E, (t.1 i).1 x + B.hum (w i).1 x + Y i x = 0)

variable {B : Board θ} {o : Organ θ} {φ : Scalar}
variable {m : Mode} {n : ℕ} {t : Hy Timbre} {J : Badge B.Ink}
variable {Y : Hy (Duo TenField)} {w : Hy (Duo (Vox θ))}
variable {T : ℝ} {g : Slot B.key → Hy MeanFn}
variable {s : Hy (Duo (Slow θ))} {e : Hy (Duo PhaseFn)}

lemma Registers.by_alto (k : B.ModeReady m)
    (h : n = 2 → ∃ r : Hy (Duo (Slow θ)), Ev (J.col = B.alto m r 0) ∧
      (B.slowSource m).Ok B.ω.slim 1 (s - B.ω.L • r)) :
    B.Registers m n J s := by
  intro hn p
  obtain ⟨r,hc,hr⟩ := h hn
  rw [ModeReady.space_slow]
  refine (B.slow_valid m).congr (k.slow hr) ?_
  filter_upwards [hc] with _ he
  rw [he]
  rfl

lemma slip_off (k : B.Axle) (v : Vox θ) {x} (hx : x ∉ B.chip) :
    B.slip φ v =ᶠ[𝓝 x] 0 := by
  filter_upwards [k.closed.isOpen_compl.mem_nhds hx] with y hy
  rw [slip, move, k.lamp_off hy, zero_smul, map_zero]
  rfl

lemma tiltV_lane (k : B.Seating φ) (v : Vox θ) (g : MeanFn)
    {x} (hx : x ∈ B.rays 10) (ho : x ∉ B.chip) (hg : v.1 x = g x) :
    B.tiltV φ v x = B.key.h B.fleet.phase g x := by
  have hz := B.D_scale φ (q := 0) 0
  rw [zero_smul,zero_smul] at hz
  rw [tiltV, Pi.sub_apply, Key.D, grad_congr (slip_off k.toAxle v ho), ← Key.D, hz,
    Pi.zero_apply, sub_zero, Key.h, hg, k.same hx]
  rfl

lemma phase_exchange {q : Slot B.key} {j : Half}
    {u : Hy View} {f : Hy MeanFn} {b : Hy PhaseFn}
    (h : Ev (∀ x ∈ B.key.aperture q.1 T,
      e q.2 x = u.2.1 x + B.key.h B.key.fleet.phase f x)) :
    B.key.PhaseAt q.1 T (0,e q.2,0) j 0 b ↔ B.key.PhaseAt q.1 T u j f b := by
  have hz := B.h_scale B.key.fleet.phase (g := 0) 0
  rw [zero_smul,zero_smul] at hz
  constructor
  · intro k
    refine ⟨k.regular, ?_⟩
    filter_upwards [k.eqn,h] with _ hk he x hx
    have g := hk x hx
    rw [he x ⟨hx.1,j,hx.2⟩, hz, Pi.zero_apply,add_zero] at g
    rw [g, neg_add_rev, add_comm (-_), add_assoc, neg_add_cancel, add_zero]
  · intro k
    refine ⟨k.regular, ?_⟩
    filter_upwards [k.eqn,h] with _ hk he x hx
    rw [he x ⟨hx.1,j,hx.2⟩, hz, Pi.zero_apply,add_zero, neg_add_rev, ←hk x hx]
    abel

variable {C : Cast} {L : Rates} {S : Hy Output} {u : B.Screens}
variable [Tracks] [Cusp.Engine]

namespace Revue

variable (k : B.Revue o φ m L C n .a T S u t)
include k

lemma inbox {j : Half} {b : Slot B.key → Hy PhaseFn}
    (r : B.Refrain φ m.z t w e) (sh : B.Shares T w g) :
    B.Inbox T e j b ↔ ∀ q, B.key.PhaseAt q.1 T (u q) j (g q) (b q) := by
  refine forall_congr' fun q => phase_exchange ?_
  filter_upwards [r.equation, sh q, k.face q, k.sheet.eq] with _ he hg hf ht x hx
  have a := k.seats.toAxle
  have hr := (a.balcony_aperture k.range hx.1).mp hx
  have hu : (u q).2.1 x = t.2.1 q.2 x := by
    rw [← hf.phase hx, ht]
    exact Set.indicator_of_mem hr _
  rw [hu, he _ x hr, tiltV_lane k.seats _ _ hr (a.balcony_off k.range hx.1) (hg hx.1)]
  rfl

end Revue

omit [Tracks] [Cusp.Engine] in
lemma close_cord {v : Vox θ} {i : Bool} {a : Timbre} {y : TenField} {p : Scalar}
    (hm : ∀ x ∈ B.E, (a.1 i).1 x + B.hum v.1 x + y x = 0)
    (hp : ∀ x ∈ B.rays 10, B.key.D φ p x = -(a.2.1 i x + B.tiltV φ v x)) :
    ((B.hears a i).1 + (B.chord φ v p).1) + B.E.indicator y = 0 ∧
      (B.hears a i).2.1 + (B.chord φ v p).2.1 = 0 := by
  simp only [hears, chord, closeView]
  constructor
  · rw [←Set.indicator_add',←Set.indicator_add']
    funext x
    by_cases hx : x ∈ B.E
    · rw [Set.indicator_of_mem hx]
      exact hm x hx
    · exact Set.indicator_of_notMem hx _
  · rw [←Set.indicator_add']
    funext x
    by_cases hx : x ∈ B.rays 10
    swap; · exact Set.indicator_of_notMem hx _
    rw [Set.indicator_of_mem hx]
    change a.2.1 i x + (B.tiltV φ v x + B.key.D φ p x) = 0
    rw [hp x hx, ←add_assoc, add_neg_cancel]

namespace Revue

variable [Sample.API] [Reduced.ReducedAPI]
variable (k : B.Revue o φ m L C n .a T S u t)
include k

lemma refrain [Wedge.Capsule.ForwardAPI]
    (h : B.Backing o m B.ω.sub w s) :
    ∃ e : Hy (Duo PhaseFn), B.Refrain φ m.z t w e := by
  obtain ⟨f,hf,he⟩ := k.amp.drift_source k.seats h
  refine ⟨_,(B.phaseScreen_valid m.z).add k.sheet.phase hf, ?_⟩
  filter_upwards [he] with _ he i x hx
  exact congrArg (_ + ·) (he i hx)

theorem coda {b d : Slot B.key → Hy PhaseFn}
    (h : B.Cantabile o m n t J Y w) (sh : B.Shares T w g)
    (hy : Ev (∀ i, Y i = Y (m.channel i)))
    (r : B.Refrain φ m.z t w e)
    (hr : B.PhaseReturn m.pin φ m.z T e b d) :
    B.Coda o φ m L C J n T S Y g b d := by
  obtain ⟨⟨s,hv,l⟩,hm⟩ := h
  obtain ⟨p,hp,hd,hb⟩ := hr
  refine ⟨_, k.amp.admits.alto_coeff hv.ok hp k.live, fun hn => l hn _, ?_, ?_⟩
  · intro q hq
    filter_upwards [k.amp.backing_edge hv, sh q,hb q] with _ he hg hp
    simp only [alto, Mode.feed, k.toSoundtrack.channel q.2 hq]
    have a := k.seats.toAxle
    exact ⟨fun _ hx => (he _ ⟨a.balcony k.range hx,
      a.balcony_off k.range hx⟩).trans (hg hx), hp, fun _ _ => rfl⟩
  · have hw : Ev (n = 2 → Rig.WaveZero S) :=
      ev_imp.mpr fun hn => k.eligible.low (ev_const.mp hn)
    filter_upwards [k.amp.alto_hit k.seats hv hp, hm, hy, r.equation,
      k.feed,k.sheet.eq,hw,hd false,hd true] with _ ha hm hy he hf ht hw d0 d1
    rw [ha]
    constructor
    · intro i
      simp only [Pi.add_apply]
      rw [← hf i, hy i, ht]
      refine close_cord (hm _) fun x hx => ?_
      rw [←he _ x hx]
      cases m.channel i
      · exact d0 x hx
      · exact d1 x hx
    · intro hn i
      simp [chord, closeView,hw hn i]

theorem refrain' [Wedge.Capsule.ForwardAPI] (h : B.Cantabile o m n t J Y w) :
    ∃ e : Hy (Duo PhaseFn), B.Refrain φ m.z t w e :=
  have ⟨_,hb,_⟩ := h.1
  k.refrain hb

end Revue

abbrev Returns (B : Board θ) (T : ℝ) (n : ℕ) (C : Cast)
    (f g : Slot B.key → Hy MeanFn) :=
  ∀ q, B.key.SendG q.1 T n (C.role q.2) (f q) (g q)

abbrev Begins (B : Board θ) (T : ℝ) (n : ℕ) (u : B.Screens)
    (f : Slot B.key → Hy MeanFn) :=
  ∀ q, B.key.SendF q.1 T n (u q) (f q)

theorem Revue.free [Sample.API] [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI]
    {v : Show θ} (k : B.Revue o φ m L C n .a T S u t)
    (b : B.PhasePlayer v φ)
    (hn : m.pin = false) (hc : C.kind ≠ .pin)
    (plan : ∀ f, B.Begins T n u f → ∃ (w : Hy (Duo (Vox θ))), ∃ g,
      B.Cantabile o m n t J 0 w ∧ B.Shares T w g ∧ B.Returns T n C f g) :
    B.key.EFree T n C u ((B.rig o φ m L).Won B.port C J n .a S T) := by
  intro f hf
  obtain ⟨w,g,h,sh,ret⟩ := plan f hf
  obtain ⟨e,r⟩ := k.refrain' h
  refine ⟨g,ret,fun c d hb hd => Coda.free (k.coda h sh (.of_forall fun _ => rfl) r ?_) hc⟩
  rw [hn]
  exact b.free (hn ▸ k.amp.admits.allowed) k.range r.source
    ((k.inbox r sh).mpr hb) ((k.inbox r sh).mpr hd)

open Port Port.Control

abbrev ChorusForce := Cx (Ground (Ten ℝ))

/-- Pair of fields and slots inserted together. -/
def duet (song : Cx (Song θ)) : Duo (Vox θ) :=
  fun i => ((song (probe i)).u.uncurry,(song (probe i)).slots)

/-- Portion of stress owed to outgoing shift. -/
def owing (F : ChorusForce) (song : Cx (Song θ)) : Duo TenField :=
  fun i => (F (probe i)).uncurry - (song (probe i)).force.uncurry

abbrev ExtendsF (B : Board θ) (T : ℝ) (f : Slot B.key → Hy MeanFn) (F : Hy ChorusForce) :=
  ∀ q, Ev (Set.EqOn (F (probe q.2)).uncurry (f q) (B.fleet.diamond q.1 T))

abbrev Backed (B : Board θ) (o : Organ θ) (m : Mode) (w : Hy (Duo (Vox θ))) :=
  ∃ s : Hy (Duo (Slow θ)), B.Backing o m B.ω.sub w s

/-- Interface to slow solve for the pinned stage. w₀ is a provisional
contribution serving to fix phase offsets. -/
structure DuetPlan (B : Board θ) (o : Organ θ) (m : Mode) (n : ℕ)
    (T : ℝ) (t : Hy Timbre) (J : Badge B.Ink)
    (v : Show θ) (δ r : Hy ℝ) (dev : Fin B.count → Hy Device) (h : Hy ℝ)
    (f : Slot B.key → Hy MeanFn) (w₀ : Hy (Duo (Vox θ))) (F : Hy ChorusForce) : Prop where
  starter : B.Backed o m w₀
  twined : B.key.Twined m.z F
  extendsF : B.ExtendsF T f F
  accompany {y} {song : Hy (Cx (Song θ))} {p Z} :
    B.key.Broadcast v δ r dev m.z h F y song p Z →
      B.Backed o m (duet song) ∧
      B.Cantabile o m n t J (owing F song) (w₀ + duet song) ∧
      B.Shares T (w₀ + duet song) (fun q => (duet song q.2).1)

namespace Revue
variable {Γ : Seed B.key} {a : Hy (AmpRaw B.count)}
variable {v : Show θ} {δ r : Hy ℝ} {dev : Fin B.count → Hy Device}
variable {w₀ : Hy (Duo (Vox θ))} {e₀ : Hy (Duo PhaseFn)}
variable {F : Hy ChorusForce}

variable [Sample.API]
variable (k : B.Revue o φ m L C n .a T S u t)
include k

lemma slip_ok (h : B.Backed o m w) :
    Ev (∀ i, ∀ x ∈ B.E, DifferentiableAt ℝ (B.slip φ (w i)) x) := by
  obtain ⟨_,hb⟩ := h
  filter_upwards [k.amp.voicing hb (B.phase_valid m).zero] with _ hv i x hx
  exact (hv.clear.slip k.seats.toAxle (hv.range i) _ hx).differentiableAt (by simp)

lemma pays {H} (hoff : B.Handle v φ m.z T H)
    (hd : δ ≺ 1) (hr : r ≺ 1) {y} {song : Hy (Cx (Song θ))} {p Z}
    (hb : B.key.Broadcast v δ r dev m.z C.gain F y song p Z)
    (r₀ : B.Refrain φ m.z t w₀ e₀) (r₁ : B.Refrain φ m.z t (w₀ + duet song) e)
    (h₀ : B.Backed o m w₀) (h : B.Backed o m (duet song)) :
    B.key.Pays v song (H e) δ r (fun q => H e₀ q ∘ B.key.seam q.1 .back) := by
  refine hoff.pays r₀.source r₁.source hd hr (fun i => ?_) (fun i => ?_)
    (fun i j => (hb.channel i).reads j)
  · filter_upwards [r₀.equation,r₁.equation,k.slip_ok h₀,k.slip_ok h] with _ e₀ e₁ s₀ s x hx
    rw [Pi.sub_apply,e₀ _ _ hx,e₁ _ _ hx, Pi.add_apply,
      tiltV_add _ _ (s₀ _ _ hx.1) (s _ _ hx.1), ← add_assoc,add_sub_cancel_left]
    rfl
  · obtain ⟨_,hv⟩ := h
    filter_upwards [k.amp.backing_range hv] using fun _ z => (z i).frame.differentiable (by simp)

theorem pin [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI]
    (beam : B.Beams v φ Γ a)
    (d : B.Drum φ Γ a C J)
    (hn : m.pin = true) (hp : C.kind = .pin)
    (hd : δ ≺ 1) (hr : r ≺ 1)
    (plan : ∀ f, B.Begins T n u f → ∃ (w₀ : Hy (Duo (Vox θ))) (F : Hy ChorusForce),
      B.DuetPlan o m n T t J v δ r dev C.gain f w₀ F) :
    B.key.EPin T n (fun i => C.gain • Γ i) (B.key.exchange v δ r dev m.z C.gain)
      u ((B.rig o φ m L).Won B.port C J n .a S T) := by
  have ha : B.Allowed true m.z := hn ▸ k.amp.admits.allowed
  obtain ⟨H,h⟩ := beam.phase.pin ha k.range
  intro f hf
  obtain ⟨w₀,F,prep⟩ := plan f hf
  obtain ⟨_,hs⟩ := prep.starter
  obtain ⟨e₀,r₀⟩ := k.refrain hs
  refine ⟨F, fun q => H e₀ q ∘ B.key.seam q.1 .back, prep.twined, prep.extendsF,
    fun q => k.seats.core.offset k.range (h.inbox r₀.source q).regular, ?_⟩
  intro y song p Z _ hb
  obtain ⟨hs,hc,sh⟩ := prep.accompany hb
  obtain ⟨e,r₁⟩ := k.refrain' hc
  refine ⟨H e, k.pays h hd hr hb r₀ r₁ prep.starter hs,
    (k.inbox r₁ sh).mp (h.inbox r₁.source), ?_⟩
  intro b w ho emit
  have hphase : B.PhaseReturn m.pin φ m.z T e (H e) b := by
    rw [hn]
    exact h.solve r₁.source ((k.inbox r₁ sh).mpr ho)
  obtain ⟨_,hshift⟩ := beam.shift k.amp.level ha k.range hd hr prep.twined hb emit
  refine (k.coda hc sh ?_ r₁ hphase).pin k d hp (fun q => (emit q).poly) hshift
  have he : C.kind ≠ .nonlinear := by rw [hp]; decide
  exact .of_forall fun i => by rw [k.toSoundtrack.channel i (fun hi => (he hi).elim)]

end Revue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Board
