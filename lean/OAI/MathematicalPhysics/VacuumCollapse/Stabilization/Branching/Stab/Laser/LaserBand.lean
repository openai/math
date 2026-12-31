module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.SeamBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Station data carried through a laser campaign

* A `Band` is the varying part of the (possibly approximate) shrinking
  chamber station. The page is given in long-moment form—we carry the
  compactly supported primitive. The source is an acceleration, used to
  keep track of residuals; it's dropped in making an exact station.
* An `Album` includes the expanding-chamber fields and marking parameters.
* At the start of the campaign we choose slow modulation columns in these
  same spaces: real tangent columns and nilpotent columns at unit twists.
  `Album.Base` holds these persistent data.

See in particular Hl2; also Hn1 for expanding allocations.
-/

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

/-- The source, page primitive and body. -/
def Band (θ : Turf) := Ground (Ten ℝ) × Page × Body θ

/-- Add expanding allocations, field and marking knobs. -/
def Album (θ : Turf) := Band θ × Ha.Slots ℝ × Ground (Ten ℝ) × (Hb.Knob → ℝ)

variable {θ : Turf}

instance : AddCommGroup (Band θ) := by unfold Band; infer_instance
instance : Module ℝ (Band θ) :=
  inferInstanceAs (Module ℝ (Ground (Ten ℝ) × Page × Body θ))

instance : AddCommGroup (Album θ) := by unfold Album; infer_instance
instance : Module ℝ (Album θ) :=
  inferInstanceAs (Module ℝ (Band θ × Ha.Slots ℝ × Ground (Ten ℝ) × (Hb.Knob → ℝ)))

namespace Band

def source : Band θ →ₗ[ℝ] Ground (Ten ℝ) := LinearMap.fst ..
def page : Band θ →ₗ[ℝ] Page := (LinearMap.fst ..).comp (LinearMap.snd ..)

def body : Band θ →ₗ[ℝ] Body θ := (LinearMap.snd ..).comp (LinearMap.snd ..)

def u : Band θ →ₗ[ℝ] Ground (Ten ℝ) := Body.u.comp body
def slots : Band θ →ₗ[ℝ] (ℝ → Cusp.Slots θ) := Body.slots.comp body

def tape : Band θ →ₗ[ℝ] Page := (Page.long θ).toLinearMap.comp page

theorem tape_apply (b : Band θ) : b.tape = Page.long θ b.page := rfl

section
variable (f : Ground (Ten ℝ)) (p : Page) (v : Body θ)

def mk : Band θ := (f,p,v)

@[simp] theorem source_mk : (mk f p v).source = f := rfl
@[simp] theorem page_mk : (mk f p v).page = p := rfl
@[simp] theorem body_mk : (mk f p v).body = v := rfl
@[simp] theorem u_mk : (mk f p v).u = v.u := rfl
@[simp] theorem slots_mk : (mk f p v).slots = v.slots := rfl
end

@[ext] theorem ext {a b : Band θ} (hf : a.source = b.source) (hp : a.page = b.page)
    (hb : a.body = b.body) : a = b := Prod.ext hf (Prod.ext hp hb)

def stem (τ : Take θ) (p : Page) : Band θ := mk 0 p (Body.mk τ.u τ.slots)

/-- Plug the data into a fixed station. -/
def take (b : Band θ) (τ : Take θ) : Take θ :=
  {τ with tape := b.tape, u := b.u, slots := b.slots}

/-- Real variation, with repeated tape. -/
def song : Band θ →ₗ[ℝ] Song θ :=
  (source.prod ((LinearMap.pi (fun _ => tape)).prod 0)).prod body

theorem song_eq (b : Band θ) :
    b.song = Song.mk (Drive.mk b.source (fun _ => b.tape) 0) b.body := rfl

@[simp] theorem body_song (b : Band θ) : b.song.body = b.body := rfl

@[simp] theorem drive_song (b : Band θ) :
    b.song.drive = Drive.mk b.source (fun _ => b.tape) 0 := rfl

/-- Twisted variation with the same actual field per probe; wind the tape
by the appropriate twist power on each page. -/
def wind (z : ℂ) : Cx (Band θ) →ₗ[ℂ] Cx (Song θ) where
  toFun b := Cx.ofLinear <|
    let pages := LinearMap.pi (fun k : ℤ => tape.comp (z^k • b).toLinear)
    ((source.comp b.toLinear).prod (pages.prod 0)).prod (body.comp b.toLinear)
  map_add' b c := by
    apply Cx.ext; intro w
    refine Song.ext (Drive.ext (map_add source _ _) ?_ (zero_add _).symm) (map_add body _ _)
    exact funext (fun _ => map_add tape _ _)
  map_smul' x b := by
    apply Cx.ext; intro w
    refine Song.ext (Drive.ext rfl ?_ rfl) rfl
    funext k
    change tape (b (w * z^k * x)) = tape (b (w * x * z^k))
    rw [mul_right_comm]

variable (z : ℂ) (b : Cx (Band θ)) (w : ℂ)

@[simp] theorem body_wind : (wind z b w).body = (b w).body := rfl

@[simp] theorem drive_wind :
    (wind z b w).drive = Drive.mk (b w).source (fun k => tape (b (w * z^k))) 0 := rfl

theorem wind_one : wind 1 b = Cx.map song b := by
  apply Cx.ext; intro w
  exact Song.ext (by simp) rfl

end Band

namespace Album

def band : Album θ →ₗ[ℝ] Band θ := LinearMap.fst ..
def xi : Album θ →ₗ[ℝ] Ha.Slots ℝ := (LinearMap.fst ..).comp (LinearMap.snd ..)
def v : Album θ →ₗ[ℝ] Ground (Ten ℝ) :=
  ((LinearMap.fst ..).comp (LinearMap.snd ..)).comp (LinearMap.snd ..)
def knobs : Album θ →ₗ[ℝ] (Hb.Knob → ℝ) :=
  ((LinearMap.snd ..).comp (LinearMap.snd ..)).comp (LinearMap.snd ..)

section
variable (c : Band θ) (x : Ha.Slots ℝ) (h : Ground (Ten ℝ)) (a : Hb.Knob → ℝ)

def mk : Album θ := (c,x,h,a)

@[simp] theorem band_mk : (mk c x h a).band = c := rfl
@[simp] theorem xi_mk : (mk c x h a).xi = x := rfl
@[simp] theorem v_mk : (mk c x h a).v = h := rfl
@[simp] theorem knobs_mk : (mk c x h a).knobs = a := rfl
end

@[ext] theorem ext {a b : Album θ} (hb : a.band = b.band) (hx : a.xi = b.xi)
    (hv : a.v = b.v) (hk : a.knobs = b.knobs) : a = b :=
  Prod.ext hb (Prod.ext hx (Prod.ext hv hk))

def run (a : Album θ) (r : Run θ) : Run θ :=
  {r with toTake := a.band.take r.toTake, xi := a.xi, v := a.v}

/-! ## Slow columns -/

variable [Keys]

/-- Selected albums:
`zero`: base station.
`beam`: real tangent controls indexed by input directions (amplitude
ignored).
`echo`: response columns for each unit twist and allocator basis input.
`venue`: page support parameter for the campaign.
`R`: outer spectral test radius. -/
class Base where
  zero (e : Cal.Env) : Album e.θ
  beam (e : Cal.Env) : Cue e →ₗ[ℝ] Album e.θ
  echo (e : Cal.Env) (z : ℂ) (i : OKey e) : Cx (Album e.θ)
  venue : Cal.Env → ℝ
  R : Cal.Env → ℝ

variable [Base] (e : Cal.Env)

/-- Desired leading amplitudes. -/
def line : Arc e (Album e.θ) where
  fn p := Base.beam e p
  vel _ v := Base.beam e v
  nil _ z i := Base.echo e z i

/-- Base plus the desired modulation. -/
def guide : Arc e (Album e.θ) where
  fn p := Base.zero e + pulse.σ • Base.beam e p
  vel _ v := pulse.σ • Base.beam e v
  nil _ z i := pulse.σ • Base.echo e z i

theorem grad_guide (p : Hy (Cue e)) (s : Sting e) [UIdx] :
    (guide e).grad p s = pulse.σ • (line e).grad p s := by
  cases s with
  | tangent => rfl
  | nil _ _ b => cases b <;> rfl

end Album

/-! ## Later stages -/

variable [Keys]

/-- Band after exterior continuation in the shrinking chamber, pre-canonicalization. -/
class Next.West where
  arc (e : Cal.Env) : Arc e (Band e.θ)

/-- Approximate arc on the whole shrinking chamber, with canonical extensions. -/
class Piano where
  arc (e : Cal.Env) : Arc e (Band e.θ)

/-- Adjustment to lock the detuning outputs before correction. -/
class CutD where
  tilt (e : Cal.Env) : Tilt e

/-- Exact corrected shrinking station. -/
class FixM where
  arc (e : Cal.Env) : Arc e (Band e.θ)

/-- Fields after exterior continuation in the expanding chamber. -/
class Next.East where
  arc (e : Cal.Env) : Arc e (Ground (Ten ℝ))

/-- Adjustment to lock the allocator outputs. -/
class Door where
  tilt (e : Cal.Env) : Tilt e

/-- Total reparametrization through both adjustments. -/
def Door.input [CutD] [Door] (e : Cal.Env) : Tilt e :=
  (CutD.tilt e).comp (Door.tilt e)

namespace Door

variable [Album.Base] [CutD] [FixM] [Next.East]

/-- The two-sided arc, prior to locking allocator outputs. -/
def frame (e : Cal.Env) : Arc e (Album e.θ) :=
  let west := FixM.arc e
  let east := Next.East.arc e
  let knobs := (Album.guide e).pre (CutD.tilt e)
  { fn p := Album.mk (west.fn p) (knobs.fn p).xi (east.fn p) (knobs.fn p).knobs
    vel p v := Album.mk (west.vel p v) (knobs.vel p v).xi (east.vel p v) (knobs.vel p v).knobs
    nil p z i := Cx.ofLinear <|
      (west.nil p z i).toLinear.prod
      ((Album.xi.comp (knobs.nil p z i).toLinear).prod
        ((east.nil p z i).toLinear.prod (Album.knobs.comp (knobs.nil p z i).toLinear))) }

/-- After locking allocator outputs. -/
def arc [Door] (e : Cal.Env) : Arc e (Album e.θ) :=
  (frame e).pre (tilt e)

end Door

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
