module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Phi.Stack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPhiLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.SeamLaw

/-!
# Chamber-I test signals

Verification Vq. The raw inputs, including tape data and forces, are
"orbits"; no solution or stationarity is presumed. The outputs needed
here are three signals:

* the damped feedback equation, less the force,
* the slot-equation error,
* the remainder proxy test — after subtracting cusp and remainder,
  should get zero.

These are sufficient even for verifying linear impulse responses:
we shall check nonlinear expressions at base values and at base plus
a short step times trial response.

Use `Strand` for both the trial-field triple (field/slots/remainder)
and the signal triple. We will measure signals on the physical
chamber. Their spatial extensions need not be canonical.

This file develops estimates for evaluating signals near a fixed
reference, including box estimates, but not yet the inversion step.

* Data: `Orbit`, `Strand`, and their gauges `Bank.level` and `strings`.
* `Bank` fixes a reference take (and clipping etc. props,
  and a page support radius bound). The time period, scene, damping
  device are throughout held fixed; the tape can vary, as can rates,
  field, slots, forcing and detuning frequency.
* `Bank.signal a` is the orbit test (`a` frequency).
* `Bank.Book`: ordinary reference hypotheses for the estimates here.
  This implies `Firm`, the package with more reference estimates.
* `Bank.Halo`: basic closeness to reference orbit, in particular
  keeping our playback reads in a compact subset of the safe zone.
  `Bank.Link` captures similar closeness of cusp read inputs.
* `BoxHalo.signal`: two-axis estimate.
* `Halo.lip`: Lipschitz estimate.
* `BoxHalo.seat`: cube estimate for correcting to true slots.
* `Book.roll_machine`, `Halo.roll_signal`: time shifts.
* `Book.quiet`, `Quiet.test`: short-step accuracy at exact solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar

open Ultra Ultra.Cross Ground Gauge EAlg Set Filter
open scoped FastInstances Weyl.Fast

abbrev Field := Ground (Ten ℝ)

def Strand (θ : Turf) := Body θ × Field

def Orbit (θ : Turf) := Drive × Strand θ

variable {θ : Turf}

instance : AddCommGroup (Strand θ) := by unfold Strand; infer_instance
instance : Module ℝ (Strand θ) :=
  inferInstanceAs (Module ℝ (Body θ × Field))
instance : AddCommGroup (Orbit θ) := by unfold Orbit; infer_instance
instance : Module ℝ (Orbit θ) :=
  inferInstanceAs (Module ℝ (Drive × Strand θ))

namespace Strand

def body : Strand θ →ₗ[ℝ] Body θ := LinearMap.fst ..
def u : Strand θ →ₗ[ℝ] Field := Body.u.comp body
def q : Strand θ →ₗ[ℝ] (ℝ → Cusp.Slots θ) := Body.slots.comp body
def y : Strand θ →ₗ[ℝ] Field := LinearMap.snd ..

def mk (u : Field) (q : ℝ → Cusp.Slots θ) (y : Field) : Strand θ :=
  (Body.mk u q, y)

variable (f : Field) (v : ℝ → Cusp.Slots θ) (g : Field)

@[simp] lemma u_mk : (mk f v g).u = f := rfl
@[simp] lemma q_mk : (mk f v g).q = v := rfl
@[simp] lemma y_mk : (mk f v g).y = g := rfl

@[ext]
lemma ext {x z : Strand θ} (hu : x.u = z.u) (hq : x.q = z.q)
    (hy : x.y = z.y) : x = z :=
  Prod.ext (Body.ext hu hq) hy

def roll (P : ℝ) (n : ℤ) : Module.End ℝ (Strand θ) where
  toFun x := (Body.shift P n x.body, advance (n*P) x.y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P : ℝ) (n : ℤ) (x : Strand θ)

@[simp] lemma u_roll : (roll P n x).u = advance (n*P) x.u := rfl
@[simp] lemma q_roll : (roll P n x).q = fun t => x.q (t+n*P) := rfl
@[simp] lemma y_roll : (roll P n x).y = advance (n*P) x.y := rfl

end Strand

namespace Orbit

def mk (d : Drive) (s : Strand θ) : Orbit θ := (d, s)

def drive : Orbit θ →ₗ[ℝ] Drive := LinearMap.fst ..
def strand : Orbit θ →ₗ[ℝ] Strand θ := LinearMap.snd ..

def song : Orbit θ →ₗ[ℝ] Song θ :=
  drive.prod (Strand.body.comp strand)

def ofSong (s : Song θ) (y : Field) : Orbit θ :=
  mk s.drive (s.body, y)

def roll (P : ℝ) (n : ℤ) : Module.End ℝ (Orbit θ) :=
  (Drive.shift P n).prodMap (Strand.roll P n)

variable (d : Drive) (f : Strand θ) (x : Orbit θ) (s : Song θ) (g : Field)
  (P : ℝ) (n : ℤ)

@[simp] abbrev u := x.strand.u
@[simp] abbrev q := x.strand.q
@[simp] abbrev y := x.strand.y
@[simp] abbrev force := x.drive.force
@[simp] abbrev tape := x.drive.tape
@[simp] abbrev rates := x.drive.rates

@[simp] lemma drive_mk : (mk d f).drive = d := rfl
@[simp] lemma strand_mk : (mk d f).strand = f := rfl

@[ext]
lemma ext {x z : Orbit θ} (hd : x.drive = z.drive) (hs : x.strand = z.strand) : x = z :=
  Prod.ext hd hs

@[simp] lemma song_ofSong : (ofSong s g).song = s := rfl
@[simp] lemma song_drive : x.song.drive = x.drive := rfl
@[simp] lemma song_body : x.song.body = x.strand.body := rfl

@[simp] lemma drive_roll : (roll P n x).drive = Drive.shift P n x.drive := rfl
@[simp] lemma strand_roll : (roll P n x).strand = Strand.roll P n x.strand := rfl
@[simp] lemma song_roll : (roll P n x).song = Song.shift P n x.song := rfl

end Orbit

/-! ## Gauges -/

def strings (k : ℕ) (T : Set ℝ) : Gauge (Strand θ) :=
  ((Iso k T).prod (ofNorm.cube k T)).prod (Iso k T)

/-- Fixed reference for I estimates. -/
structure Bank (θ : Turf) where
  τ : Take θ
  props : Props
  radius : ℝ

namespace Bank

variable (B : Bank θ)

abbrev pages : Gauge (ℤ → Page) :=
  Cusp.tape θ B.τ.P 0 B.radius

def vol (k : ℕ) (T : Set ℝ) : Gauge Drive :=
  (Iso k T).prod (B.pages.prod ofNorm)

def level (k : ℕ) (T : Set ℝ) : Gauge (Orbit θ) :=
  (B.vol k T).prod (strings k T)

end Bank

variable {k j : ℕ} {T T' : Set ℝ} {B : Bank θ} {R : ℝ}

lemma strings_valid : (strings (θ := θ) k T).Valid :=
  (Iso_valid.prod (ofNorm_valid.cube ..)).prod Iso_valid

lemma pages_valid : B.pages.Valid := Cusp.tape_valid ..

lemma vol_valid : (B.vol k T).Valid :=
  Iso_valid.prod (pages_valid.prod ofNorm_valid)

lemma level_valid : (B.level k T).Valid := vol_valid.prod strings_valid

lemma strings_le {x : Strand θ} (h : strings k T x R) (l : j ≤ k) (s : T' ⊆ T) :
    strings j T' x R :=
  ⟨⟨Iso_mono (Iso_of_le h.1.1 l) s, cube_mono (cube_of_le h.1.2 l) s⟩,
    Iso_mono (Iso_of_le h.2 l) s⟩

lemma level_le {x : Orbit θ} (h : B.level k T x R) (l : j ≤ k) (s : T' ⊆ T) :
    B.level j T' x R :=
  ⟨⟨Iso_mono (Iso_of_le h.1.1 l) s, h.1.2⟩, strings_le h.2 l s⟩

lemma iso_advance {E : Type*} [NormedAddCommGroup E] {f : Ground E}
    (h : Iso k T f R) {p : ℝ} (s : MapsTo (· + p) T' T) :
    Iso k T' (advance p f) R := by
  change ofNorm.cube _ _ (advance p f).uncurry _
  rw [advance_uncurry]
  exact cube_translate h fun _ hz => s hz

lemma strings_roll {x : Strand θ} (h : strings k T x R)
    {P : ℝ} {j : ℤ} (s : MapsTo (· + j * P) T' T) :
    strings k T' (Strand.roll P j x) R :=
  ⟨⟨iso_advance h.1.1 s, cube_translate h.1.2 s⟩, iso_advance h.2 s⟩

lemma level_roll {x : Orbit θ} (h : B.level k T x R)
    {P : ℝ} {j : ℤ} (s : MapsTo (· + j * P) T' T) :
    B.level k T' (Orbit.roll P j x) R := by
  refine ⟨⟨iso_advance h.1.1 s, ?_, h.1.2.2⟩, strings_roll h.2 s⟩
  simpa only [abs_zero, zero_mul, Real.exp_zero, mul_one] using! Cusp.tape_shift h.1.2.1 j

section
variable {r : Hy ℝ} {rel : Hy ℝ → Hy ℝ → Prop} {b : Budget} {D : Hy Box}

lemma strings_g [GRel rel b] {x : Hy (Strand θ)} :
    GBound rel (strings k T) x r ↔
      GBound rel (Iso k T) x.u r ∧
      GBound rel (ofNorm.cube k T) x.q r ∧
      GBound rel (Iso k T) x.y r :=
  ((Iso_valid.prod (ofNorm_valid.cube ..)).evValid.prod_iff Iso_valid.evValid).trans
    (((Iso_valid.evValid.prod_iff (ofNorm_valid.cube ..).evValid).and Iff.rfl).trans and_assoc)

lemma vol_g [GRel rel b] {x : Hy Drive} :
    GBound rel (B.vol k T) x r ↔
      GBound rel (Iso k T) x.force r ∧
      GBound rel B.pages x.tape r ∧
      GBound rel ofNorm x.rates r :=
  (Iso_valid.evValid.prod_iff (pages_valid.prod ofNorm_valid).evValid).trans
    (Iff.rfl.and (pages_valid.evValid.prod_iff ofNorm_valid.evValid))

lemma level_g [GRel rel b] {x : Hy (Orbit θ)} :
    GBound rel (B.level k T) x r ↔
      GBound rel (B.vol k T) x.drive r ∧
      GBound rel (strings k T) x.strand r :=
  vol_valid.evValid.prod_iff strings_valid.evValid

lemma strings_box [GRel rel b] {x : HC (Strand θ)} :
    GBound rel ((strings k T).box D) x r ↔
      GBound rel ((Iso k T).box D) x.u r ∧
      GBound rel ((ofNorm.cube k T).box D) x.q r ∧
      GBound rel ((Iso k T).box D) x.y r :=
  ((Iso_valid.prod (ofNorm_valid.cube ..)).evValid.box_prod_iff Iso_valid.evValid).trans
    (((Iso_valid.evValid.box_prod_iff (ofNorm_valid.cube ..).evValid).and Iff.rfl).trans and_assoc)

lemma vol_box [GRel rel b] {x : HC Drive} :
    GBound rel ((B.vol k T).box D) x r ↔
      GBound rel ((Iso k T).box D) x.force r ∧
      GBound rel (B.pages.box D) x.tape r ∧
      GBound rel (ofNorm.box D) x.rates r :=
  (Iso_valid.evValid.box_prod_iff (pages_valid.prod ofNorm_valid).evValid).trans
    (Iff.rfl.and (pages_valid.evValid.box_prod_iff ofNorm_valid.evValid))

lemma level_box [GRel rel b] {x : HC (Orbit θ)} :
    GBound rel ((B.level k T).box D) x r ↔
      GBound rel ((B.vol k T).box D) x.drive r ∧
      GBound rel ((strings k T).box D) x.strand r :=
  vol_valid.evValid.box_prod_iff strings_valid.evValid

lemma down {x : Hy (Orbit θ)} (h : GBound rel (B.level k T) x r)
    (l : j ≤ k) (s : T' ⊆ T := by exact Subset.rfl) :
    GBound rel (B.level j T') x r :=
  h.map (.of_forall fun _ hg => level_le hg l s)

lemma down_box {x : HC (Orbit θ)} (h : GBound rel ((B.level k T).box D) x r)
    (l : j ≤ k) (s : T' ⊆ T := by exact Subset.rfl) :
    GBound rel ((B.level j T').box D) x r :=
  h.map (.of_forall fun _ hg _ hf => level_le (hg _ hf) l s)

lemma reroll {x : Hy (Orbit θ)} (h : GBound rel (B.level k univ) x r)
    (P : Hy ℝ) (n : Hy ℤ) :
    GBound rel (B.level k univ) (Orbit.roll P n x) r :=
  h.map (.of_forall fun _ hg => level_roll hg (mapsTo_univ ..))

lemma reroll_box {x : HC (Orbit θ)} (h : GBound rel ((B.level k univ).box D) x r)
    (P : Hy ℝ) (n : Hy ℤ) :
    GBound rel ((B.level k univ).box D) (Orbit.roll P n x) r :=
  h.map (.of_forall fun _ hg =>
    box_map hg (Orbit.roll P n) fun _ hx => level_roll hx (mapsTo_univ ..))

end

/-! ## Representative constraints -/

lemma per_add {f g : Field} (h : Per f univ) (e : Per g univ) :
    Per (f+g) univ := by
  intro t ht
  exact (h t ht).add (e t ht)

lemma per_smul {f : Field} (a : ℝ) (h : Per f univ) :
    Per (a • f) univ := by
  intro t ht
  exact fun x k => congrArg (a • ·) (h t ht x k)

structure Thread (c : Ha.Shop) (f : Field) : Prop where
  per : Per f univ
  canon : ∀ t, c.Canon (f t)

variable {c : Ha.Shop} {f g : Field}

lemma Thread.zero : Thread c 0 :=
  ⟨fun _ _ => .zero, fun _ => map_zero _⟩

lemma Thread.add (h : Thread c f) (e : Thread c g) : Thread c (f+g) :=
  ⟨per_add h.per e.per, fun t => (h.canon t).add (e.canon t)⟩

lemma Thread.smul (h : Thread c f) (a : ℝ) : Thread c (a • f) :=
  ⟨per_smul a h.per, fun t => (h.canon t).smul a⟩

lemma Thread.sub (h : Thread c f) (e : Thread c g) : Thread c (f-g) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (e.smul (-1))

lemma Thread.advance (h : Thread c f) (p : ℝ) : Thread c (advance p f) :=
  ⟨fun _ _ => h.per _ trivial, fun _ => h.canon _⟩

structure Mode (x : Orbit θ) : Prop where
  force : Per x.force univ
  u : Thread Ha.shopI x.u
  y : Thread Ha.shopI x.y

variable {x z : Orbit θ}

lemma Mode.zero : Mode (0 : Orbit θ) :=
  ⟨fun _ _ => .zero, .zero, .zero⟩

lemma Mode.add (h : Mode x) (e : Mode z) : Mode (x+z) :=
  ⟨per_add h.force e.force, h.u.add e.u, h.y.add e.y⟩

lemma Mode.smul (h : Mode x) (a : ℝ) : Mode (a • x) :=
  ⟨per_smul a h.force, h.u.smul a, h.y.smul a⟩

lemma Mode.sub (h : Mode x) (e : Mode z) : Mode (x-z) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (e.smul (-1))

lemma Mode.roll (h : Mode x) (P : ℝ) (n : ℤ) : Mode (Orbit.roll P n x) :=
  ⟨fun _ _ => h.force _ trivial, h.u.advance _, h.y.advance _⟩

/-! ## Signals -/

def loopOrbit [Cusp.Engine] (τ : Take θ) : Orbit θ :=
  .mk (.mk 0 (fun _ => τ.tape) τ.rates) (.mk τ.u τ.slots τ.rem)

def tangent [Cusp.Engine] (τ : Take θ) (s : Song θ) : Orbit θ :=
  .ofSong s (τ.drem s)

namespace Bank
open SmoothBranching.Extensions

variable (B : Bank θ)

abbrev loop [Cusp.Engine] : Orbit θ := loopOrbit B.τ

def tip (x : Orbit θ) : Cusp.Input θ :=
  (x.rates, B.τ.setup.localS, x.u, x.q)

/-- The indicated frequency and orbit; placeholder page. -/
def build (a : ℝ) (x : Orbit θ) : Take θ :=
  { B.τ with k := a, rates := x.rates, u := x.u, slots := x.q }

variable [Cusp.Engine]

def cusp (x : Orbit θ) : Field :=
  (B.tip x).play B.τ.cut B.τ.P x.tape

def slack (x : Orbit θ) : Field := x.u - B.cusp x - x.y

def signal (a : ℝ) (x : Orbit θ) : Strand θ :=
  .mk ((B.build a x).cF B.props - x.force) (B.tip x).err (B.slack x)

structure Book : Prop extends B.τ.Playing 0 where
  radius : 0 < B.radius
  pages : B.pages.mem B.loop.tape
  ready : Ha.Ready B.props.γ Ha.ki B.τ.u

structure Firm : Prop extends B.Book where
  level : (B.level (bar θ 890) univ).mem B.loop
  mode : Mode B.loop
  roll (j : ℤ) : Orbit.roll B.τ.P j B.loop = B.loop

structure Halo (x : Hy (Orbit θ)) : Prop where
  close : x - B.loop ≺₀g[B.level (bar θ 10) univ] 1
  mode : Ev (Mode x)

/-- A level of control sufficient for using cusp playback estimates. -/
structure Link (T : Set ℝ) (i : Hy (Cusp.Input θ)) : Prop where
  raw : Ev (Cusp.Raw T i)
  hush : Cusp.Hush T (i - B.τ.tip)

structure BoxHalo (D : Hy Box) (x : HC (Orbit θ)) : Prop where
  corner (v : Hy (Finset ℕ)) : Ev (v ⊆ D.axes) → B.Halo (vertex v x)

variable {B} {x z : Hy (Orbit θ)}

omit [Cusp.Engine] in
lemma fixed_bound {E : Type*} {p : Gauge E} {v : E} (h : p.mem v) :
    v ≲g[p] 1 :=
  (GBound.of_ball (.of_forall h.choose_spec)).trans_base (.const _)

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
set_option synthInstance.maxSize 2048

namespace Book

variable (h : B.Book)
include h

lemma right (n : ℕ) : B.τ.setup.RightI n B.τ.P :=
  h.studio.setup.of_le le_top

lemma equipped (n : ℕ) : Light.Equipped n (-1) B.τ.setup :=
  Light.equipped_i (h.right n)

lemma localS (n : ℕ) (T : Set ℝ) :
    (Iso n T).mem B.τ.setup.localS :=
  let ⟨_, e⟩ := (h.right n).smooth.localS.iso h.periodic.s h.pos
  ⟨_, Iso_mono e (subset_univ _)⟩

lemma raw (T : Set ℝ) : Cusp.Raw T B.τ.tip :=
  ⟨h.reg.base.mono (subset_univ _), (h.slots.of_le (by unfold Turf.xt; upar at h.valid.tower)).mono
    (subset_univ _)⟩

end Book

omit [Cusp.Engine] in
lemma buf_margin (hv : θ.Valid) :
    Cusp.buffer θ + 8 ≤ bar θ 1 ∧ 8 ≤ Cusp.buffer θ := by
  unfold Cusp.buffer Cusp.N
  upar at hv.tower

lemma Book.ready_x [Ha.ClipAPI] (h : B.Book) (g : B.Halo x) :
    Ev (Ha.Ready B.props.γ Ha.ki x.u) :=
  Light.ready_near (n := bar θ 10) (u := B.τ.u) (isCompact_rad_le _)
    (continuous_iff_continuousAt.mpr fun _ => (h.smooth.at trivial).continuousAt)
    h.period h.pos h.ready (strings_g.mp (level_g.mp g.close).2).1

lemma Book.link (h : B.Book)
    (hu : x.u - B.τ.u ≺₀g[Iso (bar θ 10) univ] 1)
    (hq : x.q - B.τ.slots ≺₀g[ofNorm.cube (bar θ 10) univ] 1)
    (hr : x.rates - B.τ.rates ≺₀g[ofNorm] 1) :
    B.Link T (B.tip x) := by
  have l : Cusp.buffer θ + 1 ≤ bar θ 10 := by
    upar at h.valid.tower [(buf_margin h.valid).1]
  have lq : 2+1 ≤ bar θ 10 := by upar at h.valid.tower
  constructor
  · have ht := h.raw T
    filter_upwards [hu.mem, hq.mem] with i hu hq
    refine ⟨⟨ht.reg.s, ?_⟩, fun t hm => ?_⟩
    · have c := Iso_class (Iso_of_le hu.choose_spec l) isOpen_univ
      simpa only [show B.τ.tip.u = B.τ.u from rfl, sub_add_cancel] using! (c.mono (subset_univ T)).add ht.reg.u
    · have c := (cube_contDiffOn (cube_of_le hq.choose_spec lq) isOpen_univ).contDiffAt
        (x := t) Filter.univ_mem
      have e : x.q - B.τ.slots + B.τ.tip.q = (B.tip x).q := sub_add_cancel ..
      rw [← e]
      exact c.add (ht.qclass t hm)
  exact ⟨Budget.little_base.mp (gbound_ofNorm_iff.mp hr),
    Iso_evValid.zero.congr (.of_forall (sub_self _).symm),
    (hu.iso_of_le (by omega)).iso_mono (.of_forall fun _ => trivial),
    hq.map (.of_forall fun _ g => cube_mono (cube_of_le g (by omega)) (subset_univ _))⟩

lemma Halo.link (g : B.Halo x) (h : B.Book) :
    B.Link T (B.tip x) :=
  let a := strings_g.mp (level_g.mp g.close).2
  h.link a.1 a.2.1 (vol_g.mp (level_g.mp g.close).1).2.2

lemma Book.small_dim {D : Hy Box} (h : B.Book) (hd : Ev (D.dim ≤ 2)) :
    Ev (D.dim ≤ θ.B) :=
  hd.mono fun h' => h'.trans (by upar at h.valid.tower)

section Like
variable [Cusp.FieldBoxAPI] {i : Hy (Cusp.Input θ)}

lemma Link.like (g : B.Link T i) (h : B.Book) (ht : Span T) :
    Cusp.Like T i B.τ.tip := by
  let base := B.τ.tip
  let j : HC (Cusp.Input θ) := quad base i base i
  have r : i.r - base.r ≺₀g[ofNorm] 1 :=
    gbound_ofNorm_iff.mpr (Budget.little_base.mpr g.hush.r)
  have ul : (Iso (Cusp.buffer θ) T).mem base.u :=
    ⟨_, Iso_mono (Iso_of_le h.sound.choose_spec (by
      unfold Turf.sound; upar at h.valid.tower [(buf_margin h.valid).1])) (subset_univ _)⟩
  have ql : (ofNorm.cube 2 T).mem base.q :=
    ⟨_, cube_mono (cube_of_le h.pitch.choose_spec (by
      unfold Turf.pitch Turf.sound Turf.cash; upar at h.valid.tower)) (subset_univ _)⟩

  have rs := flat_shrink (q := j.r) ofNorm_valid Step.one ⟨_, le_rfl⟩ r
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
  have ss := flat_shrink (q := j.s) Iso_valid Step.one (h.localS _ _) g.hush.s
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
  have us := flat_shrink (q := j.u) Iso_valid Step.one ul g.hush.u
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
  have qs := flat_shrink (q := j.q) (ofNorm_valid.cube ..) Step.one ql g.hush.q
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
  obtain ⟨d, rs, ss, us, qs, sd, td⟩ := (rs.and (ss.and (us.and (qs.and (shrink_ty _))))).exists
  have sized : Cusp.Sized .base (two d 1) T (Cusp.buffer θ) 2 j 1 := ⟨⟨rs, ss, us⟩, qs⟩
  have b := Cusp.FieldBoxAPI.lens (i := j) h.valid (h.small_dim (.of_forall le_rfl)) ht
    (g.raw.mono fun hg => Cross.all (h.raw T).reg hg.reg (h.raw T).reg hg.reg)
    (k := 0) (sized.of_le (by omega) (by decide))
  intro t hm
  apply Budget.little_base.mp
  apply gbound_ofNorm_iff.mp
  have e := ((ofNorm_valid.cube ..).evValid.unscale sd.ne).mp (b.horizontal sd)
  simp only [mul_one] at e
  exact (e.cube_apply hm).trans_rel td.little

lemma Book.sleeve (h : B.Book) {D : Hy Box} {i : HC (Cusp.Input θ)} (ht : Span T)
    (link : ∀ v : Hy (Finset ℕ), Ev (v ⊆ D.axes) → B.Link T (vertex v i)) :
    Cusp.Sleeve D T B.τ.cut i :=
  ((h.reg.sleeve_univ (h.slots.of_le (Nat.zero_le _)) h.pos h.periodic D).mono
    (subset_univ T)).of_like fun v hv => (link v hv).like h ht

lemma Link.well (g : B.Link T i) (h : B.Book) (ht : Span T) :
    Ev (i.Well B.τ.cut T) :=
  ((h.sleeve (D := Box.unit ∅) (i := i) ht (fun _ _ => g)).visor.well ht.nonempty).mono
    fun w => w.vertex (Finset.empty_subset _)

lemma Link.reg (g : B.Link T i) (h : B.Book) (ht : Span T) :
    Ev (i.Reg B.τ.cut T) :=
  filter_all _i => ⟨¡(g.well h ht), (¡(g.raw)).reg⟩

end Like

omit [Cusp.Engine] in
lemma enlarge {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Hy (Gauge E)} (hp : EvValid p) {x y : Hy E}
    (hx : x - y ≺₀g[p] 1) (hy : y ≲g[p] 1) :
    x ≲g[p] 1 :=
  (hp.add hx.bound hy).congr (.of_forall (sub_add_cancel ..))

lemma Halo.level (g : B.Halo x) (h : B.Firm) :
    x ≲g[B.level (bar θ 10) univ] 1 :=
  enlarge level_valid.evValid g.close (down (fixed_bound h.level)
    (by upar at h.valid.tower))

lemma Firm.halo (h : B.Firm) : B.Halo B.loop :=
  ⟨level_valid.evValid.zero.congr (.of_forall (sub_self _).symm), .of_forall h.mode⟩

lemma Halo.add (g : B.Halo x) (hz : z ≺₀g[B.level (bar θ 10) univ] 1)
    (m : Ev (Mode z)) :
    B.Halo (x + z) :=
  ⟨(level_valid.evValid.add g.close hz).congr (.of_forall (by intro; abel)),
    filter_all _i => (¡(g.mode)).add ¡m⟩

lemma Halo.path (g : B.Halo x) {r : Hy ℝ} (hr : r ≺₀ 1)
    (hz : z ≲g[B.level (bar θ 10) univ] 1) (m : Ev (Mode z)) :
    B.Halo (x + r • z) :=
  g.add (by simpa only [mul_one] using level_valid.evValid.smul_left
              (Budget.little_base.mpr hr) hz) (m.mono fun m => m.smul _)

lemma Halo.roll (g : B.Halo x) (h : B.Firm) (n : Hy ℤ) :
    B.Halo (Orbit.roll B.τ.P n x) :=
  ⟨(reroll g.close B.τ.P n).congr (.of_forall (by intro; rw [map_sub, h.roll])),
    g.mode.mono fun m => m.roll ..⟩

lemma Halo.congr (g : B.Halo x) (e : Ev (x = z)) : B.Halo z :=
  ⟨g.close.congr (e.mono fun h => by rw [h]), filter_all _i => ¡e ▸ ¡(g.mode)⟩

variable {D : Hy Box} {m : HC (Orbit θ)}

omit [Cusp.Engine] in
lemma at_box {p : HC Prop} (h : ∀ v : Hy (Finset ℕ), Ev (v ⊆ D.axes) → Ev (vertex v p)) :
    Ev (D.At p) := by
  simp only [Box.At, onCube_iff]
  exact ev_forall.mpr fun v => ev_imp.mpr (h v)

lemma BoxHalo.mode (g : B.BoxHalo D m) : Ev (D.At (Mode m)) :=
  at_box fun v hv => (g.corner v hv).mode

lemma BoxHalo.roll (g : B.BoxHalo D m) (h : B.Firm) (n : Hy ℤ) :
    B.BoxHalo D (Orbit.roll B.τ.P n m) :=
  ⟨fun v hv => (g.corner v hv).roll h n⟩

omit [Cusp.Engine] in
lemma four {a b : Hy ℝ} {v : Hy (Finset ℕ)} (hv : Ev (v ⊆ (two a b).axes)) :
    Ev (∅ = v) ∨ Ev ({0} = v) ∨ Ev ({1} = v) ∨ Ev ({0, 1} = v) := by
  rw [← ev_or, ← ev_or, ← ev_or]
  have he : ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  refine hv.mono fun h => ?_
  have h : v ∈ ({0, 1} : Finset ℕ).powerset := Finset.mem_powerset.mpr h
  simpa only [he, Finset.mem_insert, Finset.mem_singleton, eq_comm] using h

lemma BoxHalo.two {a b : Hy ℝ}
    (h : B.Halo (c00 m)) (i : B.Halo (c10 m)) (j : B.Halo (c01 m)) (k : B.Halo (c11 m)) :
    B.BoxHalo (two a b) m := by
  constructor
  intro v hv
  rcases four hv with e|e|e|e
  · exact h.congr (e.mono fun eq => by rw [← eq]; rfl)
  · exact i.congr (e.mono fun eq => by rw [← eq]; rfl)
  · exact j.congr (e.mono fun eq => by rw [← eq]; rfl)
  · exact k.congr (e.mono fun eq => by rw [← eq]; rfl)

/-! ## Box estimates -/

lemma Book.sized (h : B.Book)
    (hm : m ≲g[(B.level k T).box D] 1) :
    Cusp.Sized .base D T k k (B.tip m) 1 :=
  let l := level_box.mp hm
  let v := vol_box.mp l.1
  let s := strings_box.mp l.2
  ⟨⟨v.2.2, (fixed_bound (h.localS _ _)).const_box Iso_evValid D, s.1⟩, s.2.1⟩

lemma BoxHalo.sleeve [Cusp.FieldBoxAPI] (g : B.BoxHalo D m) (h : B.Book) (ht : Span T) :
    Cusp.Sleeve D T B.τ.cut (B.tip m) :=
  h.sleeve ht fun v hv => (g.corner v hv).link h

lemma BoxHalo.raw (g : B.BoxHalo D m) (h : B.Book) :
    Ev (D.At (Cusp.Raw T (B.tip m))) :=
  at_box fun v hv => ((g.corner v hv).link h).raw

section
omit [Cusp.Engine]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma chord_cube {f g : ℝ → E} (h : ofNorm.cube (k+1) univ f R)
    (hg : ∀ t, HasDerivAt f (g t) t) : ofNorm.cube k univ g R := by
  have d : ofNorm.cube k univ (fderiv ℝ f) R := by
    refine cube_ofNorm_iff.mpr ⟨h.1, ?_⟩
    simpa only [div_one] using (cube_ofNorm_iff.mp h).2.deriv
      zero_lt_one zero_lt_one isOpen_univ (fun t _ => (hg t).differentiableAt)
  rw [show g = deriv f from funext fun t => (hg t).deriv.symm, ← one_mul R]
  refine cube_map (ContinuousLinearMap.apply ℝ E (1:ℝ))
    ⟨zero_le_one, fun L _ hL => ?_⟩ d
  exact (L.le_opNorm _).trans (by rw [norm_one, mul_one, one_mul];exact hL)

lemma chord_box {f : Cu (ℝ → E)} {D : Box}
    (h : (ofNorm.cube (k+1) univ).box D f R) (hg : D.At (Differentiable ℝ f)) :
    (ofNorm.cube k univ).box D (deriv f) R :=
  fun _ hv => chord_cube (h _ hv)
    (hv.coeff_rel (fun u v : ℝ → E => ∀ t, HasDerivAt u (v t) t)
      (fun h g t => (h t).sub (g t)) (fun h r t => (h t).const_smul r)
      (fun _ e t => (hg e t).hasDerivAt))

end

lemma Book.play [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] (h : B.Book)
    (ht : Span T) (hd : Ev (D.dim ≤ 2))
    {i : HC (Cusp.Input θ)}
    (link : ∀ v : Hy (Finset ℕ), Ev (v ⊆ D.axes) → B.Link T (vertex v i))
    (hi : Cusp.PlaysBound .base D T (k+2) k i 1)
    {p : HC (ℤ → Page)} {r : Hy ℝ} (hp : p ≲g[B.pages.box D] r)
    (hk : j + k + 8 ≤ θ.S) :
    i.play B.τ.cut B.τ.P p ≲g[(Rg j k T).box D] r ∧
    i.play B.τ.cut B.τ.P p ≲g[(Iso k T).box D] r :=
  Cusp.PlaybackAPI.play h.valid ht h.pos h.radius (.zero _) hd
    ⟨le_rfl, by norm_num, by
      push_cast
      have l : (j : ℝ) + k + 8 ≤ θ.S := by exact_mod_cast hk
      linarith only [l]⟩
    (h.sleeve ht link).visor hi hp

lemma BoxHalo.box_cusp [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] (g : B.BoxHalo D m)
    (h : B.Book) (hd : Ev (D.dim ≤ 2))
    (hm : m ≲g[(B.level (k+2) univ).box D] 1) (l : j + k + 8 ≤ θ.S) :
    B.cusp m ≲g[(Rg j k univ).box D] 1 ∧
    B.cusp m ≲g[(Iso k univ).box D] 1 :=
  h.play .univ hd (fun v hv => (g.corner v hv).link h)
    ((h.sized hm).of_le le_rfl (by omega)).playsBound
    (vol_box.mp (level_box.mp hm).1).2.1 l

lemma BoxHalo.box_err [Cusp.FieldBoxAPI] (g : B.BoxHalo D m)
    (h : B.Book) (hd : Ev (D.dim ≤ 2))
    (hm : m ≲g[(B.level (k + Cusp.buffer θ) univ).box D] 1) :
    (B.tip m).err ≲g[(ofNorm.cube k univ).box D] 1 := by
  have raw := g.raw (T := univ) h
  have fld := Cusp.FieldBoxAPI.field h.valid (h.small_dim hd) .univ
    (g.sleeve h .univ).focused (raw.mono fun w _ e => (w e).reg)
    ((h.sized hm).of_le le_rfl (by omega))
  apply ((ofNorm_valid.cube ..).evValid.box D).sub _ fld
  exact ((h.sized hm).of_le le_rfl
    (show k+1 ≤ _ from Nat.add_le_add_left (le_trans (by decide) (buf_margin h.valid).2) _)).q.map
      (raw.mono fun w _ hb => chord_box hb
        fun _ e t => ((w e).qclass _ trivial).differentiableAt (by decide))

lemma Book.beam_eq (h : B.Book) (a : ℝ) (x : Orbit θ) :
    (B.build a x).cF B.props =
      Light.beam B.props.γ B.τ.damp (-1) B.τ.setup a 0 x.u := by
  change (Ha.clip _).eval B.τ.scene _ + _ = _
  rw [h.shrink]
  rfl

section
variable [RegAPI] [Micro.MoserAPI] [Ha.Wiring.API] [Ha.ClipAPI] [He.DampAPI] {a : Hy ℝ}

lemma BoxHalo.box_beam (g : B.BoxHalo D m)
    (h : B.Book) (ha : a⁻¹ ≲ 1) (hd : Ev (D.dim = 2))
    (hm : m ≲g[(B.level (k+7) univ).box D] 1) :
    (B.build a m).cF B.props ≲g[(Iso k univ).box D] 1 ∧
    Ev (D.At (((B.build a m).cF B.props).Per univ)) := by
  simp only [h.beam_eq]
  exact (h.equipped _).box_beam _ h.studio.damp h.pos hd ha
    ((Ha.Wiring.slots_ev.box D).zero) (strings_box.mp (level_box.mp hm).2).1
    (g.mode.mono fun w _ e => (w e).u.per)

variable [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]

theorem BoxHalo.signal (g : B.BoxHalo D m)
    (h : B.Book) (ha : a⁻¹ ≲ 1) (hd : Ev (D.dim = 2))
    (hm : m ≲g[(B.level (k + Cusp.buffer θ) univ).box D] 1)
    (hk : k + 8 ≤ θ.S) :
    B.signal a m ≲g[(strings k univ).box D] 1 :=
  let l := level_box.mp (down_box hm (Nat.le_add_right ..))
  let v := strings_box.mp l.2
  let ev := Iso_valid (k := k) (T := univ) (E := Ten ℝ)
  let e := ev.evValid.box D
  have b := (buf_margin h.valid).2
  strings_box.mpr ⟨e.sub (g.box_beam h ha hd (down_box hm (by omega))).1
    (vol_box.mp l.1).1, g.box_err h (hd.mono le_of_eq) hm,
    e.sub (e.sub v.1 (g.box_cusp h (hd.mono le_of_eq)
      (down_box hm (by omega)) (j := 0) (by omega)).2) v.2.2⟩

lemma Halo.lip (g : B.Halo x) (g' : B.Halo z)
    (h : B.Firm) (ha : a⁻¹ ≲ 1) {r : Hy ℝ} (hr : Step r)
    (e : x - z ≲g[B.level (bar θ 10) univ] r) :
    B.signal a x - B.signal a z ≲g[strings (bar θ 1) univ] r := by
  let q : HC (Orbit θ) := quad z x z x
  have bh : B.BoxHalo (two r 1) q := .two g' g g' g
  have ev := level_valid (B := B) (k := bar θ 10) (T := univ)
  have hl : q ≲g[(B.level (bar θ 10) univ).box (two r 1)] 1 :=
    ev.evValid.from_quad hr Step.one (g'.level h) ((ev.evValid.unscale hr.ne).mpr
      (by simpa only [mul_one]))
      (by simp only [sub_self, smul_zero]; exact ev.evValid.zero)
      (by simp only [sub_self, smul_zero]; exact ev.evValid.zero)
  have m := bh.signal h.toBook ha (.of_forall rfl)
    (down_box hl (show bar θ 1 + Cusp.buffer θ ≤ _ by
      upar at h.valid.tower [(buf_margin h.valid).1]))
    (by upar at h.valid.tower)
  simpa only [mul_one] using! (strings_valid.evValid.unscale hr.ne).mp (m.horizontal hr)

end

/-! ## Support and canonicity -/

def Clear (B : Bank θ) (t : ℝ) (x : V 3) : Prop :=
  rad x < 0.12 ∧ tx t x ∉ B.τ.setup.locus ∧
    (t ∉ tsupport B.τ.damp.pulse ∨ x ∉ tsupport B.τ.damp.pad)

omit [Cusp.Engine] in
private lemma tube {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (ht : IsCompact T) {K : Set F} (hk : IsCompact K)
    {s : Set ((ℝ × E) × F)} (hs : IsOpen s) {u : ℝ → E} (hc : Continuous u)
    (h : ∀ t ∈ T, ∀ x ∈ K, ((t, u t), x) ∈ s) :
    ∃ δ > 0, ∀ t ∈ T, ∀ q : E, dist q (u t) ≤ δ →
      ∀ x ∈ K, ((t, q), x) ∈ s := by
  obtain ⟨δ, p, e⟩ := ((ht.image (continuous_id.prodMk hc)).prod hk)
    |>.exists_cthickening_subset_open hs (by
      rintro ⟨_, x⟩ ⟨⟨t, ht, rfl⟩, hx⟩
      exact h t ht x hx)
  refine ⟨δ, p, fun t ht q hq x hx => e (Metric.mem_cthickening_of_dist_le
    _ ((t, u t), x) _ _ ⟨⟨t, ht, rfl⟩, hx⟩ ?_)⟩
  simpa only [Prod.dist_eq, dist_self, max_le_iff] using And.intro (And.intro p.le hq) p.le

lemma Book.clear (h : B.Book) (ht : IsCompact T) :
    ∃ δ > 0, ∀ t ∈ T, ∀ q : Cusp.Slots θ, dist q (B.τ.slots t) ≤ δ →
      ∀ x ∈ Metric.closedBall 0 B.τ.cut, B.Clear t (q.frame.X x) := by
  let f (p : (ℝ × Cusp.Slots θ) × V 3) := p.1.2.frame.X p.2
  have c : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Frame.Slot.cd_X (k := 0) contDiffAt_fst.snd.fst contDiffAt_snd).continuousAt
  obtain ⟨_, _, htm⟩ := h.studio.setup.timed
  have op : IsOpen {p : (ℝ × Cusp.Slots θ) × V 3 | B.Clear p.1.1 (f p)} :=
    (isOpen_lt (continuous_rad.comp c) continuous_const).inter
      ((htm.isClosed_locus.isOpen_compl.preimage (continuous_fst.fst.tx c)).inter
        (((isClosed_tsupport B.τ.damp.pulse).isOpen_compl.preimage continuous_fst.fst).union
          ((isClosed_tsupport B.τ.damp.pad).isOpen_compl.preimage c)))
  have cc : Continuous B.τ.slots :=
    continuous_iff_continuousAt.mpr fun _ => (h.slots _ trivial).continuousAt
  exact tube ht (isCompact_closedBall ..) op cc (fun t _ x hx => h.foot t trivial _ ⟨x, hx, rfl⟩)

variable {i : Hy (Cusp.Input θ)}

omit [Cusp.Engine] in
lemma Link.dist (g : B.Link T i) {δ : ℝ} (p : 0 < δ) :
    Ev (∀ t ∈ T, dist (i.q t) (B.τ.slots t) ≤ δ) := by
  obtain ⟨_, h, hδ⟩ := g.hush.q
  filter_upwards [h, Budget.little_base.mp hδ p] with j h e
  rw [abs_one, mul_one] at e
  exact fun t ht => by
    rw [dist_eq_norm]
    exact (show ‖_‖ ≤ _ from cube_apply h ht).trans ((le_abs_self _).trans e)

lemma Link.foot (h : B.Book) {a : Hy ℝ} (g : B.Link T (B.tip x)) (ht : IsCompact T) :
    Ev ((B.build a x).Foot T) :=
  let ⟨_, p, c⟩ := h.clear ht
  (g.dist p).mono fun d t ht _ ⟨y, hy, e⟩ => e ▸ c t ht _ (d t ht) y hy

lemma Link.rad (g : B.Link T i) (h : B.Book) :
    Ev (∀ t ∈ T, ∀ x ∈ i.footprint B.τ.cut t, rad x < 0.12) := by
  obtain ⟨_, p, c⟩ := h.clear (T := Icc 0 B.τ.P) isCompact_Icc
  refine (g.dist p).mono ?_
  rintro _ d t ht _ ⟨y, hy, rfl⟩
  have s := h.period_slots.image_Icc h.pos 0
  rw [zero_add] at s
  obtain ⟨u, hu, e⟩ := s.superset (mem_range_self t)
  exact (c u hu (i.q t) (by rw [e]; exact d t ht) y hy).1

lemma Link.thread [Ha.PanelAPI] {i : Hy (Cusp.Input θ)} (g : B.Link univ i)
    (h : B.Book) {u : Hy Field} (f : Ev (i.Foot B.τ.cut univ u))
    (m : Ev ((Iso 8 univ).mem u)) :
    Ev (Thread Ha.shopI u) := by
  filter_upwards [g.rad h, f, m] with _ r f m
  refine ⟨f.per, fun t => (Ha.PanelAPI.fitsOnI Span.univ m f.per
    (Iso_class (Iso_of_le m.choose_spec (by decide)) isOpen_univ)
    ?_ t trivial).1.1⟩
  intro t ht x hx hr
  rw [Ha.cube, Metric.mem_closedBall, dist_zero_right] at hx
  exact f.small t ht x (hx.trans (by norm_num)) fun hm =>
    (hr.trans (r t ht x hm)).not_ge (by norm_num)

section

variable [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.EmitAPI] [Ha.PanelAPI]

omit [Cusp.PlaybackAPI] in
lemma Link.thread_play (g : B.Link univ i) (h : B.Book)
    {p : Hy (ℤ → Page)} (m : Ev ((Iso 8 univ).mem (i.play B.τ.cut B.τ.P p))) :
    Ev (Thread Ha.shopI (i.play B.τ.cut B.τ.P p)) :=
  g.thread h ((g.well h .univ).mono fun w => (Cusp.EmitAPI.foot h.valid h.pos w 0 p 0).1) m

lemma Halo.slack (g : B.Halo x) (h : B.Firm) :
    Ev (Thread Ha.shopI (B.slack x)) := by
  let d : Hy Box := two 1 1
  have bg : B.BoxHalo d x := ⟨fun _ _ => g⟩

  have m := (bg.box_cusp h.toBook (.of_forall le_rfl)
    ((down (j := 8+2) (g.level h) (by upar at h.valid.tower)).const_box
      level_valid.evValid d)
    (j := 0) (by upar at h.valid.tower)).2.vertex (s := ∅) (.of_forall (by intro _; exact Finset.empty_subset _))
  have t := (g.link h.toBook).thread_play h.toBook m.mem
  exact filter_all _i => ((¡(g.mode)).u.sub ¡t).sub (¡(g.mode)).y

end

/-! ## Reference estimates -/

lemma Link.play_iso [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]
    (g : B.Link univ i) (h : B.Book) (hu : i.u ≲g[Iso (k+2) univ] 1)
    (hq : i.q ≲g[ofNorm.cube k univ] 1)
    {p : Hy (ℤ → Page)} (hp : p ≲g[B.pages] 1) (l : k + 8 ≤ θ.S) :
    i.play B.τ.cut B.τ.P p ≲g[Iso k univ] 1 :=
  have r : i.r ≲g[ofNorm] 1 :=
    enlarge ofNorm_valid.evValid
      (gbound_ofNorm_iff.mpr (Budget.little_base.mpr g.hush.r)) (fixed_bound ⟨_, le_rfl⟩)
  (h.play (D := two 1 1) (j := 0) (i := i) .univ (.of_forall le_rfl)
    (fun _ _ => g)
    ⟨r.const_box ofNorm_valid.evValid _, hu.const_box Iso_evValid _,
      hq.const_box (ofNorm_valid.cube ..).evValid _⟩
    (hp.const_box pages_valid.evValid _) (by omega)).2.vertex
    (s := ∅) (.of_forall (by intro _; exact Finset.empty_subset _))

omit [Cusp.Engine] in
lemma shift_tip (periodic : B.τ.tip.Periodic B.τ.P) (x : Orbit θ) (j : ℤ) :
    B.tip (Orbit.roll B.τ.P j x) = (B.tip x).shift (j*B.τ.P) :=
  Prod.ext rfl (Prod.ext (funext (periodic.s.int_mul j)).symm rfl)

lemma roll_loop [Cusp.EmitAPI] {τ : Take θ} (h : τ.Basic) (j : ℤ) :
    Orbit.roll τ.P j (loopOrbit τ) = loopOrbit τ := by
  have pu := h.period.int_mul j
  have pq := h.period_slots.int_mul j
  have pc : Function.Periodic τ.cusp (j*τ.P) := by
    have pe : τ.tip.Periodic (j*τ.P) := ⟨h.periodic.s.int_mul j, pu, pq⟩
    obtain ⟨_, r, tape⟩ := h.tape
    intro t
    have e := Cusp.EmitAPI.shift h.valid h.pos (Cusp.fed_const r tape) j
      (h.reg.view (t := t + j*τ.P) trivial)
    rw [pe.shift_eq] at e
    exact e.symm
  exact Orbit.ext (Drive.ext rfl rfl rfl)
    (Strand.ext (funext pu) (funext pq) (funext (pu.sub pc)))

lemma Book.link_self (h : B.Book) :
    B.Link univ B.τ.tip :=
  h.link (x := B.loop)
    (Iso_evValid.zero.congr (.of_forall (sub_self _).symm))
    ((ofNorm_valid.cube ..).evValid.zero.congr (.of_forall (sub_self _).symm))
    (ofNorm_valid.evValid.zero.congr (.of_forall (sub_self _).symm))

section
variable [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.EmitAPI] [Ha.PanelAPI]

lemma Book.firm (h : B.Book) : B.Firm := by
  let k := bar θ 890
  have u : B.τ.u ≲g[Iso (k+2) univ] 1 :=
    (fixed_bound h.sound).iso_of_le (by unfold k Turf.sound; upar at h.valid.tower)

  have q : B.τ.slots ≲g[ofNorm.cube k univ] 1 :=
    fixed_bound ⟨_, cube_of_le h.pitch.choose_spec (by
      unfold k Turf.pitch Turf.sound Turf.cash; upar at h.valid.tower)⟩
  have c := h.link_self.play_iso h u q (fixed_bound h.pages) (by unfold k; upar at h.valid.tower)
  have w : B.τ.u ≲g[Iso k univ] 1 := u.iso_of_le (by omega)
  have l : B.loop ≲g[B.level k univ] 1 :=
    level_g.mpr ⟨vol_g.mpr ⟨Iso_evValid.zero, fixed_bound h.pages, fixed_bound ⟨_, le_rfl⟩⟩,
      strings_g.mpr ⟨w, q, Iso_evValid.sub w c⟩⟩
  have m : Thread Ha.shopI B.τ.u :=
    ⟨h.per, fun t => (h.fits _ trivial).1.1⟩
  have mc := h.link_self.thread_play h ((c.iso_of_le (by unfold k; upar at h.valid.tower)).mem)
  exact ⟨h, l.mem.exists.choose_spec, ⟨fun _ _ => .zero, m, m.sub mc.exists.choose_spec⟩,
    roll_loop h.toBasic⟩

end

/-! ## Correcting to genuine slots on a slab

Though tests ask only for approximate slot equations, to use the high
regularity estimate for the cusp part after applying the paradifferential
operator we really do need *exact* slot dynamics: a slot error can
affect coefficients of low gain in the packet expansion.
-/

omit [Cusp.Engine] in
lemma Link.set {q : Hy (ℝ → Cusp.Slots θ)} (g : B.Link T i)
    (hq : Ev ((i.setQ q).QClass 2 T))
    (e : q - i.q ≺₀g[ofNorm.cube 2 T] 1) :
    B.Link T (i.setQ q) :=
  ⟨filter_all _i => ⟨⟨(¡(g.raw)).reg.s, (¡(g.raw)).reg.u⟩, ¡hq⟩,
    g.hush.r, g.hush.s, g.hush.u,
    ((ofNorm_valid.cube ..).evValid.add e g.hush.q).congr
      (.of_forall (sub_add_sub_cancel ..))⟩

omit [Cusp.Engine] in
lemma Link.congr {j : Hy (Cusp.Input θ)} (g : B.Link T i) (e : Ev (i = j)) :
    B.Link T j :=
  ⟨filter_all _i => ¡e ▸ ¡(g.raw),
    (fun _ p => filter_all _i => by change |‖(j - B.τ.tip).r‖| ≤ _; rw [← ¡e]; exact ¡(g.hush.r p)),
    g.hush.s.congr (e.mono fun h => by rw [h]), g.hush.u.congr (e.mono fun h => by rw [h]),
    g.hush.q.congr (e.mono fun h => by rw [h])⟩

section
def patch (x : Orbit θ) (q : ℝ → Cusp.Slots θ) : Orbit θ :=
  .mk x.drive (.mk x.u q x.y)

variable [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]

/-- Playback after patching is close at the *vertex*. The error bound
takes two time derivatives (we need to apply a wave operator). -/
lemma Halo.patch_play (g : B.Halo x) (h : B.Firm) (ht : Span T)
    (q : Hy (ℝ → Cusp.Slots θ)) {r : Hy ℝ} (hr : Step r)
    (g' : B.Link T (B.tip (patch x q)))
    (e : q - x.q ≲g[ofNorm.cube 2 T] r)
    (lk : k + 10 ≤ θ.S) :
    B.cusp (patch x q) - B.cusp x ≲g[Rg k 2 T] r := by
  let D : Hy Box := two r 1
  let qc : HC (ℝ → Cusp.Slots θ) := quad x.q q x.q q
  let i : HC (Cusp.Input θ) := B.tip (patch x qc)
  have link : ∀ v : Hy (Finset ℕ), Ev (v ⊆ D.axes) → B.Link T (vertex v i) := by
    intro v hv
    rcases four hv with v|v|v|v
    · exact (g.link h.toBook).congr (v.mono fun e => by rw [← e]; rfl)
    · exact g'.congr (v.mono fun e => by rw [← e]; rfl)
    · exact (g.link h.toBook).congr (v.mono fun e => by rw [← e]; rfl)
    · exact g'.congr (v.mono fun e => by rw [← e]; rfl)
  have m := down (g.level h) (show 4 ≤ _ by upar at h.valid.tower) (subset_univ T)
  have v := vol_g.mp (level_g.mp m).1
  have s := strings_g.mp (level_g.mp m).2
  have eq := (ofNorm_valid (E := Cusp.Slots θ)).cube 2 T
  have bq : qc ≲g[(ofNorm.cube 2 T).box D] 1 :=
    eq.evValid.from_quad hr Step.one (s.2.1.map (.of_forall fun _ g => cube_of_le g (by decide)))
      ((eq.evValid.unscale hr.ne).mpr (by simpa only [mul_one]))
      (by simp only [sub_self, smul_zero]; exact eq.evValid.zero)
      (by simp only [sub_self, smul_zero]; exact eq.evValid.zero)
  have p := h.toBook.play (D := D) ht (.of_forall le_rfl) link (k := 2)
    ⟨v.2.2.const_box ofNorm_valid.evValid _, s.1.const_box Iso_evValid _, bq⟩
    (v.2.1.const_box pages_valid.evValid _) (j := k) (by omega)
  have e := (Rg_valid.evValid.unscale hr.ne).mp (p.1.horizontal hr)
  simp only [mul_one] at e
  exact e

/-- Cube seat, with vertexwise high accuracy for the playback. -/
theorem BoxHalo.seat [Cusp.SolveBoxAPI] (g : B.BoxHalo D m)
    (h : B.Firm) (hd : Ev (D.dim ≤ 2)) (ht : Span T) (hc : IsCompact T)
    (b : m ≲g[(B.level (bar θ 10) univ).box D] 1)
    {r : Hy ℝ} (rpos : Ev (0 < r)) (tiny : r ≺₀ 1)
    (test : ∀ v : Hy (Finset ℕ), Ev (v ⊆ D.axes) →
      (B.tip (vertex v m)).err ≲g[ofNorm.cube 1 T] r) (a : Hy ℝ) :
    ∃ q : HC (ℝ → Cusp.Slots θ),
      Phi.Seat .base D T (B.build a (patch m q)) ∧
      ∀ v : Hy (Finset ℕ), Ev (v ⊆ D.axes) →
        B.cusp (vertex v (patch m q)) - B.cusp (vertex v m)
          ≲g[Rg (bar θ 10) 2 T] r := by
  have bm : B.τ.tip.Motion T :=
    ⟨(h.reg.mono (subset_univ _)).baseReg, h.law.mono (subset_univ _), (h.raw T).qclass⟩
  have s := h.sized (down_box b (show 1 + Cusp.buffer θ ≤ _ by
    upar at h.valid.tower [(buf_margin h.valid).1]) (subset_univ T))
  have u := g.raw (T := T) h.toBook
  obtain ⟨t, tm⟩ := ht.nonempty

  obtain ⟨q, c, qb, d⟩ := Cusp.SolveBoxAPI.correct h.valid (h.small_dim hd) ht hc bm
    (u.mono fun ug _ e => ⟨(ug e).reg, (ug e).qclass⟩)
    (fun v hv => ((g.corner v hv).link h.toBook).hush)
    tm s.toLoad
    (s.q.map (.of_forall fun _ hb => box_map hb (LinearMap.proj t) (fun _ w => cube_apply w tm)))
    tiny test
  have link : ∀ v : Hy (Finset ℕ), Ev (v ⊆ D.axes) →
      B.Link T (B.tip (vertex v (patch m q))) := by
    intro v hv
    exact ((g.corner v hv).link h.toBook).set
      (filter_all _i => ((¡c).vertex ¡hv).motion.qclass)
      ((d v hv).trans_rel (Budget.little_base.mpr tiny))
  refine ⟨q, ⟨at_box fun v hv => (link v hv).reg h.toBook ht,
    c.mono fun w _ e => (w e).motion.law, c.mono fun w _ e => (w e).motion.qclass,
    at_box fun v hv => (link v hv).foot h.toBook hc, s.r, qb,
    ⟨_, .of_forall (fun _ => rfl), h.sleeve ht link⟩⟩, ?_⟩
  exact fun v hv => (g.corner v hv).patch_play h ht _
    (.of_tiny rpos (tiny.strict (.of_forall one_ne_zero))) (link v hv) (d v hv)
    (by upar at h.valid.tower)

end

/-! ## Time translation -/

lemma Book.roll_machine (h : B.Book) (x : Orbit θ) (a : ℝ) (j : ℤ) :
    (B.build a (Orbit.roll B.τ.P j x)).mach B.props =
      ((B.build a x).mach B.props).advance (j * B.τ.P) := by
  have lc : advance (j * B.τ.P) ((Ha.clip B.props.γ).lc B.τ.scene x.u) =
      (Ha.clip B.props.γ).lc B.τ.scene (Orbit.roll B.τ.P j x).u :=
    funext (h.studio.periodic.lc_shift _ _ _)
  have p : (fun t => B.τ.damp.pulse (t+j*B.τ.P)) = B.τ.damp.pulse :=
    funext (h.studio.damp.pp.int_mul j)
  have off : (Ha.Delay.off (I := SymIx)).advance (j * B.τ.P) = Ha.Delay.off := by
    simp [Ha.Delay.advance, Ha.Delay.off]
    exact ⟨rfl, rfl⟩
  simp only [Take.mach, build, Ha.Scene.mach, Ha.Machine.advance, lc, p, off]

lemma Book.roll_cF (h : B.Book) (x : Orbit θ) (a : ℝ) (j : ℤ) :
    (B.build a (Orbit.roll B.τ.P j x)).cF B.props =
      advance (j*B.τ.P) ((B.build a x).cF B.props) := by
  funext t
  let d := B.τ.damp
  let p := j*B.τ.P
  have eq : d.op a (advance p x.u) t = d.op a x.u (t+p) := by
    change d.pulse t • d.step a ((advance p x.u).pair t) = _
    rw [pair_advance, ← show d.pulse (t+p) = d.pulse t from h.studio.damp.pp.int_mul j t]
    rfl
  exact congrArg₂ (·+·) (h.studio.periodic.eval_shift _ _ _ _).symm eq

lemma Book.roll_signal [Cusp.LocatorAPI] [Cusp.EmitAPI]
    (h : B.Book) (a : ℝ) (j : ℤ) {x : Orbit θ}
    (w : (B.tip x).Well B.τ.cut univ) (m : B.pages.mem x.tape) :
    B.signal a (Orbit.roll B.τ.P j x) =
      Strand.roll B.τ.P j (B.signal a x) := by
  have hp : Cusp.Fed θ B.τ.P x.tape :=
    ⟨_, h.radius, _, Cusp.tape_mono m.choose_spec h.radius le_rfl (by norm_num)⟩
  let z := Orbit.roll B.τ.P j x
  let p := j*B.τ.P
  have c : B.cusp z = advance p (B.cusp x) := by
    rw [cusp, shift_tip h.periodic]
    exact funext fun t => Cusp.EmitAPI.shift h.valid h.pos hp j (w.view trivial)
  refine Strand.ext ?_ ?_ ?_
  · change (B.build a z).cF _ - _ = _
    rw [h.roll_cF]; rfl
  · change (B.tip z).err = fun t => (B.tip x).err (t+p)
    rw [shift_tip h.periodic]
    funext t
    rw [Cusp.Input.err, Cusp.Input.field_shift, Cusp.Input.err]
    exact congrArg (· - _) (deriv_comp_add_const _ _ _)
  · change B.slack z = _
    rw [slack, c]; rfl

lemma Halo.roll_signal [Cusp.LocatorAPI] [Cusp.EmitAPI] [Cusp.FieldBoxAPI]
    (g : B.Halo x) (h : B.Firm) :
    Ev (∀ a j, B.signal a (Orbit.roll B.τ.P j x) =
      Strand.roll B.τ.P j (B.signal a x)) :=
  have t := (vol_g.mp (level_g.mp (g.level h)).1).2.1.mem
  have w := (g.link h.toBook).well h.toBook .univ
  filter_all _i => fun _ _ => h.roll_signal _ _ ¡w ¡t

end Bank

/-! ## Chamber taps and quadratic test error on exact data -/

abbrev Sample (θ : Turf) := Ten ℝ × Cusp.Slots θ × Ten ℝ

def tap (t : ℝ) (x : V 3) : Strand θ →ₗ[ℝ] Sample θ where
  toFun s := (s.u t x, s.q t, s.y t x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma strings_tap {s : Strand θ} (h : strings k T s R) {t : ℝ} (ht : t ∈ T) (x : V 3) :
    ‖tap t x s‖ ≤ R := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (Iso_eval h.1.1 ht x) (max_le (cube_apply h.1.2 ht) (Iso_eval h.2 ht x))

namespace Bank

/-- Flat to first order. -/
def Quiet [Cusp.Engine] (B : Bank θ) (a : ℝ) (x z : Orbit θ) : Prop :=
  ∀ (t : ℝ) (y : V 3), y ∈ Ha.ki →
    tap t y (B.signal a x) = 0 ∧
    HasDerivAt (fun c : ℝ => tap t y (B.signal a (x + c • z))) 0 0

structure Same (B : Bank θ) (σ : Take θ) : Prop where
  period : B.τ.P = σ.P
  cut : B.τ.cut = σ.cut
  scene : B.τ.scene = σ.scene
  damp : B.τ.damp = σ.damp

variable [Cusp.Engine]

lemma Same.tip {σ : Take θ} (h : B.Same σ) : B.tip (loopOrbit σ) = σ.tip :=
  Prod.ext rfl (Prod.ext (by change B.τ.scene.setup.localS = σ.scene.setup.localS; rw [h.scene]) rfl)

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
set_option synthInstance.maxSize 2048

omit [Cusp.Engine] in
lemma tip_path (B : Bank θ) (x z : Orbit θ) (r : ℝ) :
    B.tip (x+r • z) = B.tip x + r • z.song.tip :=
  Prod.ext rfl (Prod.ext (by
    change _ = B.τ.setup.localS + r • (0 : Ground PDE.Ein.Settings)
    rw [smul_zero, add_zero]
    rfl) rfl)

variable [Cusp.LocatorAPI] [Cusp.EmitAPI] [Ha.ClipAPI]

omit [Cusp.Engine] [Cusp.LocatorAPI] [Cusp.EmitAPI] [Ha.ClipAPI] in
private lemma hdr_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun c : ℝ => x + c • y) y 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x

lemma Book.quiet (h : B.Book) {σ : Take θ} (w : B.Same σ)
    (o : σ.On) {s : Song θ} (d : σ.TuneOn true univ s)
    (r : Ha.Ready B.props.γ Ha.ki σ.u) :
    B.Quiet σ.k (loopOrbit σ) (tangent σ s) := by
  let u := loopOrbit σ
  let z := tangent σ s
  let x (c : ℝ) := u + c • z
  have tipx (c : ℝ) : B.tip (x c) = σ.tip + c • s.tip := by
    rw [tip_path B u z, w.tip]; rfl
  let g := B.props.γ
  let be := Light.beam g B.τ.damp (-1) B.τ.setup σ.k 0
  let ra := Light.ray g B.τ.damp (-1) B.τ.setup σ.k 0 σ.u 0 s.u
  have scene : Light.stage (-1) B.τ.setup 0 = σ.scene :=
    h.shrink.symm.trans w.scene

  intro t y hy
  have fed := Light.fed_i h.studio.setup
  have bz : be σ.u t y = 0 := by
    unfold be
    rw [fed.beam r hy, scene, w.damp]
    exact Take.On.zero o t hy

  have rv : ra t y = s.force t y := by
    unfold ra
    rw [fed.ray r hy, scene, w.damp]
    exact d.eqn t trivial hy
  have sq := o.law t trivial
  have vq := d.law t trivial
  constructor
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ((B.build σ.k u).cF _ t y - (0 : Ten ℝ)) = 0
      rw [h.beam_eq, sub_zero]
      exact bz
    · change (B.tip u).err t = 0
      rw [w.tip, Cusp.Input.err, sq.deriv, sub_self]
    · change (B.slack u) t y = 0
      rw [slack, cusp, w.tip, w.cut, w.period]
      exact sub_self _
  change HasDerivAt
    (fun c => ((B.build σ.k (x c)).cF B.props t y - (x c).force t y,
        (B.tip (x c)).err t, (x c).u t y - B.cusp (x c) t y - (x c).y t y))
    (0, 0, 0) 0
  simp only [h.beam_eq, tipx, cusp, w.cut, w.period]

  have su : σ.u.Class 2 univ := o.smooth.of_le (by unfold Turf.xt; upar at h.valid.tower)
  have vs : s.tip.Class (Cusp.buffer θ) univ :=
    ⟨.zero, d.smooth.of_le (by unfold Turf.xt Cusp.buffer Cusp.N; upar at h.valid.tower)⟩
  have vu := vs.u.of_le (show 2 ≤ _ from le_trans (by decide) (buf_margin h.valid).2)
  have well := o.reg.view (mem_univ t)

  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · have hh := Light.beam_path g B.τ.damp σ.k
      ((h.equipped 1).1 0) su vu 0 t y
    simp only [smul_zero, add_zero] at hh
    change HasDerivAt _ (ra t y) 0 at hh
    rw [rv] at hh
    rw [← sub_self (s.force t y)]
    exact hh.sub (hdr_path _ _)
  · let n := Cusp.depth θ
    have l : n+1 ≤ Cusp.buffer θ := by
      unfold n Cusp.depth Cusp.buffer Cusp.N
      upar at h.valid.tower
    have hd := Cusp.Input.field_var h.valid well.toFine
      ((o.reg.base.of_le l).tip (mem_univ t))
      (v := s.tip) (((vs.of_le (le_of_lt l)).s.at trivial).prodMk ((vs.of_le (le_of_lt l)).u.at trivial))
    have eq (c : ℝ) := (sq.add (vq.const_smul c)).deriv
    rw [← sub_self (σ.tip.dfield s.tip t)]
    apply HasDerivAt.sub _ hd
    exact (hdr_path _ _).congr_of_eventuallyEq (.of_forall eq)
  · have hd := Cusp.Input.play_var h.valid o.pos well
      ((su.at (show (σ.tip.tip t) 0 ∈ (univ : Set ℝ) from trivial)).differentiableAt (by decide))
      ((vu.at trivial).continuousAt) (fun _ => σ.tape) s.tape y
    rw [← sub_self (σ.drem s t y)]
    exact ((hdr_path _ _).sub hd).sub (hdr_path _ _)

omit [Cusp.LocatorAPI] [Cusp.EmitAPI] in
lemma Quiet.test [RegAPI] [Micro.MoserAPI] [Ha.Wiring.API] [He.DampAPI]
    [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]
    (h : B.Firm) {x z : Hy (Orbit θ)} {a : Hy ℝ}
    (g : B.Halo x) (ha : a⁻¹ ≲ 1)
    (hz : z ≲g[B.level (bar θ 10) univ] 1) (m : Ev (Mode z))
    (q : Ev (B.Quiet a x z)) {r : Hy ℝ} (hr : Step r) (tiny : r ≺₀ 1)
    (t : Hy ℝ) (y : Hy (V 3)) (hy : Ev (y ∈ Ha.ki)) :
    ‖tap t y (B.signal a (x + r • z))‖ ≲ r^2 := by
  have w := (q.and hy).mono fun iq => iq.1 t y iq.2
  refine (Budget.bound_base.mp (taylor_box (r := 1) (w.mono (·.2)) hr ?_)).congr ?_
    (.of_forall (mul_one _))
  swap
  · exact w.mono fun h => by rw [zero_smul, add_zero, h.1, smul_zero, sub_zero, sub_zero]
  intro s hs
  have sm : Step s := filter_all _i => ⟨(¡hs).1, (¡hs).2.trans (¡hr).2⟩
  have st : s ≺₀ 1 := fun _ p => filter_all _i => by
    rw [abs_of_pos (¡hs).1]
    exact (¡hs).2.trans ((le_abs_self _).trans ¡(tiny p))
  have h0 : B.Halo (x + (0:ℝ) • z) := by simpa only [zero_smul, add_zero]
  have hg := g.path st hz m
  have bh : B.BoxHalo (two s s) (x + quad 0 s s (s+s) • z) :=
    .two h0 hg hg (g.path (st.add st) hz m)
  have sig := bh.signal h.toBook ha (.of_forall rfl)
    (down_box (level_valid.evValid.double_line sm (g.level h) hz)
      (show 0 + Cusp.buffer θ ≤ _ by upar at h.valid.tower [(buf_margin h.valid).1]))
    (by upar at h.valid.tower)
  exact sig.map (.of_forall fun _ e => box_map e (tap t y)
    (fun _ b => strings_tap b trivial _))

end Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
