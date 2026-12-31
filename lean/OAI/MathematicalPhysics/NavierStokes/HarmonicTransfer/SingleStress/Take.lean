module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStressBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Continuous

/-!
# Reading a performance in one chamber

Paper II, charging stage (A4 + A6). Surrogate for the solver interface:
a load `l`, a drum performance (`Take`), and access to the equations
for its fields. See `Basic` for orientation on what we're extracting.
Here we set up the calculus for the chamber—one algebra of volumes
for all strips—and read the equations there.

Ring operations, differentiation, restriction to mouth data: all here,
at packet level **after phase sampling** but still with Fourier labels.
The equations we obtain are identities in the chamber. This will let
us verify Euler laws before passing to physical space—important also
for using this solution at a seam with further solves.

In `Scroll` we return to regularity of the fields, including matching
the mouth data across seams and having extensions to independent
phase angle.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SingleStress

open Analysis.AsymptoticField LayerCharging FiberEquations Set
open scoped FastPack Fast

variable [Scale] [Params] [FarApart]

/-! ## Derivatives

The time, material-coordinate, strip and angular derivatives
of the page; also use the general strip-tile directional derivative
`pd` to share some proofs across directions.
-/

abbrev pd (v : PlainPt) : Volume →L[𝓒] Volume :=
  stripMap (Packet.pd v)

lemma pd_apply (v) (f : Volume) (b i) : pd v f b i = Packet.pd v (f b i) :=
  rfl

abbrev dt := pd Frame.et
abbrev dx := pd Frame.ez
abbrev dq := pd (0, 1)
abbrev da := page.daL

lemma da_apply (f : Volume) (b i) : da f b i = Packet.da (f b i) :=
  rfl

lemma pd_comm (v w) (f : Volume) : pd v (pd w f) = pd w (pd v f) := by
  funext b i; exact Packet.pd_comm _ _ (f b i)

lemma pd_mul (v) (f g : Volume) : pd v (f * g) = pd v f * g + f * pd v g := by
  funext b i; exact Packet.pd_mul _ (f b i) (g b i)

lemma da_mul (f g : Volume) : da (f * g) = da f * g + f * da g := by
  funext b i; exact Packet.da_mul (f b i) (g b i)

/-! ## Skin fields -/

lemma simple_mul (f g) : simple (f * g) = simple f * simple g := by
  simp [simple_eq, fromSkin_mul, Pack.single_mul_single]

lemma simple_inj : Function.Injective simple := by
  intro f g e
  apply TrigonometricField.ext; intro x hx
  have := congrArg (Packet.ev x) e
  rw [simple_eval _ hx, simple_eval _ hx] at this
  simpa [Pack.embed_eq] using DFunLike.congr_fun this 0

lemma ink_apply (f : Skin) (b i) : ink f b i = audible (castSkin f) :=
  Packet.ext_ev fun x hx => by rw [ink_eval _ _ _ hx, audible_apply _ (to_plain hx),
    castSkin_apply f (to_plain hx)]; rfl

lemma ink_mul (f g) : ink (f * g) = ink f * ink g := by
  funext b i
  simp only [ink_apply, fromSkin_mul, audible_mul, Pi.mul_apply]

lemma ink_one : ink 1 = 1 := by
  funext b i
  rw [ink_apply, fromSkin_one, audible_one]; rfl

lemma dt_ink (f : Skin) : dt (ink f) = ink (TrigonometricField.dt f) := by
  funext b i; simp only [dt, pd_apply, ink_apply, pd_audible, dt_fromSkin]

lemma dx_ink (f : Skin) : dx (ink f) = ink (TrigonometricField.dz f) := by
  funext b i; simp only [dx, pd_apply, ink_apply, pd_audible, dz_fromSkin]

lemma dq_ink (f : Skin) : dq (ink f) = 0 := by
  funext b i
  simp only [dq, pd_apply, ink_apply, pd_audible, dqP_castSkin, map_zero, Pi.zero_apply]

/-! ## Mouths and lips -/

namespace Mouth
variable (j : Mouth)

lemma ev {x} (hx : x ∈ ear.dom) (f : Volume) :
    Packet.ev x (j.lip f) = Packet.ev (j.pt x) (f j.F.block j.F.strip) :=
  Pack.ext fun _ => TrigonometricField.pull_apply j.maps _ hx

lemma lip_one : j.lip 1 = 1 :=
  Packet.ext_ev fun _ hx => by simp only [j.ev hx, Pi.one_apply, map_one]

lemma lip_mul (f g) : j.lip (f * g) = j.lip f * j.lip g :=
  Packet.ext_ev fun _ hx => by simp only [j.ev hx, Pi.mul_apply, map_mul]

lemma lip_lift (f) : j.lip (page.lift f) = f :=
  Packet.ext_ev fun _ hx => (j.ev hx _).trans (eval_lift _ _ _ (j.maps.mapsTo hx))

lemma lip_ink (f) : j.lip (ink f) = simple f := j.lip_lift _

lemma pd_lip (f) (v) : Packet.pd v (j.lip f) = j.lip (pd ((v, 0), 0) f) := by
  apply Pack.ext; intro i
  refine TrigonometricField.pd_pull j.maps _ v _ fun _ _ =>
    ((HasRegularDerivAlongAt.id.prod (.const _)).prod (.const _)).eqn

lemma lip_dt (f) : j.lip (dt f) = page.dt (j.lip f) := (j.pd_lip f _).symm
lemma lip_dx (f) : j.lip (dx f) = page.dx (j.lip f) := (j.pd_lip f _).symm

end Mouth

lemma dt_simple (f : Skin) : page.dt (simple f) = simple (TrigonometricField.dt f) := by
  rw [simple_eq, simple_eq]
  exact (Packet.pd_single ..).trans (congrArg _ (dt_fromSkin f))

lemma da_simple (f : Skin) : page.da (simple f) = 0 := by
  change Packet.da _ = 0
  simp [simple_eq, Packet.da_single]

/-! ## Stitching principle

A field matching in all virtual seams—and even in collars on both sides
of the seam—has `Hem`. We'll use this particularly for primitives: zero
q-derivative throughout all strips, stitching, and zero inner value
suffice to kill a volume.
-/

/-- Match at any seam, including collars. -/
def Hem (f : Volume) : Prop :=
  ∀ j j' : Mouth, Kiss j.F j'.F → j.e = j'.e → j.lip f = j'.lip f

/-- Zero in collars of all the faces. -/
def Mute (f : Volume) : Prop := ∀ j : Mouth, j.lip f = 0

lemma Mute.hem {f} (h : Mute f) : Hem f :=
  fun j j' _ _ => (h j).trans (h j').symm

lemma Hem.kiss {f} (h : Hem f) {x} (hx : x ∈ ear.dom) (F G) (k : Kiss F G) :
    Packet.ev (F.pt x 0) (f F.block F.strip) = Packet.ev (G.pt x 0) (f G.block G.strip) := by
  let j : Mouth := ⟨F, 0, k.y_left, Face.center_mem⟩
  let j' : Mouth := ⟨G, 0, k.y_right, Face.center_mem⟩
  exact (j.ev hx _).symm.trans ((congrArg _ (h j j' k rfl)).trans (j'.ev hx _))

lemma Hem.joins {f} (h : Hem f) :
    page.Joins page.dom ((endpt .inner).lip f) f ((endpt .outer).lip f) := by
  intro x hx
  change x ∈ ear.dom at hx
  change Join (Packet.ev _ _) _ (Packet.ev _ _)
  rw [Mouth.ev _ hx, Mouth.ev _ hx]
  simp only [lev]
  exact join_of_kiss x (fun b i y => Packet.ev y (f b i)) (h.kiss hx)

lemma Hem.eq_zero {f} (h : Hem f) (d : dq f = 0) (a : (endpt .inner).lip f = 0) :
    f = 0 := by
  funext b i
  change f b i = 0
  apply Packet.ext_ev
  rintro ⟨⟨x, y⟩, q⟩ ⟨⟨hx, hy⟩, hq⟩
  have D (s t) : dqS (f s t) = 0 := congrFun (congrFun d s) t
  have e := (const_of_dq_zero f hx (h.kiss hx)
    (fun s t _ _ _ _ => by rw [D, map_zero])).2 b i y hy q hq
  rw [e, map_zero]
  exact ((endpt .inner).ev hx f).symm.trans (by rw [a, map_zero])

/-! ## Metric factors -/

abbrev pitch := page.pitch

lemma pitch_mul (f : Volume) (b i) : (pitch * f) b i = (eta * i.sgn : 𝓡) • f b i := by
  rw [← algebraMap_smul (R := 𝓡) (A := 𝓒), Algebra.smul_def]
  rfl

lemma pd_pitch (f) (v) : pd v (pitch * f) = pitch * pd v f := by
  funext b i; rw [pd_apply, pitch_mul, pitch_mul, pd_apply,
    ContinuousLinearMap.map_smul_of_tower]

-- After the calculus on volumes, we fix one solver context
-- per section; not all intermediate lemmas need every assumption.

section
variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

/-- Reference-arclength derivative along the material coordinate. -/
def ds (f : Volume) := ink invG * dx f

section

omit [MovingLoop.Wind] [MovingLoop.Room]

lemma ds_pitch (f) : ds (pitch * f) = pitch * ds f := by
  rw [ds, pd_pitch, ds, mul_left_comm]

lemma dq_ds (f) : dq (ds f) = ds (dq f) := by
  rw [ds, pd_mul, dq_ink, zero_mul, zero_add, pd_comm, ds]

lemma ds_add (f g) : ds (f + g) = ds f + ds g := by
  rw [ds, map_add, mul_add]; rfl

lemma ds_ink (f) : ds (ink f) = ink (stride f) := by
  rw [ds, dx_ink, stride_apply, ink_mul]

end

lemma strain_ink (b i) : ink strain b i = audible strain :=
  (ink_apply _ _ _).trans (congrArg _ fromSkin_strain)

lemma ds_apply (f) (b i) : ds f b i = strideS (f b i) := by
  simp only [ds, pd_apply, ink_apply, Pi.mul_apply, strideS_eq, fromSkin_invG]

lemma g_inv : ink metric * ink invG = 1 := by rw [← ink_mul, metric_invG, ink_one]

lemma ds_g (f) : ink metric * ds f = dx f := by rw [ds, ← mul_assoc, g_inv, one_mul]

/-! ### The wall and normalization of coordinates -/

structure Dressing (f : Skin) (g : SkinPt → 𝓡) : Prop where
  clear : Clean false f
  small : ‖f‖ ≤ 1
  eval {x} : x ∈ skin.dom → f x = g x

lemma dress {g : SkinPt → 𝓡} (r : Regular g) (p : Function.Periodic g (0, 1))
    (j : ∀ x, JetBound (MovingLoop.cap x) g x 1) :
    Dressing (TrigonometricField.build skin (fun x => g x)) g := by
  obtain ⟨fit, c⟩ := build_skin (r.mono (subset_univ _))
    (fun _ _ => p _) (fun x hx => (j x).mono_set (horizCap_sub (slow := false) hx))
  refine ⟨c, TrigonometricField.norm_le ?_, TrigonometricField.build_apply fit⟩
  intro x hx
  rw [TrigonometricField.build_apply fit hx, norm_algebraMap']
  exact (j x).norm

lemma dress_R : Dressing backdrop.R (fun x => (MovingLoop.Y x).1) :=
  ⟨.radius, TrigonometricField.norm_le fun x hx => by
    change ‖radius (a := skin) x‖ ≤ _
    rw [radius_apply hx, norm_algebraMap']
    exact MovingLoop.Room.r_upper _, fun hx => radius_apply hx⟩

lemma dress_Z : Dressing backdrop.Z (fun x => (MovingLoop.Y x).2) :=
  dress MovingLoop.regular_Y.snd (fun x => congrArg Prod.snd (MovingLoop.period_Y x))
    (fun x => (MovingLoop.Room.jet_Y x).snd)

lemma dress_nr : Dressing backdrop.nr (fun x => (MovingLoop.nu x).1) :=
  dress MovingLoop.Room.regular_nu.fst (fun x => congrArg Prod.fst (MovingLoop.Room.period_nu x))
    (fun x => (MovingLoop.Room.jet_nu x).fst)

lemma dress_nz : Dressing backdrop.nz (fun x => (MovingLoop.nu x).2) :=
  dress MovingLoop.Room.regular_nu.snd (fun x => congrArg Prod.snd (MovingLoop.Room.period_nu x))
    (fun x => (MovingLoop.Room.jet_nu x).snd)

lemma backdrop_eval {x} (hx : x ∈ skin.dom) :
    backdrop.via (TrigonometricField.ev x) = (ChamberSolution.charge.wall x).via (algebraMap 𝓡 𝓒) :=
  Prod.ext (Prod.ext (dress_R.eval hx) (dress_Z.eval hx))
    (Prod.ext (dress_nr.eval hx) (dress_nz.eval hx))

end

/-! ## Reading a performance -/

section
variable [Choir] [Engine]

abbrev spool (l : Load) (b i) := (perform l).reel b i
abbrev sample (l : Load) (b i) := (spool l b i).hear b i

variable {l : Load}

lemma read_add (o o') : read l (fun d => o d + o' d) = read l o + read l o' :=
  funext fun _ => funext fun _ => map_add _ _ _

lemma read_sub (o o') : read l (fun d => o d - o' d) = read l o - read l o' :=
  funext fun _ => funext fun _ => map_sub _ _ _

lemma read_smul (c : 𝓡) (o) : read l (fun d => c • o d) = c • read l o :=
  funext fun _ => funext fun _ => ContinuousLinearMap.map_smul_of_tower ..

lemma read_congr {o o'} (e : ∀ b i, o (spool l b i) = o' (spool l b i)) :
    read l o = read l o' :=
  funext fun b => funext fun i => congrArg _ (e b i)

end

section
variable [MovingLoop] [MovingLoop.Wind] [Choir] [Meter] [Engine] [Protocol] [BankJump]

/-- Fix a performance (`perform_lit`) with all its guarantees. -/
abbrev Take (slow red : Bool) (l : Load) := Lit slow red l (bank l) (perform l)

variable (l : Load)

/-! ### More fields

Compare A4.4 and A4.6; `shear` from `Basic` plays p.
-/

/-- Quadratic coefficient (A − 1). -/
def cA := read l (·.co.a)
/-- B. -/
def cB := read l (·.co.b)
/-- I. -/
def cI := read l (·.co.i)

/-- y, the signed-area offset. -/
def area := read l (·.y)
/-- ∂s y. -/
def slopeY := read l (·.z)
/-- G, transverse coefficient of induced velocity. -/
def normal := read l (·.g)
/-- C, correction to tangential covariant induced velocity (`C+p`). -/
def cov := read l (·.c)
/-- v_* (tangential drift from imposed velocity). -/
def drift := read l (·.drift)
/-- Tangential coefficient of induced velocity. -/
def slide := read l (·.b)
/-- Induced velocity dotted with vertical area-coordinate vector. -/
def bend := read l (·.cross)

/-- Vertical area-coordinate primitive of the imposed drift. -/
def vp := ink (radius ^ 4) * radial l MovingLoop.vpHat

abbrev breeze (b i) := (spool l b i).note.wind (avgCo b i (spool l b i).co)

/-- Material derivative with zero angular velocity. -/
def material (f : Volume) := dt f + u l * dx f + w l * dq f

omit [Protocol] [BankJump] in
lemma r_def : r l = ink backdrop.R + h l * ink backdrop.nr := rfl
omit [Protocol] [BankJump] in
lemma z_def : z l = ink backdrop.Z + h l * ink backdrop.nz := rfl

lemma particle (f : Volume) : page.D (story l).film f = material l f := by
  rw [Page.D, show (story l).film.v = 0 from rfl, zero_mul, add_zero]; rfl

lemma V_r : (V l).r = material l (r l) := by rw [V_eq]; exact particle l (r l)
lemma V_z : (V l).z = material l (z l) := by rw [V_eq]; exact particle l (z l)
omit [Protocol] [BankJump] in
lemma V_a : (V l).a = 0 := mul_zero (r l)

/-- meridian expression -/
lemma pressure_eq :
    pressure l =
      ((V l).r * dt (r l) + (V l).z * dt (z l) -
       (2⁻¹ : 𝓒) • ((V l).r ^ 2 + (V l).z ^ 2))
      - dt (primitive l) + flux l - weight l * r l := by
  rw [pressure, Trip.square, V_a, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
  rfl

lemma rim_story (i) : (story l).rim i = rim l i := by cases i <;> rfl

omit [Protocol] [BankJump] in
lemma slide_eq : slide l = speed l - drift l :=
  read_sub _ _

end

/-! ## Reading the equations -/

namespace Take

wvariable FarApart MovingLoop.Room EngineLaw EngineSpec LayerCharging.Finale
  BankGood SkylineLaw ProtocolLaw

open Filter Topology in
omit [MovingLoop.Wind] [MovingLoop.Room] [Engine] [BankJump] [EngineLaw] [Meter]
  [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [BankGood] in
lemma dx_thread (b i) : TrigonometricField.dz (thread b i) = 0 := by
  apply TrigonometricField.ext; intro x hx
  let g (q) := (Skyline.thread b i q : 𝓒) ^ 2
  have gr : Regular g := (SkylineLaw.thread_mask b i).reg.ofReal.pow 2
  have e : (thread b i : PlainPt → 𝓒) =ᶠ[𝓝 x] (fun y => g y.2) :=
    (plain.isOpen.eventually_mem hx).mono fun _ hy => thread_apply b i hy
  rw [TrigonometricField.dz, TrigonometricField.pd_apply _ _ hx,
    dirDerivWithin_congr_near e, TrigonometricField.zero_apply]
  have s : HasRegularDerivAlongAt x Frame.ez Prod.snd 0 := HasRegularDerivAlongAt.id.snd
  exact (s.after g (gr.regAt univ_mem)).eqn.trans (map_zero _)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [BankJump] [EngineLaw] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma pd_weight (l : Load) (d) (b i) :
    pd d (weight l) b i = l.1 • audible (TrigonometricField.pd d (thread b i)) := by
  simp only [pd_apply, weight, ContinuousLinearMap.map_smul_of_tower, pd_audible]

omit [MovingLoop.Wind] [MovingLoop.Room] [Engine] [BankJump] [EngineLaw] [Meter]
  [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [BankGood] in
lemma dx_weight (l : Load) : dx (weight l) = 0 := by
  funext b i; simp only [pd_weight, dx_thread, map_zero, smul_zero, Pi.zero_apply]

-- Fix a take. Use equations on the faces later; here the equations
-- assembled from the chamber interior.
variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] [ProtocolLaw] in
lemma reply : BankJump.Reply slow (perform l).offer := BankGood.reply t.offer_valid
omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Choir] [Play] [Riff]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma fixed : bank l = BankJump.respond (perform l).offer := EngineLaw.fixed t.valid

section

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw]

lemma clear (b i) : Clear false (dial b i).qRate (spool l b i).note.phase :=
  (t.work b i).price.phase

lemma bound (b i) : ‖(spool l b i).note.phase‖ ≤ scalePowerNorm 3 :=
  (t.work b i).price.phase_le

lemma read_sing (g) : read l (fun _ => sing g) = ink g := by
  funext b i
  rw [ink_apply]
  exact (dial b i).sample_call (t.bound b i) _

lemma read_one : read l (fun _ => 1) = 1 :=
  funext fun b => funext fun i => (dial b i).sample_one (t.bound b i)

lemma read_mul (o o') : read l (fun d => o d * o' d) = read l o * read l o' :=
  funext fun b => funext fun i => (dial b i).sample_mul (t.bound b i) _ _

/-! ### Speed and Hamiltonian formulas -/

lemma drift_eq : drift l = ink radius ^ 2 * radial l MovingLoop.vHat := by
  simp only [drift, Reel.drift, pow_two, t.read_mul, t.read_sing]
  rfl

lemma rr_eq : read l (·.rr) = ink radius * radial l MovingLoop.rHat := by
  simp only [Reel.rr, t.read_mul, t.read_sing]
  rfl

lemma bend_eq : bend l =
    radial l MovingLoop.mHat * slide l + ink invR ^ 2 * radial l MovingLoop.nHat * normal l := by
  simp only [bend, Reel.cross, pow_two, read_add, t.read_mul, t.read_sing]
  rfl

lemma cA_eq : cA l = ink radius ^ 2 * radial l MovingLoop.aHat := by
  refine (read_congr (o' := fun d => sing radius ^ 2 * d.read MovingLoop.aHat)
    (fun b i => (t.work b i).a_eq)).trans ?_
  simp only [pow_two, t.read_mul, t.read_sing]
  rfl

lemma cB_eq :
    cB l = drift l + (1 + cA l) * (cov l - radial l MovingLoop.mHat * normal l) := by
  refine (read_congr (o' := fun d =>
    d.drift + (1 + d.co.a) * (d.c - d.read MovingLoop.mHat * d.g))
    (fun b i => (t.work b i).b_eq)).trans ?_
  simp only [read_add, t.read_mul, t.read_one, read_sub]
  rfl

lemma speed_eq : speed l = (1 + cA l) * shear l + cB l := by
  simp only [speed, Reel.v, Co.vel, read_add, t.read_mul, t.read_one]
  rfl

lemma flux_eq :
    flux l = (1/2 : 𝓡) • ((1 + cA l) * shear l ^ 2) + cB l * shear l + cI l := by
  simp only [flux, Reel.flux, Co.flux, pow_two, read_add, read_smul, t.read_mul, t.read_one]
  rfl

/-! ### Through system

In particular, compare A4.6: the vertical derivative of C recorded
here in potential form (`cov_eq` and `dq_psi`). And we record the
defining property of the Hamiltonian (`dq_flux`); we check later the
radius identification `rr`.
-/

lemma dq_area : dq (area l) = pitch * width l := by
  funext b i; rw [pd_apply, pitch_mul]
  exact (t.through b i).dq_y

end

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma ds_area : ds (area l) = slopeY l := by
  funext b i; rw [ds_apply]; exact (t.through b i).z.symm

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma dq_normal :
    dq (normal l) = -ds (dq (area l) * slide l) := by
  funext b i
  simp only [pd_apply, Pi.neg_apply, ds_apply, Pi.mul_apply]
  exact (t.through b i).dq_g

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma dq_psi : dq (psi l) = dq (area l) * bend l := by
  funext b i; exact (t.through b i).dq_psi

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [ProtocolLaw] in
lemma cov_eq :
    cov l = ds (ink (BankJump.potential (perform l).offer)) + ds (psi l) := by
  rw [ds_ink, t.reply.deriv, ← t.fixed]
  funext b i
  rw [Pi.add_apply, Pi.add_apply, ds_apply, ink_apply]
  exact (t.through b i).c

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma dq_flux : dq (flux l) =
    speed l * dq (shear l) + read l (·.rr) * dq (weight l) := by
  funext b i
  simp only [Pi.add_apply, Pi.mul_apply, pd_weight, mul_smul_comm]
  exact (t.through b i).dq_flux

/-! ### Evolution and drift

Compare A4.1. The equations include vertical drift terms (for the
interpolating regions between material surfaces).
-/

omit [BankJump] [EngineLaw] [Meter] [Play] [Riff]
  [EngineSpec] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma continuity :
    dt (width l) + ink strain * width l + ds (speed l * width l) + dq (w l * width l) = 0 := by
  funext b i
  simp only [Pi.add_apply, Pi.mul_apply, pd_apply, ds_apply, strain_ink]
  exact (t.report b i).continuity

omit [BankJump] [EngineLaw] [Meter] [Play] [Riff]
  [EngineSpec] [BankGood] [SkylineLaw] [ProtocolLaw] in
lemma shear_eq :
    dt (shear l) + ink strain * shear l + ds (flux l) + w l * dq (shear l) = 0 := by
  funext b i
  simp only [Pi.add_apply, Pi.mul_apply, pd_apply, ds_apply, strain_ink]
  exact (t.report b i).momentum

open SkylineLaw in
section

omit [MovingLoop.Wind] [MovingLoop.Room] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [BankGood] [ProtocolLaw]

lemma ev_w (b i) {x} (hx : x ∈ plain.dom)
    (c : (‖x.2 - qBand.lo‖ < 1 ∨ ‖x.2 - qBand.hi‖ < 1) ∨ 2/3 ≤ Frame.t x) :
    Packet.ev x (w l b i) = 0 := by
  have e : breeze l b i x = 0 := by
    apply (t.report b i).verified.wind_zero hx
    rw [← or_assoc]
    refine c.imp_left ?_
    rintro (h | h)
    · cases e : shore b i
      · exact .inl <| by rw [seam_day b i hx.2 (.inl ⟨h, e⟩)]; exact one_ne_zero
      · exact .inr <| by rw [shore_night e hx.2 h]; exact one_ne_zero
    · exact .inl <| by rw [seam_day b i hx.2 (.inr h)]; exact one_ne_zero
  change Packet.ev x (audible (breeze l b i)) = _
  rw [audible_apply _ hx, e, map_zero]

lemma mute : Mute (w l) := by
  intro j
  apply Packet.ext_ev; intro x hx
  rw [j.ev hx, map_zero]
  exact t.ev_w _ _ (to_plain (j.maps.mapsTo hx)) (.inl (j.F.atQ_edge j.he))

lemma quiet : page.Quiet page.dom (w l) := by
  intro x hx b i y hy q hq c
  rw [lev]
  exact t.ev_w b i ⟨⟨to_skin hx, hy⟩, hq⟩ (.inl <|
    c.imp (·.trans_lt qBand.margin_lt) (·.trans_lt qBand.margin_lt))

lemma late : page.Layer {x ∈ page.dom | 2/3 ≤ x.1} (w l) 0 := by
  intro x hx b i y hy q hq
  rw [map_zero, lev]
  exact t.ev_w b i ⟨⟨to_skin hx.1, hy⟩, hq⟩ (.inr hx.2)

end

end Take
end HarmonicTransfer.SingleStress

end

end OAI.MathematicalPhysics.NavierStokes
