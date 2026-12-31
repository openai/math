module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Whistle

/-!
# Resonator: Fourier synthesis in the plane kernels

For a column width (`Stave`), the kernel prediction can equivalently
be made via the Fourier coefficients: at each key, take the response
to that bandlet minus a neutral response (same launch modulation,
zero width frequency). This file implements the equivalence. In
particular, the memory term interchanges with Fourier summation
using joint lifting.

We set up two levels of summation. Outer indices are chord (halved)
and key. Inner indices are clock triples. Each complex coefficient
used for synthesis can be distributed among the latter with weights of
sum one; that's useful because in the field problem we will have
tensors calculated at each such index.

We also assign the actual slots (`Register.slot`) and prepare for
crediting their contributions to a profile (`Register.ink`) of
coefficients on the slot grid. The coefficients are to be realized at
the end via unit phases and a copy trick. We include that trick
here (`Phase`).

Guide:

* `Ruling.echo` is the predicted screen-tensor from a single packet.
  `Register.echo` relates this to the plane trial.
* For each atom, `spark` combines two echoes with the Fourier coefficient
  times -i, and takes real part. `spark_eq` goes to real kernel form
  (`say`).
* `pulse` computes a spark by integrating echo differences with
  coefficients (`gain`) against the clock grid.
* `collect` recovers the kernel prediction (`sound`) if the contributions
  per atom match `spark` on the chord and are otherwise zero.
* `pay_ink` integrates the slot payment against the ink, via an integral over
  atoms. `release` then computes the integrand. Given its clock
  expansion (`read`) on the selected slots, the pairing computes the
  clock and dilation averages with the gains and dilation weights.
  We include the normalization monomial `mon 1` in this interface.

These computations will let us use a packet identity in two ways:
a field emission will have both a screen observation given by `sound`
and an accounting directly in terms of `ink` and the cubic payment.

In the second part of the file we consider how to join such screen
observations. The result `Matches.total` does so by elementary
geometry; one can combine it with the `Register` lemmas and the
concert from `Whistle`. We also prepare some window localizations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RealArith

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table
variable [Zoom]

namespace Plane.Kernel

private theorem re_left (r : K) (z : KC) : (↑r * z).re = r*z.re := by simp

private theorem re_div (z : KC) (r : K) : (z / ↑r).re = z.re / r := by
  rw [div_eq_inv_mul, ← KC.ofK_inv, re_left, div_eq_inv_mul]

private theorem project (a : KC) (M : Sq 2 K) :
    Tint.re (a • Tint.wash M) = a.re • M := by
  rw [Tint.re_cmul, Tint.re_wash, Tint.im_wash, smul_zero, sub_zero]

private theorem project_all {ι : Type} (s : Finset ι) (f : ι → Sq 2 KC) :
    Tint.re (∑ i ∈ s, f i) = ∑ i ∈ s, Tint.re (f i) :=
  map_sum Tint.reAdd f s

private theorem re_memory (μ : MeasureZ K) (a : KC) (h : K → K) (w : K → KC) :
    (a * (∫ᶻ y, (h y:KC) * w y ∂μ)).re =
      ∫ᶻ y, h y * (a * w y).re ∂μ := by
  rw [← integral_KC_mul]
  change KC.reₗ _ = _
  rw [map_integralZ]
  exact integralZ_congr fun _ _ => by rw [mul_left_comm]; exact re_left ..

def ds (k : K) : KC := 2 * K.pi * KC.I * k

theorem tone_real (m : Kernel) (W : K → K) (k z : K) (a : KC) :
    Tint.re (a • m.tone W k z) =
      m.say (fun y => (a * KC.wave (k * W y)).re)
        (fun y => ((a * ds k) * KC.wave (k * W y)).re) z := by
  rw [tone, say]
  rw [smul_add, smul_add, Finset.smul_sum, Tint.re_add, Tint.re_add, project_all]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · rw [smul_smul, project]
  · rw [smul_smul, project, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc, re_div]
    rfl
  · rw [smul_smul, smul_add, smul_comm _ (Lt z), smul_smul,
      Tint.re_add, Tint.re_smul, project, project]
    rw [smul_smul, mul_right_comm a, re_memory _ a (fun y => m.h y j),
      re_memory _ _ (fun y => m.h y j)]
    rfl

theorem say_sub (m : Kernel) (f g F G : K → K) (z : K) :
    m.say (fun y => f y - F y) (fun y => g y - G y) z = m.say f g z - m.say F G z := by
  have swap (a b c d : Sq 2 K) : a-b + (c-d) = a+c - (b+d) := by abel
  simp only [say, sub_div, mul_sub, integralZ_sub, sub_smul, swap,
    Finset.sum_sub_distrib]

theorem ds_freq (i) (b : Box.X) : ds (Box.freq i b) = Box.dh i b := by
  rw [ds, Box.dh, KC.ofK_mul, KC.ofK_mul]
  simp only [KC.ofK_ofNat]
  ac_rfl

theorem pair_tone (m : Kernel) (W : K → K) (i : ℕ) (b : Box.X) (a : KC)
    (u : K) (Y : KV 3) (z : K) :
    Tint.re ((a * Box.shift i b u Y) • (m.tone W (Box.freq i b) z - m.tone W 0 z)) =
      m.say (fun y => Box.strike i b a (W y) u Y)
        (fun y => Box.slope i b a (W y) u Y) z := by
  have zero : ds 0 = 0 := by simp [ds]
  rw [smul_sub, Tint.re_sub, tone_real, tone_real, ← say_sub]
  simp only [Box.strike_eq, Box.slope_eq, zero_mul, mul_zero, KC.wave_zero, zero,
    ds_freq, mul_sub, KC.sub_re, KC.zero_re, sub_zero, mul_assoc]

end Plane.Kernel

namespace Plane.Kernel
variable [IntegrationTheory] [GenericAPI.FubiniTheory] {α R : Type} [Reps α R]
  {μ : MeasureZ α} [μ.Finite]

private theorem integral_memory {z : K} {h : K → K} {f : α → K → K}
    (lh : LiftsOn h (boxZ 0 z).set)
    (lf : LiftsOn (Function.uncurry f) (μ.set ×ˢ (boxZ 0 z).set)) :
    (∫ᶻ a, (∫ᶻ y in 0..z, h y * f a y) ∂μ) =
      ∫ᶻ y in 0..z, h y * (∫ᶻ a, f a y ∂μ) := by
  rw [integralZ_swap_finite]
  · simp only [integralZ_const_mul]
  · exact (lh.comp (.snd .id) (fun _ h => h.2)).mul lf

theorem integral_say {m : Kernel} {z : K} {f g : α → K → K}
    (hz : 0 ≤ z) (h : m.Lift z)
    (lf : LiftsOn (Function.uncurry f) (μ.set ×ˢ (boxZ 0 z).set))
    (lg : LiftsOn (Function.uncurry g) (μ.set ×ˢ (boxZ 0 z).set)) :
    (∫ᶻ a, m.say (f a) (g a) z ∂μ) =
      m.say (fun y => ∫ᶻ a, f a y ∂μ) (fun y => ∫ᶻ a, g a y ∂μ) z := by
  unfold say
  simp only [div_eq_mul_inv, integralZ_add, integralZ_smul_const, integralZ_mul_const]
  rw [integralZ_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  have lh : LiftsOn (fun y => m.h y j) (boxZ 0 z).set := by
    rw [boxZ_set_k, uIcc_of_le hz]
    exact h.h.apply j
  rw [integralZ_add, integralZ_smul_const, integralZ_smul_const, integralZ_const_mul,
    integral_memory lh lf, integral_memory lh lg]

end Plane.Kernel

/-! ## Echo from an individual bandlet -/

theorem cast_smul {X : Type} [MulAction KC X] [SMul K X] [IsScalarTower K KC X]
    (r : K) (v : X) : (r:KC) • v = r • v :=
  IsScalarTower.algebraMap_smul KC r v

def blank (b : Box.X) : Box.X := (0,b.2)

theorem blank_freq (i) (b) : Box.freq i (blank b) = 0 := zero_div _

def bias (a : KC) : KC := -(KC.I * a)

theorem bias_mul (a p) : bias a * (KC.I * p) = a * p := by
  rw [bias, neg_mul, mul_mul_mul_comm, KC.I_mul_I, neg_one_mul, neg_neg]

def factor (x : K) := x.sin ^ 2 / Lt x ^ 2

theorem launch_echo (x) (p : KC) (A : Sq 2 KC) :
    factor x • (KC.I * p) • A =
      (x.sin ^ 2) • p • (KC.I / (Lt x : KC) ^ 2) • A := by
  rw [← cast_smul (factor x), ← cast_smul (x.sin ^ 2)]
  simp only [smul_smul, factor, KC.ofK_mul, KC.ofK_inv, KC.ofK_pow, div_eq_mul_inv]
  ac_rfl

namespace Ruling
variable [Plane.KernelData] {d : Day} (r : Ruling d)

def lamp (a : Axis) (c : Part) : Plane.Kernel :=
  Plane.kernel r.thread (r.screenTilt (direction a c)) (Plane.ink r.colors c)

variable (a : Axis) (c : Part) (i : ℕ)

/-- Predicted contribution to screen tensor at a single bandlet,
with no coefficient yet. -/
def echo (b : Box.X) (x : K) : Sq 2 KC :=
  factor x •
    (KC.I * Box.shift i b r.label.1 r.label.2) •
    (r.lamp a c).tone (r.W (direction a c)) (Box.freq i b) x

def spark (b : Box.X) (z : KC) (x : K) : Sq 2 K :=
  Tint.re (bias z • (r.echo a c i b x - r.echo a c i (blank b) x))

theorem spark_eq (b : Box.X) (z : KC) (x : K) :
    r.spark a c i b z x = factor x •
      (r.lamp a c).say
        (fun y => Box.strike i b z (r.W (direction a c) y) r.label.1 r.label.2)
        (fun y => Box.slope i b z (r.W (direction a c) y) r.label.1 r.label.2)
        x := by
  rw [spark, echo, echo, blank_freq, show Box.shift i (blank b) = Box.shift i b from rfl,
    ← smul_sub, ← smul_sub, smul_comm (bias z), smul_smul, bias_mul,
    Tint.re_smul, Plane.Kernel.pair_tone]

end Ruling

structure Tuned (i : ℕ) (q : ℝ) (F : Stave) : Prop where
  lift : LiftsOn (Function.uncurry F) (Clip.chords.s ×ˢ univ)
  soft {j} : IntK j → Box.Soft i (F j)
  neutral {j} : IntK j → ∀ u Y, F j (0,u,Y) = 0
  price {j} : IntK j → ∀ z, Price q (F j z)

variable {i : ℕ} {q : ℝ} {F : Stave} {d : Day}

theorem Reed.tuned {r} (h : Reed r q F) (hi : i < nAct) (hr : r ∈ Ico 0 (pitchRate i)) :
    Tuned i q F where
  lift := h.fringe.lift
  soft hj := ⟨hi,(h.fringe.fixLeft hj).lift,r,hr.1,hr.2,h.hol hj⟩
  neutral hj := h.neutral hj
  price hj _ := (h.fringe.fixLeft hj).price (mem_univ _)

namespace Tuned
open Ruling
variable [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]
  [Plane.KernelData] [Plane.KernelTheory] [GenericAPI.FubiniTheory]
  [PorchTheory] [SpoolTheory] [Bell.WindowTheory] [RulingTheory]

theorem sounds (h : Tuned i q F) (s : Sun d) {N} (t : Atlas d N)
    {r : Ruling d} (hr : r.OK) {x} (hx : x ∈ Zs d) (hp : 0 < x) (a c) :
    (∫ᶻ b, r.spark a c i (Box.front b) (Box.amplitude i (F r.chord) b) x ∂Box.keys d.now) =
      r.sound a c F x := by
  let S := (Box.keys d.now).set ×ˢ (boxZ 0 x).set
  have front : LiftsOn (fun u => Box.front u.1) S :=
    Box.lift_front.comp (.fst .id) (fun _ k => k.1)
  have amp : LiftsOn (fun u => Box.amplitude i (F r.chord) u.1) S :=
    (Box.amplitude_lift (c := d.now) i h.lift).comp (.pair (.const _) (.fst .id))
      (fun _ k => ⟨hr.int,k.1⟩)
  have W : LiftsOn (fun u => r.W (direction a c) u.2) S :=
    ((hr.line s.toSound).lens hx hp _).gloss.lift.comp (.snd .id)
      (fun _ k => by rw [← uIcc_of_le hp.le, ← boxZ_set_k]; exact k.2)
  have m : (r.lamp a c).Lift x :=
    Plane.KernelTheory.lift ((hr.line s.toSound).span hx hp) _ _
  simp only [spark_eq]
  rw [integralZ_smul, Plane.Kernel.integral_say hp.le m]
  · refine congrArg (factor x • ·) (say_congr (r.lamp a c) hp.le ?_)
    intro y hy
    have wx : Price 0 (r.W (direction a c) y,r.label) :=
      .pair ((t.width _ _ le_rfl (direction_price a c)).maps
        ((hr.point s.toSound (Zs.Icc s.toSound hx hy)).ice)) (label_price _ s hr)
    have g := h.soft hr.int
    constructor
    · exact (g.strikes s.now wx).trans (by rw [h.neutral hr.int,sub_zero]; rfl)
    · exact (g.slopes s.now wx).difZ.symm
  · exact Box.strike_lift i front amp W (.const _) (.const _)
  · exact Box.slope_lift i front amp W (.const _) (.const _)

end Tuned

/-! ## Atom grids -/

abbrev Atom := K × Box.X

def atoms (d : Day) : MeasureZ Atom :=
  gridBoxZ (0, -d.now.hiBandlet) ((d.booth.beats - 1) / 2, d.now.hiBandlet)

def chord (u : Atom) : K := 2 * u.1

def band (u : Atom) : Box.X := Box.front u.2

theorem atoms_set :
    (atoms d).set = (Note.grid d.booth.beats).set ×ˢ (Box.keys d.now).set :=
  gridBoxZ_set_prod ..

theorem atom_chord {u} (hu : u ∈ (atoms d).set) : Active d (chord u) :=
  Note.twice.mp ((atoms_set ▸ hu).1)

theorem Active.int {j} (h : Active d j) : IntK j :=
  (mem_gridBoxZ_set_k.mp h.1).1

theorem lift_chord : Lifts chord :=
  .mul (.const _) (.fst .id)

theorem lift_band : LiftsOn band (atoms d).set :=
  Box.lift_front.comp (.snd .id) (fun _ hu => ((atoms_set ▸ hu).2))

theorem Sun.beats_price (s : Sun d) : Price (-σG) d.booth.beats :=
  (s.ground.frugal.data 8).mono (by rarith)

theorem Sun.kit [Bell.WindowTheory] [Catalyst.Theory] (s : Sun d) :
    d.now.Kit d.booth.beats 1 :=
  Catalyst.Theory.kit s.now zero_lt_one (by rw [one_mul]; exact s.beats_price) s.windows.beats_int

section
variable [IntegrationTheory]

instance (d : Day) : (atoms d).Finite := by unfold atoms; infer_instance

variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem atoms_pair {f : Atom → B} (hf : LiftsOn f (atoms d).set) :
    integralZ (atoms d) f =
      ∫ᶻ j, (∫ᶻ b, f (j,b) ∂Box.keys d.now) ∂Note.grid d.booth.beats :=
  gridBoxZ_prod hf

theorem Sun.atoms_price (s : Sun d) : Price (-1) (atoms d).mass := by
  have e := atoms_pair (d := d) (.const (1:K))
  simp only [integralZ_const, smul_eq_mul, mul_one] at e
  rw [e]
  exact ((Note.grid_mass s.beats_price).mul (Box.keys_mass s.now)).mono (by rarith)

theorem atom_local {f : Atom → B} (hf : LiftsOn f (atoms d).set) {j} (hj : Active d j)
    (k : ∀ u ∈ (atoms d).set, chord u ≠ j → f u = 0) :
    integralZ (atoms d) f = ∫ᶻ b, f (j/2,b) ∂Box.keys d.now := by
  rw [atoms_pair hf]
  refine gridBoxZ_eq_single (Note.half hj.1 hj.2) ?_
  intro j' hj' ne
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro b hb
  exact k _ (atoms_set ▸ ⟨hj',hb⟩) (fun e => ne (by rw [← e]; exact (mul_div_cancel_left₀ _ two_ne_zero).symm))

end

/-- Fourier selection for one column of controls. -/
structure Register (d : Day) where
  tilt : Tilt
  axis : Axis
  c : Part
  i : ℕ
  F : Stave

namespace Register

variable (b : Register d)

def amp (u : Atom) : KC := Box.amplitude b.i (b.F (chord u)) u.2

variable {b}

theorem lift_amp [ArcTheory] [ElemTheory] [FourierTheory]
    (h : Tuned b.i q b.F) : LiftsOn b.amp (atoms d).set :=
  (Box.amplitude_lift b.i h.lift).comp (.pair (lift_chord.restrict _) (.snd .id))
    (fun _ hu => ⟨(atom_chord hu).int, (atoms_set ▸ hu).2⟩)

theorem price_amp [ArcTheory] [ElemTheory] [FourierTheory]
    (h : Tuned b.i q b.F) {u} (hu : u ∈ (atoms d).set) :
    Price q (b.amp u) :=
  (h.soft (atom_chord hu).int).amplitude_price (h.price (atom_chord hu).int) _

variable [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory]
  [Plane.KernelData] [Plane.KernelTheory] [GenericAPI.FubiniTheory]
  [PorchTheory] [SpoolTheory] [Bell.WindowTheory] [RulingTheory]

/-- Collect individual chord and bandlet contributions in a screen observation. -/
theorem collect (h : Tuned b.i q b.F) (s : Sun d) {N} (t : Atlas d N)
    {r : Ruling d} (hr : r.OK) (hj : Active d r.chord) {x} (hx : x ∈ Zs d) (hp : 0 < x)
    {T : Atom → Sq 2 K} (l : LiftsOn T (atoms d).set)
    (on : ∀ u ∈ (atoms d).set, chord u = r.chord →
      T u = r.spark b.axis b.c b.i (band u) (b.amp u) x)
    (off : ∀ u ∈ (atoms d).set, chord u ≠ r.chord → T u = 0) :
    integralZ (atoms d) T = r.sound b.axis b.c b.F x := by
  rw [atom_local l hj off, ← h.sounds s t hr hx hp]
  refine integralZ_congr' fun w hw => ?_
  have e : chord (r.chord/2,w) = r.chord := mul_div_cancel₀ _ two_ne_zero
  rw [on _ (atoms_set ▸ ⟨Note.half hj.1 hj.2,hw⟩) e, amp, e]
  rfl

end Register

namespace Clock

def tune (j : J) : J :=
  if chord j = 0 then j else 0

/-- Weights for the resonant clock triples; zero on the others. -/
def weight (j : J) : KC :=
  (maskCube 1)⁻¹ • chime j

theorem chord_tune (j) : chord (tune j) = 0 := by
  rw [tune]
  split
  · assumption
  · simp [chord]

theorem flat {j} (hj : chord j ≠ 0) : weight j = 0 := by
  rw [weight,chime,ite_eq_right hj,smul_zero]

variable {c : Catalyst K}

theorem tune_mem (hc : c.Good 1) : MapsTo tune (grid c).set (grid c).set := by
  intro j hj
  rw [tune]
  split
  · exact hj
  · have z : (0:K) ∈ c.harmonics.set :=
      mem_gridBoxZ_set_k.mpr ⟨.zero,neg_nonpos.mpr hc.band_pos.le,hc.band_pos.le⟩
    exact grid_set ▸ ⟨z,z,z⟩

theorem tune_lift : LiftsOn tune (grid c).set :=
  lift_cases .id (.const _)

theorem weight_lift (m : Catalyst.MaskRules 1) :
    LiftsOn weight (grid c).set :=
  .smul (.const _) (lift_chime m)

theorem weight_price (m : Catalyst.MaskRules 1) (j) :
    Price (-1) (weight j) :=
  (m.cube_low.inv.smul (price_chime m j)).mono (by rarith)

theorem total [IntegrationTheory] [FourierTheory] [GenericAPI.FubiniTheory]
    {beats} (kit : c.Kit beats 1) : integralZ (grid c) weight = 1 := by
  unfold weight
  rw [integralZ_smul, grid_chime kit, KC.smul_def, ← KC.ofK_mul,
    inv_mul_cancel₀ kit.mask.cube_low.ne_zero, KC.ofK_one]

end Clock

/-! ## Realization via clock weights -/

section
variable {α Z A : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
variable (μ : MeasureZ α)

theorem integral_real [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A] (f : α → Z) :
    (∫ᶻ x, Tint.re (f x) ∂μ) = Tint.re (integralZ μ f) :=
  (map_integralZ μ f (show Z →ₗ[K] A from ⟨⟨_,Tint.re_add⟩,Tint.re_smul⟩)).symm

variable [Module KC Z] [IsScalarTower K KC Z]

theorem integral_cmul_const (f : α → KC) (z : Z) :
    (∫ᶻ x, f x • z ∂μ) = integralZ μ f • z :=
  (map_integralZ μ f (((LinearMap.lsmul KC Z).flip z).restrictScalars K)).symm

theorem integral_cmul (a : KC) (f : α → Z) :
    (∫ᶻ x, a • f x ∂μ) = a • integralZ μ f :=
  (map_integralZ μ f (((LinearMap.lsmul KC Z) a).restrictScalars K)).symm

end

namespace Register
variable (b : Register d)

def lead (u : Atom) : KC := bias (b.amp u)

def gain (u : Atom) (j : Clock.J) : KC := b.lead u * Clock.weight j

theorem total [IntegrationTheory] [FourierTheory] [GenericAPI.FubiniTheory]
    [Bell.WindowTheory] [Catalyst.Theory] (s : Sun d) (u) :
    integralZ (Clock.grid d.now) (b.gain u) = b.lead u := by
  unfold gain
  rw [integral_KC_mul, Clock.total s.kit, mul_one]

theorem pulse [IntegrationTheory] [FourierTheory] [GenericAPI.FubiniTheory]
    [Bell.WindowTheory] [Catalyst.Theory] [Plane.KernelData] (s : Sun d) (r : Ruling d) (u x) :
    (∫ᶻ j, Tint.re (b.gain u j •
      (r.echo b.axis b.c b.i (band u) x - r.echo b.axis b.c b.i (blank (band u)) x))
      ∂Clock.grid d.now) =
        r.spark b.axis b.c b.i (band u) (b.amp u) x := by
  rw [integral_real, integral_cmul_const, b.total s]
  rfl

variable [ArcTheory] [ElemTheory] [FourierTheory] {b} (h : Tuned b.i q b.F)
include h

theorem lift_lead : LiftsOn b.lead (atoms d).set :=
  .neg (.mul (.const _) (lift_amp h))

theorem price_lead {u} (hu : u ∈ (atoms d).set) :
    Price q (b.lead u) :=
  (Price.I.mul (price_amp h hu)).neg.mono (zero_add _).ge

variable [Bell.WindowTheory] [Catalyst.Theory] (s : Sun d)
include s

theorem lift_gain :
    LiftsOn (Function.uncurry b.gain) ((atoms d).set ×ˢ (Clock.grid d.now).set) :=
  .mul ((lift_lead h).comp (.fst .id) (fun _ h => h.1))
    ((Clock.weight_lift s.kit.mask).comp (.snd .id) (fun _ h => h.2))

theorem price_gain {u} (hu : u ∈ (atoms d).set) (j) :
    Price (q-1) (b.gain u j) :=
  ((price_lead h hu).mul (Clock.weight_price s.kit.mask j)).mono (by rarith)

end Register

/-! ## The two slots (bandlet key and blank) and their echo -/

abbrev Slot := WSlot K

abbrev roll (d : Day) := d.now.slots d.booth.beats

abbrev dils (d : Day) := d.now.dilations

def tagBand (s : Bool) (u : Atom) : Box.X :=
  if s then band u else blank (band u)

theorem lift_tagBand (s) :
    LiftsOn (tagBand s) (atoms d).set := by
  cases s
  · exact .pair (.const _) lift_band.snd
  · exact lift_band

theorem blank_mem {c : Catalyst K} (hc : c.Good 1) {x} (hx : x ∈ c.bandlets.set) :
    blank x ∈ c.bandlets.set := by
  rw [Catalyst.bandlets, gridBoxZ_set_prod] at hx ⊢
  exact ⟨mem_gridBoxZ_set_k.mpr ⟨.zero, le_rfl, hc.cap_pos.le⟩, hx.2⟩

theorem Sun.tagBand (h : Sun d) (s) {u} (hu : u ∈ (atoms d).set) :
    tagBand s u ∈ d.now.bandlets.set := by
  have hx := Box.front_mem ((atoms_set ▸ hu).2)
  cases s
  · exact blank_mem h.now hx
  · exact hx

theorem Sun.row_zero (h : Sun d) :
    0 ∈ d.now.rows.set :=
  mem_gridBoxZ_set_k.mpr ⟨.zero,le_rfl, sub_nonneg.mpr h.now.mirrors_ge⟩

theorem Sun.dil_zero (h : Sun d) :
    0 ∈ (dils d).set :=
  mem_gridBoxZ_set_k.mpr ⟨.zero,le_rfl, sub_nonneg.mpr h.now.count_ge⟩

private theorem tilt_mem (t : Tilt) : t.ell ∈ (gridBoxZ (-1) 1).set := by
  apply mem_gridBoxZ_set_pi.mpr
  intro i
  rw [mem_gridBoxZ_set_k]
  simp only [Tilt.ell,Pi.neg_apply,Pi.one_apply]
  rcases t i with _|(_|_)
  · exact ⟨.zero,by norm_num⟩
  · exact ⟨IntK.one.neg,by norm_num [legSign]⟩
  · exact ⟨IntK.one,by norm_num [legSign]⟩

theorem snap_ell (t : Tilt) : Tilt.snap t.ell = t := by
  funext i
  rw [Tilt.snap,Tilt.ell]
  rcases t i with _|(_|_) <;> norm_num [legSign]

namespace Register
variable (b : Register d)

def taste : Taste K :=
  (b.tilt.ell,direction b.axis b.c,fun i => (b.c.2 i).ell)

theorem taste_mem : b.taste ∈ Catalyst.tastes.set := by
  rw [Catalyst.tastes, gridBoxZ_set_prod, gridBoxZ_set_prod]
  refine ⟨tilt_mem _,mem_gridBoxZ_set_pi.mpr (fun i => ?_),
    mem_gridBoxZ_set_pi.mpr (fun i => tilt_mem _)⟩
  apply mem_gridBoxZ_set_k.mpr
  change IntK (direction b.axis b.c i) ∧ -1 ≤ direction b.axis b.c i ∧ direction b.axis b.c i ≤ 1
  rcases direction_mem b.axis b.c i with h | h <;> rw [h]
  · exact ⟨.zero,by norm_num⟩
  · exact ⟨.one,by norm_num⟩

/-- Exactly the slots used, with variable dilation. -/
def slot (s : Bool) (u : Atom) (n : K) : Slot :=
  ((b.i, chord u, b.taste), tagBand s u, 0, n, 0)

variable (s : Bool)

theorem lift_slot :
    LiftsOn (Function.uncurry (b.slot s)) ((atoms d).set ×ˢ univ) :=
  .pair (.pair (.const _)
    (.pair (lift_chord.comp (.fst .id) (mapsTo_univ ..)) (.const _)))
    (.pair ((lift_tagBand s).comp (.fst .id) (fun _ h => h.1))
      (.pair (.const _) (.pair (.snd .id) (.const _))))

theorem snap (u n) : Tilt.snap (b.slot s u n).ell = b.tilt :=
  snap_ell _

theorem colors (r : Ruling d) {u} (e : chord u = r.chord) (n) :
    r.slotSlope (b.slot s u n) = Plane.ink r.colors b.c := by
  funext i
  rw [Ruling.slotSlope, Booth.silk]
  rw [show (b.slot s u n).chord = r.chord from e]
  rfl

variable [Catalyst.Theory]

theorem mem (h : Sun d) (hi : b.i < nAct) {u} (hu : u ∈ (atoms d).set)
    {n} (hn : n ∈ (dils d).set) : b.slot s u n ∈ (roll d).set :=
  (Catalyst.Theory.boxes _ _).slot.mpr
    ⟨⟨_,hi,rfl⟩,(atom_chord hu).1,b.taste_mem,h.tagBand s hu,h.row_zero,hn,.inl rfl⟩

theorem index (u n) : (b.slot s u n).index = b.i :=
  (Catalyst.Theory.boxes d.now 0).index rfl

theorem wavenumber (u n) : (b.slot s u n).wavenumber 1 = Box.freq b.i (tagBand s u) := by
  rw [WSlot.wavenumber,index]
  rfl

theorem phase (u n t y) : KC.wave ((b.slot s u n).launchPhase 1 t y) =
    Box.shift b.i (tagBand s u) t y := by
  rw [WSlot.launchPhase,index]
  rfl

open Ruling

theorem echo [Plane.KernelData] [Plane.KernelTheory] [RulingTheory]
    (h : Sun d) {r : Ruling d} (hr : r.OK) {x} (hx : x ∈ Zs d) (hp : 0 < x)
    {u} (e : chord u = r.chord) (n)
    {A B : Fin 3 → Plane.Amp} :
    let m := b.slot s u n
    let e := r.screenTilt m.tilt
    let k := m.wavenumber 1
    0 ≤ k →
    Plane.Played r.thread x e k (r.slotSlope m) A B →
    r.echo b.axis b.c b.i (tagBand s u) x =
      (x.sin ^ 2) • KC.wave (m.launchPhase 1 r.label.1 r.label.2) •
        Plane.stress r.thread e k A B x := by
  dsimp only
  intro hk w
  have l := hr.line h.toSound
  rw [Plane.KernelTheory.stress_eq (l.span hx hp) (l.lens hx hp _) hk w x ⟨hp,le_rfl⟩,
    wavenumber, colors _ _ _ e, phase]
  exact launch_echo ..

end Register

/-! ## Depositing a coefficient into the slots

The packet identity, after clock averaging for a pair of slots, will
give a certain difference:
over dilations, integrate `weight` times the difference between the
slots' cubic values; multiply by `lead`. Here we prepare for
realizing this as pairing with a single profile on all slots.
-/

open Classical in
def spike (m s : Slot) : KC := if m = s then 1 else 0

theorem spike_price (m s) : Price 0 (spike m s) := by
  unfold spike
  split <;> [exact Price.one; exact Price.zero]

theorem Sun.lift_spike [Bell.WindowTheory] [Catalyst.Theory] (h : Sun d)
    {A R : Type} [Reps A R] {S : Set A} {m x : A → Slot}
    (lm : LiftsOn m S) (lx : LiftsOn x S)
    (hm : MapsTo m S (roll d).set) (hx : MapsTo x S (roll d).set) :
    LiftsOn (fun a => spike (m a) (x a)) S := by
  obtain ⟨b⟩ := h.kit.badge
  have l := (b.tag_lifts.comp lm hm).sub (b.tag_lifts.comp lx hx)
  have i : ∀ a ∈ S, IntK (b.tag (m a) - b.tag (x a)) :=
    fun _ ha => (b.tag_int (hm ha)).sub (b.tag_int (hx ha))
  refine (Box.lift_int_sign l i
    (Box.lift_int_sign l.neg (fun _ ha => (i _ ha).neg) (.const 1) (.const 0)) (.const 0)).congr ?_
  intro a ha
  simp only [neg_nonneg, sub_nonneg, sub_nonpos, ← ite_and, le_antisymm_iff.symm]
  have inv : LeftInvOn b.read b.tag (roll d).set := fun _ => b.read_tag
  classical
  exact if_congr ((inv.injOn.eq_iff (hx ha) (hm ha)).trans eq_comm) rfl rfl

section
variable [IntegrationTheory]

local instance (c : Catalyst K) (beats) : (c.slots beats).Finite := by
  unfold Catalyst.slots
  infer_instance
local instance (c : Catalyst K) : c.dilations.Finite := by
  unfold Catalyst.dilations
  infer_instance

theorem integral_spike {Z R : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Reps Z R] [AddCommGroup R] [Module ℝ R] [RepsCart Z R] [Module KC Z]
    (f : Slot → Z) {x} (hx : x ∈ (roll d).set) :
    (∫ᶻ m, spike m x • f m ∂roll d) = f x := by
  refine (gridBoxZ_eq_single hx ?_).trans (by simp [spike])
  intro m _ h
  rw [spike,ite_eq_right h,zero_smul]

abbrev Ink := Slot → KC

/-- An input to normalized cubic synthesis. We reserve the second
copy to realize coefficients by unit phases. -/
structure Usable (d : Day) (i : ℕ) (q : ℝ) (f : Ink) : Prop where
  lift : LiftsOn f (roll d).set
  price {m} : m ∈ (roll d).set → Price q (f m)
  copy {m} : m ∈ (roll d).set → f m ≠ 0 → m.index = i ∧ m.copyNum = 0

namespace Register
variable (b : Register d)

def spikes (u : Atom) (m : Slot) (n : K) : KC :=
  d.now.weight n • (spike m (b.slot true u n) - spike m (b.slot false u n))

def grain (u : Atom) (m : Slot) : KC :=
  b.lead u * integralZ (dils d) (b.spikes u m)

def ink : Ink :=
  fun m => ∫ᶻ u, b.grain u m ∂atoms d

variable [Bell.WindowTheory] [Catalyst.Theory] {b}
  (s : Sun d) (hi : b.i < nAct)

include s hi

omit [IntegrationTheory] in
theorem lift_spikes {A R : Type} [Reps A R] {S : Set A}
    {u : A → Atom} {m : A → Slot} {n : A → K}
    (lu : LiftsOn u S) (lm : LiftsOn m S) (ln : LiftsOn n S)
    (hu : MapsTo u S (atoms d).set) (hm : MapsTo m S (roll d).set) (hn : MapsTo n S (dils d).set) :
    LiftsOn (fun p => b.spikes (u p) (m p) (n p)) S := by
  have l (t) : LiftsOn (fun p => spike (m p) (b.slot t (u p) (n p))) S := by
    exact s.lift_spike lm ((b.lift_slot t).comp (lu.pair ln) (fun _ h => ⟨hu h,trivial⟩))
      hm (fun _ h => b.mem t s hi (hu h) (hn h))
  exact .smul (s.now.weight_lifts.comp ln hn) ((l true).sub (l false))

omit s hi [IntegrationTheory] [Bell.WindowTheory] in
theorem grain_zero {m : Slot} (hm : ¬ (m.index = b.i ∧ m.copyNum = 0)) (u) :
    b.grain u m = 0 := by
  have k (t n) : m ≠ b.slot t u n := by
    rintro rfl
    exact hm ⟨b.index ..,rfl⟩
  have z : b.spikes u m = fun _ => 0 := by
    funext n
    rw [spikes,spike,ite_eq_right (k true n),spike,ite_eq_right (k false n),sub_zero,smul_zero]
  rw [grain,z,integralZ_zero,mul_zero]

section
variable [ArcTheory] [ElemTheory] [FourierTheory] (h : Tuned b.i q b.F)
include h

theorem lift_grain [GenericAPI.FubiniTheory] :
    LiftsOn (fun x => b.grain x.2 x.1) ((roll d).set ×ˢ (atoms d).set) :=
  .mul ((lift_lead h).comp (.snd .id) (fun _ h => h.2))
    (.integralZ_finite (lift_spikes s hi (.snd (.fst .id)) (.fst (.fst .id)) (.snd .id)
      (fun _ h => h.1.2) (fun _ h => h.1.1) (fun _ h => h.2)))

variable [GenericAPI.BoundTheory]

theorem price_grain {m} (hm : m ∈ (roll d).set) {u} (hu : u ∈ (atoms d).set) :
    Price (q-1) (b.grain u m) :=
  ((price_lead h hu).mul (price_integralZ_finite (dilations_mass s.now)
    (lift_spikes s hi (.const u) (.const m) .id (fun _ _ => hu) (fun _ _ => hm) (mapsTo_id _))
    (fun n hn => (s.now.weight_price n hn).smul
      ((spike_price ..).sub (spike_price ..))))).mono (by rarith)

theorem usable [GenericAPI.FubiniTheory] : Usable d b.i (q-2) b.ink where
  lift := .integralZ_finite (lift_grain s hi h)
  price {m} hm :=
    (price_integralZ_finite s.atoms_price ((lift_grain s hi h).comp (.pair (.const m) .id)
      (fun _ h => ⟨hm,h⟩)) (fun _ hu => price_grain s hi h hm hu)).mono (by rarith)
  copy {m} _ hn := by
    by_contra e
    exact hn ((integralZ_congr' (fun _ _ => grain_zero e _)).trans (integralZ_zero _))

end

variable [GenericAPI.FubiniTheory]
  {Z R : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z R] [AddCommGroup R] [Module ℝ R] [RepsCart Z R]
  [Module KC Z] [IsScalarTower K KC Z] [SMul ℂ R] [RepsSMul KC ℂ Z R]
  {pay : Slot → Z} (l : LiftsOn pay (roll d).set)
include l

private theorem pay_grain {u} (hu : u ∈ (atoms d).set) :
    (∫ᶻ m, b.grain u m • pay m ∂roll d) =
      b.lead u • ∫ᶻ n, d.now.weight n •
        (pay (b.slot true u n) - pay (b.slot false u n)) ∂dils d := by
  simp only [grain, ← smul_smul, integral_cmul]
  simp only [← integral_cmul_const]
  rw [integralZ_swap_finite]
  · refine congrArg (_ • ·) (integralZ_congr' (fun n hn => ?_))
    simp only [spikes, smul_assoc, sub_smul, integralZ_smul, integralZ_sub,
      integral_spike _ (b.mem true s hi hu hn), integral_spike _ (b.mem false s hi hu hn)]
  · exact (lift_spikes s hi (.const u) (.fst .id) (.snd .id)
      (fun _ _ => hu) (fun _ h => h.1) (fun _ h => h.2)).smul
      (l.comp (.fst .id) (fun _ h => h.1))

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A]

theorem release {u} (hu : u ∈ (atoms d).set) (f : Bool → K → Clock.J → Z)
    (lf : ∀ t, LiftsOn (Function.uncurry (f t)) ((dils d).set ×ˢ (Clock.grid d.now).set))
    (read : ∀ n ∈ (dils d).set, ∀ t, pay (b.slot t u n) =
      mon 1 • ∫ᶻ j, Clock.weight j • f t n j ∂Clock.grid d.now) :
    Tint.re (∫ᶻ m, b.grain u m • pay m ∂roll d) =
      ∫ᶻ j, Tint.re (b.gain u j •
        (mon 1 • (∫ᶻ n, d.now.weight n • f true n j ∂dils d) -
         mon 1 • (∫ᶻ n, d.now.weight n • f false n j ∂dils d))) ∂Clock.grid d.now := by
  rw [integral_real,pay_grain s hi l hu]
  let g n j := Clock.weight j • d.now.weight n • (f true n j - f false n j)
  have e : (∫ᶻ n, d.now.weight n •
        (pay (b.slot true u n) - pay (b.slot false u n)) ∂dils d) =
      mon 1 • ∫ᶻ n, (∫ᶻ j, g n j ∂Clock.grid d.now) ∂dils d := by
    rw [← integralZ_smul]
    refine integralZ_congr' fun n hn => ?_
    rw [read n hn,read n hn, ← smul_sub, ← integralZ_sub, smul_comm, ← integralZ_smul]
    simp only [g, ← smul_sub, smul_comm (d.now.weight n)]
  rw [e,integralZ_swap_finite]
  · rw [← integralZ_smul, ← integral_cmul]
    refine congrArg Tint.re (integralZ_congr' fun j _ => ?_)
    simp only [g, integral_cmul, ← smul_sub, ← integralZ_sub, smul_comm (mon 1) (Clock.weight j),
      gain, ← smul_smul]
  · exact ((Clock.weight_lift s.kit.mask).comp (.snd .id) (fun _ h => h.2)).smul
      ((s.now.weight_lifts.comp (.fst .id) (fun _ h => h.1)).smul ((lf true).sub (lf false)))

theorem pay_ink [ArcTheory] [ElemTheory] [FourierTheory] (h : Tuned b.i q b.F) :
    Tint.re (∫ᶻ m, b.ink m • pay m ∂roll d) =
      ∫ᶻ u, Tint.re (∫ᶻ m, b.grain u m • pay m ∂roll d) ∂atoms d := by
  rw [integral_real]
  simp only [ink, ← integral_cmul_const]
  rw [integralZ_swap_finite]
  exact (lift_grain s hi h).smul (l.comp (.fst .id) (fun _ h => h.1))

end Register
end

/-! ## Phase realization

Any sufficiently small usable profile can be played using unit phases.
One subtlety is lifting a phase split: there's no good lower bound on the
input to the split, and one shouldn't expect a continuous choice at zero.
We exploit discrete indexing to use a choice on representatives.
-/

namespace Phase

omit [Zoom] in
private theorem split_raw (z : ℂ) (hz : ‖z‖ < 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖z-w‖ = 1 := by
  by_cases hz' : z = 0
  · exact ⟨1,by simp [hz']⟩
  let r := ‖z‖ / 2
  let s := Real.sqrt (1-r^2)
  have r0 : 0 ≤ r := div_nonneg (norm_nonneg _) zero_le_two
  have r1 : r ≤ 1 := (div_le_one zero_lt_two).mpr (hz.le.trans (by norm_num))
  have s2 : s^2 = 1 - r^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ r0 r1))
  have k (v : ℝ) (h : v^2 = 1-r^2) : ‖(⟨r,v⟩:ℂ)‖ = 1 := by
    have e : ‖(⟨r,v⟩:ℂ)‖ ^ 2 = (1:ℝ)^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only
      rw [← sq, ← sq, h, one_pow, add_sub_cancel]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp e
  let a : ℂ := z / ↑‖z‖
  have n : ‖a‖ = 1 := by simp [a,hz']
  refine ⟨a * ⟨r,s⟩, by rw [norm_mul,n, k _ s2, one_mul], ?_⟩
  have e : z - a * ⟨r,s⟩ = a * ⟨r,-s⟩ := by
    rw [sub_eq_iff_eq_add, ← mul_add, show (⟨r,-s⟩:ℂ) + ⟨r,s⟩ = ↑‖z‖ by apply Complex.ext <;> simp [r]]
    exact (div_mul_cancel₀ _ (by simp [hz'])).symm
  rw [e,norm_mul,n, k _ (by rw [neg_sq,s2]), one_mul]

open Ultra

private theorem snap {n : Hy ℤ} {m : K} {x : Hy ℝ} (hm : Reads m (fun [UIdx] => (n:ℝ))) (hx : Reads m x) :
    Ev (round x = n) := by
  have r : Reads ((1:K)/2) (fun [UIdx] => (1/2 : ℝ)) :=
    Reads.one.div (.ofNat 2) two_ne_zero
  have p : (0:K) < 1/2 := one_half_pos
  exact (((hm.sub r).ev_lt hx (sub_lt_self _ p)).and
    (hx.ev_lt (hm.add r) (lt_add_of_pos_right _ p))).mono fun h =>
      round_eq_iff.mpr ⟨h.1.le,h.2⟩

private theorem unit_reads (w : Hy ℂ) (h : Ev (‖w‖ = 1)) : ∃ z : KC, Reads z w := by
  obtain ⟨r,hr⟩ : ∃ r, Reads r w.re :=
    ((Moderate.const 1).of_bound (.of_abs_le (h.mono fun e => by
      rw [abs_one,← e]; exact Complex.abs_re_le_norm _))).exists_value
  obtain ⟨s,hs⟩ : ∃ s, Reads s w.im :=
    ((Moderate.const 1).of_bound (.of_abs_le (h.mono fun e => by
      rw [abs_one,← e]; exact Complex.abs_im_le_norm _))).exists_value
  refine ⟨KC.mk r s, ?_⟩
  rw [reads_kc_iff, KC.mk_re, KC.mk_im]
  exact ⟨hr,hs⟩

private def leftRaw (z : ℂ) : ℂ :=
  Classical.epsilon fun w => ‖w‖ = 1 ∧ ‖z-w‖ = 1

private theorem left_reads {z : Hy ℂ} {a : KC} (hz : Reads a z) (ha : a.abs < 1) :
    ∃ c : KC, Reads c (fun [UIdx] => leftRaw z) ∧ c.abs = 1 ∧ (a-c).abs = 1 := by
  have e : Ev (‖leftRaw z‖ = 1 ∧ ‖z-leftRaw z‖ = 1) :=
    (hz.norm.ev_lt .one ha).mono fun h => Classical.epsilon_spec (split_raw _ h)
  obtain ⟨c,hc⟩ := unit_reads _ (e.mono fun h => h.1)
  exact ⟨c,hc,hc.norm.eq .one (e.mono fun h => h.1),(hz.sub hc).norm.eq .one (e.mono fun h => h.2)⟩

private theorem int_left {S : Set K} {a : K → KC} (l : LiftsOn a S)
    (ha : ∀ m ∈ S, IntK m ∧ (a m).abs < 1) :
    ∃ b, LiftsOn b S ∧ ∀ m ∈ S, (b m).abs = 1 ∧ (a m - b m).abs = 1 := by
  obtain ⟨f,hf⟩ := l
  let g : Hy (ℝ → ℂ) := fun [UIdx] x => leftRaw (f (round x))
  have e (m) (hm : m ∈ S) :
      ∃ c : KC, (∀ {x : Hy ℝ}, Reads m x → Reads c (fun [UIdx] => g x)) ∧
        c.abs = 1 ∧ (a m-c).abs = 1 := by
    obtain ⟨⟨n,hn⟩,hs⟩ := ha m hm
    obtain ⟨c,hc,h⟩ := left_reads (hf hm hn) hs
    refine ⟨c,fun hx => hc.congr ?_,h⟩
    exact (snap hn hx).mono fun h => congrArg (fun i : ℤ => leftRaw (f i)) h.symm
  choose! b hb using e
  exact ⟨b,⟨g,fun _ hm _ hx => (hb _ hm).1 hx⟩,fun _ hm => (hb _ hm).2⟩

variable [Bell.WindowTheory] [Catalyst.Theory] (s : Sun d)

include s in
theorem left {a : Ink} (l : LiftsOn a (roll d).set)
    (ha : ∀ m ∈ (roll d).set, (a m).abs < 1) :
    ∃ b, LiftsOn b (roll d).set ∧ ∀ m ∈ (roll d).set,
      (b m).abs = 1 ∧ (a m - b m).abs = 1 := by
  obtain ⟨t⟩ := s.kit.badge
  let S := t.tag '' (roll d).set
  have i : S ⊆ {x | IntK x} := by rintro _ ⟨m,hm,rfl⟩; exact t.tag_int hm
  have r : MapsTo t.read S (roll d).set := by
    rintro _ ⟨m,hm,rfl⟩
    rwa [t.read_tag hm]
  obtain ⟨b,lb,hb⟩ := int_left (l.comp (t.read_lifts.mono i) r)
    (fun _ h => ⟨i h,ha _ (r h)⟩)
  refine ⟨_,lb.comp t.tag_lifts (mapsTo_image ..),fun m hm => ?_⟩
  simpa only [t.read_tag hm] using hb _ (mem_image_of_mem _ hm)

def setCopy (m : Slot) (k : K) : Slot :=
  (m.1,m.2.1,m.2.2.1,m.2.2.2.1,k)

def other (m : Slot) : Slot := setCopy m (1-m.copyNum)

omit [Bell.WindowTheory] [Catalyst.Theory] in
theorem involution (m : Slot) : other (other m) = m := by
  simp only [other,setCopy,WSlot.copyNum,sub_sub_cancel]

omit [Bell.WindowTheory] [Catalyst.Theory] in
theorem liftCopy : Lifts (WSlot.copyNum : Slot → K) :=
  .snd (.snd (.snd (.snd .id)))

omit [Bell.WindowTheory] [Catalyst.Theory] in
theorem lift_other : Lifts other :=
  .pair (.fst .id) (.pair (.fst (.snd .id)) (.pair (.fst (.snd (.snd .id)))
    (.pair (.fst (.snd (.snd (.snd .id)))) (.sub (.const _) liftCopy))))

omit [Bell.WindowTheory] in
theorem copy {m} (hm : m ∈ (roll d).set) :
    m.copyNum = 0 ∨ m.copyNum = 1 :=
  ((Catalyst.Theory.boxes _ _).slot.mp hm).copy

omit [Bell.WindowTheory] in
theorem maps : MapsTo other (roll d).set (roll d).set := by
  intro m hm
  have t := Catalyst.Theory.boxes d.now d.booth.beats
  have j := t.slot.mp hm
  refine t.slot.mpr ⟨j.group,j.chord,j.taste,j.bandlet,j.mirror,j.dilation,?_⟩
  change 1-m.copyNum = 0 ∨ 1-m.copyNum = 1
  rcases j.copy with h | h <;> simp [h]

include s

structure Pair (d : Day) (a z : Ink) : Prop where
  lift : LiftsOn z (roll d).set
  unit (m) : m ∈ (roll d).set → (z m).abs = 1
  sum (m) : m ∈ (roll d).set → z m + z (other m) = a m + a (other m)

theorem pair {a : Ink} (l : LiftsOn a (roll d).set)
    (h : ∀ m ∈ (roll d).set, (a m + a (other m)).abs < 1) :
    ∃ z, Pair d a z := by
  let t := fun m => a m + a (other m)
  have lt : LiftsOn t (roll d).set := l.add (l.comp (lift_other.restrict _) maps)
  obtain ⟨b,lb,hb⟩ := left s lt h
  let z := fun m : Slot => (1-m.copyNum) • b m + m.copyNum • (t (other m) - b (other m))
  have lc := liftCopy.restrict (roll d).set
  refine ⟨z, ((LiftsOn.sub (.const _) lc).smul lb).add
    (lc.smul ((lt.sub lb).comp (lift_other.restrict _) maps)), ?_, ?_⟩
  · intro m hm
    rcases copy hm with e | e
    · simpa [z,e] using (hb _ hm).1
    · simpa [z,e] using (hb _ (maps hm)).2
  · intro m hm
    have o : (other m).copyNum = 1-m.copyNum := rfl
    rcases copy hm with e | e <;> simp [z,o,e,involution,t,add_comm]

theorem of_high {a : Ink} (l : LiftsOn a (roll d).set)
    (h : ∀ m ∈ (roll d).set, High 0 (a m)) :
    ∃ z, Pair d a z := by
  apply pair s l
  intro m hm
  exact lt_of_le_of_lt (le_abs_self _) (by
    simpa only [mon_zero] using ((h _ hm).add (h _ (maps hm))).norm.abs_lt_mon)

variable [IntegrationTheory] [GenericAPI.FubiniTheory]
  {Z R : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z R] [AddCommGroup R] [Module ℝ R] [RepsCart Z R]
  [Module KC Z] [SMul ℂ R] [RepsSMul KC ℂ Z R]

theorem invariant {f : Slot → Z} (l : LiftsOn f (roll d).set) :
    (∫ᶻ m, f (other m) ∂roll d) = integralZ (roll d) f := by
  have : (roll d).Finite := by unfold roll Catalyst.slots; infer_instance
  calc
    _ = ∫ᶻ m, (∫ᶻ n, spike n (other m) • f n ∂roll d) ∂roll d :=
      integralZ_congr fun _ hm => (integral_spike f (maps hm)).symm
    _ = _ := by
      rw [integralZ_swap_finite]
      · refine integralZ_congr' fun n hn => ?_
        rw [roll, Catalyst.slots, gridBoxZ_eq_single (maps hn)]; swap
        · intro m _ ne
          rw [spike,ite_eq_right (show n ≠ other m from fun e => ne (by rw [e,involution])),zero_smul]
        · rw [involution,spike,ite_eq_left rfl,one_smul]
      · exact (s.lift_spike (.snd .id) (lift_other.comp (.fst .id) (mapsTo_univ ..))
          (fun _ h => h.2) (fun _ h => maps h.1)).smul (l.comp (.snd .id) (fun _ h => h.2))

theorem Pair.play {a z} (p : Pair d a z) (la : LiftsOn a (roll d).set)
    {v : Slot → Z} (l : LiftsOn v (roll d).set)
    (k : ∀ m ∈ (roll d).set, v (other m) = v m) :
    (∫ᶻ m, z m • v m ∂roll d) = ∫ᶻ m, a m • v m ∂roll d := by
  let f := fun m => z m • v m
  let g := fun m => a m • v m
  have e := invariant s (f := f) (p.lift.smul l)
  have d' := invariant s (f := g) (la.smul l)
  apply smul_right_injective Z (show (2:K) ≠ 0 by norm_num)
  simp only [two_smul]
  refine (congrArg (_ + ·) e.symm).trans (Eq.trans ?_ (congrArg (_ + ·) d'))
  rw [← integralZ_add, ← integralZ_add]
  apply integralZ_congr
  intro m hm
  dsimp only [f,g]
  rw [k m hm, ← add_smul, ← add_smul, p.sum m hm]

end Phase

end

/-!
# Joining screen responses

During cubic synthesis we interpolate a target screen tensor in
ruling coordinates. Several bookkeeping points:

* The tensors actually live in the event chart. An observation
  (`Shows`) encodes the pullback to the ruling chart on a leaf of
  constant q. We use symmetric tensors and will know vanishing
  in the longitudinal slot, so that the essential datum is a 2×2
  matrix.
* For periodic tensors we only need to know matching in one
  time translate. We want to work close to the designated
  center of the chord window: that's where we set up the
  Volterra inversion.
* Matching is coordinated on the sphere of labels by our
  angular partition (`Axis.weight`). This doesn't require
  transition laws for plane kernels. For each contribution
  with nonzero weight we can work in the designated patch for
  that contribution, and when the weight is zero we will have
  control in any patch.

Cf. the width synthesis in `gfast`.
-/

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table

variable [Zoom]

def pull (J A : Sq 4 K) := Jᵀ * A * J

/-- Pullback data on a leaf, for use on symmetric tensors. -/
structure Shows (J A : Sq 4 K) (S : Sq 2 K) : Prop where
  yy : view J A = S
  row {i} : i ≠ 0 → pull J A 1 i = 0

def Blind (ξ : KV 4) (A : Sq 4 K) : Prop :=
  ∀ u v, ξ ⬝ᵥ u = 0 → ξ ⬝ᵥ v = 0 → u ⬝ᵥ (A *ᵥ v) = 0

def Hush (ξ L : KV 4) (A : Sq 4 K) : Prop :=
  ∀ v, ξ ⬝ᵥ v = 0 → L ⬝ᵥ (A *ᵥ v) = 0

/-! ## Screen tests -/

variable {A B J : Sq 4 K} {ξ : KV 4} {R S : Sq 2 K}

def project (J : Sq 4 K) : Sq 4 K →ₗ[K] Sq 4 K where
  toFun := pull J
  map_add' _ _ := by simp only [pull,mul_add,add_mul]
  map_smul' _ _ := by simp only [pull,Matrix.mul_smul, Matrix.smul_mul,RingHom.id_apply]

def observe (J : Sq 4 K) : Sq 4 K →ₗ[K] Sq 2 K :=
  (show Sq 4 K →ₗ[K] Sq 2 K from ⟨⟨yy,fun _ _ => rfl⟩, fun _ _ => rfl⟩).comp (project J)

def long (J : Sq 4 K) (i : Fin 4) : Sq 4 K →ₗ[K] K :=
  (show Sq 4 K →ₗ[K] K from ⟨⟨fun m => m 1 i,fun _ _ => rfl⟩,
    fun _ _ => rfl⟩).comp (project J)

theorem pull_symm (h : A.IsSymm) (J) : (pull J A).IsSymm := by
  rw [pull,Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,h.eq,
    Matrix.transpose_transpose,mul_assoc]

theorem pull_pair (u v) :
    (J *ᵥ u) ⬝ᵥ (A *ᵥ (J *ᵥ v)) = u ⬝ᵥ ((pull J A) *ᵥ v) := by
  rw [pull,mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ Jᵀ, Matrix.vecMul_transpose]

namespace Shows

theorem obs (h : Shows J A R) : observe J A = R := h.yy

theorem longitudinal (h : Shows J A R) {i} (hi : i ≠ 0) :
    long J i A = 0 := h.row hi

theorem mk' (yy : observe J A = R) (l : ∀ i, i ≠ 0 → long J i A = 0) :
    Shows J A R := ⟨yy,l _⟩

theorem zero : Shows J 0 0 := mk' (map_zero _) fun _ _ => map_zero _

theorem sub (h : Shows J A R) (g : Shows J B S) :
    Shows J (A-B) (R-S) :=
  mk' (by rw [map_sub,h.obs,g.obs])
    fun i hi => by rw [map_sub,h.longitudinal hi,g.longitudinal hi,sub_self]

theorem smul (h : Shows J A R) (k : K) :
    Shows J (k • A) (k • R) :=
  mk' (by rw [map_smul,h.obs])
    fun i hi => by rw [map_smul,h.longitudinal hi,smul_zero]

theorem sum {ι : Type} [Fintype ι] {A : ι → Sq 4 K} {R : ι → Sq 2 K}
    (h : ∀ x, Shows J (A x) (R x)) :
    Shows J (∑ x, A x) (∑ x, R x) := by
  apply mk'
  · rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => (h _).obs
  · intro i hi
    rw [map_sum]
    exact Finset.sum_eq_zero fun _ _ => (h _).longitudinal hi

theorem integral [IntegrationTheory] {X : Type}
    {μ : MeasureZ X} {A : X → Sq 4 K} {R : X → Sq 2 K}
    (h : ∀ x ∈ μ.set, Shows J (A x) (R x)) :
    Shows J (integralZ μ A) (integralZ μ R) := by
  apply mk'
  · rw [map_integralZ]
    exact integralZ_congr' fun _ hx => (h _ hx).obs
  · intro i hi
    rw [map_integralZ]
    rw [← integralZ_zero (μ := μ)]
    exact integralZ_congr' fun _ hx => (h _ hx).longitudinal hi

omit [Zoom] in
private theorem index_cases {i} (hi : i ≠ 0) : i = 1 ∨ ∃ j, i = yyIx j := by
  fin_cases i
  · contradiction
  · left; rfl
  · exact .inr ⟨0,rfl⟩
  · exact .inr ⟨1,rfl⟩

theorem leaf (h : Shows J A 0) (hs : A.IsSymm) {i j}
    (hi : i ≠ 0) (hj : j ≠ 0) : pull J A i j = 0 := by
  rcases index_cases hi with rfl|⟨i,rfl⟩
  · exact h.row hj
  rcases index_cases hj with rfl|⟨j,rfl⟩
  · rw [(pull_symm hs _).apply]
    exact h.row hi
  exact Matrix.ext_iff.mpr h.yy i j

theorem flip_dot (hq : Jᵀ *ᵥ ξ = Pi.single 0 1) (v) :
    ξ ⬝ᵥ (J *ᵥ v) = v 0 := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hq,single_dotProduct,one_mul]

theorem blind (h : Shows J A 0) (hs : A.IsSymm) (det : J.det ≠ 0)
    (hq : Jᵀ *ᵥ ξ = Pi.single 0 1) : Blind ξ A := by
  have surj : Function.Surjective J.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((J.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr det))
  intro u v
  obtain ⟨u,rfl⟩ := surj u
  obtain ⟨v,rfl⟩ := surj v
  rw [flip_dot hq,flip_dot hq,pull_pair]
  intro hu hv
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · rw [hi,hu,zero_mul]
  · refine mul_eq_zero_of_right _ ?_
    change ∑ j, pull J A i j * v j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · rw [hj,hv,mul_zero]
    · rw [h.leaf hs hi hj,zero_mul]

end Shows

theorem Blind.sum {ι : Type} [Fintype ι] {A : ι → Sq 4 K}
    (h : ∀ i, Blind ξ (A i)) :
    Blind ξ (∑ i, A i) := by
  intro u v hu hv
  rw [Matrix.sum_mulVec,dotProduct_sum]
  exact Finset.sum_eq_zero (fun i _ => h i _ _ hu hv)

theorem Hush.shows {L} (h : Hush ξ L A) {k : K}
    (hq : Jᵀ *ᵥ ξ = Pi.single 0 1)
    (hz : J *ᵥ Pi.single 1 1 = k • L) :
    Shows J A (view J A) := by
  refine ⟨rfl, fun {i} hi => ?_⟩
  have c := pull_pair (J:=J) (A:=A) (Pi.single 1 1) (Pi.single i 1)
  rw [single_dotProduct,one_mul, Matrix.mulVec_single_one (pull J A),hz,smul_dotProduct,
    h _ (by rw [Shows.flip_dot hq, Pi.single_eq_of_ne (Ne.symm hi)]),smul_zero] at c
  exact c.symm

variable {d : Day}

theorem Ruling.Point.shows {r : Ruling d} {w} (p : r.Point w)
    (h : Hush (r.dq w) (r.pen.ray d.g r.leg (r.x w)) A) :
    Shows (r.J w) A (view (r.J w) A) :=
  h.shows p.dq p.radial

/-! ## Observation from bands and clocks -/

def paintC (J : Sq 4 K) : Sq 4 KC := Matrix.of fun i j => J i j

def pullC (J : Sq 4 K) (A : Sq 4 KC) : Sq 4 KC :=
  (paintC J)ᵀ * A * paintC J

theorem pull_re (A : Sq 4 KC) :
    pull J (Tint.re A) = Tint.re (pullC J A) := by
  ext i j
  change _ = (pullC J A i j).re
  simp [pull,pullC,Matrix.mul_apply,paintC, KC.re_sum, KC.mul_re]
  rfl

theorem Shows.colored {A : Sq 4 KC} {S : Sq 2 KC} (z : KC)
    (hy : Cubic.yy (pullC J A) = S) (hr : ∀ i, i ≠ 0 → pullC J A 1 i = 0) :
    Shows J (Tint.re (z • A)) (Tint.re (z • S)) := by
  have e : pull J (Tint.re (z • A)) = Tint.re (z • pullC J A) := by
    rw [pull_re,pullC,Matrix.mul_smul,Matrix.smul_mul]; rfl
  constructor
  · rw [← hy]
    change Cubic.yy (pull _ _) = _
    rw [e]; rfl
  · intro i hi
    rw [e]
    change (z • pullC J A 1 i).re = 0
    rw [hr _ hi,smul_zero]; simp

namespace Register
variable [FourierTheory] [IntegrationTheory] [Plane.KernelData] [GenericAPI.FubiniTheory]
  [Bell.WindowTheory]
  {q : ℝ} {b : Register d}

theorem showsClock [Catalyst.Theory] (s : Sun d) (r : Ruling d)
    {u : Atom} {x} {A : Clock.J → Sq 4 K}
    (h : ∀ j ∈ (Clock.grid d.now).set,
      Shows (r.J x) (A j) (Tint.re (b.gain u j •
        (r.echo b.axis b.c b.i (band u) x - r.echo b.axis b.c b.i (blank (band u)) x)))) :
    Shows (r.J x) (integralZ (Clock.grid d.now) A)
      (r.spark b.axis b.c b.i (band u) (b.amp u) x) := by
  rw [← b.pulse s]
  exact .integral h

theorem showsAtom [Plane.KernelTheory] [PorchTheory] [SpoolTheory] [RulingTheory]
    [ArcTheory] [ElemTheory] (h : Tuned b.i q b.F) (s : Sun d) {N} (t : Atlas d N)
    {r : Ruling d} (hr : r.OK) (hj : Active d r.chord) {x} (hx : x ∈ Zs d) (hp : 0 < x)
    {A : Atom → Sq 4 K} (l : LiftsOn A (atoms d).set)
    (on : ∀ u ∈ (atoms d).set, chord u = r.chord →
      Shows (r.J x) (A u) (r.spark b.axis b.c b.i (band u) (b.amp u) x))
    (off : ∀ u ∈ (atoms d).set, chord u ≠ r.chord → A u = 0) :
    Shows (r.J x) (integralZ (atoms d) A) (r.sound b.axis b.c b.F x) := by
  rw [← collect h s t hr hj hx hp (l.linear (observe (r.J x)))
    (fun _ hu e => (on _ hu e).obs) (fun _ hu e => by rw [off _ hu e,map_zero])]
  refine .integral fun u hu => ?_
  by_cases e : chord u = r.chord
  · rw [(on _ hu e).obs]
    exact on _ hu e
  · rw [off _ hu e,map_zero]
    exact .zero

end Register

/-! ## Localizing in a chord -/

abbrev Slide (d : Day) := Slides d.booth.trueSpace

namespace Slide
variable {v} (h : Slide d v)
include h

theorem space (x) : ksp (x+v) = ksp x := by
  obtain ⟨i,hi,rfl⟩ := d.booth.slides_trueSpace.mp h
  ext j
  rw [ksp,ksp,Pi.add_apply]
  fin_cases j <;> exact add_zero _

theorem srad (x) : AxK.srad (x+v) = AxK.srad x := by
  rw [AxK.srad,h.space]; rfl

theorem z (x) : G.z (x+v) = G.z x := by
  rw [G.z,h.srad]; rfl

theorem ice {x e} (hx : x ∈ d.booth.Ice e) : x+v ∈ d.booth.Ice e :=
  ice_of_z ⟨x,hx,(h.z x).symm⟩

end Slide

namespace Sun
variable (h : Sun d) {v} (k : Slide d v)
include h k

theorem Q_slides (t s x) :
    (d.fleet.pen t).Q s (x+v) = (d.fleet.pen t).Q s x + v := by
  have e := congrFun ((h.fleet.recv t).tile (d.booth.space_true.trans k) x) s
  rw [Pencil.recv,Pencil.recv,sub_eq_iff_eq_add,← add_assoc,sub_add_cancel] at e
  exact e

theorem q_slides (t s x) :
    (d.fleet.pen t).q s (x+v) = (d.fleet.pen t).q s x + v 0 := by
  rw [Pencil.q,h.Q_slides k]; rfl

omit k in
theorem q_hol (t s x) : HolAt ((d.fleet.pen t).q s) x := by
  have g : HolAt (fun z => (d.fleet.pen t).recv z s + z) x :=
    ⟨_,(((h.fleet.recv t).hol x).apply s).add .id⟩
  simp only [Pencil.recv,sub_add_cancel] at g
  exact g.apply 0

theorem dq_slides [ArcTheory] (t s x) :
    (d.fleet.pen t).dq s (x+v) = (d.fleet.pen t).dq s x := by
  ext i
  apply HasDifZ.difZ
  change HasDifZ _ _ _ (difZ _ x (Pi.single i 1))
  intro p
  obtain ⟨r,m⟩ := (h.q_hol t s x).hasDifZ (Pi.single i 1) p
  exact ⟨r,fun τ hτ ne => by
    rw [add_right_comm x, h.q_slides k, h.q_slides k, add_sub_add_right_eq_sub]
    exact m τ hτ ne⟩

end Sun

variable {u : Site d} {t : Tilt} {s : Bool} {j : K} {x : KV 4}

/-- In a speaking window on a stratum needed for interpolation. -/
structure Spot (u : Site d) (t : Tilt) (s : Bool) (j : K) (x : KV 4) : Prop where
  mem : x ∈ u.V
  pos : 0 < z x
  active : Active d j
  opal : d.booth.Opal j 0.6 ((d.fleet.pen t).q s x)

def Local (d : Day) (t : Tilt) (s : Bool) (j : K) (x : KV 4) : Prop :=
  |(d.fleet.pen t).q s x - d.booth.center j| ≤ (2/3)*d.booth.pitch

namespace Spot

theorem shift [Bell.WindowTheory] (k : Spot u t s j x) (h : Sun d) :
    ∃ v, Slide d v ∧ Spot u t s j (x+v) ∧ Local d t s j (x+v) := by
  obtain ⟨n,hn,b⟩ := h.windows.opal_near (d' := 2/3) (by norm_num) k.opal
  let v := vec4 (-n*d.booth.period) 0 0 0
  have l : Slide d v := d.booth.slides_trueSpace.mpr ⟨_,hn.neg,rfl⟩
  refine ⟨v,l, ⟨l.ice k.mem,by rw [l.z]; exact k.pos,k.active,?_⟩,?_⟩
  · rw [h.q_slides l]
    exact (h.windows.opal_period _ _ _ hn.neg).mpr k.opal
  · rw [Local,h.q_slides l, show v 0 = -n*d.booth.period from rfl,neg_mul,
      ← sub_eq_add_neg, sub_right_comm]
    exact b

end Spot

/-- Data coordinating an observation at x in a chosen ruling chart.
The window chord is stored in `r`. -/
structure Seat (t : Tilt) (s : Bool) (x : KV 4) (r : Ruling d) : Prop where
  tilt : r.tilt = t
  leg : r.leg = s
  ok : r.OK
  active : Active d r.chord
  opal : d.booth.Opal r.chord 0.6 r.q
  pos : 0 < z x
  ice : x ∈ Sun.ice d
  hit : r.x (z x) = x

namespace Seat
variable {r : Ruling d} (k : Seat t s x r)
include k

theorem radius : z x ∈ Zs d := ⟨x,k.ice,rfl⟩

variable [RulingTheory] (h : Sun d)
include h

theorem point : r.Point (z x) := k.ok.point h.toSound k.radius

omit h [RulingTheory] in
theorem dq : r.dq (z x) = (d.fleet.pen t).dq s x := by
  rw [Ruling.dq,k.hit,← k.tilt,← k.leg]

theorem label : (d.fleet.pen t).y s x = r.n := by
  have e := (k.point h).y; rw [k.hit] at e
  rw [← k.tilt,← k.leg]; exact e

theorem window : d.booth.Opal r.chord 0.6 ((d.fleet.pen t).q s x) := by
  have e := (k.point h).q; rw [k.hit] at e
  rw [← k.tilt,← k.leg]
  erw [e]
  exact k.opal

theorem spot (hx : x ∈ u.V) : Spot u t s r.chord x :=
  ⟨hx,k.pos,k.active,k.window h⟩

theorem target (ha : Hush ((d.fleet.pen t).dq s x) ((d.fleet.pen t).ray d.g s x) A) :
    Shows (r.J (z x)) A (view (r.J (z x)) A) := by
  apply (k.point h).shows
  rw [k.dq,k.hit]
  simpa only [Ruling.pen,k.tilt,k.leg]

end Seat

namespace Spot

variable (k : Spot u t s j x) (h : u.Ok)
include k h

theorem ice : x ∈ Sun.ice d := h.sub (h.nested k.mem)

variable [SpoolTheory] [PorchTheory]

theorem unit : (d.fleet.pen t).y s x ⬝ᵥ (d.fleet.pen t).y s x = 1 :=
  h.y_unit (k.ice h) ..

variable [Bell.WindowTheory]

theorem seat (l : Local d t s j x) {a : Axis} (ha : 1/3 ≤ a.face ((d.fleet.pen t).y s x)) :
    ∃ r : Ruling d, Seat t s x r ∧ r.Local ∧ r.axis = a := by
  obtain ⟨c,e⟩ := h.chartAt (k.ice h) k.active.int
    (h.windows.opal_mono (by norm_num) k.opal) ha
  exact ⟨_,⟨rfl,rfl,c.ok,k.active,k.opal,k.pos,k.ice h,e⟩,l,rfl⟩

theorem choose [RulingTheory] (l : Local d t s j x) (a : Axis) :
    ∃ r : Ruling d, Seat t s x r ∧ r.Local ∧ (a.weight r.n ≠ 0 → r.axis = a) := by
  by_cases ha : 1/3 ≤ a.face ((d.fleet.pen t).y s x)
  · obtain ⟨r,hr,hl,e⟩ := k.seat h l ha
    exact ⟨r,hr,hl,fun _ => e⟩
  · obtain ⟨b,hb⟩ := Axis.exists_face (k.unit h)
    obtain ⟨r,hr,hl,_⟩ := k.seat h l (le_trans (by norm_num) hb)
    refine ⟨r,hr,hl,fun ne => False.elim (ne ?_)⟩
    rw [←hr.label h.toSun]
    exact Axis.weight_zero ((le_of_not_ge ha).trans (by norm_num))

end Spot

/-! ## Interpolation -/

/-- Screen match for one partition piece. -/
def Matches (u : Site d) (t : Tilt) (s : Bool) (T : Sheet) (a : Axis) (A : Sheet) : Prop :=
  ∀ x, x ∈ u.V → ∀ {r : Ruling d}, Seat t s x r →
  r.Local → (a.weight r.n ≠ 0 → r.axis = a) →
  Shows (r.J (z x)) (A x) (a.weight r.n • view (r.J (z x)) (T x))

/-- Screen match for one summand before summing over columns. -/
def Sings [Plane.KernelData] (d : Day) (t : Tilt) (a : Axis) (c : Part) (F : Stave)
    (A : Bool → Sheet) : Prop :=
  ∀ {s x} {r : Ruling d}, Seat t s x r →
  Shows (r.J (z x)) (A s x) (r.sound a c F (z x))

theorem Concert.matches_axis [Plane.KernelData] {q T a F} {A : Part → Bool → Sheet}
    (c : Concert u q t T a F)
    (e : ∀ b, Sings d t a b (F b) (A b)) (h : u.Ok) (s) :
    Matches u t s (if s then T else 0) a (∑ b, A b s) := by
  intro x hx r k l ha
  have g := Shows.sum (fun b => e b k)
  rw [c.play k.ok k.active l k.tilt ha _ k.pos (h.inner hx), k.leg, Ruling.see,k.hit] at g
  rw [Finset.sum_apply]
  split
  · rw [ite_eq_left ‹_›] at g
    exact g
  · rw [ite_eq_right ‹_›] at g
    rwa [Pi.zero_apply,view_zero,smul_zero]

namespace Matches

variable [RulingTheory] [PorchTheory] [SpoolTheory] [Bell.WindowTheory]
  {a : Axis} {T A : Sheet} (m : Matches u t s T a A) (h : u.Ok)
include m h

theorem patch (k : Spot u t s j x) (l : Local d t s j x)
    (asym : (A x).IsSymm) (tsym : (T x).IsSymm)
    (hush : Hush ((d.fleet.pen t).dq s x) ((d.fleet.pen t).ray d.g s x) (T x)) :
    Blind ((d.fleet.pen t).dq s x)
      (A x - a.weight ((d.fleet.pen t).y s x) • T x) := by
  obtain ⟨r,hr,hl,e⟩ := k.choose h l a
  rw [hr.label h.toSun,←hr.dq]
  have g := (m _ k.mem hr hl e).sub ((hr.target h.toSun hush).smul (a.weight r.n))
  rw [sub_self] at g
  exact g.blind (asym.sub (tsym.smul _))
    (hr.point h.toSun).det.ne_zero (hr.point h.toSun).dq

omit m

/-- Patch together all the axes. We only need screen matching on
the local time translates, but conclude on the entire windows.
As input we can use `Concert.matches_axis`. -/
theorem total [ArcTheory] {A : Axis → Sheet}
    (g : ∀ a, Matches u t s T a (A a))
    (asym : ∀ a, ∀ x ∈ u.V, (A a x).IsSymm)
    (tsym : ∀ x ∈ u.V, (T x).IsSymm)
    (hush : ∀ x, Spot u t s j x →
      Hush ((d.fleet.pen t).dq s x) ((d.fleet.pen t).ray d.g s x) (T x))
    (tile : TilesOn d.booth.trueSpace u.V ((∑ a, A a) - T))
    (k : Spot u t s j x) :
    Blind ((d.fleet.pen t).dq s x) (((∑ a, A a) - T) x) := by
  obtain ⟨v,hv,k',l⟩ := k.shift h.toSun
  rw [←tile hv k.mem,←h.dq_slides hv t s x,Pi.sub_apply,Finset.sum_apply]
  have p := Blind.sum fun a => (g a).patch h k' l (asym a _ k'.mem) (tsym _ k'.mem) (hush _ k')
  rwa [Finset.sum_sub_distrib, ← Finset.sum_smul, Axis.sum_weight (k'.unit h),one_smul] at p

end Matches

/-! ## Spotlight targets from a speaker

We prepare also the opposite operation needed in the proof: splitting
input data according to target window. In fact, for the metric controls
used to attack optics, we can work in the intersection of *all*
the windows for one chord, here the chord at zero.
-/

/-- An intersection of speaker windows away from the wall. -/
def Cone (d : Day) : Set (KV 4) :=
  {x | (¬ Haze 0 (z x) 0) ∧ ∀ t, d.booth.Opal 0 0.05 ((d.fleet.pen t).q true x)}

variable {p r : ℝ}

namespace Cone

theorem far (hx : x ∈ Cone d) {a} (ha : High 0 a) : a < z x :=
  lt_of_not_ge fun h => hx.1 (Haze.trans (.inl h) (.inr (by rwa [sub_zero])))

theorem beyond (hx : x ∈ Cone d) (h : 0 < r) :
    mon r < z x :=
  far hx ((Price.mon r).high h)

variable [Bell.WindowTheory]

theorem zone (hx : x ∈ Cone d) (s : Sun d) :
    x ∈ Porch.zone d.booth d.fleet :=
  s.windows.opal_near (by norm_num) (hx.2 .flat)

end Cone

namespace Sun

variable [Bell.WindowTheory] (dawn : Sun d)
include dawn

theorem active : Active d 0 := by
  refine ⟨dawn.windows.ring.mpr ⟨.zero,le_rfl,sub_nonneg.mpr
    (le_trans (by norm_num) dawn.ground.ticks.beats_ge)⟩,?_⟩
  simp [color,IntK.zero]

theorem lit (hx : x ∈ Cone d) (t) : StageLit d t true 0.1 x :=
  ⟨_,dawn.active,dawn.windows.opal_mono (by norm_num) (hx.2 t)⟩

variable [PorchTheory]

theorem window {y} (hy : y ∈ disc r x) (hr : σG/2 ≤ r) (t leg j b) :
    d.booth.Opal j b ((d.fleet.pen t).q leg y) ↔
    d.booth.Opal j b ((d.fleet.pen t).q leg x) := by
  apply dawn.windows.opal_stable
  rw [div_eq_mul_inv]
  have e := (dawn.ground.report.chart t leg).discQ _ hr hy
  exact ((High.apply e 0).mul_price dawn.ground.frugal.pitch).mono
    (le_trans (le_trans (by norm_num) hr) (by rw [add_zero]))

variable [SpoolTheory]

theorem cone_sat (hr : σG/2 ≤ r) (S : Set (KV 4)) :
    (Mesh.disc r S).Sat (Cone d) := by
  intro x y _ hy
  have e : High 0 (z y - z x) :=
    (z_high_sub (mem_disc.mp hy)).mono (le_trans (by norm_num) hr)
  exact and_congr (not_congr ⟨(Haze.trans (.inr e.sub_symm)),Haze.trans (.inr e)⟩)
    (forall_congr' fun t => dawn.window hy hr ..)

theorem cone (hx : x ∈ ice d) (m : x ∈ Porch.mouth d.booth d.fleet) :
    x ∈ Cone d := by
  have q := (dawn.ground.report.speaks (dawn.dom hx) m).2
  obtain ⟨_,_,_,h⟩ := m
  refine ⟨?_,fun t => dawn.windows.opal (dawn.windows.near_mono (by norm_num) (q t))⟩
  have e : 1 ≤ 2*z x := by
    rw [z]
    linarith only [h,piHalf_mem.1,dawn.ground.ticks.m_le]
  rintro (n|n)
  · linarith only [e,n]
  · rw [sub_zero] at n
    have k : High 0 (2*z x) :=
      ((Price.ofNat 2).mul_high n).mono (zero_add _).ge
    exact (not_lt_of_ge e) ((le_abs_self _).trans_lt (mon_zero ▸ k.abs_lt_mon))

theorem spotlight (hx : x ∈ ice d) (rad : srad x ≤ 4*d.booth.m)
    (hj : IntK j)
    (time : |x 0 - d.booth.m * d.fleet.speaker - j * d.booth.period| ≤ 200 * d.booth.m) :
    x ∈ Cone d := by
  have p := dawn.ground.ticks.m_pos
  refine dawn.cone hx ⟨j,hj,le_trans ?_ (show (200:K) ≤ 1000 by norm_num),
    rad.trans (mul_le_mul_of_nonneg_right (by norm_num) p.le)⟩
  rw [div_sub' p.ne',abs_div,abs_of_pos p, div_le_iff₀ p,
    sub_right_comm]
  exact time

end Sun

structure Shout (d : Day) (r p : ℝ) (H : Sheet) : Prop where
  fringe : Fringe (Mesh.disc r (Sun.ice d)).pad p H
  tile : TilesOn d.booth.trueSpace (Sun.ice d) H
  symm : ∀ x ∈ Sun.ice d, (H x).IsSymm
  trace : ∀ x ∈ Sun.ice d, ((d.g x)⁻¹ * H x).trace = 0
  cone : ∀ x ∈ Sun.ice d, H x ≠ 0 → x ∈ Cone d

def carve (d : Day) (t : Tilt) (a : KV 4 → K) (x : KV 4) : Sq 4 K :=
  a x • KerrK.square ((d.fleet.pen t).dq true x)

/-- One null-square component of a speaker control. -/
structure Raylet (d : Day) (r p : ℝ) (t : Tilt) (a : KV 4 → K) : Prop where
  hem : Hem (Mesh.disc r (Sun.ice d)).pad (Cone d) p a
  tile : TilesOn d.booth.trueSpace (Sun.ice d) (carve d t a)

namespace Shout
open Sun
variable {H : Sheet} (k : Shout d r p H)
include k

theorem hem : Hem (Mesh.disc r (ice d)).pad (Cone d) p H :=
  ⟨k.fringe,fun hx hn => by_contra fun h => hn (k.cone _ hx h)⟩

def amount (c : Tilt → KV 4 → Sq 4 K) (H : Sheet) (t : Tilt) (x) :=
  Porch.paint c x t (H x)

omit k in
theorem quiet (c : Tilt → KV 4 → Sq 4 K) (h : H x = 0) :
    amount c H t x = 0 := by simp [amount,Porch.paint,h]

variable [Bell.WindowTheory] [SpoolTheory] {c}
  (m : Porch.Dual d.booth d.g d.fleet d.ret c) (dawn : Sun d)
include m dawn

theorem period {v} (hv : Slide d v) (hx : x ∈ ice d) :
    amount c H t (x+v) = amount c H t x := by
  rw [amount,k.tile hv hx]
  by_cases h : H x = 0
  · simp [amount,h,Porch.paint]
  obtain ⟨i,hi,g⟩ := d.booth.slides_trueSpace.mp hv
  have e : v = (i*d.booth.period) • dt := by
    rw [g]; ext n; fin_cases n <;> simp [dt]
  have s := m.periodic t x ⟨dawn.dom hx,Cone.zone (k.cone _ hx h) dawn⟩ i hi
  unfold amount Porch.paint
  rw [e,s]

theorem sum (hx : x ∈ ice d) :
    (∑ t, carve d t (amount c H t) x) = H x := by
  by_cases h : H x = 0
  · simp [carve,h,quiet c h]
  · exact (m.decomposition x ⟨dawn.dom hx,Cone.zone (k.cone _ hx h) dawn⟩ _
      (k.symm _ hx) (k.trace _ hx)).symm

theorem raylet [ArcTheory] [PorchTheory] (hr : σG/2 ≤ r) (t) :
    Raylet d r (p-10) t (amount c H t) where
  hem := by
    have f : Fringe ((Mesh.disc r (ice d)).pad.cut (Cone d)) (-10) (c t) := by
      apply (m.regular t).restrict
      exact fun _ h => ⟨⟨h.plot.1,fun x hx => High.mono (h.plot.2 hx) hr⟩,
          fun x hx => ⟨dawn.dom (h.maps hx).1,Cone.zone (h.maps hx).2 dawn⟩⟩
    unfold amount Porch.paint
    exact Hem.sum fun i _ => Hem.sum fun j _ =>
      ((f.entry i j).mul_cut (k.hem.entry i j) (dawn.cone_sat hr _).still).mono
        (le_of_eq (by ring))
  tile _ hv _ hx := by
    rw [carve,k.period m dawn hv hx, dawn.dq_slides hv]; rfl

omit m in
theorem split [ArcTheory] [PorchTheory] (hr : σG/2 ≤ r) :
    ∃ a : Tilt → KV 4 → K, EqOn (∑ t, carve d t (a t)) H (ice d) ∧
      ∀ t, Raylet d r (p-10) t (a t) := by
  obtain ⟨c,m⟩ := dawn.ground.report.dual
  refine ⟨_,fun x hx => ?_,k.raylet m dawn hr⟩
  rw [Finset.sum_apply]
  exact k.sum m dawn hx

end Shout

theorem carve_symm {t a} : (carve d t a x).IsSymm :=
  Matrix.IsSymm.smul (Matrix.ext fun _ _ => mul_comm _ _) _

theorem Raylet.metric [PorchTheory] [SpoolTheory] {a} (h : Raylet d r p t a)
    (dawn : Sun d) (hr : σG/2 ≤ r) :
    Hem (Mesh.wall r (Sun.ice d)).pad (Cone d) p (carve d t a) :=
  let f := ((dawn.skin hr).texture t true).dq
  ((h.hem.smul (f.vecMulVec f)).mono (by simp)).restrict (Mesh.pad_mono Mesh.cord_le_disc)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
