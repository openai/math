module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolCalibrate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Transverse currents

Reflecting proof, membrane perturbation.
Algebra for estimating gradient rows viewed one longitude at a time.
We seek a unified way of treating

* exact local differential terms,
* leading symbols,
* and errors (local or not).

A `Ticket` can carry data for these and we can read some profile gradient
rows (`Face.score`) from it. In particular it has a slot `Rune` for a
transverse symbol. The data include an extra component to account
for variations of the chirp. We can slot pure tail data into a
ticket (no symbol information), or just slot symbol data (and then
this extra component is read off of the frequency coefficient).

* Calibration of leading symbols (`Face.Match`, etc.), including
  their frequency row. The latter involves testing against a
  dilation field as well; we do some transverse integration by parts.
* Parity facts. For instance, reading off a pin symbol in a centered
  state gives only a transverse state row (`Face.Centered.bar`).
* `Duo.Ready.Rule`: a self-adjoint operator with exact action by a symbol
  (here we include the longitudinal jet). We prove that in this case,
  the frequency coefficient of the symbol is indeed what should be
  used in reading the frequency row, since it accounts for variations
  of the phase (`pulse_wave`, via a commutator identity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

section
variable [Zoom]

/-- Coefficients as a tuple. -/
abbrev Etch := K × KC × K × K

/-- At a single longitude, a symbol acting on a transverse function.
The first component is the coefficient of the scaled frequency `f`,
the second an additional multiplier, the other two coefficients of
momentum operators. -/
abbrev Rune := Y → Etch

/-- A current in physical units. First component: transverse amplitude
output. Second component: response to phase variation induced by varying
frequency `f`, before subtracting a mean. -/
abbrev Slip := Orbital × K

/-- A symbol, plus tail data (e.g. from a nonlocal term).
We can use this to record either exact or approximate currents. -/
abbrev Ticket := Rune × Slip

/-- Carrier gradient information, in profile units, at one longitude:
mass, frequency (before subtracting a mean), and transverse state row. -/
abbrev Pip := K × K × Orbital

namespace Rune

def touch (A : Orbital) : Rune →ₗ[K] Orbital where
  toFun c y := (c y).1 • A y
  map_add' _ _ := funext fun _ => add_smul ..
  map_smul' _ _ := funext fun _ => mul_smul ..

/-- Transverse action of a symbol. -/
def act (f : K) (A : Orbital) : Rune →ₗ[K] Orbital where
  toFun c y := (c y).1 • f • A y + (c y).2.1 * A y +
    (c y).2.2.1 • pOp 0 A y + (c y).2.2.2 • pOp 1 A y
  map_add' := by intros; funext; simp [add_smul, add_mul]; abel
  map_smul' := by intros; funext; simp [mul_smul, smul_add]

theorem touch_apply (A c y) : touch A c y = (c y).1 • A y := rfl

theorem act_apply (f A c y) :
    act f A c y = (c y).1 • f • A y + (c y).2.1 * A y +
      (c y).2.2.1 • pOp 0 A y + (c y).2.2.2 • pOp 1 A y :=
  rfl

def chink (A : Orbital) : Rune →ₗ[K] K where
  toFun c := (kip2 A (touch A c)).re
  map_add' := by intros; rw [map_add, kip2_add_right]; simp
  map_smul' := by intros; rw [map_smul, kip2_real_right]; simp

def play (f : K) (A : Orbital) : Rune →ₗ[K] Slip :=
  (act f A).prod (chink A)
end Rune

namespace Ticket

def out (f : K) (A : Orbital) : Ticket →ₗ[K] Slip :=
  (Rune.play f A).coprod LinearMap.id

def rune : Rune →ₗ[K] Ticket := LinearMap.inl ..

def tail : Slip →ₗ[K] Ticket := LinearMap.inr ..

theorem out_eq (f A t) : out f A t = Rune.play f A t.1 + t.2 :=
  rfl

@[simp] theorem out_rune (f A c) : out f A (rune c) = Rune.play f A c := add_zero _

@[simp] theorem out_tail (f A t) : out f A (tail t) = t := by
  change Rune.play f A 0 + t = t
  simp

end Ticket
end

variable [Request] [Design] [Block]

/-- Carrier data at one longitude. -/
structure Face where
  β : K
  m : K
  f : K
  u : Orbital
  tint : KC
  anchor : Orbital

namespace Face
variable (x : Face)

def D := K.sqrt (|x.β| * x.f)

def A : Orbital :=
  K.sqrt x.m • x.tint • qPhys x.β x.f x.u

def decode : Orbital →ₗ[K] Orbital :=
  (K.sqrt x.m * x.f)⁻¹ • conj x.tint • ((Tour.stdL x.β x.f).restrictScalars K)

/-- Half the normalized dilation field, divided by `f`. -/
def stir : Orbital :=
  fun y => (2 * x.f)⁻¹ • difZ x.A y y

/-- Frequency test including a phase adjustment (writing the
normalizing factor using `m`, for convenience on extended domains). -/
def pick : Orbital :=
  x.stir - (KC.I * (((kip2 x.A x.stir).im / (x.m / x.f) : K) : KC)) • x.A

def mass : Orbital →ₗ[K] K where
  toFun v := (kip2 x.u v).re
  map_add' := by intros; rw [kip2_add_right]; simp
  map_smul' := by intros; rw [kip2_real_right]; simp

def ping : Slip →ₗ[K] K where
  toFun s := s.2 + 2 * (kip2 x.pick s.1).re
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, kip2_add_right]; simp; ring
  map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd, kip2_real_right]; simp; ring

def acrossL (u : Orbital) : Orbital →ₗ[K] Orbital where
  toFun := across u
  map_add' v w := by
    simp only [across, alongside, kip2_add_right, add_smul]
    exact add_sub_add_comm ..
  map_smul' a v := by
    simp only [across, alongside, kip2_real_right, smul_assoc, RingHom.id_apply, smul_sub]

def side : Orbital →ₗ[K] Orbital :=
  (acrossL x.anchor).comp (acrossL x.u)

def read : Slip →ₗ[K] Orbital := x.decode.comp (LinearMap.fst ..)

def weigh : Slip →ₗ[K] Pip :=
  (x.mass.comp x.read).prod (x.ping.prod (x.side.comp x.read))

def score : Ticket →ₗ[K] Pip :=
  x.weigh.comp (Ticket.out x.f x.A)

theorem decode_apply (v) :
    x.decode v = (K.sqrt x.m * x.f)⁻¹ • conj x.tint • qStd x.β x.f v := rfl

theorem weigh_eq (s) :
    x.weigh s = (x.mass (x.read s), x.ping s, x.side (x.read s)) := rfl

theorem score_rune (c) : x.score (Ticket.rune c) = x.weigh (Rune.play x.f x.A c) :=
  congrArg x.weigh (Ticket.out_rune ..)

theorem score_tail (s) : x.score (Ticket.tail s) = x.weigh s :=
  congrArg x.weigh (Ticket.out_tail ..)

/-- Decoding a known current, before projection of the state row. -/
def Tally (s : Slip) (v : Orbital) (k : K) : Prop :=
  x.read s = v ∧ x.ping s = k

/-- The special case of a symbol current. -/
def Match (c : Rune) : Orbital → K → Prop :=
  x.Tally (Rune.play x.f x.A c)

namespace Tally

variable {x} {s t : Slip} {v w : Orbital} {k l : K}

theorem weigh (h : x.Tally s v k) :
    x.weigh s = (x.mass v, k, x.side v) := by rw [weigh_eq, h.1, h.2]

theorem add (h : x.Tally s v k) (g : x.Tally t w l) : x.Tally (s + t) (v + w) (k + l) :=
  ⟨by rw [map_add, h.1, g.1], by rw [map_add, h.2, g.2]⟩

end Tally

namespace Match

variable {x} {s t : Rune} {v w : Orbital} {k l : K}

theorem tally (h : x.Match s v k) : x.Tally (Rune.play x.f x.A s) v k := h

theorem score (h : x.Match s v k) :
    x.score (Ticket.rune s) = (x.mass v, k, x.side v) := by rw [score_rune, h.tally.weigh]

theorem add (h : x.Match s v k) (g : x.Match t w l) :
    x.Match (s + t) (v + w) (k + l) := by
  rw [Match, map_add]
  exact h.tally.add g.tally

theorem smul (h : x.Match s v k) (a : K) :
    x.Match (a • s) (a • v) (a * k) := by
  rw [Match, map_smul]
  exact ⟨by rw [map_smul, h.1], by rw [map_smul, h.2]; rfl⟩

theorem neg (h : x.Match s v k) : x.Match (-s) (-v) (-k) := by simpa using h.smul (-1)

theorem sub (h : x.Match s v k) (g : x.Match t w l) :
    x.Match (s - t) (v - w) (k - l) := by simpa only [sub_eq_add_neg] using h.add g.neg

theorem zero : x.Match 0 0 0 := by
  rw [Match, map_zero]
  exact ⟨map_zero _, map_zero _⟩

theorem sum {ι : Type} {I : Finset ι} {s : ι → Rune} {v : ι → Orbital} {k : ι → K}
    (h : ∀ i ∈ I, x.Match (s i) (v i) (k i)) :
    x.Match (∑ i ∈ I, s i) (∑ i ∈ I, v i) (∑ i ∈ I, k i) := by
  rw [Match, map_sum]
  exact ⟨(map_sum ..).trans (Finset.sum_congr rfl fun i hi => (h i hi).1),
    (map_sum ..).trans (Finset.sum_congr rfl fun i hi => (h i hi).2)⟩

end Match

/-- A valid normalized face. -/
structure Good : Prop where
  β : x.β ≠ 0
  m : 0 < x.m
  f : 0 < x.f
  unit : kip2 x.u x.u = 1
  soft : SoftZ x.u
  tint : conj x.tint * x.tint = 1

namespace Good
variable {x : Face} (hx : x.Good)
include hx

theorem Dpos : 0 < x.D := K.sqrt_pos.mpr (mul_pos (abs_pos.mpr hx.β) hx.f)
theorem Dsq : x.D ^ 2 = |x.β| * x.f := K.sq_sqrt (mul_pos (abs_pos.mpr hx.β) hx.f).le

theorem mass_u : x.mass x.u = 1 := by change (kip2 _ _).re = _; rw [hx.unit, KC.one_re]

theorem side_u : x.side x.u = 0 := by
  have a : across x.u x.u = 0 := by simp [across, alongside, hx.unit]
  change (acrossL _) (across x.u x.u) = _
  rw [a, map_zero]

theorem soft_A [QuadTheory] : SoftZ x.A :=
  (((soft_qDil hx.soft x.D⁻¹).const_smul (K.sqrt x.f)⁻¹).const_smul x.tint).const_smul (K.sqrt x.m)

variable [BowlTheory]

theorem std_A : qStd x.β x.f x.A = K.sqrt x.m • x.tint • x.u := by
  let L := Tour.stdL x.β x.f
  have e : L (qPhys x.β x.f x.u) = x.u := qStd_qPhys hx.β hx.f _
  change L x.A = _
  rw [A, L.map_smul_of_tower, L.map_smul, e]

omit [BowlTheory] in
theorem decode_of {u v}
    (h : qStd x.β x.f u = (K.sqrt x.m * x.f) • x.tint • v) :
    x.decode u = v := by
  rw [decode_apply, h, smul_comm (conj x.tint), smul_smul (conj x.tint), hx.tint, one_smul,
    inv_smul_smul₀ (mul_pos (K.sqrt_pos.mpr hx.m) hx.f).ne']

theorem decode_fA : x.decode (x.f • x.A) = x.u :=
  hx.decode_of ((LinearMap.map_smul_of_tower (Tour.stdL ..) ..).trans (by
    change x.f • qStd _ _ _ = _; rw [hx.std_A, mul_comm, mul_smul]))

variable [QuadTheory]

theorem stake {u} (hu : SoftZ u) :
    (kip2 x.A u).re = x.m * x.mass (x.decode u) := by
  have e := (kip2_qStd hx.β hx.f hx.soft_A hu).symm
  rw [hx.std_A, kip2_real_left, kip2_smul_left, ←kip2_smul_right] at e
  have r := congrArg KC.re e
  rw [KC.smul_re, KC.smul_re] at r
  change _ = _ * (kip2 _ _).re
  rw [decode_apply, kip2_real_right, KC.smul_re]
  apply mul_left_cancel₀ hx.f.ne'
  rw [r]
  have h := K.sqrt_pos.mpr hx.m
  field_simp [hx.f.ne', h.ne']
  rw [K.sq_sqrt hx.m.le, mul_comm]

theorem pick : x.pick = freqTest x.f x.A := by
  have e := hx.stake (u := x.f • x.A) (hx.soft_A.const_smul x.f)
  change (kip2 x.A (x.f • x.A)).re = _ at e
  rw [kip2_real_right, KC.smul_re, hx.decode_fA, hx.mass_u, mul_one] at e
  rw [Face.pick, ←(eq_div_iff hx.f.ne').mpr ((mul_comm ..).trans e)]
  rfl

end Good
end Face

/-! ## Calibration by homogeneity -/

namespace Rune

/-- Frequency multiplier. -/
def note (c : Y → K) : Rune := fun y => (c y, 0, 0, 0)

/-- Identity. -/
def one : Rune := fun _ => (0, 1, 0, 0)

/-- Momentum. -/
def mom (i : Fin 2) : Rune :=
  if i = 0 then fun _ => (0, 0, 1, 0) else fun _ => (0, 0, 0, 1)

theorem play_note (f A c) :
    play f A (note c) =
      let v := fun y => c y • A y
      (f • v, (kip2 A v).re) := by
  refine Prod.ext ?_ rfl
  funext y
  change act _ _ _ _ = _
  simp [act_apply, note, smul_comm f]

theorem play_one (f A) : play f A one = (A, 0) := by
  have e : touch A one = 0 := funext fun _ => zero_smul _ _
  refine Prod.ext (show act f A one = A by funext; simp [act_apply, one]) ?_
  change (kip2 _ (touch A one)).re = 0
  simp [e]

theorem play_mom (f A i) : play f A (mom i) = (pOp i A, 0) := by
  have e : touch A (mom i) = 0 := by unfold mom; split <;> exact funext fun _ => zero_smul _ _
  refine Prod.ext (show act f A (mom i) = _ by fin_cases i <;> funext <;> simp [act_apply, mom]) ?_
  change (kip2 _ (touch A _)).re = 0
  simp [e]

end Rune

namespace Face.Good

variable [QuadTheory] {x : Face} (hx : x.Good)
include hx

/-- Calibration from a commutator calculation. -/
theorem cross
    (P : Orbital → Orbital) (v : Orbital)
    (hs : SoftZ (P x.A))
    (ha : ∀ u, SoftZ u → kip2 x.A (P u) = kip2 (P x.A) u)
    (he : qDilGen (P x.A) = P (qDilGen x.A) + v) :
    x.f * (2 * (kip2 x.pick (P x.A)).re) =
      (kip2 x.A v).re / 2 - (kip2 x.A (P x.A)).re := by
  have pair : (kip2 x.pick (P x.A)).re = (kip2 x.stir (P x.A)).re := by
    have k := congrArg KC.im ((kip2_conj_symm (P x.A) x.A).trans (ha x.A hx.soft_A).symm)
    rw [KC.conj_im] at k
    have k0 := neg_eq_self.mp k
    simp [Face.pick, kip2_sub_left, kip2_smul_left, KC.mul_re, k0, -KC.ofK_div]
  have e := kip2_qDilGen hx.soft_A hs
  rw [he, kip2_add_right, ha _ (soft_qDilGen hx.soft_A), ←kip2_conj_symm (P x.A)] at e
  have e' := congrArg KC.re e
  rw [KC.neg_re, KC.add_re, KC.conj_re] at e'
  have w : (2 * x.f) • x.stir = -qDilGen x.A - x.A := by
    funext y
    simp [-mul_inv_rev, stir, qDilGen, smul_inv_smul₀ (mul_pos zero_lt_two hx.f).ne']
  rw [pair, ←mul_assoc, mul_comm x.f, ←KC.smul_re, ←kip2_real_left, w, kip2_sub_left,
    kip2_neg_left, KC.sub_re, KC.neg_re]
  linear_combination -e' / 2

variable [BowlTheory]

theorem match_one :
    x.Match Rune.one (x.f⁻¹ • x.u) (-x.m / x.f / x.f) := by
  have d : x.decode x.A = x.f⁻¹ • x.u := by
    rw [←hx.decode_fA, map_smul, inv_smul_smul₀ hx.f.ne']
  rw [Match, Rune.play_one]
  refine ⟨d, ?_⟩
  have s := hx.stake hx.soft_A
  rw [d, map_smul, hx.mass_u, smul_eq_mul, mul_one] at s
  change 0 + 2 * (kip2 x.pick x.A).re = _
  rw [zero_add]
  have e := hx.cross (fun a => a) 0 hx.soft_A (fun _ _ => rfl) (add_zero _).symm
  rw [kip2_zero_right, KC.zero_re, s] at e
  apply (eq_div_iff hx.f.ne').mpr
  rw [mul_comm, e]
  ring

omit [QuadTheory] in
theorem decode_mul (c : Y → K) :
    x.decode (x.f • fun y => c y • x.A y) =
      fun y => c (x.D⁻¹ • y) • x.u y := by
  rw [←hx.decode_fA]
  funext y
  simp only [decode_apply, qStd, qDil, D, Pi.smul_apply]
  repeat rw [←smul_comm (c _)]

variable [ArcTheory]

/-- Frequency multiplier with radial derivative. -/
theorem match_note (c d : Y → K) (hd : ∀ y, HasDifZ c y y (d y))
    (hs : SoftZ (fun y => c y • x.A y))
    (ht : SoftZ (fun y => d y • x.A y)) :
    x.Match (Rune.note c)
      (fun y => c (x.D⁻¹ • y) • x.u y)
      (-x.m / x.f * x.mass (fun y => d (x.D⁻¹ • y) • x.u y) / 2) := by
  let P (u : Orbital) y := c y • u y
  let z (y) := d y • x.A y
  rw [Match, Rune.play_note]
  refine ⟨hx.decode_mul c, ?_⟩
  change (kip2 x.A (P x.A)).re + 2 * (kip2 x.pick (x.f • P x.A)).re = _
  rw [kip2_real_right, KC.smul_re, mul_left_comm 2]
  rw [hx.cross P (-z) hs ?_ ?_, kip2_neg_right, KC.neg_re]
  · have e := hx.stake (u := x.f • z) (ht.const_smul x.f)
    rw [kip2_real_right, KC.smul_re, hx.decode_mul d] at e
    rw [(eq_div_iff hx.f.ne').mpr ((mul_comm ..).trans e)]
    ring
  · intro u _
    rw [kip2_kc, kip2_kc]
    refine integralZ_congr fun y _ => ?_
    have e : conj (c y • x.A y) = c y • conj (x.A y) := by ext <;> simp
    simp [P, e]
  · funext y
    have v := ((hd y).smul (hx.soft_A.hasDifZ y y)).difZ
    simp only [qDilGen, P, z, v, Pi.add_apply, Pi.neg_apply, smul_neg, smul_add]
    abel

theorem match_note_const (b : K) :
    x.Match (Rune.note (fun _ => b)) (b • x.u) 0 := by
  have h := hx.match_note (fun _ => b) (fun _ => 0) (fun _ => .const b)
    (hx.soft_A.const_smul b) (hx.soft_A.const_smul (0 : K))
  change x.Match _ (b • x.u) (_ * x.mass ((0 : K) • x.u) / _) at h
  simpa using h

end Face.Good

namespace Face
variable (x : Face)

/-- Calibration for symbols transforming like a negative half power
of frequency (in state units). -/
def Half (c : Rune) (v : Orbital) :=
  x.Match c v (-x.m / x.f * x.mass v / 2)

namespace Half
variable {x} {s t : Rune} {v w : Orbital}

theorem ok (h : x.Half s v) : x.Match s v (-x.m / x.f * x.mass v / 2) := h

theorem add (h : x.Half s v) (g : x.Half t w) : x.Half (s + t) (v + w) := by
  rw [Half, map_add, mul_add, add_div]
  exact h.ok.add g.ok

theorem smul (h : x.Half s v) (a : K) : x.Half (a • s) (a • v) := by
  rw [Half, map_smul, smul_eq_mul, mul_left_comm _ a, mul_div_assoc]
  exact h.ok.smul a

theorem neg (h : x.Half s v) : x.Half (-s) (-v) := by simpa using h.smul (-1)

end Half

theorem Good.half_note [QuadTheory] [BowlTheory] [ArcTheory] {x : Face} (hx : x.Good) (i) :
    x.Half (Rune.note (fun y => y i)) (x.D⁻¹ • yOp i x.u) := by
  obtain ⟨p, hp⟩ := hx.soft_A.bands.exists
  have hs : SoftZ (fun y => y i • x.A y) :=
    (hp.smul_of_right (LiftsOn.id.apply i) (fun _ _ a _ => a i)).softZ
  have e := hx.match_note (fun y => y i) (fun y => y i)
    (fun _ => HasDifZ.id.apply i) hs hs
  rw [show (fun y => (x.D⁻¹ • y : Y) i • x.u y) = x.D⁻¹ • yOp i x.u by
    funext; simp [mul_smul, yOp]] at e
  exact e

end Face

namespace Rune
variable [ArcTheory] {u v : Orbital}

section
variable [IntegrationTheory]

omit [ArcTheory] in
/-- Integration by parts on transverse space. -/
private theorem integral_difZ (hu : SoftZ u) (a) :
    integralZ volumeZ (fun y => difZ u y a) = 0 := by
  obtain ⟨p, hp⟩ := hu.bands.exists
  have w (y) : Hol (fun x => u (y + x)) (disc p 0) := by
    intro g ha hm
    refine hp.hol y ((Arc.const _).add ha) ?_
    intro t ht
    simpa [mem_disc] using mem_disc.mp (hm ht)
  have d := hasDifZ_integralZ_hol (fun y _ => w y)
    (fun x _ => (hu.translate x).integrableZ) (.disc p 0) a
  have tr := fun x => volumeZ_translate x hu.integrableZ
  simp only [tr] at d
  refine Eq.trans (integralZ_congr ?_) (d.difZ.symm.trans (HasDifZ.const _).difZ)
  intro y _
  exact difZ_congr_line (Filter.Eventually.of_forall (by simp))

theorem adjoint_pOp (hu : SoftZ u) (hv : SoftZ v) (i) :
    kip2 u (pOp i v) = kip2 (pOp i u) v := by
  let a : Y := Pi.single i 1
  let du y := difZ u y a
  let dv y := difZ v y a
  have e : kip2 du v + kip2 u dv = 0 := by
    rw [kip2, kip2, ←integralZ_add, ← integral_difZ (hu.bilinear hv kipLinear) a]
    exact integralZ_congr fun _ _ =>
      (((hu.hasDifZ _ _).bilinear (hv.hasDifZ _ _) kipLinear).difZ).symm
  change kip2 u (-KC.I • dv) = kip2 (-KC.I • du) v
  rw [kip2_smul_right, kip2_smul_left, eq_neg_of_add_eq_zero_left e, map_neg, KC.conj_I]
  ring

end

variable [IntegrationTheory] [GenericTheory]

theorem soft_pOp (hu : SoftZ u) (i) : SoftZ (pOp i u) :=
  (hu.difZ _).const_mul _

/-- Dilation commutator. -/
theorem comm_pOp (hu : SoftZ u) (i) :
    qDilGen (pOp i u) = pOp i (qDilGen u) + pOp i u := by
  funext y
  let a : Y := Pi.single i 1
  let du z := difZ u z a
  have ed : HasDifZ (fun z => difZ u z z) y a (difZ du y y + du y) := by
    have k := (((HasDifZ.id (x := y) (v := a)).apply i).sub (.const (y i))).smul
      ((hu.difZ a).hasDifZ y a)
    rw [sub_self, zero_smul, add_zero, sub_zero, show a i = 1 by simp [a], one_smul] at k
    have d := ((hu.difZ y).hasDifZ y a).add k
    rw [(hu.holAt y).difZ_comm] at d
    refine d.congr_line (Filter.Eventually.of_forall fun t => ?_)
    rw [(hu.holAt _).difZ_dir_add, (hu.holAt _).difZ_dir_smul]
    simp [a]
  have q := ((hu.hasDifZ y a).add ed).neg.difZ
  have p := ((HasDifZ.const (-KC.I)).mul ((hu.difZ a).hasDifZ y y)).difZ
  change difZ (qDilGen u) y a = _ at q
  change difZ (pOp i u) y y = _ at p
  change -(_ + difZ (pOp i u) y y) = -KC.I * difZ (qDilGen u) y a + _
  rw [q, p]
  unfold pOp
  dsimp [du, a]
  ring

end Rune

namespace Face.Good

variable [QuadTheory] [BowlTheory] [ArcTheory] {x : Face} (hx : x.Good)
include hx

theorem decode_p (i) :
    x.decode (pOp i x.A) = (|x.β| / x.D) • pOp i x.u := by
  let L : KC →ₗ[KC] KC := (K.sqrt x.m * x.f)⁻¹ • conj x.tint •
    K.sqrt x.f • x.D⁻¹ • (LinearMap.id : KC →ₗ[KC] KC)
  funext y
  let a : Y := Pi.single i 1
  have d : HasDifZ (fun t => x.A (x.D⁻¹ • t)) y a (x.D⁻¹ • difZ x.A (x.D⁻¹ • y) a) := by
    rw [←(hx.soft_A.holAt _).difZ_dir_smul]
    exact ((hx.soft_A.hasDifZ _ _).congr_line (Filter.Eventually.of_forall fun t => by
      rw [smul_add, smul_comm t]))
  have h := ((HasDifZ.const x.f).smul d).linear (L.restrictScalars K)
  rw [zero_smul, zero_add] at h
  change HasDifZ (x.decode (x.f • x.A)) _ _ (L _) at h
  rw [hx.decode_fA] at h
  change L ((-KC.I) • difZ x.A _ a) =
    (|x.β| / x.D) • (-KC.I) • difZ x.u y a
  rw [h.difZ, ← L.map_smul, ←L.map_smul_of_tower, smul_comm (|x.β| / x.D),
    smul_smul (|x.β| / x.D), smul_smul]

  rw [show |x.β| / x.D * x.f * x.D⁻¹ = 1 by field_simp [hx.Dpos.ne']; exact hx.Dsq.symm, one_smul]
  rfl

theorem half_p [IntegrationTheory] [GenericTheory] (i) :
    x.Half (Rune.mom i) ((|x.β| / x.D) • pOp i x.u) := by
  rw [Half, Match, Rune.play_mom]
  refine ⟨hx.decode_p i, ?_⟩
  change 0 + 2 * (kip2 x.pick (pOp i x.A)).re = _
  apply mul_left_cancel₀ hx.f.ne'
  have p := Rune.soft_pOp hx.soft_A i
  rw [zero_add, hx.cross (pOp i) _ p (fun _ hu => Rune.adjoint_pOp hx.soft_A hu i)
    (Rune.comm_pOp hx.soft_A i), hx.stake p, hx.decode_p]
  field_simp [hx.f.ne']
  ring

end Face.Good

/-! ### Pin symbols and parity -/

/-- Leading physical pin symbols. -/
def Rune.bar (β ψ : K) : Fin 4 → Rune :=
  let y i := Rune.note (fun y => y i)
  arr4
    ((-|β|) • y 0)
    ((-|β|⁻¹) • Rune.mom 0)
    (K.sin ψ • y 1 + (K.cos ψ / β) • Rune.mom 1)
    (-K.cos ψ • y 1 + (K.sin ψ / β) • Rune.mom 1)

namespace Face

def pin (x : Face) (ψ : K) (i) := pinLead |x.β| (x.β / |x.β|) x.D ψ i x.u

variable {x : Face}

theorem Good.bar [QuadTheory] [ArcTheory] [BowlTheory] [IntegrationTheory] [GenericTheory]
    (hx : x.Good) (ψ i) : x.Half (Rune.bar x.β ψ i) (x.pin ψ i) := by
  have g (s t : K) :
      x.Half (s • Rune.note (fun y => y 1) + (t / x.β) • Rune.mom 1)
        (x.D⁻¹ • (s • yOp 1 x.u + (x.β / |x.β| * t) • pOp 1 x.u)) := by
    have h := ((hx.half_note 1).smul s).add ((hx.half_p 1).smul (t / x.β))
    rw [smul_add, smul_comm _ s, smul_smul x.D⁻¹]
    rwa [smul_smul (t / _), show t / x.β * (|x.β| / x.D) = x.D⁻¹ * (x.β / |x.β| * t) by
      field_simp [hx.β, hx.Dpos.ne', abs_ne_zero.mpr hx.β]; rw [sq_abs]] at h

  fin_cases i
  · have h := (hx.half_note 0).smul (-|x.β|)
    rw [smul_comm _ x.D⁻¹] at h
    exact h
  · have h := (hx.half_p 0).smul (-|x.β|⁻¹)
    rw [smul_smul, show -|x.β|⁻¹ * (|x.β| / x.D) = -x.D⁻¹ by
      field_simp [abs_ne_zero.mpr hx.β, hx.Dpos.ne'], neg_smul x.D⁻¹, ←smul_neg x.D⁻¹] at h
    exact h
  · exact g (K.sin ψ) (K.cos ψ)
  · exact g (-K.cos ψ) (K.sin ψ)

structure Centered (x : Face) : Prop extends x.Good where
  anchor : x.anchor = x.u
  parity : ∃ b : K, b ^ 2 = 1 ∧ ∀ y, x.u (-y) = b • x.u y

namespace Centered

variable (hx : x.Centered)
include hx

theorem side (v) : x.side v = across x.u v := by
  change across x.anchor (across x.u v) = _
  rw [hx.anchor, across]
  have k : kip2 x.u (across x.u v) = 0 := by
    simp [across, alongside, kip2_sub_right, kip2_smul_right, hx.unit]
  simp [alongside, k]

theorem score_odd {s v} (h : x.Half s v) (k : kip2 x.u v = 0) :
    x.score (Ticket.rune s) = (0, 0, v) := by
  have w : x.mass v = 0 := show (kip2 x.u v).re = 0 by simp [k]
  rw [h.ok.score, w, hx.side]
  simp [across, alongside, k]

variable [IntegrationTheory]

theorem orth {b : K} (bs : b ^ 2 = 1) (u : ∀ y, x.u (-y) = b • x.u y)
    {v} (hv : SoftZ v) (p : ∀ y, v (-y) = (-b) • v y) : kip2 x.u v = 0 := by
  have e : kip2 (fun y => x.u (-y)) (fun y => v (-y)) = kip2 x.u v := by
    simpa [kip2] using volumeZ_scale (hx.soft.bilinear hv kipLinear).integrableZ
      (c := -1) (by simp)
  simp only [u, p] at e
  change kip2 (b • x.u) ((-b) • v) = _ at e
  rw [kip2_real_left, kip2_real_right, smul_smul, mul_neg, ←pow_two, bs, neg_smul, one_smul] at e
  exact neg_eq_self.mp e

theorem y (i) : kip2 x.u (yOp i x.u) = 0 := by
  obtain ⟨b, k, u⟩ := hx.parity
  obtain ⟨_, hp⟩ := hx.soft.bands.exists
  exact hx.orth k u (hp.smul_of_right (LiftsOn.id.apply i) (fun _ _ a _ => a i)).softZ
    (fun y => by simp [yOp, u, smul_comm b])

variable [ArcTheory] [GenericTheory]

theorem p (i) : kip2 x.u (pOp i x.u) = 0 := by
  obtain ⟨b, k, u⟩ := hx.parity
  refine hx.orth k u (Rune.soft_pOp hx.soft i) ?_
  intro y
  let a : Y := Pi.single i 1
  have d := ((HasDifZ.const b).smul (hx.soft.hasDifZ y (-a)))
    |>.congr_line (y := -y) (w := a) (g := x.u)
      (Filter.Eventually.of_forall (by intro t; rw [←u]; simp [add_comm]))
  rw [zero_smul, zero_add, (hx.soft.holAt y).difZ_dir_neg] at d
  rw [pOp, d.difZ, pOp]
  simp [a]

theorem pin (ψ i) : kip2 x.u (x.pin ψ i) = 0 := by
  unfold Face.pin pinLead
  fin_cases i <;> simp [kip2_real_right, kip2_add_right, hx.y, hx.p]

theorem bar [QuadTheory] [BowlTheory] (ψ i) :
    x.score (Ticket.rune (Rune.bar x.β ψ i)) = (0, 0, x.pin ψ i) :=
  hx.score_odd (hx.toGood.bar ..) (hx.pin ψ i)

end Centered
end Face

namespace Face

/-- The reading of a symbol is unchanged if we flip the phase by a sign. -/
theorem score_rune_neg_tint [ArcTheory] {x : Face} (h : SoftZ x.A) (c : Rune) :
    ({x with tint := -x.tint} : Face).score (Ticket.rune c) =
      x.score (Ticket.rune c) := by
  let y := {x with tint := -x.tint}
  have a : y.A = -x.A := by simp [A, y]
  have g z v : difZ (-x.A) z v = -difZ x.A z v := (h.hasDifZ z v).neg.difZ
  have s : y.stir = -x.stir := by funext; simp [stir, a, g]; rfl
  have p : y.pick = -x.pick := by simp [pick, s, a, y]; abel
  have cp : Rune.act x.f (-x.A) c = -Rune.act x.f x.A c := by
    funext; simp [Rune.act_apply, pOp, g]; abel
  have ct : Rune.chink (-x.A) c = Rune.chink x.A c := by
    have e : Rune.touch (-x.A) c = -Rune.touch x.A c := by
      funext; simp [Rune.touch_apply]
    change (kip2 _ _).re = (kip2 _ _).re
    simp [e]
  have d v : y.decode (-v) = x.decode v := by simp [map_neg, decode_apply, y]
  rw [score_rune, score_rune]
  let read (x : Face) :=
    (x.mass (x.decode (Rune.act x.f x.A c)),
     Rune.chink x.A c + 2 * (kip2 x.pick (Rune.act x.f x.A c)).re,
     x.side (x.decode (Rune.act x.f x.A c)))
  change read y = read x
  simp [read, a, p, show y.f = x.f from rfl, cp, ct, d]
  exact ⟨rfl, rfl⟩

end Face

end

/-! ## Exact operators -/

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

abbrev Scroll := Fin 2 → K → Rune

namespace Duo

variable (d : Duo) (ℓ : K)

/-- Longitudinal momentum of an amplitude in frequency units. -/
def jet (u : Pattern KC) (ψ : K) : Orbital :=
  fun y => (ℓ ^ 2 / d.L.β) • (-KC.I * difZ (fun x => u x y) ψ 1)

/-- Reading the symbol including the jet. -/
def action (j : Fin 2) (u : Pattern KC) (ψ : K) : Rune →ₗ[K] Orbital :=
  Rune.act (d.f j ψ) (u ψ) + Rune.touch (d.jet ℓ u ψ)

namespace Ready
variable {d ℓ} {p r e : ℝ} {row : RayRow}
/-- Exact action by a symbol of a self-adjoint packet operator.
We keep the normalization of `Duo.raw` throughout. -/
structure Rule (_ : d.Ready ℓ row p r e) (L : Rad → Rad) (c : Scroll) : Prop where
  tube {v} : Tube p row v → Tube p row (L v)
  adj {u v} : Tube p row u → Tube p row v → kip2 u (L v) = kip2 (L u) v
  raw {v} : Tube p row v → ∀ j ψ, d.raw ℓ j (L v) ψ =
    d.action ℓ j (d.read ℓ j v) ψ (c j ψ)

def packets [Kinematics] (h : d.Ready ℓ row p r e) : Submodule K Rad where
  carrier := {a | Tube p row a}
  zero_mem' := by
    rw [←map_zero (d.L.renderLinear ℓ d.g)]
    exact h.tune.render_tube (fun _ => .zero)
  add_mem' {u v} hu hv := by
    let L := d.L.renderLinear ℓ d.g
    have eu : L _ = u := h.tune.render_recover hu
    have ev : L _ = v := h.tune.render_recover hv
    rw [←eu, ←ev, ←map_add]
    exact h.tune.render_tube (fun j => (h.read hu j).add (h.read hv j))
  smul_mem' c u hu := by
    have eu : d.L.renderLinear ℓ d.g _ = u := h.tune.render_recover hu
    rw [←eu, ←LinearMap.map_smul_of_tower]
    exact h.tune.render_tube (fun j => (h.read hu j).const_smul c)

end Ready

def rawL (j : Fin 2) : Rad →ₗ[K] Pattern KC :=
  ℓ ^ 2 • (LinearMap.proj j).comp ((d.L.recoverLinear ℓ d.g).restrictScalars K)

theorem raw_add (j u v) : d.raw ℓ j (u + v) = d.raw ℓ j u + d.raw ℓ j v :=
  (d.rawL ℓ j).map_add ..

theorem raw_smul (j) (c : K) (u) : d.raw ℓ j (c • u) = c • d.raw ℓ j u :=
  (d.rawL ℓ j).map_smul ..

namespace Ready.Rule

variable [Kinematics] {d ℓ} {p r e : ℝ} {row : RayRow} {h : d.Ready ℓ row p r e}
  {L M : Rad → Rad} {s t : Scroll}

theorem add (a : h.Rule L s) (b : h.Rule M t) : h.Rule (L + M) (s + t) where
  tube hu := h.packets.add_mem (a.tube hu) (b.tube hu)
  adj hu hv := by simp only [Pi.add_apply, kip2_add_left, kip2_add_right, a.adj hu hv, b.adj hu hv]
  raw hu j ψ := by simp only [Pi.add_apply, raw_add, map_add, a.raw hu, b.raw hu]

theorem smul (a : h.Rule L s) (c : K) : h.Rule (c • L) (c • s) where
  tube hu := h.packets.smul_mem c (a.tube hu)
  adj hu hv := by simp only [Pi.smul_apply, kip2_real_left, kip2_real_right, a.adj hu hv]
  raw hu j ψ := by simp only [Pi.smul_apply, raw_smul, map_smul, a.raw hu]

theorem neg (a : h.Rule L s) : h.Rule (-L) (-s) := by simpa using a.smul (-1)

theorem sub (a : h.Rule L s) (b : h.Rule M t) : h.Rule (L - M) (s - t) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem zero : h.Rule 0 0 where
  tube _ := h.packets.zero_mem
  adj _ _ := by simp
  raw _ j ψ := by
    change d.rawL ℓ j 0 ψ = d.action ℓ j _ ψ 0
    rw [map_zero, map_zero]; rfl

theorem sum {ι : Type} {I : Finset ι} {L : ι → Rad → Rad} {s : ι → Scroll}
    (a : ∀ i ∈ I, h.Rule (L i) (s i)) : h.Rule (∑ i ∈ I, L i) (∑ i ∈ I, s i) := by
  classical
  induction I using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (a i (Finset.mem_insert_self ..)).add (ih fun j hj => a _ (Finset.mem_insert_of_mem hj))

variable (a : h.Rule L s)
include a

theorem wave (j ψ) :
    d.raw ℓ j (L (d.wave ℓ)) ψ = d.action ℓ j (d.U j) ψ (s j ψ) := by
  rw [a.raw h.wave, h.read_wave]

theorem single (j) {u} (hu : CutWeb p r e u) :
    d.raw ℓ j (L (d.L.packOne ℓ j (d.g j) u)) =
      fun ψ => d.action ℓ j u ψ (s j ψ) := by
  have eu : d.read ℓ j _ = u := (h.tune j).unpackOne_packOne j hu
  funext
  rw [a.raw ((h.tune j).packOne_tube j hu), eu]

end Ready.Rule

def act (s : Scroll) (j : Fin 2) (u : Pattern KC) : Pattern KC :=
  fun ψ => d.action ℓ j u ψ (s j ψ)

namespace Ready.Rule

variable [Kinematics] {d ℓ} {p r e : ℝ} {row : RayRow} {h : d.Ready ℓ row p r e}
  {L : Rad → Rad} {s : Scroll} (a : h.Rule L s) (j : Fin 2)
  {u v : Pattern KC}
include a

theorem cloth (hu : CutWeb p r e u) : CutWeb p r e (d.act ℓ s j u) := by
  unfold act
  rw [←a.single j hu]
  exact h.raw (a.tube ((h.tune j).packOne_tube j hu)) j

open Zone

theorem circle (hu : CutWeb p r e u) (hv : CutWeb p r e v) :
    (circleIP u (d.act ℓ s j v)).re = (circleIP v (d.act ℓ s j u)).re := by
  have pu := (h.tune j).packOne_tube j hu
  have pv := (h.tune j).packOne_tube j hv

  unfold act
  rw [←a.single j hu, ←a.single j hv, ←h.nip_one (a.tube pu) j hv,
    ←h.nip_one (a.tube pv) j hu, a.adj pu pv, ←kip2_conj_symm, KC.conj_re]

end Ready.Rule

end Duo

namespace Rune

theorem touch_smul (z : KC) (u c) : touch (z • u) c = z • touch u c :=
  funext fun y => smul_comm (c y).1 z (u y)

theorem act_smul [ArcTheory] (f) (z : KC) {u} (hu : SoftZ u) (c) :
    act f (z • u) c = z • act f u c := by
  funext y
  have p (i) : pOp i (z • u) y = z • pOp i u y := by
    have h := ((HasDifZ.const z).mul (hu.hasDifZ y (Pi.single i 1))).difZ
    change difZ (z • u) _ _ = _ at h
    simp [pOp, h, mul_left_comm z]
  simp only [Pi.smul_apply, act_apply, p, smul_add]
  simp_rw [←smul_comm z, smul_eq_mul]
  rw [mul_left_comm (c y).2.1]

end Rune

namespace Duo

variable (d : Duo) (ℓ : K) [ArcTheory]
  {p q r : ℝ} {u : Pattern KC}

omit [ArcTheory] in
theorem slice (hu : Web p q r u) (y) (ψ) :
    Hol (fun x => u x y) (disc p ψ) :=
  fun g a b => hu.hol ψ y (g := fun t => (g t, y)) ⟨a, .const _⟩
    (fun _ h => ⟨b h, mem_disc_self⟩)

variable {ψ b : K} {m : K → K}

def spark (a : K) := a • KC.I

def heat (m : K → K) (u : Pattern KC) : Pattern KC :=
  fun ψ => spark (m ψ) • u ψ

theorem jet_heat (hu : Web p q r u) (hm : HasDifZ m ψ 1 b) :
    d.jet ℓ (heat m u) ψ =
      spark (m ψ) • d.jet ℓ u ψ + (ℓ ^ 2 / d.L.β * b) • u ψ := by
  funext y
  have h := ((hm.smul (HasDifZ.const KC.I)).mul
    (((slice hu y ψ).atZ (.disc ..)).hasDifZ 1)).difZ
  change difZ (fun x => heat m u x y) _ _ = _ at h
  rw [smul_zero, add_zero] at h
  simp only [jet, h, Pi.add_apply, Pi.smul_apply, spark, mul_add, smul_add]
  rw [add_comm]
  congr 1
  · rw [mul_left_comm (-KC.I), ←mul_smul_comm]
    rfl
  · rw [←mul_assoc, mul_smul_comm, neg_mul, KC.I_mul_I, neg_neg, smul_mul_assoc, one_mul, mul_smul]

theorem comm (hu : Web p q r u) (hm : HasDifZ m ψ 1 b) (s j) :
    d.act ℓ s j (heat m u) ψ =
      heat m (d.act ℓ s j u) ψ +
        (ℓ ^ 2 / d.L.β * b) • Rune.touch (u ψ) (s j ψ) := by
  unfold act
  simp only [action, LinearMap.add_apply, jet_heat _ _ hu hm]
  rw [heat, Rune.act_smul _ _ (hu.band ψ).softZ, heat, smul_add, add_assoc]
  congr 1
  rw [←Rune.touch_smul]
  funext
  simp only [Pi.add_apply, Pi.smul_apply, Rune.touch_apply, smul_add]
  rw [smul_comm (ℓ ^ 2 / _ * b)]

theorem comm_im (hu : Web p q r u) (hm : HasDifZ m ψ 1 b) (s j) :
    ℓ ^ 2 / d.L.β * (b * Rune.chink (u ψ) (s j ψ)) =
      2 * (m ψ * (kip2 (u ψ) (d.act ℓ s j u ψ)).im) +
      ((kip2 (u ψ) (d.act ℓ s j (heat m u) ψ)).re -
       (kip2 (heat m u ψ) (d.act ℓ s j u ψ)).re) := by
  rw [comm _ _ hu hm, kip2_add_right, kip2_real_right, heat, heat,
    kip2_smul_right, kip2_smul_left, KC.add_re, KC.mul_re, KC.smul_re, KC.mul_re,
    KC.conj_re, KC.conj_im]
  change _ = _ + (_ + _ * Rune.chink (u ψ) (s j ψ) - _)
  simp only [spark, KC.smul_re, KC.smul_im, KC.I_re, KC.I_im]
  ring

end Duo

/-! ### The frequency response of a self-adjoint operator -/

namespace Duo

section
variable [ElemTheory] {p : ℝ}

omit [ElemTheory] in
private theorem disc_price0 (hp : 0 ≤ p) {g : K → K} {ψ}
    (h : Set.MapsTo g delta (disc p ψ)) :
    ∀ t ∈ delta, Price 0 (g t - g 0) := by
  intro t ht
  simpa using ((mem_disc.mp (h ht)).sub (mem_disc.mp (h zero_mem_delta))).price.mono hp

theorem ribbon_sin (hp : 0 ≤ p) : Ribbon p K.sin where
  lifts := .sin .id
  periodic := .sin
  hol _ _ a g := a.sin (disc_price0 hp g)

theorem ribbon_cos (hp : 0 ≤ p) : Ribbon p K.cos where
  lifts := .cos .id
  periodic := .cos
  hol _ _ a g := a.cos (disc_price0 hp g)
end

def chink (s : Scroll) (j : Fin 2) (u : Pattern KC) (ψ : K) :=
  Rune.chink (u ψ) (s j ψ)

namespace Ready.Rule

variable [ArcTheory] [Kinematics] [RibbonTheory] {d : Duo} {ℓ : K} {p r e : ℝ}
  {row : RayRow} {h : d.Ready ℓ row p r e} {L : Rad → Rad} {s : Scroll} (a : h.Rule L s)
  (j : Fin 2) {u : Pattern KC} (hu : CutWeb p r e u)

include a hu

private theorem ribbon_mul {m b : K → K} (hm : Ribbon p m)
    (hb : ∀ ψ, HasDifZ m ψ 1 (b ψ)) :
    Ribbon p (fun ψ => b ψ * chink s j u ψ) := by
  let k := ℓ ^ 2 / d.L.β
  have kn : k ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (h.tune j).scale.ne_zero) (h.tune j).valid.radius.ne_zero
  have hw : CutWeb p r e (heat m u) := (hm.smul (.const KC.I)).smul_web hu
  have cv := a.cloth j hu
  have w := (Ribbon.const k⁻¹).mul
    (((Ribbon.const (2 : K)).mul (hm.mul (hu.kip2 cv).im)).add
      ((hu.kip2 (a.cloth j hw)).re.sub (hw.kip2 cv).re))
  simp only [← comm_im _ _ hu (hb _)] at w
  simpa only [←mul_assoc, show k⁻¹ * (ℓ ^ 2 / d.L.β) = 1 from inv_mul_cancel₀ kn, one_mul,
    chink] using w

theorem chink_ribbon [ElemTheory] (hp : 0 ≤ p) : Ribbon p (chink s j u) := by
  have hs ψ : HasDifZ K.sin ψ 1 ψ.cos := by simpa using (HasDifZ.id (x := ψ) (v := (1 : K))).sin
  have hc ψ : HasDifZ K.cos ψ 1 (-ψ.sin) := by simpa using (HasDifZ.id (x := ψ) (v := (1 : K))).cos
  have v := ((ribbon_sin hp).neg.mul (a.ribbon_mul j hu (ribbon_cos hp) hc)).add
    ((ribbon_cos hp).mul (a.ribbon_mul j hu (ribbon_sin hp) hs))
  simp only [← mul_assoc, ← add_mul, neg_sq, ←pow_two, K.sin_sq_add_cos_sq, one_mul] at v
  exact v

theorem tap_pulse {g} (hg : Ribbon p g) :
    tap g (d.L.β • pulse ℓ u (d.act ℓ s j u)) = tap g (rebase (chink s j u)) := by
  have kn := div_ne_zero (pow_ne_zero 2 (h.tune j).scale.ne_zero) (h.tune j).valid.radius.ne_zero
  have hv := (hu.kip2 (a.cloth j hu)).im
  have c : CutWeb p r e (heat (saw g) u) :=
    (hg.saw_ribbon.smul (.const KC.I)).smul_web hu
  have w := integralZ_congr (μ := circleZ)
    (fun ψ _ => d.comm_im ℓ hu (hg.hasDifZ_saw ψ) s j)
  rw [integralZ_add, integralZ_const_mul, integralZ_const_mul, integralZ_sub, ←re_integralZ,
    ←re_integralZ, hg.saw_antisymm hv] at w
  have ee := a.circle j hu c
  unfold Zone.circleIP at ee
  rw [ee, sub_self, add_zero] at w
  apply mul_left_cancel₀ kn
  have e : tap g (rebase (chink s j u)) = tap (rebase g) (chink s j u) := by
    simp only [tap_apply, rebase_apply, mul_sub, sub_mul, integralZ_sub, integralZ_const_mul,
      integralZ_mul_const]
  rw [e]
  refine Eq.trans ?_ w.symm
  rw [tap_apply, ←integralZ_const_mul, mul_neg, ←integralZ_const_mul, ←integralZ_neg]
  refine integralZ_congr fun ψ _ => ?_
  rw [Pi.smul_apply, pulse, smul_eq_mul]
  field_simp [(h.tune j).scale.ne_zero, (h.tune j).valid.radius.ne_zero]

variable [ElemTheory] [IntegrationTheory] [KIPTheory]

theorem pulse_eq (hp : 0 < p) :
    d.L.β • pulse ℓ u (d.act ℓ s j u) = rebase (chink s j u) := by
  have v := pulse_ribbon (hu.kip2 (a.cloth j hu)).im ℓ
  refine sub_eq_zero.mp (zero_of_price fun q => tap_read hp ?_ fun τ ht => ?_)
  · exact ((Ribbon.const d.L.β).mul v).sub (a.chink_ribbon j hu hp.le).rebase
  · rw [map_sub, a.tap_pulse j hu ht.ribbon, sub_self]
    exact .zero

omit hu in
/-- For an exact operator represented by a symbol, the frequency response
to stamp variation is exactly (after subtracting the mean) the one read
from the frequency coefficient of the symbol at each longitude. -/
theorem pulse_wave (hp : 0 < p) :
    d.L.β • pulse ℓ (d.U j) (d.raw ℓ j (L (d.wave ℓ))) =
      rebase (chink s j (d.U j)) := by
  rw [funext (a.wave j)]
  exact a.pulse_eq j (h.amp j) hp

end Ready.Rule
end Duo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
