module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolyThread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave

/-!
# Joint oscillator calculus: packets and ladders

Basis elements with a common phase and shifted Hermite levels,
and the expression `Packet` specifying an expansion in them with
a classical symbol. The two faces are tracked together: this carries
the symbol calculus even across turning. Sharp WKB interpretations
come later.

Here we verify the basic ladder operation: in suitable coordinates
it's ζ ± 1/q ∂ζ, and on the classical side multiplication by ζ ± iV.
This gives normal multiplication and differentiation, with the right
symbols. The weights for the shifts, with the chosen normalization,
make this operation on family data polynomial even across the bottom
of the oscillator ladder.

We also verify the symbol rule for differentiation, and polynomiality
of pairings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice

section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] {g : Setup}

namespace Row

variable (r : Row g)

/-- Weighted Hermite at the shifted level. -/
def radial (m : ℤ) (x : K) : K :=
  r.weight m * Hermite.scaled r.q (r.height m) x

/-- Oscillator coordinate. -/
def normal (X : K4) : K :=
  (X 2 - r.y * g.p.ξ (X 3)) / g.p.ρ (X 3)

/-- The fixed phase. -/
def phase (X : K4) : K :=
  g.p.phase r.note.lab g.σ X

/-- Carrier with half-density factor. -/
def envelope (X : K4) : KC :=
  KC.phase (r.phase X) / K.sqrt (g.p.A (X 3) * g.p.ρ (X 3))

def wavelet (m : ℤ) (X : K4) : KC :=
  r.envelope X * r.radial m (r.normal X)

def shifted (m : ℤ) : Note :=
  (r.note.1, r.note.spin, r.height m, r.note.key)

theorem shifted_zero : r.shifted 0 = r.note := by
  rw [shifted, r.height_zero]
  rfl

theorem wavelet_eq (m : ℤ) :
    r.wavelet m = r.weight m • g.p.basis (r.shifted m) := by
  funext X
  rw [Pi.smul_apply]
  change _ = _ • ((_ / _) • KC.phase (g.p.phase r.note.lab r.r.spin X))
  rw [r.spin]
  let h := Hermite.scaled r.q (r.height m) (r.normal X)
  let N := K.sqrt (g.p.A (X 3) * g.p.ρ (X 3))
  let φ := KC.phase (r.phase X)
  change φ / N * (↑(r.weight m * h)) = _ • ((h / N) • φ)
  rw [KC.smul_def, KC.smul_def, KC.ofK_div, KC.ofK_mul]
  ring

theorem wavelet_zero : r.wavelet 0 = g.p.basis r.note := by
  rw [r.wavelet_eq, r.weight_zero, one_smul, r.shifted_zero]

theorem profile_wavelet [LightTheory] (m : ℤ) :
    Profile r.note.lab (r.wavelet m) := by
  rw [r.wavelet_eq]
  by_cases h : r.weight m = 0
  · rw [h, zero_smul]
    exact .zero
  · have hp := ((LightTheory.spectral g.hp).basis (n := r.shifted m)
      r.ne (r.height_int _) (r.height_nonneg h)).profile
    exact hp.const_smul _

/-! ### Radial ladder -/

abbrev scale : K := K.sqrt |r.q|

theorem scale_sq : r.scale ^ 2 = |r.q| := K.sq_sqrt (abs_nonneg _)

theorem scale_pos : 0 < r.scale := K.sqrt_pos.mpr (abs_pos.mpr r.ne)

variable [LightTheory]

theorem H_reg (m : ℤ) : Reg (Hermite.H (r.height m)) := by
  rcases lt_or_ge (r.height m) 0 with h | h
  · exact (Reg.const 0).cong fun x => by simp [Hermite.H, h]
  obtain ⟨p, hp⟩ := exists_price (r.height m)
  have p' := hp.mono (show -(max 0 (-p)) ≤ p by rw [neg_le]; exact le_max_right ..)
  exact .of_uniform (LightTheory.hermite.regular (r.height_int _) h (le_max_left ..) p')

theorem radial_reg (m : ℤ) : Reg (r.radial m) :=
  .mul (.const (r.weight m))
   ((Reg.const (K.sqrt r.scale)).fun_mul
     ((r.H_reg m).pre_linear (LinearMap.mulLeft K r.scale)))

variable [ArcTheory]

private theorem dif_radial (x v : K) (m : ℤ) :
    difZ (r.radial m) x v =
      r.weight m * (K.sqrt r.scale * (r.scale * v) *
        difZ (Hermite.H (r.height m)) (r.scale * x) 1) := by
  have u := (r.H_reg m).holAt (r.scale * x)
  have s : HasDifZ (fun y => r.scale * y) x v (r.scale * v) :=
    HasDifZ.id.linear (LinearMap.mulLeft K r.scale)
  have t := s.comp u
  have b := (HasDifZ.const (r.weight m)).mul ((HasDifZ.const (K.sqrt r.scale)).mul t)
  refine b.difZ.trans ?_
  rw [u.difZ_eq_smul]
  ring

omit [ArcTheory] in
private theorem ladder_H {m a : ℤ} (hx : 0 ≤ r.height m) (ha : Step a) (u : K) :
    u * Hermite.H (r.height m) u + (g.ε * a) * difZ (Hermite.H (r.height m)) u 1 =
      (r.scale * r.factor m a) * Hermite.H (r.height (m + a)) u := by
  have root : K.sqrt (2 * r.height m + 1 - g.ε * a) = r.scale * r.factor m a := by
    refine K.sqrt_eq (mul_nonneg r.scale_pos.le (K.sqrt_nonneg _)) ?_
    rw [mul_pow, r.scale_sq, r.factor_sq ha hx, r.radicand_eq,
      mul_div_cancel₀ _ (abs_ne_zero.mpr r.ne)]
  rw [← root, r.height_add]
  rcases g.sign.mul ha.sign with h | h <;> rw [h]
  · rw [one_mul, add_sub_cancel_right]
    exact LightTheory.hermite.down (r.height_int _) hx _
  · rw [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, sub_neg_eq_add,
        show 2 * r.height m + 1 + 1 = 2 * (r.height m + 1) by ring]
    exact LightTheory.hermite.up (r.height_int _) hx _

theorem ladder_radial (m : ℤ) {a : ℤ} (ha : Step a) (x : K) :
    x * r.radial m x + (a : K) / r.q * difZ (r.radial m) x 1 =
      along m a r.desk * r.radial (m + a) x := by
  let H := fun k => Hermite.H (r.height k)
  let u := r.scale * x
  rw [r.dif_radial]
  unfold radial
  rw [← mul_assoc (along ..), ← r.weight_mul ha]
  change x * (_ * (r.scale.sqrt * H m u)) + _ =
    _ * (r.scale.sqrt * H (m + a) u)
  by_cases hw : r.weight m = 0
  · simp [hw]
  have h : r.scale ^ 2 * ((a : K) / r.q) = g.ε * a := by
    rw [r.scale_sq, r.abs_eq]
    have := r.ne
    field_simp
  apply mul_left_cancel₀ r.scale_pos.ne'
  change _ * (_ + _ * (_ * (_ * difZ (H m) u 1))) = _
  have t : (r.scale * x) * H m u + (g.ε * a) * difZ (H m) u 1 =
      (r.scale * r.factor m a) * H (m + a) u :=
    r.ladder_H (r.height_nonneg hw) ha u
  rw [← h] at t
  linear_combination r.weight m * r.scale.sqrt * t

end Row

def drift (p : Plane) (t y u : K) : K :=
  difZ p.ρ t 1 * u + y * difZ p.ξ t 1

namespace Row

variable (r : Row g)

def tilt (X : K4) := drift g.p (X 3) r.y (r.normal X)

theorem normal_line (X : K4) (h : K) :
    r.normal (X + h • (Pi.single 2 1 : K4)) = r.normal X + h * (g.p.ρ (X 3))⁻¹ := by
  simp [normal]; ring

theorem phase_line (X : K4) (h : K) :
    r.phase (X + h • (Pi.single 2 1 : K4)) =
      r.phase X + h * (r.q * r.tilt X) +
      h ^ 2 * (r.q * difZ g.p.ρ (X 3) 1 / (2 * g.p.ρ (X 3))) := by
  simp [phase, Plane.phase, Plane.site, tilt, drift, normal]
  rw [show r.note.lab.pitch = r.y from rfl,
      show r.note.lab.q = r.q from rfl]
  generalize r.y = y
  ring

theorem dx_normal (X : K4) :
    HasDifZ r.normal X (Pi.single 2 1) (g.p.ρ (X 3))⁻¹ := by
  refine (HasDifZ.id (x := r.normal X)).congr_line (.of_forall fun h => ?_)
  exact (r.normal_line X h).symm

theorem dx_phase (X : K4) :
    HasDifZ r.phase X (Pi.single 2 1) (r.q * r.tilt X) := by
  let b := r.q * r.tilt X
  let c := r.q * difZ g.p.ρ (X 3) 1 / (2 * g.p.ρ (X 3))
  have i := HasDifZ.id (x := (0 : K)) (v := 1)
  have d : HasDifZ (fun h => r.phase X + h * b + h ^ 2 * c) 0 1 b :=
    dv (((HasDifZ.const (r.phase X)).add (i.mul (.const b))).add
      ((i.pow 2).mul (.const c))) (by simp)
  refine d.congr_line (.of_forall fun h => ?_)
  rw [smul_eq_mul, mul_one, zero_add, r.phase_line]

omit [Request] [Design] [Forecast] in
private theorem dx_angle (u : K → KC) (X : K4) :
    HasDifZ (fun X => u (X 3)) X (Pi.single 2 1) 0 := by
  refine (HasDifZ.const (x := X) (v := 0) (u (X 3))).congr_line (.of_forall fun h => ?_)
  simp

variable [ElemTheory]

theorem dx_envelope (X : K4) :
    HasDifZ r.envelope X (Pi.single 2 1)
      (r.envelope X * KC.I * (r.q * r.tilt X)) := by
  unfold envelope
  simp only [div_eq_mul_inv]
  refine dv ((r.dx_phase X).phase.mul
    (dx_angle (fun t => (K.sqrt (g.p.A t * g.p.ρ t) : KC)⁻¹) X)) ?_
  rw [KC.ofK_mul]
  ring

variable [ArcTheory] [LightTheory]

theorem dx_wavelet (X : K4) (m : ℤ) :
    HasDifZ (r.wavelet m) X (Pi.single 2 1)
      (r.wavelet m X * KC.I * (r.q * r.tilt X) +
       r.envelope X * (g.p.ρ (X 3) : KC)⁻¹ * difZ (r.radial m) (r.normal X) 1) := by
  have h := (r.radial_reg m).holAt (r.normal X)
  refine dv ((r.dx_envelope X).mul (ofK_dv ((r.dx_normal X).comp h))) ?_
  unfold wavelet
  rw [h.difZ_eq_smul, smul_eq_mul, KC.ofK_mul, KC.ofK_inv]
  ring

/-- Demodulated radial derivative (at the oscillator scale). -/
def kick (f : K4 → KC) (X : K4) : KC :=
  g.p.ρ (X 3) * (Cal.D 2 f X / r.q - KC.I * r.tilt X * f X)

def ladder (a : ℤ) (f : K4 → KC) (X : K4) : KC :=
  (r.normal X : KC) * f X + a * r.kick f X

theorem kick_wavelet (m : ℤ) (X : K4) :
    r.kick (r.wavelet m) X = r.envelope X * difZ (r.radial m) (r.normal X) 1 / r.q := by
  rw [kick, Cal.D_zoom, (r.dx_wavelet X m).difZ]
  have q := r.cne
  have t : (g.p.ρ (X 3) : KC) ≠ 0 := by simpa using (g.hp.ρ_pos (X 3)).ne'
  field_simp
  ring

theorem ladder_wavelet (m : ℤ) {a : ℤ} (ha : Step a) (X : K4) :
    r.ladder a (r.wavelet m) X =
      along m a r.desk * r.wavelet (m + a) X := by
  have h := congrArg KC.ofK (r.ladder_radial m ha (r.normal X))
  push_cast at h
  rw [ladder, r.kick_wavelet]
  unfold wavelet
  linear_combination r.envelope X * h

private theorem ladder_wavelet_mul (m : ℤ) {a : ℤ} (ha : Step a) (X : K4) (u : K → KC) :
    r.ladder a (fun Y => u (Y 3) * r.wavelet m Y) X =
      u (X 3) * (along m a r.desk * r.wavelet (m + a) X) := by
  rw [← r.ladder_wavelet m ha]
  have d := r.dx_wavelet X m
  have h : Cal.D 2 (fun Y => u (Y 3) * r.wavelet m Y) X =
      u (X 3) * Cal.D 2 (r.wavelet m) X := by
    rw [Cal.D_zoom, Cal.D_zoom, ((dx_angle u X).mul d).difZ, d.difZ, zero_mul, zero_add]
  unfold ladder kick
  rw [h]; ring

end Row

/-! ## Packets -/

abbrev Family (g : Setup) := Row g → K4 → KC

inductive Packet (g : Setup) (ℓ : K) (d : ℕ) : Family g → (PathPoint → KC) → Prop where
  | atom {c u} (hc : Coin g d c) (hu : Thread g ℓ d u) {m : ℤ} (hm : m.natAbs ≤ d) :
      Packet g ℓ d
        (fun r X => c r.desk * u (X 3) * r.wavelet m X)
        (fun z => c (face g.p z) * u z.t * harmonic g.p m z)
  | add {f f' S S'} (hf : Packet g ℓ d f S) (hf' : Packet g ℓ d f' S') :
      Packet g ℓ d (fun r X => f r X + f' r X) (fun z => S z + S' z)

variable {ℓ k : K} {d e : ℕ} {f f' : Family g} {F F' : PathPoint → KC}

namespace Packet

theorem cong (h : Packet g ℓ d f F)
    (hx : ∀ r X, f r X = f' r X) (hz : ∀ z, F z = F' z) :
    Packet g ℓ d f' F' :=
  (funext fun r => funext (hx r)) ▸ funext hz ▸ h

theorem mono (h : Packet g ℓ d f F) (he : d ≤ e) : Packet g ℓ e f F := by
  induction h with
  | atom hc hu hm => exact .atom (hc.mono he) (hu.mono he) (hm.trans he)
  | add _ _ ih ih' => exact ih.add ih'

theorem zero : Packet g ℓ d (fun _ _ => 0) (fun _ => 0) := by
  refine (atom .zero .zero (m := 0) (by simp)).cong ?_ ?_ <;> simp

theorem mul_coin (h : Packet g ℓ d f F) {c} (hc : Coin g e c) :
    Packet g ℓ (d + e) (fun r X => c r.desk * f r X) (fun z => c (face g.p z) * F z) := by
  induction h with
  | atom hc' hu hm =>
    rw [Nat.add_comm]
    refine (atom (hc.mul hc') (hu.mono (by omega)) (hm.trans (by omega))).cong ?_ ?_ <;>
      intros <;> simp only [mul_assoc]
  | add _ _ ih ih' =>
    simp only [mul_add]
    exact ih.add ih'

theorem const_mul (h : Packet g ℓ d f F) {b : KC} (p : Price 0 b) :
    Packet g ℓ d (fun r X => b * f r X) (fun z => b * F z) :=
  h.mul_coin (Coin.const₀ (d := 0) p)

theorem neg (h : Packet g ℓ d f F) :
    Packet g ℓ d (fun r X => -(f r X)) (fun z => -(F z)) :=
  (h.const_mul (.neg .one)).cong (fun _ _ => neg_one_mul _) (fun _ => neg_one_mul _)

theorem sub (h : Packet g ℓ d f F) (h' : Packet g ℓ d f' F') :
    Packet g ℓ d (fun r X => f r X - f' r X) (fun z => F z - F' z) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Row g → K4 → ι → KC} {F : PathPoint → ι → KC}
    (h : ∀ i ∈ s, Packet g ℓ d (fun r X => f r X i) (fun z => F z i)) :
    Packet g ℓ d (fun r X => ∑ i ∈ s, f r X i) (fun z => ∑ i ∈ s, F z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem symbol [PlaneTheory] (h : Packet g ℓ d f F) : Symbol g ℓ d F := by
  induction h with
  | atom hc hu hm => exact .atom hc hu hm
  | add _ _ ih ih' => exact ih.add ih'

theorem wavelet {m : ℤ} (hm : m.natAbs ≤ d) :
    Packet g 0 d (fun r => r.wavelet m) (harmonic g.p m) :=
  (atom .one .one hm).cong (by simp) (by simp)

theorem base :
    Packet g 0 d (fun r => g.p.basis r.note) (fun _ => 1) :=
  (wavelet (m := 0) (by simp)).cong
    (fun r X => congrFun r.wavelet_zero X) (harmonic_zero g.p)

end Packet

def Row.label (r : Row g) (ℓ : K) : Label :=
  (r.note.1, r.note.key + ℓ)

theorem Row.label_eq (r : Row g) (ℓ : K) : r.label ℓ = r.note.lab + mute ℓ :=
  Prod.ext (add_zero _).symm rfl

theorem Row.label_zero (r : Row g) : r.label 0 = r.note.lab :=
  Prod.ext rfl (add_zero _)

omit [Request] [Design] [Forecast] in
theorem angle_reg {u : K → KC} (h : Reg u) : Reg (fun X : K4 => u (X 3)) :=
  h.pre_linear (LinearMap.proj 3 : K4 →ₗ[K] K)

theorem Packet.profile [LightTheory] (h : Packet g ℓ d f F) (r : Row g) :
    Profile (r.label ℓ) (f r) := by
  induction h with
  | @atom c u hc hu m hm =>
    rw [r.label_eq, add_comm]
    exact (r.profile_wavelet m).flo_mul
      (hu.flo.const_smul (c r.desk)) ((angle_reg hu.reg).const_smul (c r.desk))
  | add _ _ ih ih' => exact ih.add ih'

/-! ## Multiplication operators -/

/-- Joint scalar multiplier on packet expansions.
The expense is an *increment* in grade. -/
structure Op (g : Setup) (k : K) (e : ℕ)
    (t : Family g) (T : PathPoint → KC) : Prop where
  act {ℓ : K} {d : ℕ} {f : Family g} {F : PathPoint → KC} : Packet g ℓ d f F →
    Packet g (ℓ + k) (d + e) (fun r X => t r X * f r X) (fun z => T z * F z)

namespace Op

variable {t s : Family g} {T S : PathPoint → KC}

theorem act0 (ht : Op g 0 e t T) (h : Packet g ℓ d f F) :
    Packet g ℓ (d + e) (fun r X => t r X * f r X) (fun z => T z * F z) := by
  simpa only [add_zero] using ht.act h

theorem act' (ht : Op g k e t T) (h : Packet g 0 d f F) :
    Packet g k (d + e) (fun r X => t r X * f r X) (fun z => T z * F z) := by
  simpa only [zero_add] using ht.act h

theorem cong (ht : Op g k e t T)
    (hx : ∀ r X, t r X = s r X) (hz : ∀ z, T z = S z) :
    Op g k e s S :=
  (funext fun r => funext (hx r)) ▸ funext hz ▸ ht

theorem mono (ht : Op g k d t T) (he : d ≤ e) : Op g k e t T :=
  ⟨fun h => (ht.act h).mono (by omega)⟩

theorem zero : Op g k d (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => Packet.zero.cong (by simp) (by simp)⟩

theorem add (ht : Op g k e t T) (hs : Op g k e s S) :
    Op g k e (fun r X => t r X + s r X) (fun z => T z + S z) where
  act h := by simp only [add_mul]; exact (ht.act h).add (hs.act h)

theorem neg (ht : Op g k e t T) :
    Op g k e (fun r X => -(t r X)) (fun z => -(T z)) where
  act h := by simp only [neg_mul]; exact (ht.act h).neg

theorem sub (ht : Op g k e t T) (hs : Op g k e s S) :
    Op g k e (fun r X => t r X - s r X) (fun z => T z - S z) := by
  simp only [sub_eq_add_neg]
  exact ht.add hs.neg

theorem mul (ht : Op g k d t T) (hs : Op g ℓ e s S) :
    Op g (k + ℓ) (d + e) (fun r X => t r X * s r X) (fun z => T z * S z) where
  act h := by
    rw [add_comm k, ← add_assoc, Nat.add_comm d, ← Nat.add_assoc]
    simp only [mul_assoc]
    exact ht.act (hs.act h)

theorem mul0 (ht : Op g k d t T) (hs : Op g 0 e s S) :
    Op g k (d + e) (fun r X => t r X * s r X) (fun z => T z * S z) := by
  simpa only [add_zero] using ht.mul hs

end Op

theorem Coin.op {c} (hc : Coin g e c) :
    Op g 0 e (fun r _ => c r.desk) (fun z => c (face g.p z)) where
  act h := by rw [add_zero]; exact h.mul_coin hc

theorem Thread.op {t} (ht : Thread g k e t) :
    Op g k e (fun _ X => t (X 3)) (fun z => t z.t) := by
  refine ⟨?_⟩
  intro ℓ d f F h
  induction h with
  | atom hc hu hm =>
    rw [add_comm ℓ, Nat.add_comm]
    refine (Packet.atom (hc.mono (by omega)) (ht.mul hu) (hm.trans (by omega))).cong ?_ ?_ <;>
      intros <;> rw [mul_left_comm _ (t _), mul_assoc]
  | add _ _ ih ih' =>
    simp only [mul_add]
    exact ih.add ih'

theorem Seed.op {a} (ha : Seed g a) :
    Op g 0 0 (fun _ X => a (X 3)) (fun z => a z.t) :=
  ha.thread.op

namespace Op

theorem pitch : Op g 0 1 (fun r _ => r.y) (fun z => z.y) :=
  Coin.pitch.op

theorem inv : Op g 0 1 (fun r _ => (r.q : KC)⁻¹) (fun _ => 0) :=
  Coin.inv.op.cong (fun _ _ => KC.ofK_inv _) (fun _ => KC.ofK_zero)

theorem charge (t : ¬g.tight) : Op g 0 1 (fun r _ => r.q) (fun _ => 0) :=
  (Coin.charge t).op.cong (fun _ _ => rfl) (fun _ => KC.ofK_zero)

theorem const₀ {z} (h : Price 0 z) : Op g 0 0 (fun _ _ => z) (fun _ => z) :=
  (Coin.const₀ h).op

theorem one : Op g 0 d (fun _ _ => 1) (fun _ => 1) :=
  Coin.one.op

theorem I : Op g 0 0 (fun _ _ => KC.I) (fun _ => KC.I) :=
  const₀ Price.I

theorem pow (h : Op g 0 d f F) (n : ℕ) :
    Op g 0 (d * n) (fun r X => f r X ^ n) (fun z => F z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih => simp only [Nat.mul_succ, pow_succ]; exact ih.mul0 h

theorem sum {ι : Type*} {s : Finset ι} {f : Row g → K4 → ι → KC} {F : PathPoint → ι → KC}
    (h : ∀ i ∈ s, Op g ℓ d (fun r X => f r X i) (fun z => F z i)) :
    Op g ℓ d (fun r X => ∑ i ∈ s, f r X i) (fun z => ∑ i ∈ s, F z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Op

/-! ## Ladder action -/

variable [ElemTheory] [ArcTheory] [LightTheory]

namespace Packet

theorem ladder (h : Packet g ℓ d f F) {a : ℤ} (ha : Step a) :
    Packet g ℓ (d + 1) (fun r => r.ladder a (f r)) (fun z => color g.p a z * F z) := by
  induction h with
  | @atom c u hc hu m hm =>
    refine (atom (hc.mul (along_coin (m := m) (a := a))) (hu.mono (by omega))
      ((ha.bound (m := m)).trans (by omega))).cong ?_ ?_
    · intro r X
      refine Eq.trans ?_ (r.ladder_wavelet_mul m ha X (fun t => c r.desk * u t)).symm
      ring
    · intro z
      rw [mul_left_comm (color ..), color_mul_harmonic _ ha]
      ring
  | add h h' ih ih' =>
    simp only [mul_add]
    refine (ih.add ih').cong (fun r X => ?_) (fun _ => rfl)
    unfold Row.ladder Row.kick
    simp only [Cal.D_zoom]
    rw [((h.profile r).reg.holAt X).difZ_add ((h'.profile r).reg.holAt X)]
    ring

theorem normal (h : Packet g ℓ d f F) :
    Packet g ℓ (d + 1) (fun r X => r.normal X * f r X) (fun z => ζ g.p z * F z) := by
  have p : Price 0 (2 : KC)⁻¹ := by dprice []
  refine (((h.ladder (.inl rfl)).add (h.ladder (.inr rfl))).const_mul p).cong ?_ ?_
  · intro r X
    unfold Row.ladder
    push_cast
    ring
  · intro z
    unfold color
    push_cast
    ring

theorem kick (h : Packet g ℓ d f F) :
    Packet g ℓ (d + 1) (fun r => r.kick (f r)) (fun z => KC.I * z.V * F z) := by
  refine ((h.ladder (.inl rfl)).sub h.normal).cong ?_ ?_
  · intro r X
    unfold Row.ladder
    push_cast
    ring
  · intro z
    unfold color
    push_cast
    ring

end Packet

def radialX (p : Plane) (z : PathPoint) : K :=
  p.ρ z.t * z.X

def px (p : Plane) (z : PathPoint) : K :=
  drift p z.t z.y (ζ p z) + z.V / p.ρ z.t

namespace Op

theorem normal : Op g 0 1 (fun r X => r.normal X) (fun z => ζ g.p z) where
  act h := by rw [add_zero]; exact h.normal

variable [PlaneTheory]

theorem radial : Op g 0 1 (fun _ X => X 2) (fun z => radialX g.p z) := by
  refine ((normal.mul0 g.seedρ.op).add (pitch.mul0 g.seedξ.op)).cong ?_ ?_
  · intro r X
    rw [← KC.ofK_mul, ← KC.ofK_mul, ← KC.ofK_add]
    unfold Row.normal
    rw [div_mul_cancel₀ _ (g.hp.ρ_pos _).ne', sub_add_cancel]
  · intro z
    rw [← KC.ofK_mul, ← KC.ofK_mul, ← KC.ofK_add]
    congr 1
    unfold ζ Plane.d radialX
    have h := (g.hp.ρ_pos z.t).ne'
    field_simp
    ring

variable [TransferTheory] [FilterTheory]

theorem tilt : Op g 0 1 (fun r X => r.tilt X) (fun z => drift g.p z.t z.y (ζ g.p z)) := by
  refine ((g.seedρ'.op.mul0 normal).add (pitch.mul0 g.seedξ'.op)).cong ?_ ?_ <;>
    intros <;> rw [← KC.ofK_mul, ← KC.ofK_mul, ← KC.ofK_add] <;> rfl

end Op

variable [PlaneTheory] [TransferTheory] [FilterTheory]

namespace Packet

theorem dx (h : Packet g ℓ d f F) :
    Packet g ℓ (d + 1) (fun r X => Cal.D 2 (f r) X / r.q)
      (fun z => KC.I * px g.p z * F z) := by
  refine ((g.seedρ_inv.op.act0 h.kick).add (Op.I.act0 (Op.tilt.act0 h))).cong ?_ ?_
  · intro r X
    unfold Row.kick
    rw [KC.ofK_inv, inv_mul_cancel_left₀, ← mul_assoc KC.I, sub_add_cancel]
    simpa using (g.hp.ρ_pos (X 3)).ne'
  · intro z
    unfold px
    push_cast
    ring

end Packet

end

/-!
## Differential

Order-one operators scaled by the charge are still packets,
with the symbol rule of geometric optics. For the angle derivative,
we abuse the scalar oscillator reduction: it already singles
out this derivative, and radial differentiation is understood
from the ladder.

We also prepare the inhomogeneous oscillator calculation by
conjugation on one harmonic.
-/

section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom]

/-- Screen momentum, second component (wrt orthonormal frame). -/
def transverse (p : Plane) (t y x : K) := (y - p.B t * x) / p.A t

def potential (p : Plane) (t y x : K) :=
  transverse p t y x ^ 2 - p.C t * x ^ 2

def pt (p : Plane) (z : PathPoint) :=
  -(px p z ^ 2 + potential p z.t z.y (radialX p z)) / 2

def momentum (p : Plane) (z : PathPoint) : K4 :=
  ![z.y, 1, px p z, pt p z]

section
variable [ArcTheory] {f f' : K4 → KC} {u : K → KC}

theorem D_add (hf : Reg f) (hf' : Reg f') (i : Fin 4) :
    Cal.D i (fun X => f X + f' X) = fun X => Cal.D i f X + Cal.D i f' X :=
  funext fun X => (hf.holAt X).difZ_add (hf'.holAt X) _

theorem D_const_mul (hf : Reg f) (a : KC) (i : Fin 4) :
    Cal.D i (fun X => a * f X) = fun X => a * Cal.D i f X :=
  funext fun X => (hf.holAt X).difZ_linear (LinearMap.mulLeft K a) _

theorem D_div (hf : Reg f) (a : KC) (i : Fin 4) :
    Cal.D i (fun X => f X / a) = fun X => Cal.D i f X / a := by
  simp only [div_eq_inv_mul]; exact D_const_mul hf ..

theorem Dx_angle (hf : Reg f) (hu : Reg u) :
    Cal.D 2 (fun X => u (X 3) * f X) = fun X => u (X 3) * Cal.D 2 f X := by
  funext X
  have h : difZ (fun X : K4 => u (X 3)) X (Pi.single 2 1) = 0 := by
    refine Eq.trans ?_ (difZ_const (u (X 3)) X (Pi.single 2 1))
    refine difZ_congr_line (.of_forall fun b => ?_)
    simp
  rw [Cal.D_zoom, ((angle_reg hu).holAt X).difZ_mul (hf.holAt X), h, zero_mul, zero_add, Cal.D_zoom]

theorem Dt_angle (hf : Reg f) (hu : Reg u) (X : K4) :
    Cal.D 3 (fun X => u (X 3) * f X) X =
      difZ u (X 3) 1 * f X + u (X 3) * Cal.D 3 f X := by
  have h : difZ (fun X : K4 => u (X 3)) X (Pi.single 3 1) = difZ u (X 3) 1 := by
    refine difZ_congr_line (.of_forall fun b => ?_)
    simp
  rw [Cal.D_zoom, ((angle_reg hu).holAt X).difZ_mul (hf.holAt X), h, Cal.D_zoom]

end

def correction (p : Plane) (τ t : K) : KC :=
  (2 * τ : K) * (p.B t / p.A t : K) + KC.I * (difZ p.A t 1 / p.A t : K)

def spinShift (p : Plane) (k t : K) : K := k * (p.B t / p.A t)

def frequency (p : Plane) (k : K) (m : ℤ) (t : K) :=
  m * rate p t + spinShift p k t

/-- Shifted angle derivative (scaled). -/
def tick (p : Plane) (k : K) (m : ℤ) (u : K → KC) (t : K) : KC :=
  -2 * KC.I * difZ u t 1 - 2 * frequency p k m t * u t

variable [Request] [Design] [Forecast] {g : Setup}

theorem Setup.clock_mul [PlaneTheory] (g : Setup) (t : K) :
    g.p.clockRate t * g.p.Φ = rate g.p t := by
  rw [Plane.clockRate, mul_comm g.p.Φ, ← div_div, div_mul_cancel₀ _ g.exactΦ.ne_zero]
  rfl

namespace Row

variable (r : Row g)

/-- Scalar oscillator, multiplied by clock rate, divided by q. -/
def tock (τ : K) (f : K4 → KC) (X : K4) : KC :=
  (r.q * potential g.p (X 3) r.y (X 2) - correction g.p τ (X 3)) * f X -
   Cal.D 2 (Cal.D 2 f) X / r.q -
   2 * KC.I * Cal.D 3 f X

theorem tock_eq [PlaneTheory] (ℓ τ : K) (f : K4 → KC) (X : K4) :
    (r.q : KC) * r.tock τ f X =
      g.p.clockRate (X 3) * g.p.osc (r.label ℓ) τ f X := by
  have b : (r.label ℓ).b = r.q * r.y := (mul_div_cancel₀ _ r.ne).symm
  have v : ((r.q * r.y - g.p.B (X 3) * X 2 * r.q) / g.p.A (X 3)) ^ 2 -
      g.p.C (X 3) * X 2 ^ 2 * r.q ^ 2 - 2 * τ * r.q * g.p.B (X 3) / g.p.A (X 3) =
    r.q * (r.q * potential g.p (X 3) r.y (X 2) - 2 * τ * (g.p.B (X 3) / g.p.A (X 3))) := by
      unfold potential transverse
      ring
  unfold tock Plane.osc
  rw [b, show (r.label ℓ).q = r.q from rfl]
  dsimp only
  rw [v]
  simp only [KC.smul_def, KC.ofK_mul, KC.ofK_sub, KC.ofK_inv]
  rw [mul_inv_cancel_left₀]
  · rw [mul_sub, mul_sub, mul_div_cancel₀ _ r.cne]
    unfold correction; rw [KC.ofK_mul]; ring
  · simpa using (g.exactClock (X 3)).ne_zero

theorem Λ_shifted (m : ℤ) : g.p.Λ (r.shifted m) = -m * g.p.Φ := by
  let a := g.p.c * r.r.B ^ 2 / r.q + r.r.spin * g.p.Ω
  change -(a + |r.q| / r.q * g.p.Φ * (r.l + 1 / 2)) -
    -(a + |r.q| / r.q * g.p.Φ * (r.height m + 1 / 2)) = _
  rw [r.abs_eq, mul_div_cancel_right₀ _ r.ne]
  unfold height
  linear_combination -(m : K) * g.p.Φ * g.sign.sq

variable {f f' : K4 → KC} [ArcTheory] [TransferTheory] [FilterTheory]

theorem tock_add (τ : K) (hf : Reg f) (hf' : Reg f') (X : K4) :
    r.tock τ (fun X => f X + f' X) X = r.tock τ f X + r.tock τ f' X := by
  unfold tock
  rw [D_add hf hf', D_add (hf.D _) (hf'.D _), D_add hf hf']
  ring

theorem tock_const_mul (τ : K) (hf : Reg f) (a : KC) (X : K4) :
    r.tock τ (fun X => a * f X) X = a * r.tock τ f X := by
  unfold tock
  rw [D_const_mul hf, D_const_mul (hf.D _), D_const_mul hf]
  ring

theorem tock_zero (τ : K) (X : K4) : r.tock τ 0 X = 0 := by
  change r.tock τ (fun _ => 0) X = _
  simpa using r.tock_const_mul τ (.const 1) 0 X

theorem tock_angle (τ : K) (hf : Reg f) {u : K → KC} (hu : Reg u) (X : K4) :
    r.tock τ (fun X => u (X 3) * f X) X =
      u (X 3) * r.tock g.σ f X + tick g.p (τ - g.σ) 0 u (X 3) * f X := by
  unfold tock tick frequency spinShift correction
  rw [Dx_angle hf hu, Dx_angle (hf.D _) hu, Dt_angle hf hu]
  simp only [Int.cast_zero, zero_mul, zero_add, KC.ofK_mul, KC.ofK_sub, KC.ofK_ofNat]
  ring

variable [PlaneTheory] [LightTheory]

theorem tock_wavelet (m : ℤ) (X : K4) :
    r.tock g.σ (r.wavelet m) X = -2 * m * rate g.p (X 3) * r.wavelet m X := by
  rw [r.wavelet_eq]
  by_cases hw : r.weight m = 0
  · rw [hw, zero_smul, r.tock_zero, Pi.zero_apply, mul_zero]
  have spec := (LightTheory.spectral g.hp).basis (n := r.shifted m)
    r.ne (r.height_int _) (r.height_nonneg hw)
  let f := g.p.basis (r.shifted m)
  have h : r.tock g.σ f X = -2 * m * rate g.p (X 3) * f X := by
    apply mul_left_cancel₀ r.cne
    rw [r.tock_eq 0, r.label_zero]
    have osc : g.p.osc r.note.lab g.σ f =
        (2 * r.q * g.p.Λ (r.shifted m)) • f := by rw [← r.spin]; exact spec.osc
    rw [osc, r.Λ_shifted, Pi.smul_apply, KC.smul_def]
    rw [← g.clock_mul]
    push_cast
    ring
  have w : r.weight m • g.p.basis (r.shifted m) =
      fun X => (r.weight m : KC) * f X :=
    funext fun X => KC.smul_def _ (f X)
  rw [w]
  have hf : Reg f := spec.profile.reg
  rw [r.tock_const_mul _ hf, h, mul_left_comm]

theorem tock_atom (τ : K) (c : KC) {u : K → KC} (hu : Reg u) (m : ℤ) (X : K4) :
    r.tock τ (fun X => c * u (X 3) * r.wavelet m X) X =
      c * tick g.p (τ - g.σ) m u (X 3) * r.wavelet m X := by
  have w := (r.profile_wavelet m).reg
  simp only [mul_assoc]
  rw [r.tock_const_mul _ ((angle_reg hu).fun_mul w), r.tock_angle τ w hu, r.tock_wavelet]
  unfold tick frequency
  simp only [KC.ofK_add, KC.ofK_mul, KC.ofK_intCast, Int.cast_zero, KC.ofK_zero]
  ring

end Row

variable {ℓ : K} {d : ℕ} {f : Family g} {F : PathPoint → KC}
variable [ArcTheory] [PlaneTheory]

theorem Setup.seedRate (g : Setup) : Seed g (rate g.p) := by
  unfold rate
  simp only [one_div, ← inv_pow]
  exact g.seedρ_inv.sq

variable [TransferTheory] [FilterTheory]

theorem Thread.tick {u} (hu : Thread g ℓ d u) (m : ℤ) :
    Thread g ℓ (d + 1) (tick g.p 0 m u) := by
  have p : Price 0 (-2 * KC.I) := by dprice []
  have p' : Price 0 (2 * (m : KC)) := by dprice []
  refine ((hu.dif.mul0 (.const₀ p)).sub
    (((hu.mul0 g.seedRate.thread).mul0 (.const₀ p')).mono (by omega))).cong fun t => ?_
  unfold Ladder.tick frequency spinShift
  rw [zero_mul, add_zero, KC.ofK_mul, KC.ofK_intCast]
  ring

theorem Op.correction :
    Op g 0 0 (fun _ X => correction g.p g.σ (X 3))
             (fun z => correction g.p g.σ z.t) := by
  have p : Price 0 (2 * g.σ) := by dprice [g.spin.price]
  exact ((const₀ p.ofK).mul0 g.seedBA.op).add
    (I.mul0 ((g.seedA'.div g.seedA g.exactA).op))

variable [LightTheory]

theorem Packet.tock (h : Packet g ℓ d f F) :
    Packet g ℓ (d + 1) (fun r X => r.tock g.σ (f r) X / r.q) (fun _ => 0) := by
  induction h with
  | @atom c u hc hu m hm =>
    refine (atom (hc.mul .inv) (hu.tick m) (hm.trans (by omega))).cong ?_ ?_
    · intro r X
      rw [r.tock_atom _ _ hu.reg, sub_self]
      have : (r.desk 2 : KC) = (r.q : KC)⁻¹ := KC.ofK_inv _
      rw [this]
      ring
    · intro z
      rw [show face g.p z 2 = 0 from rfl, KC.ofK_zero, mul_zero, zero_mul, zero_mul]
  | add h h' ih ih' =>
    refine (ih.add ih').cong (fun r X => ?_) (fun _ => add_zero _)
    rw [r.tock_add _ (h.profile r).reg (h'.profile r).reg, add_div]

variable [ElemTheory]

omit [TransferTheory] [FilterTheory] in
theorem Op.transverse :
    Op g 0 1 (fun r X => transverse g.p (X 3) r.y (X 2))
             (fun z => transverse g.p z.t z.y (radialX g.p z)) := by
  unfold Ladder.transverse
  refine ((pitch.sub (g.seedB.op.mul0 radial)).mul0 g.seedA_inv.op).cong ?_ ?_ <;>
    intros <;> rw [← KC.ofK_mul, ← KC.ofK_sub, ← KC.ofK_mul, ← div_eq_mul_inv]

omit [TransferTheory] [FilterTheory] in
theorem Op.potential :
    Op g 0 2 (fun r X => potential g.p (X 3) r.y (X 2))
             (fun z => potential g.p z.t z.y (radialX g.p z)) := by
  unfold Ladder.potential
  push_cast
  exact (transverse.pow 2).sub (g.seedC.op.mul0 (radial.pow 2))

namespace Packet

theorem dt (h : Packet g ℓ d f F) :
    Packet g ℓ (d + 2) (fun r X => Cal.D 3 (f r) X / r.q)
      (fun z => KC.I * pt g.p z * F z) := by
  have p : Price 0 (KC.I / 2) := by dprice []
  have m := h.tock.add (Op.inv.act0 (Op.correction.act0 h))
  refine ((((m.mono (show d + 1 ≤ d + 2 by omega)).sub (Op.potential.act0 h)).add
    h.dx.dx).const_mul p).cong ?_ ?_
  · intro r X
    rw [D_div ((h.profile r).reg.D _)]
    unfold Row.tock
    rw [sub_div, sub_div, sub_mul, sub_div, mul_assoc (r.q : KC),
      mul_div_cancel_left₀ _ r.cne]
    linear_combination -(Cal.D 3 (f r) X / r.q) * KC.I_sq
  · intro z
    unfold pt
    push_cast
    linear_combination KC.I / 2 * (px g.p z : KC) ^ 2 * F z * KC.I_sq

/-- Joint differentiation: exact principal symbol rule. -/
theorem deriv (h : Packet g ℓ d f F) (i : Fin 4) :
    Packet g ℓ (d + 2) (fun r X => Cal.D i (f r) X / r.q)
      (fun z => KC.I * momentum g.p z i * F z) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide with rfl|rfl|rfl|rfl
  · refine (((Op.I.mul0 Op.pitch).act0 h).mono (by omega)).cong ?_ (fun _ => rfl)
    intro r X
    rw [(h.profile r).flo.D_Y, smul_eq_mul]
    rw [show r.y = (r.label ℓ).b / r.q from rfl, KC.ofK_div]
    ring
  · refine (((Op.I.mul0 (Op.one (d := 0))).act0 h).mono (by omega)).cong ?_ ?_
    · intro r X
      rw [(h.profile r).flo.D_U, smul_eq_mul,
        show (r.label ℓ).q = r.q from rfl, mul_right_comm KC.I (r.q : KC),
        mul_div_cancel_right₀ _ r.cne, mul_one]
    · intro z
      rw [show momentum g.p z _ = 1 from rfl, KC.ofK_one]
  · exact h.dx.mono (by omega)
  · exact h.dt

theorem deriv2 (h : Packet g ℓ d f F) (i j : Fin 4) :
    Packet g ℓ (d + 4) (fun r X => Cal.D i (Cal.D j (f r)) X / (r.q : KC) ^ 2)
      (fun z => -(momentum g.p z i : KC) * momentum g.p z j * F z) := by
  refine ((h.deriv j).deriv i).cong ?_ ?_
  · intro r X; rw [D_div ((h.profile r).reg.D _), div_div, sq]
  · intro z
    linear_combination (momentum g.p z i : KC) * momentum g.p z j * F z * KC.I_sq

end Packet

end

/-!
## Pairings

L² pairings of packets are polynomial in the parameters.
The weights in the definition are essential. In tight applications
we also control coefficients in that polynomial.
-/

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom]

theorem int_mul {α : Type} (μ : MeasureZ α) (a : KC) (f : α → KC) :
    (∫ᶻ x, a * f x ∂μ) = a * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mulLeft K a)).symm

theorem int_ofK {α : Type} (μ : MeasureZ α) (f : α → K) :
    (∫ᶻ x, (f x : KC) ∂μ) = ((integralZ μ f : K) : KC) :=
  (map_integralZ μ f (Algebra.linearMap K KC)).symm

private theorem nint_affine [IntegrationTheory] {f : K4 → KC} {l} (hf : Profile l f)
    (t : K) {a : K} (ha : 0 < a) (b : K) :
    (∫ᶻ x, f (section4 x t)) =
      ∫ᶻ x, (a : KC) * f (section4 (a * x + b) t) := by
  refine (volumeZ_translate b (integrable_normal hf.reg.lifts hf.short t)).symm.trans ?_
  have i : IntegrableZ (fun x => f (section4 (x + b) t)) volumeZ := by
    rw [show (fun x => f (section4 (x + b) t)) =
        fun x => f (section4 x t + section4 b 0) from ?_]
    · exact integrable_normal (hf.reg.translate _).lifts (hf.short.translate _) t
    · funext x
      congr 1
      funext j; fin_cases j <;> simp [section4]
  have h := volumeZ_scale i ha.ne'
  rw [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = 1; simp,
      pow_one, abs_of_pos ha, KC.smul_def] at h
  rw [int_mul]
  exact h.symm

def mean (u : K → KC) : KC :=
  ∫ᶻ t, u (2 * K.pi * t) ∂unitZ

theorem mean_add (u v : K → KC) :
    mean (fun t => u t + v t) = mean u + mean v :=
  integralZ_add ..

theorem mean_const_mul (a : KC) (u : K → KC) :
    mean (fun t => a * u t) = a * mean u :=
  int_mul ..

theorem price_mean [IntegrationTheory] [GenericTheory] {u : K → KC} {p : ℝ}
    (h : Reg u) (hp : Price p u) : Price p (mean u) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    ((h.pre_linear (LinearMap.mulLeft K (2 * K.pi))).lifts.mono (Set.subset_univ _))
    (fun _ _ => hp _)

variable [Request] [Design] [Forecast] {g : Setup}
namespace Row
variable (r : Row g)

theorem norm_envelope (X : K4) :
    conj (r.envelope X) * r.envelope X =
      ((g.p.A (X 3) * g.p.ρ (X 3) : K) : KC)⁻¹ := by
  unfold envelope
  rw [map_div₀, KC.conj_ofK, KC.conj_phase, div_mul_div_comm,
    ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_div,
    ← KC.ofK_mul, ← sq, K.sq_sqrt (mul_pos (g.hp.A_pos _) (g.hp.ρ_pos _)).le]

private theorem wavelet_prod (t : K) (m n : ℤ) (x : K) :
    let a := g.p.ρ t / r.scale
    let X := section4 (a * x + r.y * g.p.ξ t) t
    (a : KC) * (conj (r.wavelet m X) * r.wavelet n X) =
      ((r.weight m * r.weight n / g.p.A t *
        (Hermite.H (r.height m) x * Hermite.H (r.height n) x) : K) : KC) := by
  intro a X
  have ρ := (g.hp.ρ_pos t).ne'
  have c := r.scale_pos.ne'
  have h : r.scale * r.normal X = x := by
    change r.scale * ((a * x + r.y * g.p.ξ t - r.y * g.p.ξ t) / g.p.ρ t) = x
    rw [add_sub_cancel_right]
    unfold a
    field_simp
  unfold wavelet
  rw [map_mul, KC.conj_ofK, mul_mul_mul_comm, r.norm_envelope, ← KC.ofK_mul (r.radial ..),
    ← KC.ofK_inv, ← KC.ofK_mul, ← KC.ofK_mul]
  congr 1
  rw [show X 3 = t from rfl]
  unfold radial Hermite.scaled
  rw [h]
  unfold a
  field_simp
  rw [K.sq_sqrt r.scale_pos.le]
  rw [mul_comm (r.weight m) r.scale]

variable [LightTheory] [IntegrationTheory]

theorem wavelet_ortho (t : K) (m n : ℤ) :
    (∫ᶻ x, conj (r.wavelet m (section4 x t)) * r.wavelet n (section4 x t)) =
      (g.p.A t : KC)⁻¹ * (if m = n then (r.weight m : KC) ^ 2 else 0) := by
  have hf : Profile _ (fun X => conj (r.wavelet m X) * r.wavelet n X) :=
    (r.profile_wavelet m).conjKC.mul (r.profile_wavelet n)
  rw [nint_affine hf t (div_pos (g.hp.ρ_pos t) r.scale_pos) (r.y * g.p.ξ t)]
  simp only [r.wavelet_prod]
  rw [int_ofK, integralZ_const_mul]
  by_cases hm : r.weight m = 0
  · simp [hm]
  by_cases hn : r.weight n = 0
  · have : m ≠ n := fun e => hm (e.symm ▸ hn)
    simp [hn, this]
  rw [LightTheory.hermite.orthonormal (r.height_int _) (r.height_nonneg hm)
      (r.height_int _) (r.height_nonneg hn)]
  split
  next e =>
    have := r.height_inj e
    subst n
    rw [ite_eq_left rfl, mul_one, div_eq_inv_mul, KC.ofK_mul, KC.ofK_inv, KC.ofK_mul, ← sq]
  next e =>
    rw [ite_eq_right (mt (congrArg _) e), mul_zero, mul_zero, KC.ofK_zero]

theorem wavelet_pave (m n : ℤ) (u : K → KC) :
    pave (fun X => u (X 3) * (conj (r.wavelet m X) * r.wavelet n X)) =
      (if m = n then (r.weight m : KC) ^ 2 else 0) *
        mean (fun t => u t * (g.p.A t : KC)⁻¹) := by
  rw [← mean_const_mul]
  refine integralZ_congr fun t _ => ?_
  let s := 2 * K.pi * t
  change (∫ᶻ x, u s * _) = _
  rw [int_mul, r.wavelet_ortho]
  exact (mul_assoc ..).symm.trans (mul_comm ..)

end Row

variable [IntegrationTheory] [LightTheory]

/-- Clock-weighted mean. -/
def average (p : Plane) (u : K → KC) :=
  mean (fun t => p.clockRate t * u t)

theorem Row.basis_coeff (r : Row g) (u : K → KC) (m : ℤ) :
    g.p.coeff r.note (fun X => u (X 3) * r.wavelet m X) =
      if m = 0 then average g.p u else 0 := by
  let a := fun t => (g.p.A t * g.p.clockRate t : K) • u t
  unfold Plane.coeff
  have e (X : K4) :
      (g.p.A (X 3) * g.p.clockRate (X 3)) •
        (conj (g.p.basis r.note X) * (u (X 3) * r.wavelet m X)) =
      a (X 3) * (conj (r.wavelet 0 X) * r.wavelet m X) := by
    rw [r.wavelet_zero, mul_left_comm, ← smul_mul_assoc]
  simp only [e, r.wavelet_pave]
  rw [r.weight_zero, KC.ofK_one, one_pow]
  split
  next h =>
    rw [one_mul, ite_eq_left h.symm]
    unfold average
    congr 1
    funext t
    have nz : (g.p.A t : KC) ≠ 0 := by simpa using (g.hp.A_pos t).ne'
    unfold a
    rw [KC.smul_def, KC.ofK_mul]
    field_simp
  next h => rw [zero_mul, ite_eq_right (Ne.symm h)]

variable [PlaneTheory] [GenericTheory] [ArcTheory]
variable {ℓ k : K} {d e : ℕ} {f f' : Family g} {F F' : PathPoint → KC}

private theorem cash_pair {u v} (hu : Thread g ℓ d u) (hv : Thread g k e v)
    (m n : ℤ) (hm : m.natAbs ≤ d) :
    Cash g (d + (d + e)) (fun r =>
      pave (fun X => conj (u (X 3)) * v (X 3) * (conj (r.wavelet m X) * r.wavelet n X))) := by
  simp only [Row.wavelet_pave _ _ _ (fun t => conj (u t) * v t)]
  apply Cash.mul
  · by_cases h : m = n
    · simp only [ite_eq_left h]; exact Row.cash_sq_weight.mono hm
    · simp only [ite_eq_right h]; exact .zero
  · refine .const fun tight => price_mean ?_ (fun t => ?_)
    · apply Reg.mul (hu.reg.conjKC.mul hv.reg)
      simp only [← KC.ofK_inv]
      exact g.seedA_inv.thread.reg
    · rw [g.fee_add, ← KC.ofK_inv]
      simpa using (((hu.price tight t).conj).mul (hv.price tight t)).mul
        (g.seedA_inv.price t).ofK

theorem Packet.pair (h : Packet g ℓ d f F) (h' : Packet g k e f' F') :
    Cash g (3 * (d + e)) (fun r => pave (fun X => conj (f r X) * f' r X)) := by
  induction h with
  | @atom c u hc hu m hm =>
    induction h' with
    | @atom b v hb hv n hn =>
      refine (((hc.star.cash.mul hb.cash).mul (cash_pair hu hv m n hm)).mono
        (by omega)).cong fun r => ?_
      rw [← pave_const_mul]
      congr 1
      funext X
      simp only [map_mul]
      ring
    | add _ _ ih ih' =>
      simp only [mul_add (R := KC), pave_add]
      exact ih.add ih'
  | add _ _ ih ih' =>
    simp only [map_add, add_mul, pave_add]
    exact ih.add ih'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
