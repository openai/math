module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitudeHol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolSash

/-!
# Currents: local expressions and estimates

## Exact symbols for membrane perturbation

Reflecting proof (hcell). See `Runes`, `Sash` for the calculus and
the type of estimates used here.

* `Rune.post`: pin symbols. With scale set to zero we recover
  `Rune.bar`. Also energy, axial angular momentum and field symbols.
  We show they give **exact** action, by kinematics (longitudinal
  differentiation is accounted for in `Duo.Ready.Rule`).
* `Coast.post_err`: error in the pin symbols, among the coefficient
  estimates we need. This one uses the geometry on arcs with amplified
  scale parameter.
* `Tour.localOp`, `Tour.current`: on a rail in a tour, the operator and
  symbol for everything local in the equations (~everything except
  the AF group, which includes through interactions). We can afford
  powers for transverse components of angular momentum here because
  they transform into certain pin operators with a small factor
  (`Line.rot_bend`).
* `Tour.On.sweep_coast`, `Tour.On.current_err`, etc.: coefficient
  estimates, including in particular those for the external field,
  which enters in the combination (field along sky) × (full energy symbol)
  (`Tour.pool`).

## Currents along a tour

Reflecting proof; membrane perturbation estimates. Here we work with
the exact and leading "currents" (gradient and beat data). We have been
using a musical vocabulary: symbol, operator, ticket as scores that can
be played to generate currents and row data; pitches, amplitudes; etc.

* `Chord`: any quantity along a tour at a longitude. We refer to a
  chord-valued quantity also by the codomain, e.g. "symbol".
* `play`, `pluck`: play a symbol, or play it **with** the longitude jet.
  This gives the exact and leading currents from local terms. We'll also
  have `echo` for AF−through. The total currents are `chant`, `chant₀`.
* `listen` to a current (use a carrier's `Face.weigh`); I also refer to this
  as its sound in the carrier rows. `debt` is the sound of pluck minus play.
  We have `debt_size` (with particular exponents), `debt_flame` (parity gain).
* `clang` is the local error in carrier rows: debt from symbol pair
  `current`, `current₀`. We price it as
  - a pedal (sky field error on the plinth; this carries a Lipschitz loss
    but is constant in time in the twin regime);
  - the tilt of the seat;
  - a smaller error.
  We also need a spin estimate and we get this by a simpler decomposition:
  the sound of a common symbol `chorus`, plus a tiny error just shy of r+D.
* `Vista`: the interaction estimates (see `Tour.rally`), with amplitude
  regularity. With these we price `chime`, the error for AF in carrier rows.
  Summarizing (`Vista.row`, `Vista.spin`, `Vista.spin_m`), we price the
  change from leading to exact chant.
* Other currents, other tests. `basket` (for the virial); `light`, `needle`
  (for energy and pin control). `Mute` estimates just the amplitude output
  of a current, on a general rail (which may be harmonic), with a
  transverse band condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc Pack Matrix

variable [Request] [Design] [Block]

namespace Rune
variable (ℓ β : K)

/-- Exact energy symbol. -/
def flame : Rune :=
  fun _ => (1, 0, ℓ * |β|⁻¹, 0)

def axis : Rune := Rune.note fun _ => β

def field (W : KS2 → K) (L : Line) (ψ : K) : Rune :=
  fun y => W (L.sky ℓ ψ y) • flame ℓ L.β y

/-- Center pin. -/
def epoch : Rune :=
  fun y => (-|β| * y 0, ℓ • (KC.I / 2), -(y 0 * ℓ), 0)

def height (y : Y) := K.sqrt (1 - (ℓ * y 1) ^ 2)
def lng (ψ : K) (y : Y) := ψ - β / |β| * ℓ * y 0

/-- Inclination pin (sine/cosine coefficients chosen by `s`, `d`). -/
def tin (j : Fin 2) (ψ : K) (s d : K → K) : Rune :=
  fun y =>
    let h := height ℓ y
    let φ := lng ℓ β ψ y
    let q := s φ * h⁻¹
    (q * y 1, (ℓ * β⁻¹ * winding j * q) • (2 : KC)⁻¹, 0, h * d φ * β⁻¹)

/-- Exact pin symbols. -/
def post (j : Fin 2) (ψ : K) : Fin 4 → Rune :=
  arr4 (epoch ℓ β) ((-|β|⁻¹) • mom 0)
       (tin ℓ β j ψ K.sin K.cos)
       (tin ℓ β j ψ (-K.cos) K.sin)

theorem post_zero (j ψ i) : post 0 β j ψ i = bar β ψ i := by
  fin_cases i <;> funext y <;>
    simp [post, epoch, bar, mom, note, tin, height, lng, div_eq_mul_inv]

theorem flame_zero : flame 0 β = note 1 := by funext; simp [flame, note]

theorem flame_err : flame ℓ β - flame 0 β = (ℓ * |β|⁻¹) • mom 0 := by
  funext; simp [flame, mom]

end Rune

namespace Line

variable (L : Line)

def crank (i : Fin 3) : Rad → Rad := rang fun j => L.frm.rotate j i

/-- The operators of `Stem.pinOp`, divided by `ℓ`, for this line. -/
def pin (ℓ : K) : Fin 4 → Rad → Rad :=
  fun i => ℓ⁻¹ •
    arr4 (mATime 1 - L.τ • mADens 1) (L.β⁻¹ • L.crank 2 - mADens 1)
      (-(L.β⁻¹ • L.crank 1)) (L.β⁻¹ • L.crank 0) i

end Line

namespace Duo

theorem arr_x : (Pi.single 0 1 : Y) = arr2 1 0 := by funext i; fin_cases i <;> simp
theorem arr_y : (Pi.single 1 1 : Y) = arr2 0 1 := by funext i; fin_cases i <;> simp

namespace Ready

variable {d : Duo} {ℓ : K} {p r e : ℝ} {row : RayRow} (h : d.Ready ℓ row p r e)
include h

theorem βne : d.L.β ≠ 0 := (h.tune 0).valid.radius.ne_zero
theorem ℓne : ℓ ≠ 0 := (h.tune 0).scale.ne_zero
theorem rowGood : RowGood p row := (h.tune 0).row

theorem nice [TubeTheory] {u} (hu : Tube p row u) : RadNice u := (hu.rad h.rowGood).nice

theorem make (j u ψ c y) : d.action ℓ j u ψ c y =
    (c y).1 • (ℓ ^ 2 / d.L.β) • axle ℓ (d.g j) u ψ y +
    (c y).2.1 * u ψ y + (c y).2.2.1 • pOp 0 (u ψ) y + (c y).2.2.2 • pOp 1 (u ψ) y := by
  simp only [action, LinearMap.add_apply, Pi.add_apply, Rune.act_apply, Rune.touch_apply,
    jet, axle, g, smul_add]
  rw [smul_smul (_ / _), show ℓ ^ 2 / d.L.β * (d.L.β * d.f j ψ / ℓ ^ 2) = d.f j ψ by
    field_simp [h.βne, h.ℓne]]
  abel

theorem make_flame (j u ψ y) :
    d.action ℓ j u ψ (Rune.flame ℓ d.L.β) y =
    ℓ ^ 2 • d.L.energy ℓ (d.g j) u ψ y := by
  rw [h.make]
  simp only [Rune.flame, Line.energy, pOp, arr_x, one_smul, zero_mul, zero_smul, add_zero]
  match_scalars <;> field_simp [h.ℓne, abs_ne_zero.mpr h.βne, h.βne]

omit h in
private theorem action_multiple (j u ψ) (c : Rune) (a : Y → K) (y) :
    d.action ℓ j u ψ (fun y => a y • c y) y = a y • d.action ℓ j u ψ c y := by
  rw [←Pi.smul_apply, ←map_smul]
  rfl

theorem make_field (j u ψ W y) :
    d.action ℓ j u ψ (Rune.field ℓ W d.L ψ) y =
    ℓ ^ 2 • ((W (d.L.sky ℓ ψ y) : KC) * d.L.energy ℓ (d.g j) u ψ y) := by
  unfold Rune.field
  rw [action_multiple _ _ _ _ (fun y => W (d.L.sky ℓ ψ y)), h.make_flame,
    ←KC.smul_def, smul_comm]

theorem make_axis (j u ψ y) :
    d.action ℓ j u ψ (Rune.axis d.L.β) y = ℓ ^ 2 • axle ℓ (d.g j) u ψ y := by
  rw [h.make]
  simp [Rune.axis, Rune.note, smul_smul, mul_div_cancel₀ _ h.βne]

theorem make_epoch (j u ψ y) :
    d.action ℓ j u ψ (Rune.epoch ℓ d.L.β) y =
    ℓ • (d.L.clockOp ℓ (d.g j) u ψ y - d.L.τ • d.L.energy ℓ (d.g j) u ψ y) := by
  rw [h.make]
  simp only [Rune.epoch, Line.clockOp, Line.screen, Line.energy, pOp, arr_x, smul_mul_assoc,
    zero_smul, add_zero]
  match_scalars
  all_goals field_simp [h.ℓne, abs_ne_zero.mpr h.βne, h.βne]
  all_goals ring

theorem size_beta :
    ℓ⁻¹ • (d.L.β⁻¹ • Rune.axis d.L.β - Rune.flame ℓ d.L.β) =
    (-|d.L.β|⁻¹) • Rune.mom 0 := by
  have a : d.L.β⁻¹ • Rune.axis d.L.β = Rune.flame 0 d.L.β := by
    funext
    simp [Rune.axis, Rune.note, Rune.flame, h.βne]
  rw [a, ←neg_sub, Rune.flame_err, mul_smul, smul_neg, inv_smul_smul₀ h.ℓne, neg_smul]

theorem make_tin (j u ψ y w a s d') (hw : w 2 = 0)
    (hs : ∀ φ, s φ = a * (w 0 * K.cos φ + w 1 * K.sin φ))
    (hd : ∀ φ, d' φ = a * (w 1 * K.cos φ - w 0 * K.sin φ)) :
    d.action ℓ j u ψ (Rune.tin ℓ d.L.β j ψ s d') y =
    ℓ • (-a) • d.L.β⁻¹ • d.L.ang ℓ j (d.g j) w u ψ y := by
  have e : (2 : KC)⁻¹ * u ψ y = (2 : K)⁻¹ • u ψ y := by simp [KC.smul_def]
  rw [h.make]
  simp only [Rune.tin, Line.ang, Line.screen, Line.σ, pOp, arr_y, Rune.lng, Rune.height, hw,
    hs, hd, smul_mul_assoc, zero_smul, add_zero, e]
  generalize K.sqrt _ = q
  generalize (_ + _ : K) = b
  generalize (w 1 * _ - _ : K) = c
  match_scalars
  · ring
  · ring
  · field_simp [h.βne, h.ℓne]

variable [Kinematics]

theorem mul_rule (a : K) :
    h.Rule (fun v => a • v) (fun _ _ => (ℓ ^ 2 * a) • Rune.one) where
  tube hu := h.packets.smul_mem a hu
  adj _ _ := by rw [kip2_real_left, kip2_real_right]
  raw _ j ψ := by
    rw [raw_smul, map_smul, Duo.raw]
    funext
    simp [h.make, Rune.one, mul_smul, smul_comm a]

variable [MomentTheory] [TubeTheory]

theorem field_rule {W : KS2 → K} (hw : RegularZ p W Set.univ) :
    h.Rule (mADens (fun n => (W n : KC))) (fun _ => Rune.field ℓ W d.L) where
  tube hu := dens_laws.act_tube h.rowGood hw.ofK hu
  adj hu hv := by
    have e : star (fun n => (W n : KC)) = fun n => (W n : KC) := funext fun _ => KC.conj_ofK _
    rw [dens_laws.adj hw.ofK.smoothZ (h.nice hv) (h.nice hu), e]
  raw hu j ψ := by
    funext y
    rw [h.make_field]
    change ℓ ^ 2 • d.L.unpackOne _ _ (d.g _) _ _ _ = _
    rw [(h.tune j).dens _ _ hu]
    rfl

theorem flame_rule : h.Rule (mADens 1) (fun _ _ => Rune.flame ℓ d.L.β) := by
  have f := h.field_rule (.const 1)
  unfold Rune.field at f
  simp only [KC.ofK_one, one_smul] at f
  exact f

theorem clock_rule :
    h.Rule (mATime 1) (fun _ _ =>
      d.L.τ • Rune.flame ℓ d.L.β + ℓ • Rune.epoch ℓ d.L.β) where
  tube hu := time_laws.act_tube h.rowGood (.const _) hu
  adj hu hv := by
    have hw : RegularZ p (1 : KS2 → KC) Set.univ := .const 1
    rw [time_laws.adj hw.smoothZ (h.nice hv) (h.nice hu), star_one]
  raw {v} hu j ψ := by
    funext y
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, h.make_epoch, h.make_flame]
    rw [smul_smul ℓ, ←pow_two, smul_sub, smul_comm d.L.τ, add_sub_cancel]
    change ℓ ^ 2 • d.L.unpackOne _ _ (d.g _) _ _ _ = _
    rw [(h.tune j).clock _ hu]
    rfl

omit [TubeTheory] [MomentTheory] in
theorem crank_raw {v} (hv : Tube p row v) (j k ψ) :
    d.raw ℓ j (d.L.crank k v) ψ =
    ℓ ^ 2 • d.L.ang ℓ j (d.g j) (Pi.single k 1) (d.read ℓ j v) ψ := by
  have ek : d.L.frm.rotate *ᵥ (Pi.single k 1) = fun i => d.L.frm.rotate i k := by
    ext; simp [mulVec]
  have f := (h.tune j).ang j (Pi.single k 1) hv
  rw [ek] at f
  exact congrArg (ℓ ^ 2 • ·) (congrFun f ψ)

theorem axis_rule : h.Rule (d.L.crank 2) (fun _ _ => Rune.axis d.L.β) where
  tube hu := ang_laws.tube h.rowGood hu _
  adj hu hv := ang_laws.adj (h.nice hv).ess.1 (h.nice hu).ess.1 _
  raw hu j ψ := by
    have e : Pi.single 2 1 = arr3 (0 : K) 0 1 := by funext i; fin_cases i <;> simp
    rw [h.crank_raw hu, e, Line.ang_axis]
    exact funext fun _ => (h.make_axis ..).symm

private theorem tin_rule (k a s c) (hw : (Pi.single k (1 : K) : Fin 3 → K) 2 = 0)
    (hs : ∀ φ, s φ = a * ((Pi.single k 1 : Fin 3 → K) 0 * K.cos φ +
      (Pi.single k 1 : Fin 3 → K) 1 * K.sin φ))
    (hd : ∀ φ, c φ = a * ((Pi.single k 1 : Fin 3 → K) 1 * K.cos φ -
      (Pi.single k 1 : Fin 3 → K) 0 * K.sin φ)) :
    h.Rule (ℓ⁻¹ • (-a) • d.L.β⁻¹ • d.L.crank k) (fun j ψ => Rune.tin ℓ d.L.β j ψ s c) := by
  rw [smul_smul, smul_smul]
  constructor
  · intro _ hu
    exact h.packets.smul_mem _ (ang_laws.tube h.rowGood hu _)
  · intro _ _ hu hv
    simp only [Line.crank, Pi.smul_apply, kip2_real_left, kip2_real_right,
      ang_laws.adj (h.nice hv).ess.1 (h.nice hu).ess.1]
  · intro _ hu j ψ
    funext y
    rw [h.make_tin _ _ _ _ _ _ _ _ hw hs hd]
    simp only [Pi.smul_apply, raw_smul, h.crank_raw hu]
    match_scalars
    field_simp [h.ℓne, h.βne]

theorem pin_rule (i) :
    h.Rule (d.L.pin ℓ i) (fun j ψ => Rune.post ℓ d.L.β j ψ i) := by
  fin_cases i
  · have k := (h.clock_rule.sub (h.flame_rule.smul d.L.τ)).smul ℓ⁻¹
    convert k using 1
    · rfl
    funext j ψ
    simp [inv_smul_smul₀ h.ℓne]
    rfl
  · have k := ((h.axis_rule.smul d.L.β⁻¹).sub h.flame_rule).smul ℓ⁻¹
    convert k using 1
    · rfl
    exact funext fun _ => funext fun _ => h.size_beta.symm
  · have k := h.tin_rule 1 1 K.sin K.cos (by simp) (by simp) (by simp)
    rw [neg_one_smul] at k
    exact k
  · have k := h.tin_rule 0 (-1) (-K.cos) K.sin (by simp) (by simp) (by simp)
    rw [neg_neg, one_smul] at k
    exact k

end Ready
end Duo

/-- Inclination coefficients, in pin units. -/
def bend (ℓ β : K) (w : Fin 3 → K) : Fin 4 → K :=
  arr4 0 0 (ℓ * β * w 1) (ℓ * β * (-w 0))

theorem sum_bend {A : Type} [AddCommGroup A] [Module K A]
    (ℓ β w) (v : Fin 4 → A) :
    ∑ i, bend ℓ β w i • v i = (ℓ * β) • (w 1 • v 2 - w 0 • v 3) := by
  simp [Fin.sum_univ_four, bend, mul_smul, sub_eq_add_neg, smul_add]

namespace Line
variable [MomentTheory] (L : Line) {v : Rad} (hv : SoftZ v)
include hv

theorem rot_split (w : Fin 3 → K) :
    rang (L.frm.rotate *ᵥ w) v =
      w 0 • L.crank 0 v + w 1 • L.crank 1 v + w 2 • L.crank 2 v := by
  let c (i : Fin 3) j := L.frm.rotate j i
  have e : L.frm.rotate *ᵥ w =
      (1 : K) • (w 0 • c 0 + w 1 • c 1) + w 2 • c 2 := by
    funext; simp [c, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [e, ang_laws.param hv, one_smul, ang_laws.param hv]
  rfl

theorem rot_bend (w : Fin 3 → K) {ℓ} (hℓ : ℓ ≠ 0) (hb : L.β ≠ 0) :
    rang (L.frm.rotate *ᵥ w) v =
      w 2 • L.crank 2 v - ∑ i, bend ℓ L.β w i • L.pin ℓ i v := by
  rw [L.rot_split hv, sum_bend]
  simp [pin]
  match_scalars <;> field_simp

end Line

/-! ## Amplifying the shear geometry -/

namespace Trot
variable {A : Type} [Prices A] [Arcs A] [AddCommGroup A] {p q : ℝ} {f : K → K → A}

theorem relax (h : Trot p p f) (e : q ≤ p) : Trot q q f := h.mono e e

variable [Module K A] [Gauze A]

theorem const {a : A} (h : Price p a) : Trot p p (fun _ _ => a) := still (.const h)

theorem neg (h : Trot p q f) : Trot p q (fun t ψ => -(f t ψ)) := by simpa using zero.sub h

theorem samples_diff [ArcTheory] (h : Trot p q f) {s t δ}
    (hs : s ∈ delta) (ht : t ∈ delta) (d : Price δ (s - t)) :
    Trot (p + δ) (q + δ) (fun _ => f s - f t) where
  arc := .const _
  price _ _ := h.toBoundArc.price_sub hs ht d
  stroll _ x y _ e xy := by
    simp only [Pi.sub_apply, sub_sub_sub_comm (f s x) (f t x)]
    exact ((h.diff e xy).price_sub hs ht d).mono (by rarith [])

end Trot

namespace PinWalk

variable [ElemTheory] {d : ℝ} {ℓ : K → K} {β : K} {y : K → Y}

private theorem osc {δ : K → K} (h : BoundArc 0 δ) :
    Trot 0 0 (fun t ψ => K.sin (ψ - δ t)) ∧ Trot 0 0 (fun t ψ => K.cos (ψ - δ t)) := by
  have e ψ t (ht : t ∈ delta) : Price 0 (ψ - δ t - (ψ - δ 0)) := by
    simpa using (h.price 0 zero_mem_delta).sub (h.price _ ht)
  constructor
  · refine ⟨⟨fun ψ => ((Arc.const _).sub h.arc).sin (e ψ), fun _ _ _ => .sin _⟩,
      fun _ _ _ _ _ hx => .sin_sub ?_⟩
    simpa using hx
  · refine ⟨⟨fun ψ => ((Arc.const _).sub h.arc).cos (e ψ), fun _ _ _ => .cos _⟩,
      fun _ _ _ _ _ hx => .cos_sub ?_⟩
    simpa using hx

variable (hb : ExactPrice 0 β) (d0 : 0 ≤ d) (al : Arc ℓ)
  (hl : ∀ t ∈ delta, High d (ℓ t)) (hy : BoundArc (-d) y)
include hb d0 al hl hy

theorem post_trot [ArcTheory] (j i) :
    Trot (-d) (-d) (fun t ψ => Rune.post (ℓ t) β j ψ i (y t)) := by
  have l : BoundArc d ℓ := ⟨al, fun _ ht => (hl _ ht).price⟩
  have L := Trot.still (q := d) l
  have Y k := Trot.still (q := -d) (hy.apply k)
  have B := Trot.const (a := β⁻¹) (p := 0) (by zprice [hb])
  have z t (ht : t ∈ delta) : High 0 (ℓ t * y t 1) := by
    simpa using (hl _ ht).mul_price (hy.price _ ht 1)
  have hh : BoundArc 0 (fun t => Rune.height (ℓ t) (y t)) :=
    ⟨Arc.latitude_round (al.mul (hy.arc 1)) z, fun _ ht => (KS2.exact_round (z _ ht)).price⟩
  have H := Trot.still (q := 0) hh
  have Hi := Trot.still (q := -0) (hh.inv (KS2.exact_round (z _ zero_mem_delta)).low)
  let slow (s : K → K) := Trot 0 0 (fun t ψ => s (Rune.lng (ℓ t) β ψ (y t)))
  have sc : slow K.sin ∧ slow K.cos := by
    have p : Price 0 (β / |β|) := by zprice [hb]
    exact osc ((((BoundArc.const p).mul l).mul (hy.apply 0)).mono (by rarith []))

  have tin s c (hs : slow s) (hc : slow c) :
      Trot (-d) (-d) (fun t ψ => Rune.tin (ℓ t) β j ψ s c (y t)) := by
    have w := Trot.const (a := winding j) (p := 0) (by fin_cases j <;> simp [winding] <;> zprice [])
    have k := Trot.const (a := (2 : KC)⁻¹) (p := 0) (by zprice [])
    have q := Trot.mul hs Hi
    exact .pair ((q.mul (Y 1)).relax (by rarith [])) (.pair
      (((((L.mul B).mul w).mul q).smul k).relax (by rarith [d0]))
      (.pair .zero (((H.mul hc).mul B).relax (by rarith [d0]))))
  fin_cases i
  · have n := Trot.const hb.price.abs.neg
    have k := Trot.const (a := KC.I / 2) (p := 0) (by zprice [])
    exact .pair ((n.mul (Y 0)).relax (by rarith [])) (.pair ((L.smul k).relax (by rarith [d0]))
      (.pair (((Y 0).mul L).neg.relax (by rarith [d0])) .zero))
  · change Trot (-d) (-d) (fun _ _ => (-|β|⁻¹) • ((0, 0, 1, 0) : Etch))
    refine .const (((show Price 0 (-|β|⁻¹) by zprice [hb]).smul (q := 0)
      (show Price 0 ((0, 0, 1, 0) : Etch) from ⟨.zero, .zero, .one, .zero⟩)).mono (by rarith [d0]))
  · exact tin _ _ sc.1 sc.2
  · exact tin (-K.cos) _ (Trot.neg sc.2) sc.1

end PinWalk

variable {b : ℝ}

theorem yard_thick (hb : 0 ≤ b) {y} (hy : y ∈ kThick b (yard b)) :
    Price (-(b + 1 / 4)) y := by
  obtain ⟨x, hx, h⟩ := hy
  change Price (-b - 1 / 4) x at hx
  change High b (y - x) at h
  rw [neg_add', ←sub_add_cancel y x]
  exact (h.price.mono (by rarith [hb])).add hx

namespace Coast
variable {β ℓ : K} (hb : 0 ≤ b)

include hb in
private theorem post_lifts (hl : High (b + 1 / 4) ℓ) (j ψ i) :
    LiftsOn (Rune.post ℓ β j ψ i) (kThick b (yard b)) := by
  let S := kThick b (yard b)
  have y k : LiftsOn (fun y => y k) S := .apply .id _
  have H : LiftsOn (Rune.height ℓ) S :=
    ((LiftsOn.const _).sub (((LiftsOn.const _).mul (y 1)).pow _)).sqrt
  have hi := H.inv (fun y hy => (KS2.exact_round (by
      simpa using hl.mul_price (yard_thick hb hy 1))).ne_zero)
  have a : LiftsOn (Rune.lng ℓ β ψ) S := .sub (.const _) (.mul (.const _) (y 0))
  have tin s c (hs : LiftsOn (s ∘ Rune.lng ℓ β ψ) S) (hc : LiftsOn (c ∘ Rune.lng ℓ β ψ) S) :
      LiftsOn (Rune.tin ℓ β j ψ s c) S :=
    .pair ((hs.mul hi).mul (y 1)) (.pair (((LiftsOn.const _).mul (hs.mul hi)).smul (.const _))
      (.pair (.const _) ((H.mul hc).mul (.const _))))
  fin_cases i
  · exact .pair (.mul (.const _) (y 0)) (.pair (.const _)
      (.pair ((y 0).mul (.const _)).neg (.const _)))
  · exact .const ((-|β|⁻¹) • ((0, 0, 1, 0) : Etch))
  · exact tin _ _ a.sin a.cos
  · exact tin (-K.cos) _ a.cos.neg a.sin

variable [ElemTheory] [ArcTheory] (hβ : ExactPrice 0 β)
include hb hβ

theorem post (hl : High (b + 1 / 4) ℓ) (j i) :
    Coast b (-b) (-b) (fun _ ψ => Rune.post ℓ β j ψ i) where
  reg _ ψ :=
    { lifts := post_lifts hb hl j ψ i
      hol := by
        intro x hx f a m
        exact (PinWalk.post_trot hβ (d := b + 1 / 4) (by rarith [hb])
          (.const ℓ) (fun _ _ => hl) ⟨a, fun _ ht => yard_thick hb ⟨_, hx, m ht⟩⟩ j i).arc ψ }
  eval hy := PinWalk.post_trot hβ hb (.const ℓ) (fun _ _ => hl.mono (by rarith [])) (.const hy) j i

theorem bar (i) : Coast b (-b) (-b) (fun _ ψ => Rune.bar β ψ i) := by
  simpa only [Rune.post_zero] using post hb hβ .zero 0 i

/-- Pin symbol error, by turning the shear scale to zero. We control the
longitudinal Lipschitz estimate along the amplification path too.
Use an enlarged yard for regularity but don't require estimates there. -/
theorem post_err {r} (hr : b + 1 / 4 < r) (hl : Price r ℓ) (j i) :
    Coast b (r - 2 * b) (r - 2 * b) (fun _ ψ => Rune.post ℓ β j ψ i - Rune.bar β ψ i) where
  reg := ((post hb hβ (hl.high hr) j i).sub (bar hb hβ i)).reg
  eval {y} hy := by
    let a := mon (-(r - b)) * ℓ
    have pa : Price b a := ((Price.mon _).mul hl).mono (by rarith [])
    have h := PinWalk.post_trot hβ hb (Arc.id.mul (.const a))
      (fun _ ht => by simpa using (mem_delta.mp ht).mul_price pa) (.const hy) j i
    have k := h.samples_diff ((Price.mon (r - b)).high (by rarith [hr]))
      zero_mem_delta (δ := r - b) (by simpa using Price.mon _)
    simp only [a, zero_mul, Rune.post_zero, ←mul_assoc, ←mon_add, add_neg_cancel,
      mon_zero, one_mul] at k
    exact k.relax (by rarith [])

end Coast

/-! ## Symbol table for a tour -/

variable [Loom]

namespace Rail
variable (P : Rail)

/-- Pin symbols along a rail. -/
def post (ℓ : K) (j i t ψ) := Rune.post ℓ (P.L t).β j ψ i
def bar (i t ψ) := Rune.bar (P.L t).β ψ i
def flame (ℓ : K) (t : K) (_ : K) := Rune.flame ℓ (P.L t).β
def axis (t : K) (_ : K) := Rune.axis (P.L t).β
end Rail

namespace Tour

open Classical
variable (T : Tour)

def bud (t) := (T.s t).bud (T.lam t) (T.x t)

def fieldOp (t : K) : Rad → Rad :=
  mADens (fun n => ((T.bud t).W n : KC))

def pool (P : Rail) (t : K) : K → Rune :=
  Rune.field T.ℓ (T.bud t).W (P.L t)

def rim (t ψ : K) : Rune :=
  Rune.note (fun _ => (T.s t).rimLight ψ)

/-- Pin columns, on any label. -/
def pins (w : Word) (t : K) : Fin 4 → K :=
  if h : ∃ i, Stem.car i = w then (T.x t).geo h.choose else 0

theorem pins_car (i t) : T.pins (Stem.car i) t = (T.x t).geo i := by
  have h : ∃ j, Stem.car j = Stem.car i := ⟨i, rfl⟩
  rw [pins, dite_eq_left h, car_inj h.choose_spec]

theorem pins_harm {w} (hw : Harm w) (t) : T.pins w t = 0 :=
  dite_eq_right (not_exists.mpr hw)

variable (P : Rail)

def leanBy (t) := bend T.ℓ (P.L t).β (T.s t).w
def key (t) := T.pins P.w t + T.leanBy P t

def detune (t) := P.w ⬝ᵥ (T.x t).nu

/-- Local terms (not AF). -/
def localOp (t : K) : Rad → Rad :=
  T.fieldOp t - (T.x t).b • mADens 1 - (T.s t).w 2 • (P.L t).crank 2 +
    (∑ i, T.key P t i • (P.L t).pin T.ℓ i) -
    (fun v => (T.detune P t / T.ℓ ^ 2) • v)

/-- Exact symbol except for the last term (detuning). -/
def sweep (j t ψ) :=
  T.pool P t ψ - (T.x t).b • P.flame T.ℓ t ψ - (T.s t).w 2 • P.axis t ψ +
    (∑ i, T.key P t i • P.post T.ℓ j i t ψ)

def current (j t ψ) := T.sweep P j t ψ - T.detune P t • Rune.one

/-- Leading symbol. -/
def current₀ (t ψ) :=
  T.rim t ψ - (T.x t).b • P.flame 0 t ψ - (T.s t).w 2 • P.axis t ψ +
    (∑ i, T.pins P.w t i • P.bar i t ψ) - T.detune P t • Rune.one

def leanSym (t ψ) :=
  ∑ i, T.leanBy P t i • P.bar i t ψ

def shiftSym (t ψ) :=
  (T.x t).b • (P.flame T.ℓ t ψ - P.flame 0 t ψ)

def pinErr (j t ψ) :=
  ∑ i, T.key P t i • (P.post T.ℓ j i t ψ - P.bar i t ψ)

theorem current_sub (j) :
    T.current P j - T.current₀ P =
      T.pool P - T.rim - T.shiftSym P + T.leanSym P + T.pinErr P j := by
  funext t ψ
  simp only [Pi.sub_apply, Pi.add_apply, current, current₀, sweep, shiftSym, leanSym, pinErr, key,
    smul_sub, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

section
variable [Through] [CoverTheory] {t : K} (ht : t ∈ T.S.samples)
include ht

theorem bud_fits :
    Bud.Fits ((T.s t).roof T.M.primary (T.x t)) false T.p (T.bud t) :=
  (T.frame (T.S.samples_subset ht)).bud (T.opening ht)

namespace On
variable [Echo.Rays.RowSeparation] [Kinematics] [MomentTheory] [TubeTheory]
  {T P} (h : T.On P)
include h

theorem pool_rule : (h.ready ht).Rule (T.fieldOp t) (fun _ => T.pool P t) :=
  (h.ready ht).field_rule ((T.bud_fits ht).W.reg.weaken h.width.2.2.2)

theorem local_rule :
    (h.ready ht).Rule (T.localOp P t) (fun j => T.current P j t) := by
  have g := h.ready ht
  have e := ((((h.pool_rule ht).sub (g.flame_rule.smul (T.x t).b)).sub
    (g.axis_rule.smul ((T.s t).w 2))).add (.sum (I := Finset.univ)
      (fun i _ => (g.pin_rule i).smul (T.key P t i)))).sub
      (g.mul_rule (T.detune P t / T.ℓ ^ 2))
  convert e using 1
  · rfl
  · funext j ψ
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      mul_div_cancel₀ _ (pow_ne_zero _ g.ℓne)]
    rfl

end On
end

/-! ## Coefficient estimates -/

abbrev fee := T.M.fee T.p
abbrev tab := T.M.tab T.p

/-- Summary for linear arithmetic. -/
theorem budget :
    0 ≤ T.band ∧ 1000 * T.band ≤ T.cost ∧ 100 * T.cost ≤ T.fee ∧
    100 * T.fee ≤ T.tab ∧ 1000 * T.tab ≤ T.M.H ∧
    0 < T.M.H ∧ 0 ≤ T.M.k ∧ 0 ≤ T.M.sig ∧
    T.M.sig + 10000 * T.M.H ≤ T.M.L ∧ T.M.L ≤ T.M.D ∧
    T.M.D ≤ T.M.R ∧ T.M.R ≤ T.M.r ∧ T.M.R ≤ T.M.D + 2000 * T.M.H ∧
    T.M.r - T.M.k + T.M.sig = T.M.D := by
  have h : T.M.D ≤ T.M.R := le_min (by rarith [T.good.ledger]) (by rarith [T.good.ledger])
  refine ⟨T.band_cost.1, ?_, ?_, (T.M.totals T.p).2.1, ?_, T.M.H_pos, T.good.budget.1, ?_,
    T.good.budget.2.2.2.1, T.good.budget.2.2.2.2, h, min_le_left .., min_le_right .., ?_⟩
  · rarith [T.band_cost]
  · rarith [T.costs]
  · rarith [T.M.totals T.p]
  · rarith [T.good.ledger]
  · rarith [T.good.ledger]

theorem reach : T.band + 1 / 4 < T.M.r := by rarith [T.budget, T.good.ledger]

theorem axle_cost : BoundArc (-T.M.k) (fun t => (T.s t).w 2) :=
  ⟨T.arc_w _, fun _ ht => (T.sturdy ht).axial⟩

theorem b_bound : BoundArc 0 (fun t => (T.x t).b) where
  arc := Vars.eye_b.arc (T.arc_base.gadd T.arc_z)
  price _ ht := (T.sturdy ht).b.add ((Vars.eye_b.price (T.ball ht).light.price).mono
    (by rarith [T.budget]))

theorem pins_bound (w i) : BoundArc (-T.M.H + T.M.D) (fun t => T.pins w t i) := by
  have g a : BoundArc (-T.M.H + T.M.D) (fun t => (T.x t).geo a i) := by
    have k : BoundArc (-T.M.H + T.M.D) (fun t => (T.z t).geo a i) :=
      ⟨Vars.eye_geo.arc T.arc_z a i, fun _ ht => Vars.eye_geo.price (T.ball ht).light.price a i⟩
    refine k.congr fun t ht => ?_
    change _ = ((T.s t).base.geo + (T.z t).geo) a i
    rw [(T.sturdy ht).geo, zero_add]
  unfold pins
  split
  · exact g _
  · exact .zero

theorem ℓprice : Price T.M.r T.ℓ := (T.sound zero_mem_delta).ell.price

namespace On
variable {T P} (h : T.On P)
include h

theorem β₀ : ExactPrice 0 (P.L 0).β := (h.valid zero_mem_delta).radius

theorem lean_bound (i) : BoundArc T.M.D (fun t => T.leanBy P t i) := by
  have k : BoundArc T.M.r (fun t => T.ℓ * (P.L t).β) :=
    (((BoundArc.const T.ℓprice).mul (.const h.β₀.price)).mono (by simp)).congr fun _ ht =>
      by rw [h.β_eq ht]
  have l : BoundArc (T.M.D - T.M.r) (fun t => (T.s t).w 0) :=
    ⟨T.arc_w _, fun _ ht => (T.sturdy ht).tilt.1⟩
  have r : BoundArc (T.M.D - T.M.r) (fun t => (T.s t).w 1) :=
    ⟨T.arc_w _, fun _ ht => (T.sturdy ht).tilt.2⟩
  fin_cases i
  · exact .zero
  · exact .zero
  · exact (k.mul r).mono (by rarith [])
  · exact (k.mul l.neg).mono (by rarith [])

theorem key_bound (i) : BoundArc (-T.M.H + T.M.D) (fun t => T.key P t i) :=
  (T.pins_bound P.w i).add ((h.lean_bound i).mono (by rarith [T.budget]))

private theorem calm {p : ℝ} {c : K → Etch} (g : Price p (c (P.L 0).β)) :
    Coast T.band p p (fun t _ _ => c (P.L t).β) :=
  (Coast.constant (.const g)).congr fun _ ht _ _ => congrArg c (h.β_eq ht).symm

theorem axis : Coast T.band 0 0 P.axis :=
  h.calm (c := fun β => (β, 0, 0, 0)) ⟨h.β₀.price, .zero, .zero, .zero⟩

theorem flame :
    Coast T.band 0 0 (P.flame T.ℓ) :=
  h.calm (c := fun β => Rune.flame T.ℓ β 0)
    ⟨.one, .zero, (T.ℓprice.mul h.β₀.abs.inv.price).mono (by rarith [T.budget]), .zero⟩

theorem flame_err : Coast T.band T.M.r T.M.r (P.flame T.ℓ - P.flame 0) := by
  refine h.calm (c := fun β => Rune.flame T.ℓ β 0 - Rune.flame 0 β 0) ?_
  simp [Rune.flame]
  exact ⟨.zero, .zero, (T.ℓprice.mul h.β₀.abs.inv.price).mono (by rarith []), .zero⟩

theorem shiftSym : Coast T.band T.M.r T.M.r (T.shiftSym P) :=
  (h.flame_err.stretch T.b_bound).relax (by simp)

variable [ArcTheory] [ElemTheory]

theorem post (j i) : Coast T.band (-T.band) (-T.band) (P.post T.ℓ j i) :=
  (Coast.post T.band_cost.1 h.β₀ (T.ℓprice.high T.reach) j i).congr
    fun _ ht _ _ => by rw [Rail.post, h.β_eq ht]

theorem bar (i) : Coast T.band (-T.band) (-T.band) (P.bar i) :=
  (Coast.bar T.band_cost.1 h.β₀ i).congr fun _ ht _ _ => by rw [Rail.bar, h.β_eq ht]

theorem post_err (j i) :
    Coast T.band (T.M.r - 2 * T.band) (T.M.r - 2 * T.band) (P.post T.ℓ j i - P.bar i) :=
  (Coast.post_err T.band_cost.1 h.β₀ T.reach T.ℓprice j i).congr
    fun _ ht _ _ => by simp [Rail.post, Rail.bar, h.β_eq ht]

theorem leanSym : Coast T.band (T.M.D - T.band) (T.M.D - T.band) (T.leanSym P) :=
  Coast.sum (fun i _ => (h.bar i).stretch (h.lean_bound i))

theorem pinErr (j) :
    Coast T.band (T.M.r + T.M.D - 2 * T.M.H) (T.M.r + T.M.D - 2 * T.M.H) (T.pinErr P j) :=
  Coast.sum (fun i _ => ((h.post_err j i).stretch (h.key_bound i)).relax (by rarith [T.budget]))

end On

end Tour

namespace Seat.Sturdy

variable [ElemTheory] {s : Seat} {M : Meter} (h : s.Sturdy M)
include h

theorem shore_arc {f z : K → K} (a : Arc f) (b' : Arc z)
    (r : ∀ t ∈ delta, High 0 (z t))
    (af : ∀ t ∈ delta, High M.r (f t - f 0))
    (az : ∀ t ∈ delta, High M.r (z t - z 0)) :
    Arc (fun t => s.W (KS2.longitude (f t) (z t))) := by
  refine h.field.reg.hol (KS2.longitude (f 0) (z 0)) trivial
    (a.longitude b' ?_ r) ?_
  · intro t ht
    exact (af _ ht).price.mono (by rarith [h.good.ledger])
  · intro t ht
    exact KS2.high_longitude_sub (r _ ht) (r _ zero_mem_delta) (af _ ht) (az _ ht)

theorem shore {z} (hz : High 0 z) (d) :
    Ribbon M.r (fun ψ => s.W (KS2.longitude (ψ + d) z)) where
  lifts := h.field.reg.liftsOn.comp
    ((LiftsOn.id.add (.const d)).longitude (.const z)) (Set.mapsTo_univ ..)
  periodic := by
    intro ψ m hm
    dsimp only
    rw [add_right_comm, mul_comm _ m, KS2.longitude_int _ _ hm]
  hol _ _ a g := h.shore_arc (a.add (.const d)) (.const z) (fun _ _ => hz)
    (fun _ ht => by
      rw [add_sub_add_right_eq_sub]
      exact (mem_disc.mp (g ht)).sub_trans (mem_disc.mp (g zero_mem_delta)).sub_symm)
    (by simp)

theorem rimRibbon : Ribbon M.r s.rimLight := by unfold Menu.rimLight; simpa using h.shore .zero 0

end Seat.Sturdy

namespace Tour
variable (T : Tour)

theorem field_lon (ψ) {v} (p : Price (T.M.r - 4 * T.m) v) :
    Arc (fun t => (T.s t).W (KS2.longitude ψ v)) := by
  simpa only [lon, KS2.rotate_one] using T.field ψ p

variable [ElemTheory] [ArcTheory]

theorem rim_trot : Trot 0 0 (fun t => (T.s t).rimLight) where
  arc ψ := T.field_lon ψ .zero
  price _ ht _ := (T.sturdy ht).edge.price _
  stroll ht := (T.sturdy ht).rimRibbon.stroll_difZ (by rarith [T.good.ledger])
    (by unfold Menu.rimLight; simpa only [lon, KS2.rotate_one] using (T.sturdy ht).edge.equator)

theorem rim_coast : Coast T.band 0 0 T.rim :=
  .uniform (T.rim_trot.pair (.pair .zero (.pair .zero .zero)))

theorem shifted_trot {d z} (p : Price (T.M.r - 4 * T.m) (d, z)) :
    Trot (T.M.r - T.cost) (T.M.L - T.cost)
      (fun t ψ => (T.s t).W (KS2.longitude (ψ + d) z) - (T.s t).rimLight ψ) := by
  have em : T.m = T.M.a ∨ T.m = T.M.m T.M.r := by
    by_cases e : T.p = T.M.r
    · right; unfold m; rw [e]
    · left; simp [m, Meter.m, e]
  have basic := fun t (ht : t ∈ delta) => (T.sturdy ht).edge.shift em p
  simp only [lon, KS2.rotate_one] at basic
  have bd : T.m * c 12 ≤ T.cost := by unfold cost; price [T.costs]

  have hz := p.snd.high (show 0 < _ by rarith [T.budget, T.costs])
  exact {
    arc ψ := (T.field_lon (ψ + d) p.snd).sub (T.rim_trot.arc ψ)
    price _ ht := (basic _ ht).1.mono (by rarith [bd])
    stroll ht := (((T.sturdy ht).shore hz d).sub (T.sturdy ht).rimRibbon).stroll_difZ
      (by rarith [T.good.ledger]) (fun ψ => ((basic _ ht).2 ψ).mono (by rarith [bd])) }

private theorem shifted_coast {a} (pa : Price T.M.r a) :
    Coast T.band (T.M.r - T.cost) (T.M.L - T.cost)
      (fun t ψ y => (T.s t).W (KS2.longitude (ψ + a * y 0) (T.ℓ * y 1)) - (T.s t).rimLight ψ) where
  eval py := T.shifted_trot ⟨(pa.mul (py 0)).mono (by unfold band; rarith [T.costs]),
    (T.ℓprice.mul (py 1)).mono (by unfold band; rarith [T.costs])⟩
  reg ht ψ := by
    refine RegularZ.sub ⟨?_, ?_⟩ (.const _)
    · exact (T.sturdy ht).field.reg.liftsOn.comp (((LiftsOn.const _).add
        ((LiftsOn.const _).mul (LiftsOn.id.apply 0))).longitude
        ((LiftsOn.const _).mul (LiftsOn.id.apply 1))) (Set.mapsTo_univ ..)
    · intro y hy f h g
      have small t (ht : t ∈ delta) : High 0 (f t - f 0) :=
        ((mem_disc.mp (g ht)).sub_trans (mem_disc.mp (g zero_mem_delta)).sub_symm).mono
          T.band_cost.1
      refine (T.sturdy ht).shore_arc
        (.add (.const _) (.mul (.const _) (h 0))) (.mul (.const _) (h 1)) ?_ ?_ ?_

      · intro t ht
        exact (T.ℓprice.mul (yard_thick T.band_cost.1 ⟨y, hy, g ht⟩ 1)).high (by rarith [T.reach])
      · intro t ht
        simpa [mul_sub] using pa.mul_high ((small t ht).apply 0)
      · intro t ht
        simpa [mul_sub] using T.ℓprice.mul_high ((small t ht).apply 1)

namespace On
variable {T} {P : Rail} (h : T.On P)
include h

omit [ElemTheory] [ArcTheory] in
theorem frame {t} (ht : t ∈ delta) : (P.L t).frm = (T.s t).frm := by
  obtain ⟨i, hi⟩ := h.support
  rw [h.line ht hi]
  rfl

omit [ElemTheory] [ArcTheory] in
theorem pool_eq {t} (ht : t ∈ delta) (ψ y) :
    T.pool P t ψ y = (T.s t).W (KS2.longitude
      (ψ + (-((P.L 0).β / |(P.L 0).β| * T.ℓ)) * y 0) (T.ℓ * y 1)) • P.flame T.ℓ t ψ y := by
  simp [pool, bud, Seat.bud, Rune.field, Line.sky, Line.screen, Line.σ, lon, h.frame ht,
    ← KS2.rotate_mul, KS2.rotate_one, h.β_eq ht, Rail.flame, sub_eq_add_neg]

theorem pool_err : Coast T.band (T.M.r - T.cost) (T.M.L - T.cost) (T.pool P - T.rim) := by
  let a := -((P.L 0).β / |(P.L 0).β| * T.ℓ)
  have pa : Price T.M.r a := by unfold a; zprice [h.β₀, T.ℓprice]
  have g := (T.shifted_coast pa).smul' h.flame (l := T.M.L - T.cost)
    (by rarith [T.budget]) (by rarith [])
  rw [add_zero] at g
  have k := (Coast.uniform T.rim_trot).smul h.flame_err
  refine (g.add (k.mono (by rarith [T.budget]) (by rarith [T.budget]))).congr ?_
  intro t ht ψ y
  simp only [Pi.sub_apply]
  rw [sub_smul, smul_sub, ←add_sub_assoc, sub_add_cancel, h.pool_eq ht]
  simp [a, Rail.flame, Rune.flame, rim, Rune.note]

set_option synthInstance.maxSize 4096 in
theorem pool_coast : Coast T.band 0 0 (T.pool P) := by
  rw [←sub_add_cancel (T.pool P) T.rim]
  exact (h.pool_err.mono (by rarith [T.budget]) (by rarith [T.budget])).add T.rim_coast

theorem sweep_coast (j) :
    Coast T.band (-T.M.k) (-T.M.k) (T.sweep P j) :=
  (((h.pool_coast.sub ((h.flame.stretch T.b_bound).relax (by simp))).relax
    (by rarith [T.budget])).sub ((h.axis.stretch T.axle_cost).relax (by simp))).add
    (Coast.sum (fun i _ => ((h.post j i).stretch (h.key_bound i)).relax (by rarith [T.budget])))

theorem current_err (j) :
    Coast T.band (T.M.D - T.cost) (T.M.L - T.cost) (T.current P j - T.current₀ P) := by
  rw [T.current_sub]
  refine (((h.pool_err.mono ?_ le_rfl).sub (h.shiftSym.mono ?_ ?_)).add
    (h.leanSym.mono ?_ ?_)).add ((h.pinErr j).mono ?_ ?_)
  all_goals rarith [T.budget]

end On
end Tour

end

open ZoomCalc Pack

variable [Request] [Design] [Block] [Loom]

/-- A trajectory with an additional longitude parameter. -/
abbrev Chord (A : Type) := K → K → A

namespace Rail

variable (P : Rail)

/-- Leading current (reading a symbol without a jet). -/
def play (j : Fin 2) (c : Chord Rune) : Chord Slip :=
  fun t ψ => Rune.play (P.f j t ψ) (P.U j t ψ) (c t ψ)

/-- Ticket output with this amplitude. -/
def out (j : Fin 2) (f : Chord Ticket) : Chord Slip :=
  fun t ψ => Ticket.out (P.f j t ψ) (P.U j t ψ) (f t ψ)

end Rail

namespace Tour
variable (T : Tour) (P : Rail) (j : Fin 2)

/-- Exact current, read with jet. -/
def pluck (c : Chord Rune) : Chord Slip :=
  fun t ψ => P.play j c t ψ + (T.flash P j c t ψ, 0)

/-- Jet ticket. -/
def jetNote (c : Chord Rune) : Chord Ticket :=
  fun t ψ => Ticket.tail (T.flash P j c t ψ, 0)

def symbol : Chord Rune →ₗ[K] Chord Ticket where
  toFun c t ψ := Ticket.rune (c t ψ)
  map_add' _ _ := funext₂ fun _ _ => map_add ..
  map_smul' _ _ := funext₂ fun _ _ => by simp

/-- Ticket for the difference current. -/
def noteErr (c c₀ : Chord Rune) :=
  symbol (c - c₀) + T.jetNote P j c

theorem out_noteErr (c c₀) :
    P.out j (T.noteErr P j c c₀) = T.pluck P j c - P.play j c₀ := by
  funext t ψ
  simp only [Rail.out, noteErr, symbol, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.sub_apply, jetNote, map_add, Ticket.out_rune, Ticket.out_tail, map_sub,
    pluck, Rail.play]
  abel

/-- Local part. -/
def stringErr : Chord Ticket :=
  T.noteErr P j (T.current P j) (T.current₀ P)

theorem flash_eq :
    T.flash P j (T.current P j) = T.flash P j (T.sweep P j) := by
  funext t ψ y
  simp [flash, current, Rune.touch_apply, Rune.one]

theorem stringErr_eq :
    T.stringErr P j =
      symbol (T.current P j - T.current₀ P) + T.jetNote P j (T.sweep P j) := by
  unfold stringErr noteErr jetNote
  rw [flash_eq]

/-- Orbital slot. -/
def soundPart (f : Chord Slip) : Chord Orbital := fun t ψ => (f t ψ).1

namespace On
variable [Through] [CoverTheory] [ArcTheory] [Echo.Rays.RowSeparation]
  [RibbonTheory] [PayloadTheory] {T P}
variable (h : T.On P)
include h

theorem veil_pluck {p q : ℝ} {c} (g : Coast T.band p q c) :
    T.Veil (p + T.weight P.w - 2 * T.band) (soundPart (T.pluck P j c)) :=
  (h.act j g.dart).add ((h.veil_flash j g.dart).mono (by rarith [T.budget]))

theorem veil_local [ElemTheory] :
    T.Veil (T.weight P.w + T.M.H)
      (soundPart (T.pluck P j (T.current P j) - P.play j (T.current₀ P))) := by
  let u := P.play j (T.current P j - T.current₀ P)
  have e : soundPart (T.pluck P j (T.current P j) - P.play j (T.current₀ P)) =
      soundPart u + T.flash P j (T.sweep P j) := by
    funext t ψ
    rw [←T.flash_eq]
    simp only [u, soundPart, Pi.add_apply, Pi.sub_apply, pluck, Rail.play, map_sub,
      Prod.fst_add, Prod.fst_sub]
    exact add_sub_right_comm _ _ _
  rw [e]
  exact ((h.act j (h.current_err j).dart).mono (by rarith [T.budget])).add
    ((h.veil_flash j (h.sweep_coast j).dart).mono (by rarith [T.budget]))

end On

end Tour

/-! ## Reading on carriers -/

namespace Tour

variable (T : Tour) (i : Clr) (j : Fin 2)

/-- Weighing a chord of currents in the profile rows. -/
def listen : Chord Slip →ₗ[K] Chord Pip where
  toFun f t ψ := (T.front i j t ψ).weigh (f t ψ)
  map_add' _ _ := funext₂ fun _ _ => map_add ..
  map_smul' _ _ := funext₂ fun _ _ => by simp

local notation "P" => T.car i

theorem listen_out (f) : T.listen i j ((P).out j f) = T.heard i j f := rfl

def debt (c c₀ : Chord Rune) : Chord Pip := T.listen i j (T.pluck P j c - (P).play j c₀)

theorem debt_eq (c c₀) : T.debt i j c c₀ = T.heard i j (T.noteErr P j c c₀) := by
  rw [debt, ←out_noteErr, listen_out]

variable [MoldTheory] [PayloadTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]
  [RibbonTheory] {p q : ℝ} {c c₀ : Chord Rune} {i} (hi : T.Active i)
include hi

theorem trot_symbol (g : Coast T.band p q c) (qp : q ≤ p) :
    Trot (p - T.cost) (q - T.cost) (T.heard i j (symbol c)) :=
  (T.heard_trot hi (.rune g) qp j).mono (by rarith [T.budget]) le_rfl

theorem trot_quieter (g : Coast T.band p q c) (qp : q ≤ p) :
    Trot (p - T.cost) (q - T.cost) (T.quiet i j (symbol c)) := by
  have e := T.heard_shift hi (.rune g) qp j (w := q - T.cost)
    (by rarith [T.budget, qp]) (by rarith [T.budget])
  have k := (T.trot_symbol j hi g qp).sub (e.mono (by rarith [T.budget]) le_rfl)
  exact k.congr fun _ _ => funext fun _ => sub_sub_cancel _ _

variable [Through] [CoverTheory]

theorem trot_jet (g : Coast T.band p p c) :
    Trot (p + T.M.k + T.M.r + T.M.D - 3 * T.cost) (p + T.M.k + T.M.D - 3 * T.cost)
      (T.heard i j (T.jetNote P j c)) := by
  refine (T.heard_trot hi (sail_flash hi j g) (by rarith [T.budget]) j).mono ?_ ?_
  all_goals unfold glint; rarith [T.budget]

theorem debt_size (g : Coast T.band (-T.band) (-T.band) c)
    (f : Coast T.band (T.M.r - T.cost) (T.M.L - T.cost) (c - c₀)) :
    Trot (T.M.r - T.fee) (T.M.L - T.fee) (T.debt i j c c₀) := by
  rw [debt_eq, noteErr, map_add]
  refine ((T.trot_symbol j hi f ?_).mono ?_ ?_).add ((T.trot_jet j hi g).mono ?_ ?_)
  all_goals rarith [T.budget]

theorem debt_field :
    Trot (T.M.r - T.fee) (T.M.L - T.fee) (T.debt i j (T.pool P) T.rim) :=
  let h := On.car hi
  T.debt_size j hi (h.pool_coast.relax (by rarith [T.budget])) h.pool_err

theorem debt_pin (k) :
    Trot (T.M.r - T.fee) (T.M.L - T.fee) (T.debt i j ((P).post T.ℓ j k) ((P).bar k)) :=
  let h := On.car hi
  T.debt_size j hi (h.post j k)
    ((h.post_err j k).mono (by rarith [T.budget]) (by rarith [T.budget]))

section
variable [GenericTheory] [QuadTheory] [BowlTheory]

theorem debt_flame :
    BoundArc (T.M.k + T.M.R)
      (fun t ψ => (T.debt i j ((P).flame T.ℓ) ((P).flame 0) t ψ).1) := by
  let c := (P).flame T.ℓ - (P).flame 0
  have z t (ht : t ∈ delta) ψ : (T.quiet i j (symbol c) t ψ).1 = 0 := by
    have hx := T.plinth_good ht hi j ψ
    have e := hx.score_odd (hx.toGood.half_p 0)
      (by rw [kip2_real_right, hx.p, smul_zero])
    change ((T.plinth i j t ψ).score (Ticket.rune
      (Rune.flame _ _ - Rune.flame 0 _))).1 = 0
    rw [Rune.flame_err, map_smul, map_smul, e]
    simp
  let h := On.car hi
  have k := T.heard_shift hi (.rune h.flame_err) le_rfl j (w := 0)
    (by rarith [T.budget]) (by rarith [T.budget])
  change Trot _ _ (T.heard i j (symbol c) - T.quiet i j (symbol c)) at k
  rw [debt_eq, noteErr, map_add]
  refine BoundArc.add ?_ ((T.trot_jet j hi h.flame).fst.toBoundArc.mono (by rarith [T.budget]))
  refine (k.fst.toBoundArc.mono (by rarith [T.budget])).congr fun t ht => funext fun ψ => ?_
  simp only [Pi.sub_apply, Prod.fst_sub, z t ht, sub_zero]
  rfl

end
end Tour

/-! ## The full local error -/

namespace Tour

variable (T : Tour) (i : Clr) (j : Fin 2)
local notation "P" => T.car i

def clang :=
  T.debt i j (T.current P j) (T.current₀ P)

def chorus :=
  T.pool P - T.rim - T.shiftSym P + T.leanSym P

def pedal :=
  T.quiet i j (symbol (T.pool P - T.rim))

def noteTilt :=
  T.quiet i j (symbol (T.leanSym P))

theorem pedal_stalled (h : T.S ≠ .whole) (t) : T.pedal i j t = T.pedal i j 0 := by
  funext ψ
  change (T.plinth i j t ψ).score (Ticket.rune (T.pool P t ψ - T.rim t ψ)) =
    (T.plinth i j 0 ψ).score (Ticket.rune (T.pool P 0 ψ - T.rim 0 ψ))
  simp only [plinth, center, pool, bud, rim, Rail.L, car, T.stalled h t]
  rfl

variable {i} (hi : T.Active i)
include hi

variable [ArcTheory] [ElemTheory]

theorem chorus_coast :
    Coast T.band (T.M.D - T.cost) (T.M.L - T.cost) (T.chorus i) := by
  have h := On.car hi
  refine ((h.pool_err.mono ?_ le_rfl).sub (h.shiftSym.mono ?_ ?_)).add
    (h.leanSym.mono ?_ ?_)
  all_goals rarith [T.budget]

variable [MoldTheory] [PayloadTheory] [IntegrationTheory] [RibbonTheory]

theorem pedal_trot :
    Trot (T.M.r - T.fee) (T.M.L - T.fee) (T.pedal i j) :=
  (T.trot_quieter j hi (On.car hi).pool_err (by rarith [T.budget])).mono
    (by rarith [T.budget]) (by rarith [T.budget])

theorem tilt_trot :
    Trot (T.M.D - T.fee) (T.M.D - T.fee) (T.noteTilt i j) :=
  (T.trot_quieter j hi (On.car hi).leanSym le_rfl).relax (by rarith [T.budget])

omit [ElemTheory] [RibbonTheory] in
theorem tilt_eq [QuadTheory] [GenericTheory] [BowlTheory] {t}
    (ht : t ∈ delta) (ψ) :
    T.noteTilt i j t ψ = (0, 0, (T.s t).tilt.u i j ψ) := by
  let x := T.plinth i j t ψ
  have k := (T.plinth_good ht hi j ψ).bar
  change x.score (Ticket.rune (T.leanSym P t ψ)) = _
  rw [leanSym, leanBy, sum_bend, ←T.ell_eq ht]
  change x.score (Ticket.rune (_ • (_ • Rune.bar x.β ψ 2 - _ • Rune.bar x.β ψ 3))) = _
  simp only [map_smul, map_sub]
  rw [k, k]
  simp
  rfl

variable [Through] [CoverTheory]

set_option synthInstance.maxSize 4096 in -- nested modules of tickets on chords
theorem tiny :
    Trot (T.M.r + T.M.D - 3 * T.M.H) (T.M.D - T.fee)
      (T.clang i j - T.heard i j (symbol (T.chorus i))) := by
  have h := On.car hi
  rw [clang, debt_eq, ←map_sub, ←stringErr, stringErr_eq, current_sub, ←chorus,
    map_add, add_assoc (symbol _), add_sub_cancel_left, map_add]
  refine ((T.trot_symbol j hi (h.pinErr j) le_rfl).mono ?_ ?_).add
    ((T.trot_jet j hi (h.sweep_coast j)).mono ?_ ?_)
  all_goals rarith [T.budget]

set_option synthInstance.maxSize 4096 in -- nested modules of tickets on chords
theorem rest_is_small :
    Trot (T.M.R - T.fee) (T.M.D - T.fee)
      (T.clang i j - T.pedal i j - T.noteTilt i j) := by
  let u := T.heard i j (symbol (T.chorus i))
  let v := T.quiet i j (symbol (T.chorus i))
  let w := T.quiet i j (symbol (T.shiftSym P))
  have e : T.clang i j - T.pedal i j - T.noteTilt i j =
      T.clang i j - u + (u - v) - w := by
    rw [sub_add_sub_cancel]
    unfold pedal noteTilt v chorus w
    simp only [map_add, map_sub]
    abel
  rw [e]
  have g := T.heard_shift hi (.rune (T.chorus_coast hi)) (by rarith [T.budget]) j
    (w := T.M.D - T.fee) (by rarith [T.budget]) (by rarith [T.budget])
  refine (((T.tiny j hi).mono ?_ le_rfl).add (g.mono ?_ le_rfl)).sub
    ((T.trot_quieter j hi (On.car hi).shiftSym le_rfl).mono ?_ ?_)
  all_goals rarith [T.budget]

theorem clang_spin :
    BoundArc (T.M.r + T.M.D - 3 * T.M.H) (T.clang i 1 - T.clang i 0) := by
  have g := T.heard_spin hi (T.chorus_coast hi).dart
  change BoundArc _ (T.heard i 1 (symbol (T.chorus i)) -
    T.heard i 0 (symbol (T.chorus i))) at g
  rw [←sub_add_cancel (T.clang i 1) (T.heard i 1 (symbol (T.chorus i))),
    ←sub_add_cancel (T.clang i 0) (T.heard i 0 (symbol (T.chorus i))),
    add_sub_add_comm]
  exact ((T.tiny 1 hi).toBoundArc.sub (T.tiny 0 hi).toBoundArc).add
    (g.mono (by rarith [T.budget]))
end Tour

/-! ## AF (including through terms) -/

namespace Recipe

/-- Uncentered principal beat (with β). -/
def beep (r : Recipe) (ψ) := r.tick ψ - crossTerm r.a.f r.A r.out ψ

end Recipe

namespace Tour

variable (T : Tour) (P : Rail) (j : Fin 2)

def echo₀ : Chord Slip :=
  fun t ψ => ((T.recipe P j t).out ψ, (T.recipe P j t).beep ψ)

variable [Through]

/-- Exact AF slip; the constant in the beat is chosen to follow that of
the principal slip. -/
def echo : Chord Slip :=
  fun t ψ => (T.afRaw P j t ψ,
    (T.recipe P j t).beep ψ + (P.L t).β * (T.slot P).bError j t ψ)

/-- The extension of the AF error we'll use on the whole delta disc,
even when sampling at just two points. -/
def ping := T.S.print (T.echo P j - T.echo₀ P j)

structure Vista : Prop where
  rally : T.Rally
  exactOut {P : Rail} : T.On P → ∀ ⦃t⦄, t ∈ T.S.samples → ∀ j,
    P.Cloth T.M.r (soundPart (T.echo P j) t)
  leadOut {P : Rail} : T.On P → ∀ ⦃t⦄, t ∈ T.S.samples → ∀ j,
    P.Cloth T.M.r (soundPart (T.echo₀ P j) t)

namespace On
variable {T P} (h : T.On P)
include h

omit [Through] in
theorem veil_print {p} {u} (g : ∀ ⦃t⦄, t ∈ T.S.samples → P.Cloth T.M.r (u t))
    (m : T.S.Mark p u) : T.Veil p (T.S.print u) where
  silk ψ :=
    { toBoundArc := m.toBoundArc.apply ψ
      band := fun {t} ht => h.band
        ((g T.S.zero_mem).add (((g (T.S.second_mem ht)).sub
          (g T.S.zero_mem)).const_smul (T.S.coeff t))) ψ }
end On
end Tour

namespace Tour
variable (T : Tour)

section
variable [PayloadTheory] {i} (hi : T.Active i)
include hi

theorem mass_exact (j ψ) {t} (ht : t ∈ delta) :
    ExactPrice 0 ((T.x t).m i j ψ) := by
  exact ((T.test_clay hi j ψ).good ht).mass.2

theorem mass_bound (j ψ) : BoundArc 0 (fun t => (T.x t).m i j ψ) := by
  have a : Arc (fun t => Vars.eye_m (T.x t)) := Vars.eye_m.arc T.arc_x
  exact ⟨a i j ψ, fun _ ht => (T.mass_exact hi j ψ ht).price⟩

theorem mass_spin (ψ) :
    BoundArc (-T.M.H + T.M.r) (fun t => (T.x t).m i 1 ψ - (T.x t).m i 0 ψ) :=
  ⟨(T.mass_bound hi 1 ψ).arc.sub (T.mass_bound hi 0 ψ).arc,
    fun _ ht => (T.clay_spin i ht ψ).2.1⟩

end

theorem belt_fee : T.belt.fee ≤ T.fee := T.costs.2.2.2.2.2.1

namespace Vista
variable [Through] {T} (v : T.Vista)
include v

section
variable {P : Rail} (h : T.On P) (j : Fin 2)
include h

theorem amp :
    T.S.Mark (T.weight P.w + T.M.r - T.fee) ((T.slot P).E j) :=
  ((v.rally h).amp j).mono (sub_le_sub_left T.belt_fee _)

theorem veil_ping :
    T.Veil (T.weight P.w + T.M.r - T.fee) (soundPart (T.ping P j)) :=
  h.veil_print (fun _ ht => (v.exactOut h ht j).sub (v.leadOut h ht j)) (v.amp h j)

theorem veil_echo :
    T.Veil (T.weight P.w - T.fee) (T.S.print (soundPart (T.echo P j))) := by
  have k := (v.rally h).lead j
  refine h.veil_print (fun _ ht => v.exactOut h ht j) ?_
  change T.S.Mark _ ((T.slot P).Z j)
  rw [←sub_add_cancel ((T.slot P).Z j) ((T.slot P).Z₀ j)]
  exact ((v.amp h j).mono (by rarith [T.budget])).add (k.mono (sub_le_sub_left T.belt_fee _))
end

variable {i : Clr} (hi : T.Active i) (j : Fin 2)
local notation "P" => T.car i
include hi

private theorem ping_beep :
    Trot (T.M.r - T.fee) (T.M.r - T.fee) (fun t ψ => (T.ping P j t ψ).2) := by
  let b := (T.slot P).bError j
  have h := On.car hi
  have g := (v.rally h).beat (T.star_car hi) j
  have f := (v.rally h).quick_beat (T.star_car hi) j
  have k : Trot _ _ (T.S.print b) := ⟨g.toBoundArc, fun ht => f.printed ht⟩
  let β := ((P).L 0).β
  have e := (Trot.const (show Price 0 β from h.β₀.price)).mul k
  rw [zero_add] at e
  refine (e.relax (sub_le_sub_left T.belt_fee _)).congr ?_
  have l : ∀ t ∈ delta, T.S.print (fun t => β • b t) t =
      T.S.print (fun t ψ => ((T.echo P j - T.echo₀ P j) t ψ).2) t := by
    refine Scene.print_congr fun t ht => funext fun ψ => ?_
    simp [β, b, echo, echo₀, h.β_eq (T.S.samples_subset ht)]
  intro t ht
  rw [T.S.print_smul] at l
  exact l t ht

theorem sail_ping :
    Sail T.band (T.M.r - T.fee) (T.M.r - T.fee)
      (fun t ψ => Ticket.tail (T.ping P j t ψ)) := by
  have h := On.car hi
  have e := v.veil_ping h j
  rw [show T.weight (P).w = 0 from T.weight_car hi, zero_add] at e
  refine Sail.tail (u := soundPart _) (fun _ ht ψ => (e.silk ψ).band ht)
    ⟨e.bound, fun ht => ?_⟩ (v.ping_beep hi j)
  exact (((v.rally h).quick (T.star_car hi) j).printed ht).mono (sub_le_sub_left T.belt_fee _)

end Vista

variable [Through]

/-- AF error in carrier rows. -/
def chime (i : Clr) (j) := T.listen i j (T.echo (T.car i) j - T.echo₀ (T.car i) j)

variable [MoldTheory] [PayloadTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]
  [RibbonTheory]

namespace Vista
variable {T} (v : T.Vista) {i : Clr} (hi : T.Active i) (j : Fin 2)
include v hi

theorem chime_trot :
    ∃ f, Trot (T.M.r - 2 * T.fee) (T.M.r - 2 * T.fee) f ∧
      ∀ t ∈ T.S.samples, f t = T.chime i j t := by
  refine ⟨_, (T.heard_trot hi (v.sail_ping hi j) le_rfl j).mono
    (by rarith [T.budget]) (by rarith [T.budget]), fun t ht => ?_⟩
  funext ψ
  exact (T.front i j t ψ).score_tail _ |>.trans (by rw [ping, T.S.print_eq _ ht]; rfl)

theorem chime_mark :
    T.S.Mark (T.M.r - 2 * T.fee) (T.chime i j) := by
  obtain ⟨_, f, k⟩ := v.chime_trot hi j
  exact .extend f.toBoundArc k

theorem chime_spin [BowlTheory] [QuadTheory] :
    T.S.Mark (T.M.r + T.M.D - 3 * T.M.H)
      (fun t ψ => (T.chime i 1 t ψ).1 - (T.chime i 0 t ψ).1) := by
  let h := On.car hi
  let lane := T.slot (T.car i)
  have f : T.S.Mark (T.M.r + T.M.D - 3 * T.M.H)
      (fun t => lane.mError 1 t - lane.mError 0 t) :=
    (v.rally h).spin (T.star_car hi)
  refine Scene.mark_apply.mpr fun ψ => ?_
  let a j t := (T.chime i j t ψ).1
  let m j t := (T.x t).m i j ψ
  have z : T.S.Mark _ (a 0) := (Scene.mark_prod.mp ((v.chime_mark hi 0).apply ψ)).1
  have k : T.S.Mark _ (fun t => (m 1 t)⁻¹) :=
    Scene.Mark.of_boundArc ((T.mass_bound hi 1 ψ).inv (T.mass_exact hi 1 ψ zero_mem_delta).low)
  have v' := k.mul ((f.apply ψ).sub (((Scene.Mark.of_boundArc (T.mass_spin hi ψ)).mul z).mono
    (by rarith [T.budget])))
  rw [neg_zero, zero_add] at v'
  refine v'.congr fun t ht => ?_

  have td := T.S.samples_subset ht
  have w j : lane.mError j t ψ = m j t * a j t :=
    (T.front_good td hi j ψ).stake (((v.exactOut h ht j).sub (v.leadOut h ht j)).band ψ).softZ
  have n : m 1 t ≠ 0 := (T.mass_exact hi 1 ψ td).ne_zero
  rw [Pi.sub_apply, w, w]
  change (m 1 t)⁻¹ * (_ - (m 1 t - m 0 t) * _) = a 1 t - a 0 t
  field_simp
  ring

end Vista
end Tour
/-! ## Summary for the full currents -/

namespace Tour

variable (T : Tour) (P : Rail) (j : Fin 2)

def light : Chord Slip := T.pluck P j (P.flame T.ℓ)
def light₀ : Chord Slip := P.play j (P.flame 0)

def needle (i) := T.pluck P j (P.post T.ℓ j i)
def needle₀ (i) := P.play j (P.bar i)

def chant₀ : Chord Slip :=
  P.play j (T.current₀ P) + T.echo₀ P j

def basket₀ : Chord Slip :=
  P.play j T.rim + T.echo₀ P j

variable [Through]

/-- Current for the gradient including pin columns. -/
def chant : Chord Slip :=
  T.pluck P j (T.current P j) + T.echo P j

/-- Just the field and AF parts (for virial). -/
def basket : Chord Slip :=
  T.pluck P j (T.pool P) + T.echo P j

def changeOfTune (i : Clr) (j) :=
  T.listen i j (T.chant (T.car i) j - T.chant₀ (T.car i) j)

theorem change_eq (i j) : T.changeOfTune i j = T.clang i j + T.chime i j := by
  rw [changeOfTune, chant, chant₀, add_sub_add_comm, map_add]
  rfl

end Tour
namespace Tour
variable (T : Tour)

/-- A veil extending sampled orbital component. -/
def Mute (q : ℝ) (u : Chord Slip) : Prop :=
  ∃ v, T.Veil q v ∧ ∀ t ∈ T.S.samples, v t = soundPart u t

variable {T} {q : ℝ} {P : Rail}

theorem Mute.direct {u} (h : T.Veil q (soundPart u)) : T.Mute q u := ⟨_, h, fun _ _ => rfl⟩

theorem Mute.printed {u} (h : T.Veil q (T.S.print (soundPart u))) : T.Mute q u :=
  ⟨_, h, fun _ ht => T.S.print_eq _ ht⟩

theorem Mute.plus {u v} (f : T.Mute q u) (g : T.Mute q v) : T.Mute q (u + v) := by
  obtain ⟨_, vf, ef⟩ := f
  obtain ⟨_, vg, eg⟩ := g
  exact ⟨_, vf.add vg, fun t ht => by rw [ef t ht, eg t ht]; rfl⟩

variable [Through] [CoverTheory] [PayloadTheory] [ArcTheory] [RibbonTheory]

theorem Mute.mark_ip [IntegrationTheory] {u} (f : T.Mute q u) (h : T.On P) (j ψ) :
    T.S.Mark (T.weight P.w + q - 2 * T.band)
      (fun t => (kip2 (P.U j t ψ) (soundPart u t ψ)).re) := by
  obtain ⟨_, g, e⟩ := f
  exact .extend ((h.veil_U j).ip g ψ) fun t ht => by rw [e t ht]

variable [Echo.Rays.RowSeparation] [ElemTheory]

omit [PayloadTheory] in
theorem Mute.unwrap {u} (f : T.Mute q u) (h : T.On P) (j ψ) :
    T.S.Mark q (fun t => T.unwrap P j t ψ (soundPart u t ψ)) := by
  obtain ⟨_, g, e⟩ := f
  exact .extend (h.unwrap_bound j ψ (g.silk ψ)) fun t ht => by rw [e t ht]

omit [ElemTheory] in
theorem On.light (h : T.On P) (j) :
    T.Mute (T.weight P.w - T.fee) (T.light P j) :=
  .direct ((h.veil_pluck j h.flame).mono (by rarith [T.budget]))

theorem Vista.basket (v : T.Vista) (h : T.On P) (j) :
    T.Mute (T.weight P.w - T.fee) (T.basket P j) :=
  .plus (.direct ((h.veil_pluck j h.pool_coast).mono (by rarith [T.budget])))
    (.printed (v.veil_echo h j))

theorem Vista.chant (v : T.Vista) (h : T.On P) (j) :
    T.Mute (T.weight P.w + T.M.H) (T.chant P j - T.chant₀ P j) := by
  rw [Tour.chant, chant₀, add_sub_add_comm]
  exact .plus (.direct (h.veil_local j))
    (.printed ((v.veil_ping h j).mono (by rarith [T.budget])))

end Tour
namespace Tour

/-- Common part of the carrier estimates (spin measured separately).
The second chord indicates what we're comparing against beyond the basic
correction scale. -/
structure Carrier (T : Tour) {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    (f g : Chord A) : Prop where
  mark : T.S.Mark (-T.tab + T.M.D) f
  fleet : T.Fleet f
  tilt : T.S.Mark (T.M.R - T.tab) (f - g)

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
  {T : Tour} {f g f' g' : Chord A}

theorem Fleet.congrDiff (h : T.Fleet f)
    (e : ∀ t ∈ T.S.samples, ∀ x y, f t x - f t y = f' t x - f' t y) :
    T.Fleet f' := by
  refine ⟨h.1.congrDiff e, fun w => (h.2 w).congrDiff fun _ ht x y => ?_⟩
  simp only [Pi.sub_apply]
  rw [sub_sub_sub_comm, e _ ht, e _ T.S.zero_mem, sub_sub_sub_comm]

namespace Carrier

theorem congr (h : T.Carrier f g)
    (e : ∀ t ∈ T.S.samples, f t = f' t)
    (d : ∀ t ∈ T.S.samples, g t = g' t) :
    T.Carrier f' g' where
  mark := h.mark.congr e
  fleet := h.fleet.congrDiff fun _ ht _ _ => by rw [e _ ht]
  tilt := h.tilt.congr fun _ ht => by simp only [Pi.sub_apply, e _ ht, d _ ht]

theorem zero [Gauze A] : T.Carrier (A := A) 0 0 where
  mark := .zero
  tilt := by rw [sub_zero]; exact .zero
  fleet := ⟨.const (.const _), fun _ => .const (.const ((0 : A) - 0))⟩

end Carrier

section
variable {q : ℝ} {u v : Chord (A × B)}

theorem mark_fst (h : T.S.Mark q u) : T.S.Mark q (fun t ψ => (u t ψ).1) :=
  Scene.mark_apply.mpr fun ψ => (Scene.mark_prod.mp (h.apply ψ)).1

theorem mark_snd (h : T.S.Mark q u) : T.S.Mark q (fun t ψ => (u t ψ).2) :=
  Scene.mark_apply.mpr fun ψ => (Scene.mark_prod.mp (h.apply ψ)).2

theorem Carrier.fst (h : T.Carrier u v) :
    T.Carrier (fun t ψ => (u t ψ).1) (fun t ψ => (v t ψ).1) where
  mark := mark_fst h.mark
  tilt := mark_fst h.tilt
  fleet := ⟨fun _ _ _ e d => (Scene.mark_prod.mp (h.fleet.1 e d)).1,
    fun w _ _ _ e d => (Scene.mark_prod.mp (h.fleet.2 w e d)).1⟩

theorem Carrier.snd (h : T.Carrier u v) :
    T.Carrier (fun t ψ => (u t ψ).2) (fun t ψ => (v t ψ).2) where
  mark := mark_snd h.mark
  tilt := mark_snd h.tilt
  fleet := ⟨fun _ _ _ e d => (Scene.mark_prod.mp (h.fleet.1 e d)).2,
    fun w _ _ _ e d => (Scene.mark_prod.mp (h.fleet.2 w e d)).2⟩
end

/-- Centered frequency estimates. We can check liftability after centering,
which is convenient as we may already have regularity results for rows in
their final form. -/
theorem mark_rebase [IntegrationTheory] [GenericTheory] {a b : Chord K} {p}
    (h : T.S.Mark p a)
    (e : ∀ t ∈ T.S.samples, rebase (a t) = b t)
    (g : ∀ t ∈ T.S.samples, Lifts (b t)) :
    T.S.Mark p b := by
  have k : T.S.Mark p (fun t => integralZ circleZ (a t)) := by
    refine Scene.mark_circle (fun ψ _ => h.apply ψ) fun t ht => ?_
    refine (((g t ht).mono (Set.subset_univ _)).add (.const (integralZ circleZ (a t)))).congr ?_
    intro ψ _
    rw [←e t ht]
    exact sub_add_cancel _ _
  exact Scene.mark_apply.mpr fun ψ => ((h.apply ψ).sub k).congr fun t ht => congrFun (e t ht) ψ

theorem Carrier.center [IntegrationTheory] [GenericTheory] {a b : Chord K} (h : T.Carrier a 0)
    (e : ∀ t ∈ T.S.samples, rebase (a t) = b t)
    (g : ∀ t ∈ T.S.samples, Lifts (b t)) :
    T.Carrier b 0 where
  mark := mark_rebase h.mark e g
  tilt := by rw [sub_zero]; exact mark_rebase (by simpa using h.tilt) e g
  fleet := h.fleet.congrDiff (fun t ht x y => by
    rw [←e t ht]
    exact (sub_sub_sub_cancel_right ..).symm)

end Tour
namespace Tour
variable {T : Tour} [ArcTheory]

theorem Carrier.build {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Gauze A]
    {p q g : Chord A}
    (hg : Trot (-T.tab + T.M.D) (-T.tab + T.M.D) g)
    (hp : Trot (T.M.R - T.tab) (-T.tab + T.M.L) p)
    (stall : T.S ≠ .whole → ∀ t, p t = p 0)
    (hq : Trot (T.M.R - T.tab) (-T.tab + T.M.D) q) :
    T.Carrier (p + (q + g)) g := by
  have d := (hq.mono (by rarith [T.budget]) le_rfl).add hg
  have f := (hp.mono (by rarith [T.budget]) le_rfl).add (d.mono le_rfl (by rarith [T.budget]))
  refine ⟨.of_boundArc f.toBoundArc, ⟨.of_stroll f.arc (fun _ => f.stroll), fun w => ?_⟩, ?_⟩
  · have k : T.S.Quick _ (q + g) := .of_stroll d.arc (fun _ => d.stroll)
    exact k.center.congr fun t _ => by simp only [Pi.add_apply, stall w t, add_sub_add_left_eq_sub]
  · rw [←add_assoc, add_sub_cancel_right]
    exact .of_boundArc (hp.toBoundArc.add hq.toBoundArc)

variable [MoldTheory] [PayloadTheory] [IntegrationTheory] [ElemTheory]
  [RibbonTheory] [Through]

namespace Vista
variable (v : T.Vista) {i} (hi : T.Active i)
include v hi

variable [CoverTheory]

theorem basket_debt (j) :
    let P := T.car i
    T.S.Mark (T.M.r - 2 * T.fee)
      (T.listen i j (T.basket P j - T.basket₀ P j)) := by
  intro P
  rw [Tour.basket, basket₀, add_sub_add_comm, map_add]
  exact (.add ((Scene.Mark.of_boundArc (T.debt_field j hi).toBoundArc).mono (by rarith [T.budget]))
    (v.chime_mark hi j))

theorem row [QuadTheory] [BowlTheory] [GenericTheory] (j) :
    T.Carrier (T.changeOfTune i j)
      (fun t ψ => (0, 0, (T.s t).tilt.u i j ψ)) := by
  obtain ⟨f, k, e⟩ := v.chime_trot hi j
  let q := T.clang i j - T.pedal i j - T.noteTilt i j + f
  have r : T.Carrier (T.pedal i j + (q + T.noteTilt i j)) (T.noteTilt i j) := by
    refine Carrier.build ((T.tilt_trot j hi).relax ?_) ((T.pedal_trot j hi).mono ?_ ?_)
      (T.pedal_stalled i j) (((T.rest_is_small j hi).mono ?_ ?_).add (k.mono ?_ ?_))
    all_goals rarith [T.budget]
  rw [T.change_eq]
  refine r.congr (fun t ht => ?_)
    (fun _ ht => funext (T.tilt_eq j hi (T.S.samples_subset ht)))
  simp only [q, Pi.add_apply, Pi.sub_apply, e t ht]
  abel

theorem spin :
    T.S.Mark (-T.tab + T.M.r) (T.changeOfTune i 1 - T.changeOfTune i 0) := by
  rw [change_eq, change_eq, add_sub_add_comm]
  exact .add (.mono (.of_boundArc (T.clang_spin hi)) (by rarith [T.budget]))
    (.mono ((v.chime_mark hi 1).sub (v.chime_mark hi 0)) (by rarith [T.budget]))

theorem spin_m [BowlTheory] [QuadTheory] :
    T.S.Mark (-T.tab + (T.M.r + T.M.D - 6 * T.M.H))
      (fun t ψ => ((T.changeOfTune i 1 - T.changeOfTune i 0) t ψ).1) := by
  rw [change_eq, change_eq, add_sub_add_comm]
  exact ((mark_fst (T := T) (.of_boundArc (T.clang_spin hi))).add
    (v.chime_spin hi)).mono (by rarith [T.budget])

end Vista
end Tour

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
