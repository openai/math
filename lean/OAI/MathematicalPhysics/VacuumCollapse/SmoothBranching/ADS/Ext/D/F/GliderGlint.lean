module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderRescue

/-!
# Glints

The leading form of coherent glider columns transported back to
pocket coordinates, after removal of the carrier phase (ADS demit).
At the order considered, only the screen block survives. We give the
polarization and the Gaussian profile explicitly, showing this formula
approximates the true column with a price gain. Also lifting of ground
seals as the pitch and station vary.

* `Glider.blur`: Gaussian coefficient; `hue`: amplitude remaining.
  `Planted.twin_scalar` gives this approximation for the scalar oscillator
  at small transverse pitch. Unbounded angles are harmless, factoring
  out the carrier first. We use a small calculus for coupled prices:
  `Twins` expresses agreement to higher order.
* `Kiosk.pol`: leading polarization is obtained by pulling back the plane
  circular polarization at the center. We check `Polarized` using just
  the zeroth order frame and metric data on the axis. No field equation.
* `Planted.glint`: leading approximation to the unit pocket column.
  The inverse Penrose dilation of a light-gauge field costs nothing,
  concentrating it on the screen pair; so the answer is indeed determined
  to this accuracy by the scalar oscillator. The scale in the core
  matches `across` up to the factor -ξ relating normal to depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay ZoomCalc.ZMove ZoomCalc.ZMove.Side
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Zoom]

open J

namespace Glider
open J.Hermite

/-! ## Oscillator factors -/

section
variable (p : Plane) (l : Label) (s : K)

def factor : K := l.q.sqrt.sqrt * (p.A s * p.ρ s).sqrt⁻¹

def tilt : K := difZ p.ρ s 1 * (2 * p.ρ s)⁻¹

def yaw : K :=
  p.S s - (-p.Ω) * s + p.tune l 1 * (p.θ s - s)

def hue : KC := (factor p l s * H 0 0) • KC.phase (yaw p l s)

def blur : KC :=
  KC.mk (p.d s ^ 2 / 2) (-(tilt p s * p.ξ s ^ 2))

def tone (x : K) : KC :=
  (factor p l s * H 0 (l.q.sqrt * (x / p.ρ s))) •
    KC.phase (yaw p l s + l.q * tilt p s * x ^ 2)

lemma tone_blur [ModeTheory] (q : 0 ≤ l.q) (u : K) :
    tone p l s (-(u * p.ξ s)) =
      KC.exp (-l.q * blur p s * u ^ 2) * hue p l s := by
  let x := -(u * p.ξ s)
  have e : -l.q * blur p s * u ^ 2 = KC.mk
      (-((l.q.sqrt * (x / p.ρ s)) ^ 2 / 2)) (l.q * tilt p s * x ^ 2) := by
    ext
    · rw [KC.mk_re, mul_pow, K.sq_sqrt q]
      simp [x, blur, sq, Plane.d]; ring
    simp [x, blur, sq]; ring
  change tone _ _ _ x = _
  rw [tone, ModeTheory.hermite.ground, KC.phase_add, e, hue, KC.exp, KC.mk_re, KC.mk_im]
  simp only [KC.smul_def, KC.ofK_mul]
  ring

def remainder (x : K) : K :=
  l.b * difZ p.ξ s 1 * x - l.q * l.pitch ^ 2 / 2 *
    (difZ p.ξ s 1 * p.ξ s + (p.W s - 2 * p.c * s))

lemma phase_formula (q : l.q ≠ 0) (X : K4) :
    -toneOf l X + p.phase l 1 X =
      yaw p l (X 3) + l.q * tilt p (X 3) * (X 2 - l.pitch * p.ξ (X 3)) ^ 2 +
      remainder p l (X 3) (X 2) := by
  simp only [toneOf, Plane.phase, Plane.site, Plane.getFour, yaw,
    tilt, remainder, Label.pitch, Plane.tune, div_eq_mul_inv]
  -- Only the q terms genuinely require division
  field_simp
  ring

lemma spin_up (q : 0 < l.q) : (firstNote l).spin = 1 :=
  ite_eq_left q

lemma stripped (q : 0 < l.q) (X : K4) :
    KC.phase (-toneOf l X) * p.basis (firstNote l) X =
      tone p l (X 3) (X 2 - l.pitch * p.ξ (X 3)) *
      KC.phase (remainder p l (X 3) (X 2)) := by
  simp only [Plane.basis, spin_up l q,
    show (firstNote l).lab = l from rfl, show (firstNote l).q = l.q from rfl,
    show (firstNote l).pitch = l.pitch from rfl, show (firstNote l).level = 0 from rfl]
  rw [mul_smul_comm, ← KC.phase_add, phase_formula p l q.ne', KC.phase_add,
    tone, smul_mul_assoc, scaled, abs_of_pos q]
  congr 1
  rw [factor, div_eq_mul_inv (_ * _)]
  ring

end
/-! ## Differential price bookkeeping -/

structure Twins {A : Type} [Sub A] [Prices A] (r p : ℝ) (x y : A) : Prop where
  fst : Price p x
  snd : Price p y
  step : Price (r+p) (x-y)

namespace Twins

variable {r p q : ℝ} {A : Type} [Prices A] {x y u v : A}

omit [Zoom] in
lemma step0 [Sub A] (h : Twins r 0 x y) : Price r (x-y) :=
  h.step.mono (by simp)

section

omit [Zoom]
variable [AddCommGroup A] [PriceGroup A]

lemma refl (a : Price p x) : Twins r p x x :=
  ⟨a, a, by rw [sub_self]; exact .zero⟩

lemma seed (n : 0 ≤ r) (a : Price 0 y) (d : Price r (x-y)) : Twins r 0 x y := by
  refine ⟨?_, a, d.mono (by simp)⟩
  simpa using (d.mono n).add a

lemma add (h : Twins r p x y) (g : Twins r p u v) : Twins r p (x+u) (y+v) :=
  ⟨h.fst.add g.fst, h.snd.add g.snd, by
    rw [add_sub_add_comm]; exact h.step.add g.step⟩

lemma smul {R : Type} [Ring R] [Prices R] [Module R A] [PriceSMul R A] {a b : R}
    (h : Twins r p a b) (g : Twins r q x y) :
    Twins r (p+q) (a • x) (b • y) :=
  ⟨h.fst.smul g.fst, h.snd.smul g.snd, by
    rw [← sub_add_sub_cancel _ (a • y), ← smul_sub, ← sub_smul]
    exact ((h.fst.smul g.step).mono (by linarith)).add
      ((h.step.smul g.snd).mono (by linarith))⟩
end

section
omit [Zoom]
variable [Ring A] [PriceMul A] [PriceGroup A]
lemma mul (h : Twins r p x y) (g : Twins r q u v) : Twins r (p+q) (x*u) (y*v) :=
  h.smul g

lemma times (h : Twins r 0 x y) (g : Twins r 0 u v) : Twins r 0 (x*u) (y*v) := by
  simpa using h.mul g

lemma sq (h : Twins r 0 x y) : Twins r 0 (x^2) (y^2) := by
  rw [pow_two, pow_two]; exact h.times h
end

lemma phase {a b : K} (h : Twins r 0 a b) : Twins r 0 (KC.phase a) (KC.phase b) :=
  ⟨.phase _, .phase _, h.step.phase_sub⟩

lemma cast {a b : K} (h : Twins r p a b) : Twins r p (a : KC) b :=
  ⟨h.fst.ofK, h.snd.ofK, by rw [← KC.ofK_sub]; exact h.step.ofK⟩

lemma hermite [ModeTheory] [ArcTheory] (n : 0 < r) {a b : K} (h : Twins r 0 a b) :
    Twins r 0 (H 0 a) (H 0 b) := by
  have w : UniformZ 0 (H 0) := by
    simpa using ModeTheory.hermite.regular .zero le_rfl le_rfl .zero
  have p : Price 0 (H 0) := by
    simpa using ModeTheory.hermite.crude .zero le_rfl le_rfl .zero
  exact ⟨p a, p b, ((w.hol b).price_sub_disc (fun x _ => p x)
    (h.step0.high n) (mem_disc_self ..) h.step).mono (by simp)⟩
end Twins

structure Cup (w : ℝ) (f : K → K) : Prop where
  cost : Price 0 f
  hol (s) : Hol f (disc w s)
  wrap : Plane.Wraps f

namespace Cup

variable {w : ℝ} {f g : K → K}

lemma const {c : K} (p : Price 0 c) : Cup w (fun _ => c) :=
  ⟨fun _ => p, fun _ => .const _, fun _ _ _ => rfl⟩

lemma add (a : Cup w f) (b : Cup w g) : Cup w (fun s => f s + g s) :=
  ⟨fun s => (a.cost s).add (b.cost s), fun s => (a.hol s).add (b.hol s),
    fun s i h => congrArg₂ _ (a.wrap s i h) (b.wrap s i h)⟩

lemma mul (a : Cup w f) (b : Cup w g) : Cup w (fun s => f s * g s) :=
  ⟨fun s => ((a.cost s).mul (b.cost s)).mono (by simp),
    fun s => (a.hol s).mul (b.hol s),
    fun s i h => congrArg₂ _ (a.wrap s i h) (b.wrap s i h)⟩

lemma inv [ArcTheory] (a : Cup w f) (e : ∀ s, ExactPrice 0 (f s)) :
    Cup w (fun s => (f s)⁻¹) :=
  ⟨fun s => (e s).inv.price.mono (by simp),
    fun s => (a.hol s).inv (fun _ _ => e _),
    fun s i h => congrArg _ (a.wrap s i h)⟩

lemma sqrt [ElemTheory] (a : Cup w f) (e : ∀ s, ExactPrice 0 (f s)) :
    Cup w (fun s => (f s).sqrt) :=
  ⟨fun s => (a.cost s).sqrt.mono (by simp),
    fun s _ b m => (a.hol s b m).sqrt (e _).low
      (fun _ _ => (a.cost _).sub (a.cost _)),
    fun s i h => congrArg _ (a.wrap s i h)⟩

lemma twin [ArcTheory] (a : Cup w f) {x y : K} {p q}
    (d : Price p (x-y)) (l : w < p) (b : q ≤ p - w) :
    Twins q 0 (f x) (f y) :=
  ⟨a.cost x, a.cost y, ((a.hol y).price_sub_disc (fun _ _ => a.cost _)
    (d.high l) (mem_disc_self ..) d).mono (by simpa)⟩
end Cup

lemma cup_reg {w f} (g : Plane.Reg f w) (a : Plane.LimitedSix f) : Cup w f :=
  ⟨fun s => (a.value s).price, g.hol, g.wraps⟩

lemma cup_dif [ArcTheory] {w f} (g : Plane.Reg f w) (a : Plane.LimitedSix f) :
    Cup w (fun s => difZ f s 1) :=
  ⟨fun s => (a.dif s).price, fun s => (g.hol s).hol_difZ_const (.disc ..) _, g.wraps.dif⟩

lemma app_two : Plane.Appreciable (2 : K) := ⟨2, .ofNat 2, by norm_num⟩

end Glider

variable [Request] [Design] [Forecast]

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

open J.Hermite
local notation "P" => k.base i

variable [PlaneTheory]
include h
lemma cup_A : Cup γ (P).A := cup_reg (h.base_valid i).A_reg (h.bounds i).A
lemma cup_ρ : Cup γ (P).ρ := cup_reg (h.base_valid i).ρ_reg (h.bounds i).ρ
lemma cup_ξ : Cup γ (P).ξ := cup_reg (h.base_valid i).ξ_reg (h.bounds i).ξ
lemma cup_d : Cup γ (P).d :=
  cup_reg (h.base_valid i).calculus.d (h.bounds i).d

lemma cup_tilt [ArcTheory] : Cup γ (tilt P) :=
  (cup_dif (h.base_valid i).ρ_reg (h.bounds i).ρ).mul
    (((Cup.const app_two.price).mul (h.cup_ρ i)).inv
      (fun s => (app_two.mul ((h.bounds i).ρ_unit s)).exactPrice))

lemma cup_ρi [ArcTheory] : Cup γ fun s => ((P).ρ s)⁻¹ :=
  (h.cup_ρ i).inv fun s => ((h.bounds i).ρ_unit s).exactPrice

lemma root_unit (s) : ExactPrice 0 ((P).A s * (P).ρ s).sqrt := by
  simpa using (((h.bounds i).A_unit s).mul ((h.bounds i).ρ_unit s)).exactPrice.sqrt
    (mul_pos ((h.base_valid i).A_pos s) ((h.base_valid i).ρ_pos s)).le

variable {i} {l : Label} (t : Trial k i l)
include t

omit [PlaneTheory] h in
lemma charge_exact : ExactPrice 0 l.q := t.ground.charge

omit [PlaneTheory] h in
lemma pitch_cost : Price 0 l.b := t.ground.transverse

omit [PlaneTheory] h in
lemma root_q : ExactPrice 0 l.q.sqrt := by
  simpa using (charge_exact t).sqrt t.positive.le

omit [PlaneTheory] h in
lemma root_q2 : ExactPrice 0 l.q.sqrt.sqrt := by
  simpa using (root_q t).sqrt (K.sqrt_nonneg _)

lemma cup_factor [ElemTheory] [ArcTheory] : Cup γ (factor P l) :=
  (Cup.const (root_q2 t).price).mul ((((h.cup_A i).mul (h.cup_ρ i)).sqrt
    (fun s => (((h.bounds i).A_unit s).mul ((h.bounds i).ρ_unit s)).exactPrice)).inv
      (h.root_unit i))

lemma hue_unit [ModeTheory] (s) : ExactPrice 0 (hue P l s) := by
  rw [hue, KC.smul_def]
  simpa [factor] using ((((root_q2 t).mul (h.root_unit i s).inv).mul
    ModeTheory.hermite.zero_unit).ofK.mul (.phase (yaw P l s)))

lemma cup_yaw : Cup γ (yaw P l) := by
  have c := (h.base_valid i).calculus
  have b := h.bounds i
  refine Cup.add ⟨fun s => (b.S s).price,
    fun s => (c.S_uniform.hol s).sub ((Hol.const _).mul .id), ?_⟩
      ((Cup.const ?_).mul ⟨fun s => (b.θ s).price,
        fun s => (c.θ_uniform.hol s).sub .id, ?_⟩)
  · intro s n m; dsimp only
    rw [c.S_quasi _ _ m]; ring
  · rw [Plane.tune, one_mul, div_eq_mul_inv]
    exact (t.key.add ((((b.c.price.mul ((pitch_cost t).pow 2)).mul
      (charge_exact t).inv.price)).mono (by simp))).add b.Ω.price
  · intro s n m; dsimp only
    rw [c.θ_quasi _ _ m]; ring

variable (b : Price (k.c.ω * 0.38) l.b)
include b
local notation "R" => ω * 0.2

omit [PlaneTheory] h in
lemma pitch_small : Price (ω * 0.38) l.pitch := by
  rw [Label.pitch, div_eq_mul_inv]
  exact (b.mul (charge_exact t).inv.price).mono (by simp)

lemma twin_error (s) {x} (m : Price 0 x) :
    Twins R 0 (KC.phase (remainder P l s x)) 1 := by
  rw [← KC.phase_zero]
  apply Twins.phase
  refine Twins.seed (by xpay budget []) .zero ?_
  rw [sub_zero, remainder, div_eq_mul_inv (_ * _) 2]
  have f := h.bounds i
  have d := (f.ξ.dif s).price
  exact (((b.mul d).mul m).mono (by xpay budget [])).sub
    (((((charge_exact t).price.mul ((pitch_small t b).pow 2)).mul
      app_two.inv.price).mul (((d.mul (f.ξ_unit s).price).mono
        (show 0 ≤ _ by simp)).add (f.W s).price)).mono (by xpay budget []))

variable [ArcTheory] {u : K4} (m : Price 0 (k.across i (u 2)))
include m

local notation "s₀" => u 3 / k.c.b.a
local notation "X" => k.see i u
local notation "v₀" => k.across i (u 2)
local notation "x₀" => -(v₀ * Plane.ξ P s₀)

omit t b [PlaneTheory] [ArcTheory] in
lemma zone_core : u ∈ k.zone := h.zone_of i (m.mono (by xpay budget []))

omit t b [PlaneTheory] in
lemma twin_cup {f} (a : Cup γ f) : Twins R 0 (f (X 3)) (f s₀) := by
  have d := (h.see_angle i (h.zone_core m) m).neg
  rw [neg_sub] at d
  exact a.twin d (by xpay budget []) (by xpay budget [])

lemma twin_x : Twins R 0 (X 2 - l.pitch * (P).ξ (X 3)) x₀ := by
  refine Twins.seed (by xpay budget [])
    ((m.mul ((h.cup_ξ i).cost s₀)).neg.mono (by simp)) ?_
  rw [sub_right_comm, sub_neg_eq_add]
  exact ((h.see_expansion i (m.mono (by xpay budget []))).mono (by xpay budget [])).sub
    (((pitch_small t b).mul ((h.cup_ξ i).cost _)).mono (by xpay budget []))

variable [ElemTheory] [ModeTheory]

lemma twin_tone : Twins R 0 (tone P l (X 3) (X 2 - l.pitch * (P).ξ (X 3)))
    (tone P l s₀ x₀) := by
  have x := h.twin_x t b m
  simp only [tone, KC.smul_def, div_eq_mul_inv (_ - _) _, div_eq_mul_inv x₀ _]
  apply Twins.times
  · exact ((h.twin_cup m (h.cup_factor t)).times
      (((Twins.refl (root_q t).price).times (x.times (h.twin_cup m (h.cup_ρi i)))).hermite
        (by xpay budget []))).cast
  exact ((h.twin_cup m (h.cup_yaw t)).add (((Twins.refl (charge_exact t).price).times
    (h.twin_cup m (h.cup_tilt i))).times x.sq)).phase

lemma twin_scalar :
    Twins R 0 (KC.phase (-toneOf l X) * (P).basis (firstNote l) X)
      (KC.exp (-l.q * blur P s₀ * v₀ ^ 2) * hue P l s₀) := by
  rw [stripped _ _ t.positive, ← tone_blur _ _ _ t.positive.le]
  have a := h.twin_error t b (X 3) ((h.see_cost i (h.zone_core m) _).mpr m)
  simpa only [mul_one] using (h.twin_tone t b m).times a

omit b m [ElemTheory] [ArcTheory] in
lemma blur_short (s x : K) (n : ¬ Price 0 x) :
    KC.exp (-l.q * blur P s * x ^ 2) = 0 := by
  have z : H 0 (l.q.sqrt * (-(x * (P).ξ s) / (P).ρ s)) = 0 := by
    by_contra v
    have a := ModeTheory.hermite.short .zero le_rfl le_rfl .zero v
    rw [scale_iff (root_q t), scale_div_iff ((h.bounds i).ρ_unit s).exactPrice,
      price_neg_iff, mul_comm x, scale_iff ((h.bounds i).ξ_unit s).exactPrice] at a
    exact n (a.mono (by simp))
  suffices KC.exp (-l.q * blur P s * x ^ 2) * hue P l s = 0 from
    (mul_eq_zero.mp this).resolve_right (h.hue_unit t s).ne_zero
  rw [← tone_blur _ _ _ t.positive.le, tone, z, mul_zero, zero_smul]

end Glider.Planted

/-! ## Family lifts -/

namespace Glider

omit [Request] [Design] [Forecast] in
lemma lift_circ : Lifts fun z : K × K => Plane.circ z.1 z.2 := by
  unfold Plane.circ
  have a : Lifts fun z : K × K => Plane.pol z.1 z.2 := by
    unfold Plane.pol
    zmove
  simp only [div_eq_mul_inv]
  apply LiftsOn.matrix
  exact fun i j => ((a.apply i).mul (a.apply j)).mul (.const _)

end Glider

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

open J.Hermite
local notation "P" => k.base i

include h

section
variable [TransferTheory] [FilterTheory]

lemma lift_Dρ : Lifts fun z : k.Stop × K => difZ (k.base z.1).ρ z.2 1 :=
  LiftsOn.difZ_family ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post h.lift_ρ)
    (fun _ _ => (h.base_valid _).ρ_reg.hol _) LiftsOn.id.snd (.const 1)

lemma lift_Dξ : Lifts fun z : k.Stop × K => difZ (k.base z.1).ξ z.2 1 :=
  LiftsOn.difZ_family ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post h.lift_ξ)
    (fun _ _ => (h.base_valid _).ξ_reg.hol _) LiftsOn.id.snd (.const 1)

lemma lift_blur : Lifts fun z : k.Stop × K => blur (k.base z.1) z.2 := by
  simp only [blur, Plane.d, tilt, div_eq_mul_inv]
  zmove [h.lift_Dρ, h.lift_ξ, h.lift_ρ] <;> try zside
  · exact fun _ _ => ((h.base_valid _).ρ_pos _).ne'
  · exact fun _ _ => mul_ne_zero two_ne_zero ((h.base_valid _).ρ_pos _).ne'

end

lemma lift_root_inv : Lifts fun z : k.Stop × K =>
    ((k.base z.1).A z.2 * (k.base z.1).ρ z.2).sqrt⁻¹ :=
  (h.lift_A.mul h.lift_ρ).sqrt.inv (fun _ _ => (K.sqrt_pos.mpr
    (mul_pos ((h.base_valid _).A_pos _) ((h.base_valid _).ρ_pos _))).ne')

variable [IntegrationTheory]

lemma lift_W : Lifts fun z : k.Stop × K => (k.base z.1).W z.2 := by
  unfold Plane.W Plane.f
  apply liftsOn_boxZ (.const _) LiftsOn.id.snd
  zmove [h.lift_A, h.lift_B, h.lift_ξ] <;> try zside
  exact fun _ _ => pow_ne_zero _ ((h.base_valid _).A_pos _).ne'

lemma lift_S : Lifts fun z : k.Stop × K => (k.base z.1).S z.2 := by
  unfold Plane.S
  apply liftsOn_boxZ (.const _) LiftsOn.id.snd
  zmove [h.lift_A, h.lift_B] <;> try zside
  exact fun _ _ => ((h.base_valid _).A_pos _).ne'

variable [PlaneTheory] [GenericAPI.FubiniTheory]

lemma lift_θ : Lifts fun z : k.Stop × K => (k.base z.1).θ z.2 := by
  unfold Plane.θ Plane.ψ
  refine LiftsOn.div ?_ (LiftsOn.id.fst.post h.court.Φ)
    (fun _ _ => (h.bounds _).Φ.ne)
  apply liftsOn_boxZ (.const _) LiftsOn.id.snd
  zmove [h.lift_ρ] <;> try zside
  exact fun _ _ => pow_ne_zero _ ((h.base_valid _).ρ_pos _).ne'

lemma lift_hue : LiftsOn (fun z : k.Stop × Label × K => hue (k.base z.1) z.2.1 z.2.2)
    {z | z.2.1.q ≠ 0} := by
  unfold hue yaw factor Plane.tune Label.b Label.q Label.ell
  zmove [h.court.Ω, h.court.c, h.lift_S, h.lift_root_inv, h.lift_θ] <;> zside

variable [TransferTheory] [FilterTheory]

local notation "Labs" => (k.Stop × Label) × K4
local notation "region" => Set.ofPred (fun z : Labs => Label.q (Prod.snd (Prod.fst z)) ≠ 0)

omit h [IntegrationTheory] [PlaneTheory] [GenericAPI.FubiniTheory]
  [TransferTheory] [FilterTheory] in
lemma lift_pinSpin : LiftsOn (fun z : Labs => pinSpin z.1.2) region := by
  have g : LiftsOn (fun z : Labs => z.1.2.q) region := LiftsOn.id.fst.snd.fst.snd
  refine (g.abs.div g (fun _ m => m)).congr ?_
  intro z m
  change z.1.2.q ≠ 0 at m
  dsimp only [pinSpin]
  rcases m.lt_or_gt with d|d
  · rw [ite_eq_right d.not_gt, abs_of_neg d, neg_div, div_self m]
  rw [ite_eq_left d, abs_of_pos d, div_self m]

lemma lift_phase : LiftsOn (fun z : Labs =>
    (k.base z.1.1).phase z.1.2 (pinSpin z.1.2) z.2) region := by
  simp only [Plane.phase, Plane.site, Plane.tune, getFour, Label.pitch, Label.b, Label.q,
    Label.ell, div_eq_mul_inv]
  zmove [lift_pinSpin (k := k), h.lift_W, h.lift_S, h.lift_θ, h.lift_ρ, h.lift_ξ,
    h.lift_Dρ, h.lift_Dξ, h.court.Ω, h.court.c] <;> try zside
  exact fun _ _ => mul_ne_zero two_ne_zero ((h.base_valid _).ρ_pos _).ne'

variable [ModeTheory]

lemma lift_basis : LiftsOn (fun z : Labs =>
    (k.base z.1.1).basis (firstNote z.1.2) z.2) region := by
  apply LiftsOn.smul _ h.lift_phase.phase
  change LiftsOn (fun z : Labs =>
    let p := k.base z.1.1
    let l := z.1.2
    let s := z.2 3
    scaled l.q 0 ((z.2 2 - l.pitch * p.ξ s) / p.ρ s) / (p.A s * p.ρ s).sqrt) _
  have H0 : Lifts (H 0) :=
    (ModeTheory.hermite.regular .zero le_rfl le_rfl .zero).lifts
  simp only [scaled, Label.pitch, Label.q, Label.b, div_eq_mul_inv]
  zmove [h.lift_root_inv] <;> try zside
  refine LiftsOn.post ?_ H0
  zmove [h.lift_ξ, h.lift_ρ] <;> try zside
  exact fun _ _ => ((h.base_valid _).ρ_pos _).ne'

lemma lift_token : LiftsOn (fun z : Labs => k.token z.1.1 z.1.2 z.2) region := by
  unfold token Plane.dual
  apply LiftsOn.smul
  · zmove [h.lift_A, h.court.Φ, h.lift_ρ] <;> try zside
    exact fun _ _ => mul_ne_zero (h.bounds _).Φ.ne
      (pow_ne_zero _ ((h.base_valid _).ρ_pos _).ne')
  refine h.lift_basis.smul ((lift_pinSpin.pair ?_).post lift_circ)
  zmove [h.lift_A] <;> try zside
  exact fun _ _ => ((h.base_valid _).A_pos _).ne'

lemma seals : Seals k :=
  h.lift_token.mono fun _ e => e.1.charge.ne_zero

end Glider.Planted

/-! ## Circular screen polarization -/

namespace Glider

omit [Request] [Design] [Forecast]

open Matrix
open J.Plane (byFour getFour)

lemma circ_light (σ a : K) : Light (Plane.circ σ a) :=
  ⟨by
    unfold Matrix.IsSymm
    ext i j : 1
    simp [Plane.circ, mul_comm],
   fun _ => by simp [Plane.circ, Plane.pol]⟩

lemma circ_three (σ a : K) (i) : Plane.circ σ a i 3 = 0 := by
  simp [Plane.circ, Plane.pol]

lemma light_smul (s : KC) {f} (g : Light f) : Light (s • f) :=
  ⟨g.symm.smul _, fun i => by simp [g.axial]⟩

abbrev Pin := Fin 4 → KC
abbrev vSquare (v : Pin) := Matrix.vecMulVec v v

lemma pull_square (J : Mat) (a A : K) :
    push (a^2) Jᵀ (Plane.circ 1 A) =
      (2:KC)⁻¹ • vSquare ((castM (a • J))ᵀ *ᵥ Plane.pol 1 A) := by
  have e : Plane.circ 1 A = (2:KC)⁻¹ • vSquare (Plane.pol 1 A) := by
    ext i j : 1
    simp [Plane.circ, vSquare, vecMulVec, div_eq_inv_mul]
  rw [e, push_def, castM_smul, castM_tr]
  simp only [mul_smul_comm, smul_mul_assoc, vSquare, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, transpose_smul, smul_mulVec, smul_vecMulVec, vecMulVec_smul]
  rw [smul_comm ((a^2 : K) : KC), KC.ofK_pow, sq, mul_smul]

lemma contract_square (v : Pin) (H : KM) :
    contract (vSquare v) H = v ⬝ᵥ (H *ᵥ v) := by
  rw [contract_trace, vecMulVec_mul, trace_vecMulVec, vecMul_transpose]

lemma pair_square {H : KM} (s : H.IsSymm) (v w : Pin) :
    contract (vSquare v) (H * vSquare w * H) = (v ⬝ᵥ (H *ᵥ w)) ^ 2 := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, s.eq, contract_trace,
    transpose_vecMulVec, vecMulVec_mul, trace_vecMulVec, vecMul_vecMulVec,
    dotProduct_smul, sq, smul_eq_mul]

lemma pairings {H : KM} (s : H.IsSymm) (v : Pin)
    (x : v ⬝ᵥ (H *ᵥ v) = 0) (y : star v ⬝ᵥ (H *ᵥ v) = 2) (c : KC) :
    let e := c • (2:KC)⁻¹ • vSquare v
    contract e H = 0 ∧ contract e (H * e * H) = 0 ∧
      contract (star e) (H * e * H) = c.normSq := by
  dsimp only
  rw [star_smul, star_smul, star_eq_conjTranspose (vSquare v), conjTranspose_vecMulVec]
  change _ ∧ _ ∧ contract (_ • _ • vSquare (star v)) _ = _
  simp only [mul_smul_comm, smul_mul_assoc, contract_smul, contract_smul_right]
  rw [pair_square s, pair_square s, contract_square, x, y, ← KC.mul_conj, star_inv₀,
    star_ofNat, KC.star_def c]
  exact ⟨by ring, by ring, by ring⟩

lemma screen_pol {M : Mat} (s : M.IsSymm) (row : M 2 = Pi.single 2 1)
    {A : K} (n : A ≠ 0) (yy : M 0 0 = A ^ 2) (ys : M 0 3 = 0)
    (us : M 1 3 = 1) (ss : M 3 3 = 0) :
    ∃ w : Pin, castM M *ᵥ w = Plane.pol 1 A ∧
      Plane.pol 1 A ⬝ᵥ w = 0 ∧ star (Plane.pol 1 A) ⬝ᵥ w = 2 := by
  have z (i) (d : i ≠ 2) : M i 2 = 0 := by rw [s.apply, row, Pi.single_eq_of_ne d]
  have h : (A : KC) ≠ 0 := by simpa
  refine ⟨![KC.I / A, 0, 1, -(M 1 0 * (KC.I / A))], ?_, ?_, ?_⟩
  · apply funext
    simp only [mulVec, dotProduct, Fin.sum_univ_four, getFour, castM_val, Plane.pol]
    apply byFour
    · simp [yy, z, ys, KC.smul_def]
      field_simp
    · simp [z, us]
    · rw [row]; simp
    · simp [s.apply 0 3, ys, z, ss]
  · simp [dotProduct, Fin.sum_univ_four, Plane.pol, KC.smul_def]
    field_simp
    simp
  · simp [dotProduct, Fin.sum_univ_four, Plane.pol, KC.smul_def]
    field_simp
    norm_num

lemma via_frame {M G T : Mat} (g : IsUnit G.det) (e : G = Tᵀ * M * T)
    {w v : Pin} (m : castM M *ᵥ w = v)
    (x : v ⬝ᵥ w = 0) (y : star v ⬝ᵥ w = 2) :
    let r := (castM T)ᵀ *ᵥ v
    r ⬝ᵥ (castM G⁻¹ *ᵥ r) = 0 ∧ star r ⬝ᵥ (castM G⁻¹ *ᵥ r) = 2 := by
  have a : T * G⁻¹ * Tᵀ * M = 1 := by
    rw [mul_assoc, mul_eq_one_comm, ← mul_assoc, ← e]
    exact Matrix.mul_nonsing_inv G g
  have b : castM T *ᵥ castM G⁻¹ *ᵥ (castM T)ᵀ *ᵥ v = w := by
    rw [← m, ← castM_tr]
    simp only [mulVec_mulVec, ← map_mul, ← mul_assoc, a, map_one, one_mulVec]
  constructor
  · rw [← b, dotProduct_mulVec, ← mulVec_transpose] at x
    exact x
  · rw [← b, dotProduct_mulVec] at y
    rw [star_mulVec, ← castM_tr, ← star_eq_conjTranspose, castM_star,
      castM_tr, transpose_transpose]
    exact y

lemma cast_vec (J : Mat) (v : K4) :
    castM J *ᵥ (KC.ofK ∘ v) = KC.ofK ∘ (J *ᵥ v) := by
  funext i
  simp [Function.comp, mulVec, dotProduct, castM_val, KC.ofK_sum]

lemma push_axial {J : Mat} {v : K4} {c : K} (e : J *ᵥ v = Pi.single 3 c) (s A : K) :
    push s Jᵀ (Plane.circ 1 A) *ᵥ (KC.ofK ∘ v) = 0 := by
  have b : KC.ofK ∘ (Pi.single 3 c : K4) = Pi.single 3 (c : KC) := by
    ext i : 1; by_cases i = 3 <;> simp_all
  rw [push_def, smul_mulVec, ← mulVec_mulVec, castM_tr, transpose_transpose,
    cast_vec, e, b, ← mulVec_mulVec]
  have z : Plane.circ 1 A *ᵥ Pi.single 3 (c : KC) = 0 := by
    funext i
    rw [mulVec, dotProduct_single, circ_three, zero_mul, Pi.zero_apply]
  rw [z, mulVec_zero, smul_zero]

end Glider

local notation "Jac" => T.Glide.jac

namespace Kiosk

open Glider
variable (k : Kiosk) (i : k.Stop)

def heart (y : K) : K4 := ![0, 0, k.xSlot i, y]

def beat (y : K) : Glider.Mat := Jac (k.inward i) (k.heart i y)

def pol (l : Label) (y : K) : KM :=
  hue (k.base i) l (y / k.c.b.a) •
    push (k.c.b.a ^ 2) (k.beat i y)ᵀ (Plane.circ 1 ((k.base i).A (y / k.c.b.a)))

def rate (y : K) := blur (k.base i) (y / k.c.b.a)

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

open J.Hermite
local notation "P" => k.base i

include h
variable {i} {u : K4}

lemma zone_center (e : u 2 = k.xSlot i) : u ∈ k.zone :=
  h.zone_core (i := i) (by rw [Kiosk.across, e]; simp)

lemma zone_heart (j : k.Stop) (y) : k.heart j y ∈ k.zone := h.zone_center (i := j) rfl

lemma axis_center (e : u 2 = k.xSlot i) :
    k.inward i u 2 = 0 ∧ u 3 / k.c.b.a = k.inward i u 3 := by
  have p (q) : Price q (k.across i (u 2)) := by simp [Kiosk.across, e]
  have m := h.zone_center e
  have z := zero_of_price (fun q => (h.see_cost i m q).mpr (p q))
  change α⁻¹ * _ = 0 at z
  have y : u 3 / k.c.b.a = k.see i u 3 :=
    eq_of_price fun q => (h.see_angle i m (p q)).mono (le_add_of_nonneg_left (by xpay budget []))
  rw [see_3] at y
  exact ⟨(mul_eq_zero.mp z).resolve_left (inv_ne_zero (mon_pos _).ne'), y⟩

variable [ArcTheory]

lemma beat_eq (e : u 2 = k.xSlot i) : k.beat i (u 3) = Jac (k.inward i) u := by
  refine h.inward_same i (h.zone_center e) ⟨e.symm, ?_⟩
  rw [h.deckY, show k.heart i (u 3) 3 = u 3 from rfl, sub_self, zero_div]
  exact turn_zero

lemma polarized [PlaneTheory] [ModeTheory] [Geo.MeridianTheory]
    {l} (t : Trial k i l) (e : u 2 = k.xSlot i) :
    Polarized k.c u (k.pol i l (u 3)) := by
  rw [pol, h.beat_eq e]
  have m := h.zone_center e
  have g := h.pocket_close m
  have d := (Geo.MeridianTheory.isFrame g false).g_det.isUnit
  obtain ⟨x,y⟩ := h.axis_center e
  rw [y]
  let S := k.inward i u 3
  let J := Jac (k.inward i) u
  let M := k.c.b.gMoving (k.locus i) (k.inward i u)
  let T := k.c.b.a • J
  let G := k.c.b.gPocket u
  have b : G = Tᵀ * M * T := by
    rw [show G = _ from h.metric i m, show T = k.c.b.a • J from rfl,
      Matrix.transpose_smul, T.Glide.pull,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  have z := h.fly.axis (h.near i) x
  have a := h.tube_gdom i (h.inward_mem i m)
  obtain ⟨_,wv,w0,w1⟩ := screen_pol (h.fly.symm a) (h.fly.row a)
    (((h.base_valid i).A_pos S).ne') z.yy z.ys z.us z.ss
  obtain ⟨p, q⟩ := via_frame d b wv w0 w1
  have sym : (castM G⁻¹).IsSymm := (show G.IsSymm from g.symm).inv.map _
  obtain ⟨tr,nr,pr⟩ := pairings sym _ p q (hue P l S)
  rw [show T = k.c.b.a • J from rfl, ← pull_square] at tr nr pr
  refine ⟨light_smul _ (push_light ?_ _ (circ_light ..)), ?_, tr, nr, ?_⟩
  · intro j v
    rw [Matrix.transpose_apply, h.inward_axis i m, Pi.single_eq_of_ne v]
  · rw [Chance.apex, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ d, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [push_axial (c := (k.c.b.a^2)⁻¹) ?_, smul_zero]
    rw [Matrix.mulVec_smul, h.speed_vec i m, (h.fly.along (h.quiet i) x).vel]
    funext j; by_cases j = 3 <;> simp [*]
  · change Pos _ (contract _ (castM G⁻¹ * _ * castM G⁻¹)).re
    rw [pr, KC.ofK_re]
    have c := h.hue_unit t S
    exact (pos_unit (by simpa using c.normSq) (KC.normSq_pos c.ne_zero)).mono (by xpay budget [])

end Glider.Planted

/-! ## Glint approximation -/

namespace Glider
omit [Request] [Design] [Forecast]

namespace Twins
variable {r p : ℝ}

lemma mat {A B : KM} (g : ∀ i j, Twins r p (A i j) (B i j)) : Twins r p A B :=
  ⟨fun i j => (g i j).fst, fun i j => (g i j).snd, fun i j => (g i j).step⟩

lemma circle {a b : K} (h : Twins r 0 a b) : Twins r 0 (Plane.circ 1 a) (Plane.circ 1 b) := by
  have t : ∀ i, Twins r 0 (Plane.pol 1 a i) (Plane.pol 1 b i) := by
    apply Plane.byFour
    · simp only [Plane.pol, Plane.getFour, one_mul, KC.smul_def]
      exact h.cast.times (.refl .I)
    · exact .refl .zero
    · exact .refl .one
    · exact .refl .zero
  apply mat
  intro i j
  simp only [Plane.circ, Matrix.of_apply, div_eq_mul_inv]
  have y := app_two.inv.price.ofK
  rw [KC.ofK_inv, KC.ofK_ofNat] at y
  exact ((t i).times (t j)).times (.refl y)

lemma toMat {A B : Mat} (g : Twins r p A B) : Twins r p (castM A) (castM B) :=
  ⟨price_castM g.fst, price_castM g.snd, by rw [← map_sub]; exact price_castM g.step⟩

lemma tr {A B : KM} (g : Twins r p A B) : Twins r p Aᵀ Bᵀ :=
  ⟨fun i j => g.fst j i, fun i j => g.snd j i, fun i j => g.step j i⟩

end Twins

lemma light_axis {f} (g : Light f) {i j} (e : i = 1 ∨ j = 1) : f i j = 0 := by
  rcases e with rfl | rfl
  · exact g.axial _
  · rw [g.symm.apply, g.axial]

def scrub (a : K) := push (a^2) (Matrix.diagonal (dilWeight a⁻¹))

lemma scrub_val (a : K) (f i j) : scrub a f i j =
    ((a * dilWeight a⁻¹ i : K) : KC) * ((a * dilWeight a⁻¹ j : K) : KC) * f i j := by
  have e : castM (Matrix.diagonal (dilWeight a⁻¹)) =
      Matrix.diagonal (fun i => KC.ofK (dilWeight a⁻¹ i)) := by
    ext k l : 1
    by_cases k = l <;> simp [castM_val, *]
  rw [scrub, push_def, e, Matrix.diagonal_transpose, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, KC.ofK_pow, KC.ofK_mul, KC.ofK_mul]
  ring

lemma scrub_price {a : K} {r : ℝ} (n : 0 ≤ r) (z : a ≠ 0) (w : Price r a)
    {f : KM} (l : Light f) (p : Price 0 f) (c : KC) (A : K)
    (s : ∀ i j, i ≠ 3 → j ≠ 3 → Price r ((f - c • Plane.circ 1 A) i j)) :
    Price r (scrub a f - c • Plane.circ 1 A) := by
  intro i j
  rw [Matrix.sub_apply, scrub_val]
  by_cases e : i = 1 ∨ j = 1
  · rw [light_axis l e, light_axis (light_smul _ (circ_light ..)) e, mul_zero, sub_zero]
    exact .zero
  obtain ⟨u,v⟩ := not_or.mp e
  have d : ∀ k, k ≠ 1 → a * dilWeight a⁻¹ k = if k = 3 then a else 1 := by
    apply Plane.byFour <;> simp [dilWeight, z]
  rw [d i u, d j v]
  split <;> split
  · next hj =>
    rw [hj, Matrix.smul_apply, circ_three, smul_zero, sub_zero]
    exact ((w.ofK.mul w.ofK).mul (p i _)).mono (by linarith)
  · next hi _ =>
    rw [hi, KC.ofK_one, mul_one, Matrix.smul_apply, (circ_light ..).symm.apply j 3,
      circ_three, smul_zero, sub_zero]
    exact (w.ofK.mul (p _ _)).mono (by simp)
  · next hj =>
    rw [hj, KC.ofK_one, one_mul, Matrix.smul_apply, circ_three, smul_zero, sub_zero]
    exact (w.ofK.mul (p _ _)).mono (by simp)
  · next hi hj =>
    rw [KC.ofK_one, one_mul, one_mul]
    exact s i j hi hj

lemma wave_block (p : Plane) (n : Note) (X : K4) {i j} (a : i ≠ 3) (b : j ≠ 3) :
    p.wave n X i j = p.basis n X * Plane.circ n.spin (p.A (X 3)) i j := by
  have z : ∀ k, k ≠ 3 → ![0, 0, 0, (1:KC)] k = 0 := by
    apply Plane.byFour <;> simp
  simp only [Plane.wave, Plane.extend, Matrix.add_apply, Matrix.smul_apply, EE.sym,
    Matrix.of_apply, z _ a, z _ b, smul_eq_mul, mul_zero, zero_mul, add_zero]

end Glider

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

open J.Hermite
local notation "P" => k.base i

include h
variable {i} [ArcTheory]

local notation "R" => ω * 0.2

lemma twin_jac [TransferTheory] [FilterTheory] {u : K4} (m : Price 0 (k.across i (u 2))) :
    Twins R (-(7*γ)) (Jac (k.inward i) u) (k.beat i (u 3)) := by
  let z := u 2 - k.xSlot i
  let v := u - Pi.single 2 z
  have p : Price (ω * 0.4) z := by
    rw [Kiosk.across, scale_div_iff h.half_scale] at m
    exact m.mono (by xpay budget [h.fee_bounds])
  have b : v 2 = k.xSlot i := by simp [v,z]
  have d : Price (ω * 0.4) (u-v) := by
    rw [show u-v = _ from sub_sub_cancel ..]
    exact price_single p 2
  have c : u 3 = v 3 := by simp [v]
  rw [c, h.beat_eq b]
  have f := (h.inward_reg i).jac h.wide_zone
  exact ⟨f.price (h.zone_core m), f.price (h.zone_center b),
    (f.price_diff (h.zone_center b) d (by xpay budget [])).mono (by xpay budget [])⟩

variable [ElemTheory] [ModeTheory] {Λ : K} (paid : k.Paid Λ) {l} (t : Trial k i l)
include paid t
local notation "C" => k.chord i Λ l

lemma scrubbed (X) :
    Price R (scrub α (shed l X C) -
      (KC.phase (-toneOf l X) * (P).basis (firstNote l) X) • Plane.circ 1 ((P).A (X 3))) := by
  have g := (h.clean paid t.ground).light
  have q := h.laws paid t.ground
  refine scrub_price (by xpay budget []) (mon_pos _).ne'
    ((Price.mon _).mono (by xpay budget []))
    (light_smul _ ⟨g.sym X, g.row X⟩)
    (((Price.phase _).smul (q.price X)).mono (by simp)) _ _ ?_
  intro j n a b
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc (KC.phase _), ← mul_sub]
  have e := wave_block P (firstNote l) X a b
  rw [spin_up _ t.positive] at e
  rw [← e]
  exact ((Price.phase _).mul (q.column_close X j n)).mono (by xpay budget [])

variable [PlaneTheory] (b : Price (k.c.ω * 0.38) l.b)
include b

section
variable {u : K4} (m : Price 0 (k.across i (u 2)))
include m

local notation "X" => k.see i u
local notation "s₀" => u 3 / k.c.b.a
local notation "gaussian" => KC.exp (-l.q * blur P s₀ * k.across i (u 2) ^ 2)

lemma twin_scrub : Twins R 0 (scrub α (shed l X C))
    ((gaussian * hue P l s₀) • Plane.circ 1 ((P).A s₀)) := by
  have a := (h.twin_scalar t b m).smul ((h.twin_cup m (h.cup_A i)).circle)
  rw [add_zero] at a
  refine Twins.seed (by xpay budget []) a.snd ?_
  simpa only [sub_add_sub_cancel] using (h.scrubbed paid t X).add a.step0

lemma glint_core [TransferTheory] [FilterTheory] :
    Price (0.05 * ω) (k.leader i Λ l (u 2, u 3) - gaussian • k.pol i l (u 3)) := by
  have j := (h.twin_jac m).toMat
  have p := ((Twins.refl h.ann_sq.val.ofK).smul
    ((j.tr.mul (h.twin_scrub paid t b m)).mul j)).step
  have g := h.across_near i (m.mono (by xpay budget []))
  rw [leader, h.landing_at i false (h.chord_glow paid t.ground).flo
      (g.mono (by xpay budget [])), pol,
    show k.mount i false u = _ from (rfl : _ = k.backMetric i u),
    backMetric, size2, h.see_jac i (h.zone_core m), Matrix.transpose_mul,
    Matrix.diagonal_transpose, ← push_comp, ← smul_assoc, smul_eq_mul, ← map_smul]
  rw [push_def, castM_tr, Matrix.transpose_transpose]
  rw [push_def _ (k.beat i _)ᵀ, castM_tr, Matrix.transpose_transpose]
  exact p.mono (by xpay budget [])

end

lemma glint [TransferTheory] [FilterTheory] (x y : K) :
    Price (0.05 * ω) (k.leader i Λ l (x,y) -
      KC.exp (-l.q * k.rate i y * k.across i x ^ 2) • k.pol i l y) := by
  by_cases m : Price 0 (k.across i x)
  · exact h.glint_core paid t b (u := ![0,0,x,y]) m
  have a := h.landing_core i false (.inr rfl) (h.slot_trial paid t).tight
    (h.chord_glow paid t.ground) (z := (x,y))
  rw [neg_zero] at a
  have z : k.leader i Λ l (x,y) = 0 := not_ne_iff.mp (mt a m)
  rw [z, Kiosk.rate, h.blur_short t _ _ m, zero_smul, sub_zero]
  exact .zero

end Glider.Planted

/-! ## Widths and regularity -/

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

open J.Hermite
local notation "P" => k.base i

local notation "r" => k.c.gleamFee

include h

lemma cup_deck {f} (g : Cup γ f) {z} (e : k.c.DeckY z) (y) :
    f ((y+z)/k.c.b.a) = f (y/k.c.b.a) := by
  have t := (h.deckY _).mp e
  simpa [add_div, turn_price.ne_zero] using g.wrap (y/k.c.b.a) _ t

lemma cup_hol {f} (g : Cup γ f) (y) : Hol (fun s => f (s/k.c.b.a)) (disc r y) := by
  intro x a d
  apply g.hol (y/k.c.b.a)
  · simp only [div_eq_mul_inv]
    exact a.mul (.const _)
  · intro t m
    rw [mem_disc, ← sub_div, high_div_iff h.ann]
    exact (mem_disc.mp (d m)).mono (by xpay budget [h.fee_bounds])

section

variable [ArcTheory]

lemma beat_cost (y) : Price (-(7*γ)) (k.beat i y) :=
  (h.inward_reg i).price_jac (h.zone_heart i y)

lemma beat_deck {z} (e : k.c.DeckY z) (y) : k.beat i (y+z) = k.beat i y :=
  h.inward_same i (h.zone_heart i y)
    ⟨rfl, by simpa [heart]⟩

variable [TransferTheory] [FilterTheory]

lemma beat_hol (y) : Hol (k.beat i) (disc r y) := by
  intro x a d
  apply ((h.inward_reg i).jac h.wide_zone).hol _ (h.zone_heart i y)
  · unfold heart; zmove [a]
  · intro t m
    rw [mem_disc, high_pi_iff]
    apply byFour <;> simp only [heart, Pi.sub_apply, getFour, sub_self] <;> try exact .zero
    exact (mem_disc.mp (d m)).mono (by xpay budget [])

lemma lift_beat : Lifts (fun z : k.Stop × K => (k.beat z.1 z.2)ᵀ) := by
  have a : Lifts (fun z : k.Stop × K => k.heart z.1 z.2) := by
    unfold heart
    zmove [h.good.choose_spec.lift_x]; zside
  have b : Lifts (fun z : k.Stop × K => k.beat z.1 z.2) := by
    unfold beat
    zmove [h.lift_inward_jac, a]
    exact fun _ _ => ⟨trivial, h.zone_heart _ _⟩
  apply LiftsOn.matrix
  intro i j
  simp only [Matrix.transpose_apply]
  exact b.entry j i

omit [ArcTheory] in
lemma lift_rate : Lifts (Function.uncurry k.rate) :=
  (LiftsOn.id.fst.pair
    (LiftsOn.id.snd.div (.const _) (fun _ _ => h.ann.ne_zero))).post h.lift_blur

lemma lift_pol [PlaneTheory] [IntegrationTheory] [GenericAPI.FubiniTheory] :
    LiftsOn (fun z : k.Stop × Label × K => k.pol z.1 z.2.1 z.2.2) {z | z.2.1.q ≠ 0} := by
  unfold pol
  simp only [div_eq_mul_inv]
  apply LiftsOn.smul
  · zmove [h.lift_hue]; zside
  · apply lift_push (.const _)
    · zmove [h.lift_beat]; zside
    zmove [lift_circ, h.lift_A] <;> zside

end

variable [PlaneTheory]

lemma rate_good (y) : 0 < (k.rate i y).re ∧ Bright (k.rate i y).re := by
  let s := y / k.c.b.a
  have b := h.bounds i
  have d : Plane.Appreciable ((P).d s) := by
    rw [Plane.d, div_eq_mul_inv]
    exact (b.ξ_unit s).mul (b.ρ_unit s).inv
  rw [Kiosk.rate, blur, KC.mk_re]
  change 0 < (P).d s ^ 2 / 2 ∧ Bright ((P).d s ^ 2 / 2)
  refine ⟨div_pos (sq_pos_of_ne_zero d.ne) zero_lt_two, ?_⟩
  rw [bright_app, div_eq_mul_inv]
  exact (d.pow 2).mul app_two.inv

lemma rate_limited (y) : Limited (k.rate i y) := by
  let s := y / k.c.b.a
  obtain ⟨_, a⟩ := (h.rate_good i y).2.1
  have b := h.bounds i
  have t := (b.ρ.dif s).mul (app_two.mul (b.ρ_unit s)).inv.limited
  obtain ⟨_, g⟩ := (t.mul ((b.ξ.value s).pow 2)).neg
  rw [Kiosk.rate, blur, KC.mk_re] at a
  exact ⟨_, a.mk g⟩

variable [ArcTheory]

lemma rate_deck {z} (e : k.c.DeckY z) (y) :
    k.rate i (y+z) = k.rate i y := by
  unfold Kiosk.rate blur
  rw [h.cup_deck (h.cup_d i) e, h.cup_deck (h.cup_tilt i) e,
    h.cup_deck (h.cup_ξ i) e]

lemma rate_uniform [TransferTheory] [FilterTheory] : UniformZ r (k.rate i) := by
  refine ⟨((LiftsOn.const i).pair LiftsOn.id).post h.lift_rate, ?_⟩
  intro y x a d
  unfold Kiosk.rate blur
  simp only [div_eq_mul_inv _ (2:K)]
  exact (((h.cup_hol (h.cup_d i) y a d).pow 2).mul (.const _)).mk
    (((h.cup_hol (h.cup_tilt i) y a d).mul ((h.cup_hol (h.cup_ξ i) y a d).pow 2)).neg)

variable [ElemTheory] {i} {l} (t : Trial k i l)
include t

lemma pol_deck {z} (e : k.c.DeckY z) (y) :
    k.pol i l (y+z) = k.pol i l y := by
  unfold pol hue
  rw [h.cup_deck (h.cup_factor t) e, h.cup_deck (h.cup_yaw t) e,
    h.cup_deck (h.cup_A i) e, h.beat_deck i e]

omit [ElemTheory] in
lemma pol_price [ModeTheory] : Price (-r) (k.pol i l) :=
  fun y =>
    ((h.hue_unit t _).price.smul (price_push h.ann_sq.val
      (fun j n => h.beat_cost i y n j)
      (((Twins.refl («r» := 0) ((h.cup_A i).cost _))).circle.fst))).mono
        (by xpay budget [])

lemma pol_uniform [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericAPI.FubiniTheory] : UniformZ r (k.pol i l) := by
  refine ⟨?_, ?_⟩
  · zmove [h.lift_pol]
    exact fun _ _ => t.positive.ne'
  intro y x a d
  have f := h.cup_yaw t
  have g := (h.cup_hol f y a d).phase (fun _ _ => (f.cost _).sub (f.cost _))
  unfold pol
  refine (((h.cup_hol (h.cup_factor t) y a d).mul
    (.const (H 0 0))).smul g).smul' (arc_push (.const _)
      (fun j m => h.beat_hol i y a d m j) ?_)
  have u := h.cup_hol (h.cup_A i) y a d
  have v : Arc (fun z => Plane.pol 1 ((P).A (x z / k.c.b.a))) := by
    unfold Plane.pol; zmove [u]
  simp only [Plane.circ, div_eq_mul_inv _ (2:KC)]
  exact fun j m => ((v j).mul (v m)).mul (.const _)

end Glider.Planted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
