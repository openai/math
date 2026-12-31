module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapSob
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Primary interaction fees

Reflecting proof, ADS §H. Evaluate the leading membrane table for
primary carriers, including under chamber motions. The Hartree part
at opposite crossings contributes a fee independent of pose; we
can afford it (compared with the large logarithm). The same term
gives the additional log under chamber dilation, exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem Pack

-- Shared assumptions throughout these internal lemmas.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [KIPTheory]
  [PoseTheory] [UniformPair] [QuadTheory] [SobTheory] [CLogTheory]

open Pose PoseTheory

/-! ## Chamber motions -/

/-- Parameters of a chamber motion. Translation `t`; dilation `a` about
the chamber center. -/
structure Shift where
  a : Chamber → K
  t : Chamber → K

namespace Shift

def move (s : Shift) (p : Pose) (e : Side) : Wrap :=
  ⟨p.T e.1 + s.t e.1, s.a e.1 * beta e, f e / s.a e.1⟩

instance : Zero Shift := ⟨⟨1, 0⟩⟩

lemma move_zero (p : Pose) (e : Side) : (0 : Shift).move p e = Wrap.atPose p e := by
  change Wrap.mk (_ + 0) (1 * _) (_ / 1) = _
  rw [add_zero, one_mul, div_one]
  rfl

structure Valid (s : Shift) : Prop where
  a (i) : High 0 (s.a i - 1)
  t (i) : High 0 (s.t i)

lemma zero : Valid 0 := by
  refine ⟨fun _ => ?_, fun _ => High.zero⟩
  change High _ (1 - (1:K))
  rw [sub_self]
  exact .zero

namespace Valid
variable {s : Shift} (h : s.Valid)
include h

lemma price (i) : ExactPrice 0 (s.a i) := by simpa using ExactPrice.one.add (h.a i)

lemma pos (i) : 0 < s.a i := by
  have t := (h.a i).abs_lt_mon
  rw [mon_zero, abs_lt] at t
  simpa using lt_sub_iff_add_lt.mp t.1

lemma stamp (p : Pose) (e) : (s.move p e).g = poseStamp e := by
  funext
  dsimp [move, Wrap.g, poseStamp]
  rw [mul_comm (s.a _), mul_assoc, mul_div_cancel₀ _ (h.pos _).ne']

lemma valid {p : Pose} (hp : p.Valid) (e) : (s.move p e).Valid where
  τ := (Wrap.pose_valid hp e).τ.add (h.t _).price
  β := by dsimp only [move]; zprice [h.price e.1, beta_price e]
  f := by dsimp only [move]; zprice [h.price e.1, f_price e]
  pos := div_pos (f_pos e) (h.pos _)
  ω := by
    rw [← Wrap.stamp _ 0, h.stamp]
    dsimp only [poseStamp]
    rw [mul_div_assoc, f_eq]
    exact omega_int e

lemma gap {p : Pose} (hp : p.Valid) {e e' : Side} (ne : e.1 ≠ e'.1) :
    ExactPrice 0 ((s.move p e).τ - (s.move p e').τ) := by
  dsimp only [move]
  rw [add_sub_add_comm]
  exact (T_apart hp ne).add ((h.t _).sub (h.t _))

lemma opp {p : Pose} (hp : p.Valid) (e e') :
    (s.move p e).bowl.Opp (s.move p e').bowl ↔ e.1 = e'.1 ∧ e ≠ e' := by
  constructor
  · rintro ⟨ht, hb⟩
    constructor
    · by_contra n
      exact (h.gap hp n).ne_zero (sub_eq_zero.mpr ht)
    · rintro rfl
      exact (h.valid hp e).β.ne_zero (neg_eq_self.mp hb.symm)
  · rcases e with ⟨i, x⟩
    rcases e' with ⟨j, y⟩
    rintro ⟨(rfl : i = j), hn⟩
    refine ⟨rfl, ?_⟩
    cases x <;> cases y <;> first | exact (hn rfl).elim | simp [move, Wrap.bowl, beta]

lemma freq_gap (p : Pose) {e e'} (ne : e ≠ e') :
    ExactPrice 0 ((s.move p e).f - (s.move p e').f) := by
  have t (i) : High 0 (f i - (s.move p i).f) := by
    dsimp only [move]
    rw [sub_div' (h.price i.1).ne_zero, ← mul_sub_one]
    zprice [f_price i, h.a i.1, h.price i.1]
  convert (f_apart ne).sub ((t e).sub (t e')) using 1
  abel

lemma line_ne {p : Pose} (hp : p.Valid) {e e'} (ne : e ≠ e') :
    (s.move p e).line ≠ (s.move p e').line := by
  intro g
  have ee : e.1 = e'.1 := by
    by_contra n
    exact (h.gap hp n).ne_zero (sub_eq_zero.mpr (congr_arg Line.τ g))
  have b : (s.move p e).β = (s.move p e').β := congr_arg Line.β g
  exact (h.valid hp e').β.ne_zero <| neg_eq_self.mp <|
    (((h.opp hp e e').mpr ⟨ee, ne⟩).2).symm.trans b

/-- Normalization changes under movement. -/
lemma D (p : Pose) (e) (ψ) :
    (s.move p e).bowl.D ψ = (poseBowl p e).D ψ := by
  dsimp only [move, Wrap.bowl, Bowl.D, poseBowl]
  congr 1
  rw [abs_mul, abs_of_pos (h.pos _)]
  rw [mul_comm (s.a _), mul_assoc, mul_div_cancel₀ _ (h.pos _).ne']

lemma std (p : Pose) (e) (u : Mem.Pattern KC) :
    (s.move p e).bowl.std u = (K.sqrt (s.a e.1))⁻¹ • (poseBowl p e).std u := by
  funext ψ
  simp only [Pi.smul_apply, Bowl.std, h.D, smul_smul]
  dsimp only [move, Wrap.bowl, poseBowl]
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ (K.sqrt_pos.mpr (h.pos _)).ne', ← K.sqrt_mul (h.pos _).le,
    mul_div_cancel₀ _ (h.pos _).ne']

end Valid
end Shift

/-! ## Averaging a trap -/

namespace Toll

def avg (s t z : K) (w v u : Orbital) : Orbital :=
  fun y => ∫ᶻ x, (1-K.cos x) • logTrap s t (z*x/2) w v u y ∂circleZ

lemma circle_avg (F : K → Orbital)
    (hb : ∀ t ∈ circleZ.set, Band 0 (F t))
    (hl : LiftsOn (Function.uncurry F) (circleZ.set ×ˢ Set.univ)) :
    Band 0 (fun y => ∫ᶻ x, F x y ∂circleZ) ∧
    ∃ t, knorm2 (fun y => ∫ᶻ x, F x y ∂circleZ) ≤ knorm2 (F t) := by
  have hn : circleZ.set.Nonempty := by
    rw [circleZ_set, Set.nonempty_Icc]
    exact mul_nonneg (by norm_num) K.pi_pos.le
  have hi := phaseBand_integralZ hb hl
    ⟨_, circleZ.compact_set, .rfl, fun _ _ _ h _ => h⟩
  have h := liftsOn_sob hl hb 0
  obtain ⟨t, ht, max⟩ := circleZ.compact_set.exists_isMaxOn hn h
  refine ⟨hi, t, ?_⟩
  rw [← sob_zero hi.softZ, ← sob_zero (hb t ht).softZ]
  refine (sob_integral_le hl hb 0).trans ?_
  have e := integralZ_mono h.integrableZ
    (LiftsOn.const (sob 0 (F t))).integrableZ (fun _ hx => max hx)
  rw [integralZ_const, circleZ_mass, one_smul] at e
  exact e

lemma band_avg {w v u : Orbital} {s t : K}
    (hw : Band 0 w) (hv : Band 0 v) (hu : Band 0 u)
    (hs : ExactPrice 0 s) (ht : ExactPrice 0 t) (z) :
    Band 0 (avg s t z w v u) ∧
    ∃ θ, knorm2 (avg s t z w v u) ≤ 2 * knorm2 (logTrap s t θ w v u) := by
  have b := band_logTrapβ hw hv hu le_rfl le_rfl hs.ne_zero ht.ne_zero (hs.div ht).price []
  have l {w : Orbital} (hw : Band 0 w) :
      LiftsOn (Function.uncurry fun _ => w) (circleZ.set ×ˢ Set.univ) :=
    hw.lifts.comp (.snd .id) (fun _ _ => trivial)
  have lift := liftsOn_logTrapβ (l hw) (l hv) (l hu) (.const s) (.const t)
    (.div (.mul (.const z) .id) (.const 2) (fun _ _ => two_ne_zero))
    (fun _ _ => hw) (fun _ _ => hv) (fun _ _ => hu)
    (fun _ _ => hs.ne_zero) (fun _ _ => ht.ne_zero) (fun _ _ => (hs.div ht).price) []
  obtain ⟨band, x, hx⟩ := circle_avg
    (fun x => (1-K.cos x) • logTrap s t (z*x/2) w v u)
    (fun x _ => (b (z*x/2)).const_smul (1 - K.cos x))
    (((LiftsOn.const 1).sub (.cos (.fst .id))).smul lift)
  refine ⟨band, z*x/2, hx.trans ?_⟩
  rw [knorm2_smulK]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by
    simpa [one_add_one_eq_two] using add_le_add (le_of_eq (abs_one (α := K))) (K.abs_cos_le_one x)))
    (knorm2_nonneg _)

lemma avg_mul {w v u : Orbital} {s t a : K}
    (hw : Band 0 w) (hv : Band 0 v) (hu : Band 0 u)
    (hs : s ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (z) :
    avg (a*s) (a*t) z w v u =
      avg s t z w v u + K.log a • kip2 v w • u := by
  funext y
  rw [Pi.add_apply]
  simp only [avg, logTrap_mul hw.softZ hv.softZ hu.softZ hs ht ha, Pi.add_apply,
    smul_add, integralZ_add]
  exact congrArg (_ + ·) (hit_const _ 0)

lemma avg_smul (s t z a b : K) (w v u : Orbital) :
    avg s t z (b • w) (b • v) (a • u) =
      b • b • a • avg s t z w v u := by
  funext y
  simp only [avg, ← logTrapβ_nil, logTrapβ_smulK_w, logTrapβ_smulK_v, logTrapβ_smulK_u,
    Pi.smul_apply, ← integralZ_smul]
  refine integralZ_congr fun x _ => ?_
  simp only [smul_smul]
  congr 1
  ring

lemma avg_sub (s t z : K) (w v u w' v' u' : Orbital) :
    avg s t z w v u - avg s t z w' v' u' =
      avg s t z (w-w') v u + avg s t z w' (v-v') u + avg s t z w' v' (u-u') := by
  funext y
  simp only [avg, ← logTrapβ_nil, ← logTrapβLinear_apply, map_sub,
    LinearMap.sub_apply, Pi.sub_apply, Pi.add_apply, smul_sub, integralZ_sub]
  abel

structure Bound (q : ℝ) (u : Orbital) : Prop where
  band : Band 0 u
  price : Price q (knorm2 u)

lemma Bound.of {q u} (hb : Band 0 u) (hp : Price q u) : Bound q u :=
  ⟨hb, by simpa only [mul_zero, zero_div, sub_zero] using hb.price_knorm2 hp⟩

lemma Bound.price_val {q u} (hu : Bound q u) : Price q u := by
  simpa only [mul_zero, zero_div, sub_zero] using hu.band.price_of_price_knorm2 hu.price

lemma Bound.add {q u v} (hu : Bound q u) (hv : Bound q v) : Bound q (u+v) :=
  .of (hu.band.add hv.band) (hu.price_val.add hv.price_val)

lemma Bound.kip {p q u v} (hu : Bound p u) (hv : Bound q v) :
    Price (p+q) (kip2 u v) := by
  apply price_norm_iff.mp
  refine (hu.price.mul hv.price).of_abs_le ?_
  rw [abs_of_nonneg (KC.abs_nonneg _)]
  exact (hu.band.integrableZ.kip2_abs_le hv.band.integrableZ).trans (le_abs_self _)

lemma Bound.average {p q r w v u s t} (hw : Bound p w) (hv : Bound q v) (hu : Bound r u)
    (hs : ExactPrice 0 s) (ht : ExactPrice 0 t) (z) :
    Bound (p+q+r) (avg s t z w v u) := by
  obtain ⟨b, θ, hθ⟩ := band_avg hw.band hv.band hu.band hs ht z
  have h := price_knorm2_logTrap hw.band.softZ hv.band.softZ hu.band.softZ
    hs.ne_zero ht.ne_zero hw.price hv.price hu.price θ
  refine ⟨b, Price.of_abs_le (b := 2 * knorm2 (logTrap s t θ w v u)) ?_ ?_⟩
  swap
  · rw [abs_of_nonneg (knorm2_nonneg _)]
    exact hθ.trans (le_abs_self _)
  zprice [h]

structure Near (u v : Orbital) : Prop where
  left : Bound 0 u
  right : Bound 0 v
  diff : Bound Wrap.scale (u-v)

lemma Near.kip {u u' v v'} (hu : Near u u') (hv : Near v v') :
    Price Wrap.scale (kip2 u v - kip2 u' v') := by
  rw [← sub_add_sub_cancel (kip2 u v) (kip2 u' v), ← kip2_sub_left, ← kip2_sub_right]
  exact .add (by simpa using hu.diff.kip hv.left) (by simpa using hu.right.kip hv.diff)

lemma Near.average {w v u w' v' u' s t} (hw : Near w w') (hv : Near v v') (hu : Near u u')
    (hs : ExactPrice 0 s) (ht : ExactPrice 0 t) (z) :
    Near (avg s t z w v u) (avg s t z w' v' u') where
  left := by simpa using hw.left.average hv.left hu.left hs ht z
  right := by simpa using hw.right.average hv.right hu.right hs ht z
  diff := by
    rw [avg_sub]
    refine .add (.add ?_ ?_) ?_
    · simpa using hw.diff.average hv.left hu.left hs ht z
    · simpa using hw.right.average hv.diff hu.left hs ht z
    · simpa using hw.right.average hv.right hu.diff hs ht z

end Toll

/-! ## Fixed fees -/

namespace Toll
open scoped ZoomCalc.KGrow

def sign (e : Side) := (poseBowl 0 e).sign
def breadth (e : Side) := (poseBowl 0 e).width 0

lemma breadth_tame (e : Side) : breadth e ≐ₖ[Mem.haze] 1 := by
  have hb : beta e ≐ₖ 1 := by
    have q := (beta_price e).ne_zero
    unfold beta R at *
    split_ifs at q ⊢ <;> kgrow [q]
  have hs : slip ≐ₖ[Mem.haze] 1 := by
    kgrow [slip_pos, haze_slip_inv, slip_large 1]
  have hh : High 0 (f e - aim e) := (f_err e).high (by price [])
  have ha : aim e ≐ₖ f e := by kgrow [hh, f_price e]
  have hf : f e ≐ₖ[Mem.haze] 1 := by
    unfold aim at ha
    split at ha <;> kgrow [ha, hs, f_pos e]
  dsimp only [breadth, Bowl.width, Bowl.D, poseBowl]
  kgrow [hb, hf, f_pos e]

lemma breadth_price (e : Side) : ExactPrice 0 (breadth e) := by kgrow [breadth_tame e]

open Wave.Mem.UniformPair

lemma low (e : Side) : LowTame (u e) := by
  have h := schwartzCap_iff_sob.mp (tame e)
  exact schwartzCap_iff_sob.mpr ⟨h.1, fun j => (h.2 j).mono (Ultra.Budget.base_le _)⟩

lemma haze_norm {v : Orbital} (hv : LowTame v) : knorm2 v ≲ₖ[Mem.haze] 1 :=
  sob_zero hv.band.softZ ▸ (schwartzCap_iff_sob.mp hv).2 0

lemma bound (e : Side) : Bound 0 (u e) :=
  ⟨(tame e).band, Mem.haze_price (haze_norm (low e))⟩

def state (e e' : Side) : Orbital :=
  avg (breadth e) (breadth e') (sign e) (u e') (u e') (u e)

/-- Fee for the opposite pair, defined on all pairs. -/
def fee (e e' : Side) : K := -1/2 - (kip2 (u e) (state e e')).re

lemma tame_fee (e e' : Side) : fee e e' ≲ₖ[Mem.haze] 1 := by
  obtain ⟨b, θ, h⟩ := band_avg (tame e').band (tame e').band (tame e).band
    (breadth_price e) (breadth_price e') (sign e)
  have hh := haze_norm (lowTame_logTrapβ (low e') (low e') (low e)
    (breadth_tame e) (breadth_tame e') [] θ)
  rw [logTrapβ_nil] at hh
  unfold fee state
  have k := (tame e).band.integrableZ.kip2_abs_le b.integrableZ
  kgrow [k, h, hh, haze_norm (low e), knorm2_nonneg (u e)]

lemma fee_ok : FeeOK fee := by
  intro e e'
  rw [logPlume_eq]
  kgrow [tame_fee e e', show 0 < 1-a₀ by price []]

/-! ## Flat table evaluation -/

lemma mean_eq (a b : Bowl) (h : ¬ a.Opp b) :
    flatMean plume a b = pair (a.τ - b.τ) (a.β + b.β) := by
  have H : (a.span b)^2 = (a.τ - b.τ)^2 + (a.β + b.β)^2 := by
    rw [Bowl.span, K.sq_sqrt (by positivity), add_comm]
  rw [flatMean, ite_eq_right h, pair, ← H, K.log_pow, div_pow]
  push_cast
  ring

lemma mean_price (a b : Bowl) : Price 0 (flatMean plume a b) := by
  have hp (t r : K) : Price 0 (pair t r) := by
    have h : Price 0 (t^2 / (t^2 + r^2)) := by kgrow []
    unfold pair
    zprice [h, Price.log (t^2+r^2), Price.log 2]
  by_cases h : a.Opp b
  · rw [flatMean, ite_eq_left h]; zprice [Price.log plume]
  · rw [mean_eq _ _ h]; exact hp ..

def table (a b : Wrap) (v w : Orbital) : K :=
  (flatEntry plume a.bowl b.bowl (fun _ => v) (fun _ => w) (fun _ => v) (fun _ => w)).re

open Classical in
lemma table_eq (a b : Wrap) (v w : Orbital) :
    table a b v w =
      flatMean plume a.bowl b.bowl * (kip2 w w * kip2 v v).re -
      if a.bowl.Opp b.bowl then
        (kip2 v (avg (a.bowl.width 0) (b.bowl.width 0) a.bowl.sign w w v)).re
      else 0 := by
  have m : stdM (fun _ => w) (fun _ => w) = fun _ => kip2 w w := rfl
  have t (ψ) : trap a.bowl b.bowl (fun _ => w) (fun _ => w) ψ v =
      avg (a.bowl.width 0) (b.bowl.width 0) a.bowl.sign w w v := rfl
  simp only [table, flatEntry, flatRate, m, t, flatDelay_const, integralZ_const, circleZ_mass,
    one_smul, kip2_sub_right, kip2_smul_right, smul_mul_assoc, KC.sub_re, KC.smul_re]
  split
  · rfl
  · rw [kip2_zero_right, KC.zero_re]

lemma table_smul (a b : Wrap) (v w : Orbital) (x y : K) :
    table a b (x • v) (y • w) = x^2 * y^2 * table a b v w := by
  rw [table_eq, table_eq, avg_smul]
  split_ifs <;> simp only [kip2_real_left, kip2_real_right, smul_mul_assoc, mul_smul_comm, KC.smul_re] <;> ring

lemma table_lip {a b : Wrap}
    (ha : ExactPrice 0 (a.bowl.width 0)) (hb : ExactPrice 0 (b.bowl.width 0))
    {v v' w w'} (hv : Near v v') (hw : Near w w') :
    Price Wrap.scale (table a b v w - table a b v' w') := by
  have mul_sub_mul (x y z t : KC) : x*y-z*t = x*(y-t)+(x-z)*t := by ring
  rw [table_eq, table_eq, sub_sub_sub_comm, ← mul_sub, ← KC.sub_re, mul_sub_mul]
  refine .sub (by
    zprice [mean_price a.bowl b.bowl, hv.kip hv, hw.kip hw,
      hv.right.kip hv.right, hw.left.kip hw.left]) ?_
  split
  · rw [← KC.sub_re]
    exact (hv.kip (hw.average hw hv ha hb _)).re
  · rw [sub_zero]; exact .zero

variable {s : Shift} (h : s.Valid)
include h

lemma move_sign (p : Pose) (e) : (s.move p e).bowl.sign = sign e := by
  dsimp [Shift.move, Bowl.sign, sign, Wrap.bowl, poseBowl]
  rw [abs_mul, abs_of_pos (h.pos _), mul_div_mul_left _ _ (h.pos _).ne']

lemma move_width (p : Pose) (e) :
    (s.move p e).bowl.width 0 = s.a e.1 * breadth e := by
  rw [Bowl.width, h.D]
  change |s.a e.1 * beta e| / _ = _
  rw [abs_mul, abs_of_pos (h.pos _), mul_div_assoc]
  rfl

lemma move_price (p : Pose) (e) : ExactPrice 0 ((s.move p e).bowl.width 0) := by
  rw [move_width h]
  zprice [h.price e.1, breadth_price e]

lemma table_unit_opp {p : Pose} (hp : p.Valid) (e e')
    (o : e.1 = e'.1 ∧ e ≠ e') :
    table (s.move p e) (s.move p e') (u e) (u e') =
      logPlume + fee e e' - K.log (s.a e.1) := by
  have o' := (h.opp hp e e').mpr o
  rw [table_eq, unit, unit, one_mul, KC.one_re, mul_one, ite_eq_left o', flatMean, ite_eq_left o',
    move_sign h, move_width h, move_width h, ← o.1,
    avg_mul (tame e').band (tame e').band (tame e).band
      (breadth_price e).ne_zero (breadth_price e').ne_zero (h.pos _).ne',
    unit, one_smul, kip2_add_right, kip2_real_right, unit, KC.add_re, KC.smul_re, KC.one_re,
    logPlume, fee, state]
  ring

def target (p : Pose) (e : Side) : Orbital :=
  K.sqrt (p.energy e / 2) • u e

omit h in
lemma target_bound {p : Pose} (hp : p.Valid) (e) :
    Bound 0 (target p e) := by
  have h : Price (0/2) (K.sqrt (p.energy e/2)) := Price.sqrt (by zprice [energy_price hp e])
  rw [target]
  refine ⟨(tame e).band.const_smul (K.sqrt (p.energy e / 2)), ?_⟩
  rw [knorm2_smulK]
  zprice [h, (bound e).price]

omit h in
lemma near_target {p : Pose} (hp : p.Valid) {e v}
    (hb : Band 0 v) (hd : Price Wrap.scale (v - target p e)) :
    Near v (target p e) := by
  have d := target_bound hp e
  exact ⟨.of hb (by
    simpa using (hd.mono (by unfold Wrap.scale; price [])).add d.price_val),
    d, .of (hb.sub d.band) hd⟩

lemma table_target {p : Pose} (hp : p.Valid) (e e') :
    (s.a e.1)⁻¹ * (s.a e'.1)⁻¹ *
      table (s.move p e) (s.move p e') (target p e) (target p e') =
    pairCost fee p s.a s.t e e' / 4 := by
  have non (e) : 0 ≤ p.energy e / 2 := (half_pos (energy_pos hp e)).le
  rw [target, target, table_smul, K.sq_sqrt (non e), K.sq_sqrt (non e')]
  dsimp only [pairCost]
  split_ifs with o
  · rw [table_unit_opp h hp e e' o]
    ring

  · have o' := mt (h.opp hp e e').mp o
    rw [table_eq, unit, unit, one_mul, KC.one_re, mul_one, ite_eq_right o', sub_zero, mean_eq _ _ o']
    dsimp only [Shift.move, Wrap.bowl]
    ring

def Factors (p : Pose) (e : Side) (v : Mem.Pattern KC) : Prop :=
  ∃ v₀, Near v₀ (target p e) ∧ (poseBowl p e).std v = fun _ => v₀

/-- Evaluation of a matched-helicity entry in the membrane table, up to
natural-width error. Inputs `v`, `w` are physical packet envelopes held
fixed under chamber motion. -/
lemma estimate {p : Pose} (hp : p.Valid) (e e') {v w}
    (hv : Factors p e v) (hw : Factors p e' w) :
    let a := (s.move p e).bowl
    let b := (s.move p e').bowl
    let v' := a.std v
    let w' := b.std w
    Price Wrap.scale
      ((flatEntry plume a b v' w' v' w').re - pairCost fee p s.a s.t e e' / 4) := by
  obtain ⟨v₀, hv, ev⟩ := hv
  obtain ⟨w₀, hw, ew⟩ := hw
  dsimp only
  rw [h.std, h.std, ev, ew, ← table_target h hp]
  change Price _ (table (s.move p e) (s.move p e')
    ((K.sqrt (s.a e.1))⁻¹ • v₀) ((K.sqrt (s.a e'.1))⁻¹ • w₀) - _)
  rw [table_smul, inv_pow, inv_pow, K.sq_sqrt (h.pos _).le, K.sq_sqrt (h.pos _).le, ← mul_sub]
  zprice [h.price e.1, h.price e'.1, table_lip (move_price h p e) (move_price h p e') hv hw]

end Toll

/-! ## Flat action

First reduce to finite sums of ordered elements.
-/

lemma sat_zero (e) : satDeg (poseLabel e) = 0 := satDeg_eq_zero.mpr (Wrap.label_zero e)

lemma pose_sum {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (f : Word → B) (hf : ∀ v, v ∉ Set.range poseLabel → f v = 0) :
    integralZ gridZ f = ∑ e, f (poseLabel e) := by
  classical
  let g (e : Side) (v : Word) := if poseLabel e = v then f v else 0
  calc
    _ = ∫ᶻ v, ∑ e, g e v ∂gridZ := by
      refine integralZ_congr fun v _ => ?_
      by_cases hv : v ∈ Set.range poseLabel
      · obtain ⟨e, rfl⟩ := hv
        simp [g, Wrap.label_injective.eq_iff]
      · simp [g, hf v hv]
    _ = _ := by
      rw [integralZ_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have it : CartInt (poseLabel e) := cartInt_pi.mpr fun i =>
        cartInt_k.mpr ((Wrap.short e).int i)
      rw [gridZ_eq_single it (fun _ _ h => ite_eq_right (Ne.symm h))]
      exact ite_eq_left rfl

def SparseCopy (x : Sheaf) : Prop :=
  ∀ v, v ∉ Set.range poseLabel → x v = 0

namespace SparseCopy

variable {x : Sheaf} (hx : SparseCopy x)
include hx

lemma pair (lam) (y) :
    budPair lam y x =
      ∑ e, 2 * (kip2 (x (poseLabel e)) (y (poseLabel e))).re := by
  rw [budPair, pose_sum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [sat_zero, pow_zero, one_mul, ← kip2_conj_symm, KC.conj_re]
  · intro w hw
    rw [hx w hw, kip2_zero_right, KC.zero_re, mul_zero, mul_zero]

lemma off {u v e : Side} (hu : u ≠ e) (hv : v ≠ e) :
    x (poseLabel u + poseLabel v - poseLabel e) = 0 := by
  apply hx
  rintro ⟨i, eq⟩
  have q := congrFun eq (clr e)
  rw [Pi.sub_apply, Pi.add_apply, Wrap.label_off u (clr_injective.ne hu.symm),
    Wrap.label_off v (clr_injective.ne hv.symm), Wrap.label_clr] at q
  by_cases h : i = e
  · rw [h, Wrap.label_clr] at q; norm_num at q
  rw [Wrap.label_off i (clr_injective.ne (Ne.symm h))] at q; norm_num at q

local notation "ℓ" => poseLabel

lemma packet (e : Side) :
    afG 0 x (ℓ e) =
    ∑ u, ∑ v, af 0 (x (ℓ u)) (x (ℓ v)) (x (ℓ u + ℓ v - ℓ e)) := by
  have l (a b) : af 0 0 a b = 0 := by simpa using af_smul_fst 0 0 a a b
  have r (a b) : af 0 a 0 b = 0 := by simpa using af_smul_snd 0 0 a a b
  funext z
  simp only [afG, afLog, Finset.sum_apply]
  rw [pose_sum]

  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [pose_sum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have s : satDeg (ℓ u + ℓ v - ℓ e) = 0 := satDeg_eq_zero.mpr (by simp [Wrap.label_zero])
      simp [afGap, sat_zero, s]
    · intro w hw; rw [hx w hw, r, Pi.zero_apply, smul_zero]
  · intro w hw; simp only [hx w hw, l, Pi.zero_apply, smul_zero, integralZ_zero]

variable [AFTheory]

lemma ordered (he : ∀ e, ess (x (ℓ e))) (e : Side) :
    afG 0 x (ℓ e) =
    ∑ u, ∑ v, afOrder 0 (x (ℓ u)) (x (ℓ v)) (x (ℓ u + ℓ v - ℓ e)) := by
  let g (u v : Side) := afOrder 0 (x (ℓ u)) (x (ℓ v)) (x (ℓ u + ℓ v - ℓ e))
  calc
    _ = ∑ u, ∑ v, (2:KC)⁻¹ • (g u v + g v u) := by
      rw [hx.packet]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [af_eq_order (he _) (he _)]
      unfold g; rw [add_comm (ℓ u)]
    _ = ∑ u, ∑ v, g u v := by
      have h : ∑ u, ∑ v, g v u = ∑ u, ∑ v, g u v := Finset.sum_comm
      simp only [← Finset.smul_sum, Finset.sum_add_distrib, h]
      rw [←two_smul KC, inv_smul_smul₀ two_ne_zero]

lemma action (he : ∀ e, ess (x (ℓ e)))
    (hz : ∀ u v, u ≠ v → afO 0 (x (ℓ u)) (x (ℓ v)) (x (ℓ v)) (x (ℓ u)) = 0) :
    afAction 0 x =
      (∑ e, ∑ v, (afO 0 (x (ℓ e)) (x (ℓ v)) (x (ℓ e)) (x (ℓ v))).re) / 2 := by
  have g (e : Side) : kip2 (x (ℓ e)) (afG 0 x (ℓ e)) =
      ∑ v, afO 0 (x (ℓ e)) (x (ℓ v)) (x (ℓ e)) (x (ℓ v)) := by
    simp only [hx.ordered he, kip2_sum_right]
    rw [Finset.sum_eq_single e]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [add_sub_cancel_left]; rfl
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases h : v = e
      · rw [h, add_sub_cancel_right]
        exact hz u e hu
      · have z (a b) : afOrder 0 a b 0 = 0 := by simpa using afOrder_smul_thd 0 0 a b b
        rw [hx.off hu h, z, kip2_zero_right]
    · simp
  simp only [afAction, hx.pair, g, KC.re_sum, ← Finset.mul_sum]
  ring

end SparseCopy

/-! ## Evaluating under chamber motions -/

variable [AFTheory] [WeaveTheory] [Kinematics]
open Wrap (scale)

structure Setpiece where
  p : Pose
  u : Side → Sheets

namespace Setpiece

variable (c : Setpiece)

abbrev ruling (s : Shift) (e) := s.move c.p e

def leaf (s : Shift) (e : Side) (j : Fin 2) : Mem.Leaf :=
  ⟨(c.ruling s e).line, j, (c.ruling s e).g, c.u e j⟩

def wing (s : Shift) (e : Side) (j k : Fin 2) : Mem.Wing :=
  ⟨(c.ruling s e).line, (c.ruling s e).g, j, k, c.u e j, c.u e k⟩

def fold (s : Shift) (e e' : Side) (j j' k k' : Fin 2) : Mem.Fold :=
  ⟨c.wing s e j k, c.wing s e' j' k'⟩

def cost (s : Shift) : K :=
  (∑ e, ∑ e', ∑ j, ∑ j', ∑ k, ∑ k',
      ((c.fold s e e' j j' k k').cut .flat plume).re) / 2

def Ideal : Prop :=
  ∀ e j, Toll.Factors c.p e (c.u e j)

structure Valid : Prop where
  pose : c.p.Valid
  web (e j) : Web scale 0 0 (c.u e j)
  price : Price 0 c.u
  const (e j ψ) : c.u e j ψ = c.u e j 0

lemma margin : Margin scale 0 plume where
  pos := plume_pos
  price := plume_price
  nonneg := le_rfl
  small := by simpa using Wrap.scale_pos
  margin := by simpa [floss] using Wrap.scale_pos

lemma woven : Woven scale 0 plume .flat :=
  WeaveTheory.woven margin .flat

namespace Valid

variable {c} (h : c.Valid) {s : Shift} (hs : s.Valid)
include h hs

lemma freq (e j ψ) : (c.leaf s e j).f ψ = (c.ruling s e).f :=
  mul_div_cancel_left₀ _ (hs.valid h.pose e).β.ne_zero

lemma bowl (e j k) : (c.wing s e j k).bowl = (c.ruling s e).bowl :=
  Bowl.ext rfl rfl (funext (h.freq hs e j))

lemma easy (e j) : (c.leaf s e j).Easy scale 0 plume := by
  have r := hs.valid h.pose e
  refine {carrier := {valid := r.line, ribbon := Ribbon.const _, wind := (r.tuned Wrap.width).wind,
                       lip := ?_, freq := ?_}
          web := ?_
          amp := ?_}
  · intro ψ; dsimp only [leaf]; unfold Wrap.g; rw [difZ_const]; exact .zero
  · intro ψ; change Freq 0 ((c.leaf s e j).f ψ); rw [h.freq hs]
    exact ⟨r.pos, by rw [neg_zero]; exact r.f.price, r.f.low⟩
  · rw [add_zero]; exact h.web e j
  · rw [neg_zero]; exact h.price e j

lemma geometry (e e') : (c.ruling s e).line.With (c.ruling s e').line where
  frame := rfl
  cases_geom := by
    by_cases i : e = e'
    · subst e'; exact .inl rfl
    right
    by_cases j : e.1 = e'.1
    · exact .inl ((hs.opp h.pose e e').mpr ⟨j, i⟩)
    exact .inr (hs.gap h.pose j)

lemma folder (e e' j j' k k') : (c.fold s e e' j j' k k').Easy scale 0 plume :=
  ⟨h.geometry hs e e',
   ⟨h.easy hs e j, h.easy hs e k⟩, ⟨h.easy hs e' j', h.easy hs e' k'⟩⟩

lemma exchange {e e'} (ne : e ≠ e') (j j' k k') :
    Fabric.entry .flat plume (c.leaf s e j) (c.leaf s e' j') (c.leaf s e' k) (c.leaf s e k') = 0 := by
  have gap (ψ) : Low 0 ((c.leaf s e j).f ψ - (c.leaf s e' k).f ψ) := by
    rw [h.freq hs, h.freq hs]; exact (hs.freq_gap _ ne).low
  exact woven.split ⟨h.easy hs e j, h.easy hs e' j', h.easy hs e' k, h.easy hs e k', gap⟩
    (h.geometry hs e e') (.inr rfl) (.inr rfl) (.inl rfl) (.inl (hs.line_ne h.pose ne.symm))

lemma render (e) : ess ((c.ruling s e).render (c.u e)) := by
  have cut (j) : CutWeb scale scale scale (c.u e j) := by
    simpa only [CutWeb, sub_self, two_mul] using h.web e j
  exact (((hs.valid h.pose e).tunedPair Wrap.width).render_tube cut).ess

omit h hs in
lemma afO_sum (a b d f : Fin 2 → Rad) :
    afO 0 (∑ i, a i) (∑ i, b i) (∑ i, d i) (∑ i, f i) =
    ∑ j, ∑ j', ∑ k, ∑ k', afO 0 (a j) (b j') (d k) (f k') := by
  have A (b d f) : afO 0 (∑ i, a i) b d f = ∑ i, afO 0 (a i) b d f := by
    simp only [Fin.sum_univ_two, afO, afOrder_add_fst, kip2_add_right]
  have B (a d f) : afO 0 a (∑ i, b i) d f = ∑ i, afO 0 a (b i) d f := by
    simp only [Fin.sum_univ_two, afO, afOrder_add_snd, kip2_add_right]
  have D (a b f) : afO 0 a b (∑ i, d i) f = ∑ i, afO 0 a b (d i) f := kip2_sum_left ..
  have F (a b d) : afO 0 a b d (∑ i, f i) = ∑ i, afO 0 a b d (f i) := by
    simp only [Fin.sum_univ_two, afO, afOrder_add_thd, kip2_add_right]
  rw [A]
  simp_rw [B, D, F]

lemma action (x : Sheaf) (hx : SparseCopy x)
    (hr : ∀ e, (c.ruling s e).render (c.u e) = x (poseLabel e)) :
    afAction 0 x = c.cost s := by
  let a e j := (c.leaf s e j).packet plume
  have f (e) : x (poseLabel e) = ∑ j, a e j := (hr e).symm
  rw [hx.action (fun e => hr e ▸ h.render hs e)]
  · simp only [f, afO_sum, KC.re_sum]
    rfl
  intro u v ne
  rw [f, f, afO_sum]
  exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => h.exchange hs ne j j' k k'

omit h hs in
lemma flip {f : Fold} (hf : f.Easy scale 0 plume) (hm : ¬ f.Match) :
    Price scale (f.cut .flat plume) :=
  (woven.flip hf hm).1.mono (by simp only [floss, mul_zero, sub_zero]; linarith only [Wrap.scale_pos])

omit h hs in
lemma table {f : Fold} (hf : f.Easy scale 0 plume) (hm : f.Match) :
    Price scale (f.cut .flat plume - f.table .flat plume) := by
  simpa only [floss, mul_zero, sub_zero] using (woven.prices hf hm).2.value.1

omit h hs in
lemma cut {f : Fold} (hf : f.Easy scale 0 plume) : Price 0 (f.cut .flat plume) := by
  by_cases hm : f.Match
  · have q := (woven.prices hf hm).1.value.1
    simp only [floss, mul_zero, sub_zero] at q
    simpa using ((table hf hm).mono Wrap.scale_pos.le).add q
  exact (flip hf hm).mono Wrap.scale_pos.le

lemma cost_price : Price 0 (c.cost s) := by
  rw [cost]
  have d (x : K) (p) (hx : Price p x) : Price p (x/2) := by zprice [hx]
  apply d
  refine Price.sum fun e _ => Price.sum fun e' _ => Price.sum fun j _ =>
    Price.sum fun j' _ => Price.sum fun k _ => Price.sum fun k' _ =>
    (cut (h.folder hs e e' j j' k k')).re

lemma entry (hi : c.Ideal) (e e' j j' k k') :
    Price scale (((c.fold s e e' j j' k k').cut .flat plume).re -
      if k = j ∧ k' = j' then pairCost Toll.fee c.p s.a s.t e e' / 4 else 0) := by
  have hf := h.folder hs e e' j j' k k'
  split
  · rename_i eq; rcases eq with ⟨rfl, rfl⟩
    have first := (table hf ⟨rfl, rfl⟩).re
    rw [KC.sub_re] at first
    refine first.sub_trans ?_
    dsimp only [Fold.table, fold]
    rw [h.bowl hs, h.bowl hs]
    exact Toll.estimate hs h.pose e e' (hi e k) (hi e' k')
  · rename_i hn; rw [sub_zero]
    exact (flip hf (fun m => hn ⟨m.1.symm, m.2.symm⟩)).re

lemma compare (hi : c.Ideal) :
    Price scale (c.cost s - selfCost Toll.fee c.p s.a s.t) := by
  have split_pair (x : K) :
      x = ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k, ∑ k', if k = j ∧ k' = j' then x / 4 else 0 := by
    simp [ite_and, Finset.sum_ite_irrel]
    ring
  have d (x : K) (p) (hx : Price p x) : Price p (x/2) := by zprice [hx]
  rw [cost, selfCost, ← sub_div]
  apply d
  simp only [← Finset.sum_sub_distrib]
  refine Price.sum fun e _ => Price.sum fun e' _ => ?_
  rw [split_pair (pairCost ..)]
  simp only [← Finset.sum_sub_distrib]
  exact Price.sum fun j _ => Price.sum fun j' _ => Price.sum fun k _ => Price.sum fun k' _ =>
    h.entry hs hi e e' j j' k k'

end Valid

/-! ### Arc along chamber motions -/

structure Motion (s : K → Shift) : Prop where
  valid (t) : t ∈ delta → (s t).Valid
  a (i) : Arc (fun t => (s t).a i)
  t (i) : Arc (fun z => (s z).t i)

lemma glide (h : c.Valid) {s} (m : Motion s) (e j) :
    Glides (floss 0) (fun t => c.leaf (s t) e j) := by
  rw [floss, mul_zero]
  have r z hz := m.valid z hz
  have b z hz := (r z hz).valid h.pose e
  have b0 := b 0 zero_mem_delta
  have eq z hz : (c.leaf (s z) e j).g = poseStamp e := (r z hz).stamp ..
  exact
    { arc := ⟨⟨Arc.const 1, (Arc.const (c.p.T e.1)).add (m.t _),
              (m.a _).mul (Arc.const (beta e))⟩,
              fun _ _ => rfl, (Arc.const _).congr (fun z hz => (eq z hz).symm), Arc.const _⟩
      frame := by intro; intros; dsimp only [leaf, Wrap.line]; rw [sub_self]; exact .zero
      time := fun z hz => (b z hz).τ.sub b0.τ
      rad := fun z hz => (b z hz).β.price.sub b0.β.price
      slope := fun z hz => by rw [eq z hz, eq 0 zero_mem_delta, sub_self]; exact .zero
      lip := fun z hz ψ => by
        rw [eq z hz, eq 0 zero_mem_delta, sub_self, show (0 : K → K) = fun _ => 0 from rfl, difZ_const]
        exact .zero }

lemma Valid.arc {c : Setpiece} (h : c.Valid) {s} (m : Motion s) :
    Arc (fun t => c.cost (s t)) := by
  simp only [cost, div_eq_mul_inv]
  refine Arc.mul ?_ (.const _)
  refine Arc.sum fun e _ => Arc.sum fun e' _ => Arc.sum fun j _ =>
    Arc.sum fun j' _ => Arc.sum fun k _ => Arc.sum fun k' _ => ?_
  have g := c.glide h m
  have f : Fold.Motion (fun t => c.fold (s t) e e' j j' k k') (floss 0) :=
    ⟨g e j, g e k, g e' j', g e' k',
      .inr (.inr (.inl (fun _ _ ψ => ⟨rfl, h.const e j ψ, h.const e k ψ⟩)))⟩
  exact (woven.arc (fun t ht => h.folder (m.valid t ht) ..) f).1.re

/-- Motion of just one chamber: time by `z.1`, centered dilation by `1+z.2`. -/
def spot (i : Chamber) (z : K × K) : Shift :=
  ⟨1 + Pi.single i z.2, Pi.single i z.1⟩

lemma spot_zero (i : Chamber) : spot i 0 = 0 := by
  change Shift.mk (1 + Pi.single i 0) (Pi.single i 0) = _
  rw [Pi.single_zero, add_zero]
  rfl

lemma spot_valid (i : Chamber) {z} (hz : z ∈ disc 0 0) : (spot i z).Valid := by
  change High 0 (z - 0) at hz
  rw [sub_zero] at hz
  constructor
  · intro j
    simp only [spot, Pi.add_apply, Pi.one_apply, add_sub_cancel_left, Pi.single_apply]
    split
    · exact hz.snd
    exact .zero
  · intro j
    simp only [spot, Pi.single_apply]
    split
    · exact hz.fst
    exact .zero

def localCost (i) (z) := c.cost (spot i z)

/-- Flat contribution to a chamber test. -/
def force (i : Chamber) : K × K → K := difZ (c.localCost i) 0

namespace Valid

variable {c} (h : c.Valid) (i : Chamber)
include h

lemma hol : Hol (c.localCost i) (disc 0 0) := by
  intro z hz hzm
  refine h.arc ⟨fun _ ht => spot_valid _ (hzm ht), ?_, ?_⟩
  · intro j
    simp only [spot, Pi.add_apply, Pi.one_apply, Pi.single_apply]
    split
    · exact (Arc.const _).add hz.snd
    exact .const _
  · intro j
    simp only [spot, Pi.single_apply]
    split
    · exact hz.fst
    exact .const _

lemma at_zero : HolAt (c.localCost i) 0 := ⟨0, h.hol i⟩

lemma scale (a : K) (v) : c.force i (a • v) = a * c.force i v :=
  (h.at_zero i).difZ_dir_smul a v

lemma has (v) : HasDifZ (fun t : K => c.cost (spot i (t • v))) 0 1 (c.force i v) := by
  simpa only [zero_add, force, localCost] using hasDifZ_line_iff.mpr ((h.at_zero i).hasDifZ v)

lemma force_price {v} (hv : Price 0 v) : Price 0 (c.force i v) := by
  simpa [force] using (h.hol i).price_difZ_disc
    (fun _ hz => h.cost_price (spot_valid _ hz)) mem_disc_self hv

lemma center (t : K) : c.force i (0, 1) = c.force i (t, 1) - t * c.force i (1, 0) := by
  rw [←h.scale i]
  unfold force
  rw [← (h.at_zero i).difZ_dir_sub]
  simp [Prod.smul_mk]

lemma leading (hi : c.Ideal) {v} (hv : Price 0 v) :
    let s := spot i (mon 0.25 • v)
    Price 0.25 (c.force i v -
      (selfCost Toll.fee c.p s.a s.t - selfCost Toll.fee c.p 1 0) / mon 0.25) := by
  let d := mon 0.25
  have hd : ExactPrice 0.25 d := .mon _
  have hz : Price 0.25 (d • v - 0) := by simpa using hd.price.smul hv
  have zm : d • v ∈ disc 0 0 := hz.high (by norm_num)
  have taylor := (h.hol i).price_sub_difZ_disc
    (fun _ hz => h.cost_price (spot_valid _ hz)) zm hz
  rw [sub_zero (d • v), ← force, h.scale] at taylor
  unfold localCost at taylor
  rw [spot_zero] at taylor
  have gap := (h.compare (spot_valid i zm) hi).sub (h.compare Shift.zero hi)
  rw [sub_sub_sub_comm] at gap
  have hdiff := taylor.sub_symm.sub_trans (gap.mono (by unfold Wrap.scale; price []))
  dsimp only
  rw [sub_div' hd.ne_zero, mul_comm (c.force ..)]
  exact (hdiff.div hd.low).mono (by norm_num)

end Valid
end Setpiece

namespace Shift.Valid
variable [TubeTheory] {s : Shift} (h : s.Valid)
include h

lemma row (p : Pose) (e) (r : K)
    (hr : p.T e.1 + s.t e.1 = s.a e.1 * p.T e.1 + r) :
    (s.move p e).row = ((Wrap.atPose p e).row.dilate (s.a e.1)).shift r := by
  dsimp only [move, Wrap.row, Wrap.atPose, RayRow.dilate, RayRow.shift]
  rw [hr, add_comm _ r, div_right_comm,
      mul_comm (s.a _) (beta e), mul_assoc, mul_div_cancel₀ _ (h.pos _).ne']

/-- Render a moved packet. -/
lemma render {p : Pose} (hp : p.Valid) (e) (r : K)
    (hr : p.T e.1 + s.t e.1 = s.a e.1 * p.T e.1 + r)
    {x} (hx : Tube scale (Wrap.atPose p e).row x) :
    (s.move p e).render ((Wrap.atPose p e).unpack x) =
      rshift r (rdil (s.a e.1) x) := by
  have g := Wrap.pose_valid hp e
  have row := g.row Wrap.width
  have pos := h.pos e.1
  have price := h.price e.1
  let y := rshift r (rdil (s.a e.1) x)
  have hy : Tube scale (s.move p e).row y := by
    rw [h.row p e r hr]
    exact (hx.rdil row pos price).rshift (row.dilate pos price) _
  have line : (s.move p e).line = (Wrap.atPose p e).line.relocate 1 (s.a e.1) r := by
    dsimp only [move, Wrap.line, Wrap.atPose, Line.relocate]
    rw [hr, one_mul]

  have eq : (s.move p e).unpack y = (Wrap.atPose p e).unpack x := by
    funext j
    unfold Wrap.unpack Line.recover
    rw [line, h.stamp]
    have t := (g.tuned Wrap.width).relocate j 1 r pos hx
    rw [rspin_one] at t
    exact t
  rw [← eq]
  exact (h.valid hp e).render_unpack Wrap.width hy

end Shift.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
