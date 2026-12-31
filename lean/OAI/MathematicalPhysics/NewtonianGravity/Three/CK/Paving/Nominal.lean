module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Route
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Placement
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
# Nominal terminal arms (§§CK.3, CK.4)

`Good.nominal` proves `Nominal` (see Route). Here's the steering
estimate; we're in offset and corrected-longitude coordinates.
Delivery geometry and the affine action itself are in the paving
spec; we certify its controlled execution as well.

* By the bias account in Route (seam identities proved below), steering
  is the core conjugated by P (`H`); all delivery bias has been prepaid
  in this leg.
* In place of the permutation/quarter-turn/dilation in CK.3 we use a
  shear P with **integer** strength m within 2 of κ/S at reference;
  S is level action scale. It adds m qₖ to p₀ for the chosen axis k.
  We only target approximate slope; the rounding and the unmodified p₀
  contribute errors well within budget. Our calibration already gives
  positive sign in the turn differential for either orientation.
* Specifically (`aimed`), on a tight window in (α,U), parameter difference
  costs X^-1.0388 and offset U costs X^-.998 (X=L^A). By the calibration,
  the core fixes 0 to first order at reference (as reduced offset map),
  and its yaw differential in offset is S dp₀. Taylor evaluated at P(U) gives
  these affine approximations up to X^-1.03870 (`error`, also allowing
  parameter variation). Mapping displacement back through P⁻¹
  costs ≤ X^.01921. Yaws add; both P factors have yaw quadratic
  in offset. So like CK.4, displacement ≤ X^-1.01850 and turn follows
  target (incl. laps) + κ U_qₖ up to X^-.993. This last estimate uses the
  **input** offset. We have not yet counted inner part (including unit
  change). All costs are analytic bounds on chart pullbacks.

The second part of the proof concatenates through paths and the
reset, certifying the exact trail identities, applicability and
bounds on much larger windows, for the physical calculation. Also
record radius checks needed for prediction (`Good.pockets`).

As bookkeeping we use an exponent mesh of 10^-5.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Paving
open Two Final Filter CE

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {r : Paving E} {t : Kit E} {rom : ℕ} {out : Side} {i : Row D}

/-! ## Coordinates for crossing the reset -/

section
public lemma pre_eval (x) :
    (r.pre t out i).eval x = (r.P t out i).eval x := by
  rw [pre, Arr.eval_mul, drift_eval]

open scoped FastNormed FastBox

/-! ## Prices -/

lemma price_pos (k : Knobs) (n) (i : ℤ) : 0 < price k n i := by
  unfold price scaleL; positivity

structure Budget where
  k : Knobs
  n : ℕ
  large : 3 ≤ price k n 1

namespace Budget

variable (b : Budget) {i j : ℤ}

def x := price b.k b.n

lemma pos (i) : 0 < b.x i := price_pos ..

lemma zero : b.x 0 = 1 := by simp [x, price]

lemma add (i j) : b.x (i + j) = b.x i * b.x j := by
  have p : 0 < scaleL b.n := by unfold scaleL; positivity
  unfold x price
  rw [Int.cast_add, add_div, add_mul, Real.rpow_add p]

lemma sub (i j) : b.x (i - j) = b.x i / b.x j :=
  (eq_div_iff (b.pos j).ne').mpr (by rw [← b.add, sub_add_cancel])

lemma lt : StrictMono b.x := by
  refine strictMono_int_of_lt_succ fun i => ?_
  rw [b.add]
  exact lt_mul_of_one_lt_right (b.pos i) ((by norm_num : (1 : ℝ) < 3).trans_le b.large)

lemma le : Monotone b.x := b.lt.monotone

lemma sum (i j : ℤ) : b.x i + b.x j ≤ b.x (max i j + 1) := by
  refine (add_le_add (b.le (le_max_left i j)) (b.le (le_max_right i j))).trans ?_
  rw [b.add, ← mul_two]
  exact mul_le_mul_of_nonneg_left ((by norm_num : (2 : ℝ) ≤ 3).trans b.large) (b.pos _).le

variable {T F G : Type} [FastBox T] [FastBox F] [FastBox G]

/-- Bound at the origin on a chart of radius `r`. -/
def B (r : ℝ) (i : ℤ) (f : T → F) : Prop := ABound r f 0 (b.x i)

variable {b} {r : ℝ} {f g : T → F}

lemma of_ab {u} (h : ABound r f 0 u) (e : u ≤ b.x i) : b.B r i f := h.mono e

lemma B.ab (h : b.B r i f) : ABound r f 0 (b.x i) := h

lemma B.congr (h : b.B r i f) (e : ∀ z, g z = f z) : b.B r i g := funext e ▸ h

lemma B.mono (h : b.B r i f) (e : i ≤ j := by decide) : b.B r j f := of_ab h (b.le e)

lemma B.neg (h : b.B r i f) : b.B r i (fun z => -f z) := h.ab.neg

lemma B.add (h : b.B r i f) (k : b.B r j g) :
    b.B r (max i j + 1) (fun z => f z + g z) := of_ab (h.ab.add k.ab) (b.sum i j)

lemma B.sub (h : b.B r i f) (k : b.B r j g) :
    b.B r (max i j + 1) (fun z => f z - g z) := of_ab (h.ab.sub k.ab) (b.sum i j)

lemma B.pair {g : T → G} (h : b.B r i f) (k : b.B r j g) :
    b.B r (max i j) (fun z => (f z, g z)) :=
  of_ab (h.ab.prodMk k.ab) (max_le (b.le (le_max_left ..)) (b.le (le_max_right ..)))

lemma B.fst {f : T → F × G} (h : b.B r i f) :
    b.B r i (fun z => (f z).1) := h.ab.fst

lemma B.snd {f : T → F × G} (h : b.B r i f) :
    b.B r i (fun z => (f z).2) := h.ab.snd

lemma B.smul {a : T → ℝ} (h : b.B r i a) (k : b.B r j f) :
    b.B r (i + j) (fun z => a z • f z) := of_ab (h.ab.smul k.ab) (b.add i j).ge

lemma B.mul {a f : T → ℝ} (h : b.B r i a) (k : b.B r j f) :
    b.B r (i + j) (fun z => a z * f z) := h.smul k

lemma B.clm {g : F →L[ℝ] G} (h : b.B r i f) (e : ‖g‖ ≤ b.x j) :
    b.B r (j + i) (fun z => g (f z)) :=
  of_ab (h.ab.clm g) (by rw [b.add]; exact mul_le_mul_of_nonneg_right e (b.pos i).le)

variable (b)

lemma const {x : F} (h : ‖x‖ ≤ b.x i) : b.B r i (fun _ : T => x) := of_ab (ABound.const x) h

lemma coin (i) : b.B r i (fun _ : T => b.x i) :=
  b.const (Real.norm_of_nonneg (b.pos i).le).le

lemma B.scale {b : Budget} (i) (h : b.B r 0 f) : b.B r i (fun z => b.x i • f z) :=
  ((b.coin i).smul h).mono (by rw [add_zero])

lemma input (h : r ≤ b.x i) : b.B r i (fun z : T => z) :=
  of_ab ABound.id (by rwa [norm_zero, zero_add])

/-- Remainder for the calibrated core on small input. -/
lemma taylor {g : F → G} {a} (h : ABound (b.x (-1)) g a (b.x 1))
    (k : b.B r i (fun z => f z - a)) (e : i + 1 ≤ -1 := by decide) :
    b.B r (1 + 1 + ((i + 1 - -1) + (i + 1 - -1)))
      (fun z => g (f z) - g a - fderiv ℝ g a (f z - a)) := by
  refine of_ab ((h.linear_error (b.pos _) (b.le e)).comp_lt k.ab
    (b.lt (by omega))) ?_
  rw [b.add (1 + 1), b.add 1 1, b.add (_ - _), b.sub, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b.large (b.pos 1).le)
    (mul_self_nonneg _)

end Budget

/-! ## Local facts -/

variable (r t rom out i)

structure Facts : Prop where
  strong : t.k.Strong
  tile : r.Tiled t rom out i
  cal : (r.run rom out i).Calibrated t.k (scaleL i.1) (t.l.track out i.1)
    (t.ref i) (i.2.turn t.k i.1 out) (r.src t rom out i) (r.dst t rom out i)
    (r.extra t rom out i)
  bridge : ∃ δ, 1 ≤ δ * price t.k i.1 1 ∧ Bridge.Transfers t.l t.k δ i.1
  calm : Calm t.l t.k i.1
  large : 3 ≤ price t.k i.1 1
  room : price t.k i.1 (-1) ≤ t.l.rad / 2
  ref : dist (t.ref i) t.l.ref ≤ scaleL i.1 ^ (-1.0399 * t.k.A)
  bil : 2 * ‖Prim.bil (0 : Rn D.d)‖ ≤ price t.k i.1 1
  coeff : |(r.coeff out i : ℝ)| ≤ strength t.k i.1
  slack : 3 * (scaleL i.1 ^ t.k.lo 31400) ≤ scaleL i.1 ^ t.k.tiny
  width (p) : r.Pivot t .deliver i p →
    ‖p‖ + price t.k i.1 (-100998) ≤ min (r.thin i.1) 1

variable {r t rom out i}

lemma narrow {a b m p : ℝ} (hm : 1 ≤ m)
    (hp : m * p ≤ a) (h : a + m * b ≤ 1 / 100) :
    p + b ≤ min (1 / (100 * m)) 1 := by
  have pos := zero_lt_one.trans_le hm
  have q : p + b ≤ 1 / (100 * m) := by
    rw [← div_div, le_div_iff₀ pos, mul_comm, mul_add]
    exact le_trans (add_le_add_left hp _) h
  exact le_min q (q.trans (one_div_le_one_div_of_le (by norm_num) (by est [hm]) |>.trans
    (show 1 / (1 : ℝ) ≤ 1 by norm_num)))

lemma width [t.k.Strong] (h : r.Good t rom) :
    ∀ᶠ i in t.ctx.l, ∀ p, r.Pivot t .deliver i p →
      ‖p‖ + price t.k i.1 (-100998) ≤ min (r.thin i.1) 1 := by
  obtain ⟨B, hp, h⟩ := h.mag
  have lo : ∀ᶠ n in atTop, (1 : ℝ) ≤ B⁻¹ * scaleL n ^ (1.005 * t.k.A) := by
    rates scaleL.tendsto [hp]
  have hi : ∀ᶠ n in atTop,
      scaleL n ^ (-t.k.b / 3) +
        B * scaleL n ^ (1.005 * t.k.A) * price t.k n (-100998) ≤ 1 / 100 := by
    rates scaleL.tendsto [hp]
  filter_upwards [t.tendsto.eventually (lo.and (h.and hi))] with i hi
  intro p hp
  obtain ⟨l, m, u⟩ := hi
  exact narrow (l.trans m.1) hp
    ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_right m.2 (price_pos ..).le)).trans u)

lemma eventually_facts [t.k.Strong] (hr : r.Good t rom) (ht : t.Good)
    (he : E.Spec) (out : Side) :
    ∀ᶠ i in t.ctx.l, r.Facts t rom out i := by
  obtain ⟨δ, hp, transfer⟩ := Bridge.transfers he ht.lab
  have top : Tendsto (fun i => price t.k i.1 1) t.ctx.l atTop := by rates t.scaleTop
  have room : ∀ᶠ i in t.ctx.l, price t.k i.1 (-1) ≤ t.l.rad / 2 := by
    rates t.scaleTop [ht.lab.rad]
  have slack : ∀ᶠ i in t.ctx.l, 3 * (scaleL i.1 ^ t.k.lo 31400) ≤ scaleL i.1 ^ t.k.tiny := by
    rates t.scaleTop
  have priv : Tendsto (Kit.priv rom) t.ctx.l (Priv.ctx t.S t.k).l :=
    (Priv.fromSetting ..).tendsto
  filter_upwards [hr.tiled out, priv.eventually (hr.reset out).trace,
    t.tendsto.eventually (transfer.and ht.lab.calm), ht.ref, ht.close_bound, width hr,
    top.eventually (eventually_ge_atTop (1 / δ)), top.eventually (eventually_ge_atTop 3),
    top.eventually (eventually_ge_atTop (2 * ‖Prim.bil (0 : Rn D.d)‖)), room, slack]
    with i tile trace op ref coeff thin size large bil room slack
  refine ⟨inferInstance, tile, ?_, ⟨δ, (div_le_iff₀' hp).mp size, op.1⟩, op.2, large, room, ref, bil,
    coeff _ tile.slope, slack, thin⟩
  have h := (trace tile.loaded).calibrated
  cases out <;> exact h

/-! ## The conjugated core -/

namespace Facts

variable (h : r.Facts t rom out i)

def b (h : r.Facts t rom out i) : Budget := ⟨_, _, h.large⟩

lemma L : 1 ≤ scaleL i.1 := one_le_pow₀ one_le_two

lemma pay {a : ℝ} {e : ℤ} (u : a ≤ ((e : ℝ) / 100000) * t.k.A) :
    scaleL i.1 ^ a ≤ h.b.x e :=
  Real.rpow_le_rpow_of_exponent_le L u

lemma afford {a : ℝ} {e : ℤ} (u : ((e : ℝ) / 100000) * t.k.A ≤ a) :
    h.b.x e ≤ scaleL i.1 ^ a :=
  Real.rpow_le_rpow_of_exponent_le L u

local notation "P₀" => r.P t out i
local notation "m" => (r.coeff out i : ℝ)
local notation "core" => Reset.core (r.run rom out i)
local notation "center" => ((t.ref i, 0) : Loc D.d)

variable {s : ℝ} {c : Loc D.d → Loc D.d}

/-! ### Core control and shear estimates -/

lemma ctrl :
    Controlled (t.l.g i.1) core id center (h.b.x (-1)) (h.b.x 1) :=
  (h.cal.control.shrink (h.afford (by let := h.strong; cost))).mono (h.pay (by let := h.strong; cost))

lemma coeff_le : ‖m‖ ≤ h.b.x 1920 := h.coeff.trans (h.pay (by let := h.strong; cost))

lemma ref_le : dist (t.ref i) t.l.ref ≤ h.b.x (-2) :=
  h.ref.trans (h.pay (by let := h.strong; cost))

lemma half {a : Loc D.d → Param} (ha : h.b.B s (-95989) (fun z => a z - t.ref i)) :
    ABound s (fun z => a z - t.l.ref) 0 (t.l.rad / 2) := by
  have hc := h.ref_le
  rw [dist_eq_norm] at hc
  exact ((ha.add (h.b.const hc)).ab.mono h.room).congr fun _ _ =>
    (sub_add_sub_cancel ..).symm

abbrev gate (t : Kit E) (i : Row D) (out : Side) (w : ℝ) :=
  (shear (i.2.head.axis out) w).arr (t.l.s i.1)

lemma back : P₀⁻¹ = gate t i out (-m) := by
  rw [gate, shear_neg, Lift.arr_inv _ (shear_good ..).real]; rfl

variable {w : ℝ}

lemma kick {j} {z : Loc D.d → PC D.d} (hw : ‖w‖ ≤ h.b.x 1920)
    (hz : h.b.B s j z) :
    h.b.B s (max j (1920 + (0 + j)) + 1) (fun u => z u + w • beam (i.2.head.axis out) (z u)) :=
  hz.add ((h.b.const hw).smul (hz.clm (by rw [h.b.zero]; exact beam_norm _)))

lemma P_z (hz : h.b.B s (-95990) (fun z => (c z).2)) :
    h.b.B s (-94000) (fun z => (P₀).f (c z)) :=
  ((h.kick h.coeff_le hz).congr fun _ => shear_arr_f ..).mono

lemma quadratic {z : Loc D.d → PC D.d} (hz : h.b.B s (-90000) z) :
    h.b.B s (-179999) (fun u => Prim.bil 0 (z u) (z u)) := by
  refine Budget.of_ab (hz.ab.bilin (Prim.bil 0) hz.ab) ?_
  change _ ≤ h.b.x (1 + (-90000) + (-90000))
  rw [h.b.add, h.b.add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.bil (h.b.pos _).le)
    (h.b.pos _).le

lemma through (ha : ABound s (fun z => (c z).1 - t.l.ref) 0 (t.l.rad / 2))
    (hw : ‖w‖ ≤ h.b.x 1920)
    (hz : h.b.B s (-91999) (fun z => (c z).2)) :
    Controlled (t.l.g i.1) (gate t i out w) c 0 s (h.b.x (-90000)) ∧
    h.b.B s (-160000) (fun z => (gate t i out w).yaw (t.l.g i.1) (c z)) := by
  let f z := (gate t i out w).f (c z)
  let lift := shear (i.2.head.axis out) w
  let cot z := lift.realPart.cot ((pairsPC D.d).symm (c z).2)
  have fbd : h.b.B s (-90000) f :=
    ((h.kick hw hz).congr fun _ => shear_arr_f ..).mono
  have half : h.b.B s 0 (fun _ : Loc D.d => (1 / 2 : ℝ)) :=
    h.b.const (by rw [h.b.zero]; norm_num)
  have cb : h.b.B s (-179998) cot := by
    refine (half.mul ((h.quadratic hz.mono).sub (h.quadratic fbd))).congr fun z => ?_
    unfold cot f
    rw [gate, Lift.arr_f, Lift.cot, shear_k, zero_add, bil_zero_pairsPC,
      ← bil_zero_pairsPC, LinearIsometryEquiv.apply_symm_apply,
      Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  let a u := (c u).1
  have sc : h.b.B s 0 (fun u => t.l.s i.1 (a u)) :=
    Budget.of_ab (h.calm.scale_comp (a := a) ha) h.b.zero.ge
  have sj : h.b.B s 0 (fun u => CE.sj t.l i.1 (a u)) :=
    Budget.of_ab (h.calm.sj_comp (a := a) ha) h.b.zero.ge
  have K : h.b.B s (-179998) (fun z => (gate t i out w).K (c z)) := (sc.mul cb).neg
  have hq z (hz : z ∈ Metric.ball 0 s) : dist (c z).1 t.l.ref ≤ t.l.rad / 2 := by
    rw [dist_eq_norm]; exact ha.bound _ hz
  have good := shear_good (i.2.head.axis out) w
  have yaw : h.b.B s (-179998) (fun z => (gate t i out w).yaw (t.l.g i.1) (c z)) :=
    (sj.mul cb).ab.congr fun _ hz => good.yaw_arr (h.calm.scale_diff (hq _ hz)) _
  exact ⟨⟨fun _ hz => good.reg_arr (h.calm.good (hq _ hz)), (fbd.pair (K.pair yaw)).ab⟩, yaw.mono⟩

/-! ### Applying the core between two shears -/

section
variable
  (ha : h.b.B s (-95990) (fun z => (c z).1 - t.ref i))
  (hz : h.b.B s (-95990) (fun z => (c z).2))

include ha hz

lemma P_ctrl : Controlled (t.l.g i.1) P₀ c 0 s (h.b.x (-90000)) :=
  (h.through (c := c) (h.half (a := fun z => (c z).1) ha.mono) h.coeff_le hz.mono).1

lemma P_in : h.b.B s (-94000) (fun z => (P₀).eval (c z) - center) :=
  (ha.pair (h.P_z (c := c) hz)).congr fun _ => Prod.ext rfl (sub_zero _)

lemma core_ctrl : Controlled (t.l.g i.1) core ((P₀).eval ∘ c) 0 s (h.b.x 1) :=
  h.ctrl.comp (f := (P₀).eval ∘ c) (h.P_in (c := c) ha hz).ab (h.b.lt (by decide))

lemma core_z : h.b.B s (-92000) (fun z => (core).f ((P₀).eval (c z))) := by
  have q := (h.ctrl.f_bound.schwarz_bound h.cal.center
    (h.b.le (by decide : (-93000 : ℤ) ≤ -1))).comp_lt (f := (P₀).eval ∘ c)
      (h.P_in (c := c) ha hz).ab (h.b.lt (by decide))
  rw [← h.b.add, ← h.b.sub] at q
  exact Budget.of_ab q (h.b.le (by decide))

lemma exit :
    Controlled (t.l.g i.1) P₀⁻¹ ((core).eval ∘ (P₀).eval ∘ c) 0 s (h.b.x (-90000)) ∧
    h.b.B s (-160000) (fun z => (P₀⁻¹).yaw (t.l.g i.1) ((core).eval ((P₀).eval (c z)))) := by
  rw [back]
  exact h.through (h.half (a := fun z => (c z).1) ha.mono) (by rw [norm_neg]; exact h.coeff_le)
    (h.core_z (c := c) ha hz).mono

lemma H_ctrl : Controlled (t.l.g i.1) (r.H t rom out i) c 0 s (h.b.x 3) :=
  let left := ((h.exit (c := c) ha hz).1.mul (h.core_ctrl (c := c) ha hz)).mono (h.b.sum ..)
  (left.mul (h.P_ctrl (c := c) ha hz)).mono (h.b.sum ..)

lemma yaw_H : h.b.B s (-159999)
    (fun z => (r.H t rom out i).yaw (t.l.g i.1) (c z) - (core).yaw (t.l.g i.1) ((P₀).eval (c z))) := by
  obtain ⟨reg1, e1⟩ := h.exit (c := c) ha hz
  obtain ⟨reg2, e2⟩ := h.through (c := c) (h.half (a := fun z => (c z).1) ha.mono) h.coeff_le hz.mono
  refine (e2.add e1).ab.congr fun z zs => ?_
  have x := reg1.regular _ zs
  have y := (h.core_ctrl (c := c) ha hz).regular _ zs
  change _ = (P₀).yaw (t.l.g i.1) (c z) + _
  change Arr.Reg _ _ _ ((core).eval ((P₀).eval (c z))) at x
  change Arr.Reg _ _ _ ((P₀).eval (c z)) at y
  have r2 : (P₀).Reg (t.l.g i.1) (t.l.g i.1) (c z) := reg2.regular _ zs
  rw [Paving.H, (x.mul y).yaw_mul r2, x.yaw_mul y,
    add_sub_assoc, add_sub_cancel_left]

end

/-! ### Tight-window estimates -/

section
variable
  (ha : h.b.B s (-103880) (fun z => (c z).1 - t.ref i))
  (hz : h.b.B s (-99800) (fun z => (c z).2))

include ha hz

lemma error {T : Type} [FastBox T] {f : Loc D.d → T}
    (hf : ABound (h.b.x (-1)) f center (h.b.x 1)) :
    h.b.B s (-103870) (fun z =>
      f ((P₀).eval (c z)) - f center - fderiv ℝ f center (0, ((P₀).eval (c z)).2)) := by
  have taylor := h.b.taylor (f := (P₀).eval ∘ c) hf (h.P_in (c := c) ha.mono hz.mono)
  have α := ha.pair (h.b.const
    (show ‖(0 : PC D.d)‖ ≤ h.b.x (-103880) by rw [norm_zero]; exact (h.b.pos _).le))
  have fd := hf.norm_fderiv_le (h.b.pos _)
  rw [← h.b.sub] at fd
  refine ((taylor.add (α.clm fd)).mono (j := -103870)).congr fun z => ?_
  rw [Function.comp_apply, sub_add, ← map_sub]
  congr 2
  exact Prod.ext (sub_self _).symm (by simp)

lemma displacement :
    h.b.B s (-101850) (fun z => (r.H t rom out i).f (c z) - (c z).2) := by
  have err : h.b.B s (-103870) (fun z => (core).f ((P₀).eval (c z)) - ((P₀).eval (c z)).2) := by
    refine (h.error (c := c) ha hz (f := (core).f) h.ctrl.f_bound).congr fun z => ?_
    rw [h.cal.center, h.cal.linear, map_zero, add_zero, sub_zero]
  have coeff : ‖-m‖ ≤ h.b.x 1920 := by rw [norm_neg]; exact h.coeff_le
  refine ((h.kick coeff err).mono (j := -101850)).congr fun z => ?_
  have sub (x y : Loc D.d) :
      (P₀⁻¹).f x - (P₀⁻¹).f y = x.2 - y.2 + -m • beam (i.2.head.axis out) (x.2 - y.2) := by
    rw [back, gate, shear_arr_f, shear_arr_f, map_sub, smul_sub, add_sub_add_comm]
  rw [← show (P₀⁻¹).f ((P₀).eval (c z)) = (c z).2 from ?_]
  · exact sub ((core).eval ((P₀).eval (c z))) ((P₀).eval (c z))
  · change (P₀⁻¹ * P₀).f (c z) = _
    rw [inv_mul_cancel]; rfl

omit ha hz in
include h in
lemma scale : 0 < t.unitScale i ∧ ‖t.unitScale i‖ ≤ 1 :=
  have he := h.ref_le.trans ((h.b.le (by decide : (-2 : ℤ) ≤ -1)).trans h.room)
  have hs := Metric.mem_ball.mpr (he.trans_lt h.calm.inner)
  ⟨(h.calm.good he).1, h.calm.scale.bound _ hs⟩

lemma angle : h.b.B s (-99300)
    (fun z => (r.H t rom out i).yaw (t.l.g i.1) (c z) - r.desired t rom out i (c z)) := by
  let u := t.unitScale i
  let y := (core).yaw (t.l.g i.1)
  let K := scaleL i.1 ^ (0.019 * t.k.A)
  have dev : ‖u * m - K‖ ≤ h.b.x 1 := by
    have eq : u * m - K = u * (m - K / u) := by
      rw [mul_sub, mul_div_cancel₀ _ h.scale.1.ne']
    rw [eq, norm_mul]
    exact (mul_le_mul h.scale.2 h.tile.slope (abs_nonneg _) zero_le_one).trans
      ((by norm_num : (1 : ℝ) * 2 ≤ 3).trans h.large)
  have scale : ‖u‖ ≤ h.b.x 0 := h.scale.2.trans h.b.zero.ge
  have longitude :
      ‖y center - totalYaw (r.run rom out i).laps - i.2.turn t.k i.1 out‖ ≤ h.b.x (-99400) :=
    h.cal.longitude.trans (h.pay (by let := h.strong; cost))
  have err : h.b.B s (-103870) (fun z =>
      y ((P₀).eval (c z)) - y center - u * ((c z).2.2 0 + m * (c z).2.1 (i.2.head.axis out))) := by
    refine (h.error (c := c) ha hz (f := y) h.ctrl.yaw_bound).congr fun z => ?_
    have e : ((P₀).eval (c z)).2.2 0 = (c z).2.2 0 + m * (c z).2.1 (i.2.head.axis out) := by
      rw [Arr.snd_eval, Paving.P, shear_arr_f, Prod.snd_add, Pi.add_apply, Prod.smul_snd,
        Pi.smul_apply, beam_snd_zero, smul_eq_mul]
    have ey : fderiv ℝ y center (0, ((P₀).eval (c z)).2) = u * ((P₀).eval (c z)).2.2 0 := h.cal.slope _
    rw [ey, e]
  have pos : h.b.B s (-99800) (fun z => (c z).2.1 (i.2.head.axis out)) := hz.ab.fst.apply (i.2.head.axis out)
  have momentum : h.b.B s (-99800) (fun z => (c z).2.2 0) := hz.ab.snd.apply 0
  have slope := ((h.b.const scale).mul momentum).add ((h.b.const dev).mul pos)
  have total := (((h.yaw_H (c := c) ha.mono hz.mono).add err).add
    (h.b.const longitude)).add slope
  refine (total.mono (j := -99300)).congr fun z => ?_
  have bal (t l f a b v p k q w : ℝ) :
      f - (t + k * q + l) =
        f - a + (a - b - v * (p + w * q)) + (b - l - t) + (v * p + (v * w - k) * q) := by
    rw [sub_mul, ← add_sub_assoc (v * p), mul_assoc, ← mul_add]; abel
  exact bal ..

end

include h in
lemma aimed : r.Aimed t rom out i := by
  have value : h.b.B 1 0 (fun z : Loc D.d => z) := h.b.input h.b.zero.ge
  have α : h.b.B 1 (-103880) (fun z => (tight t i z).1 - t.ref i) :=
    (value.fst.scale _).congr fun _ => add_sub_cancel_left ..
  have z : h.b.B 1 (-99800) (fun z => (tight t i z).2) :=
    value.snd.scale _
  exact ⟨h.displacement (c := tight t i) α z, h.angle (c := tight t i) α z⟩

end Facts

/-! ## Seams -/

namespace Facts

variable (h : r.Facts t rom out i)

local notation "cv" => Bridge.convert t.l out (Prod.fst i)

lemma cv_start (p : Macro.StrictPath E) : (cv p).start = first t out i p :=
  Bridge.convert_start ..

lemma cv_stop (p : Macro.StrictPath E) :
    (cv p).stop = drift t.l out i.1 p.len * last t out i p :=
  Bridge.convert_stop ..

section
include h

lemma glue₁ : (cv (r.enter out i)).stop =
    ((r.run rom out i).trail.right (r.pre t out i)).start := by
  rw [cv_stop, h.tile.enter_stop, Trail.right_start, h.cal.start,
      (drift_commute ..).eq, mul_assoc]; rfl

lemma glue₂ :
    ((cv (r.enter out i)).append ((r.run rom out i).trail.right (r.pre t out i))).stop =
      ((cv (r.exit out i)).right (r.post t rom out i)).start := by
  rw [Trail.append_stop, Trail.right_stop, h.cal.stop, h.tile.extra, Trail.right_start,
    cv_start, h.tile.exit_start, post]
  simp only [mul_assoc]

lemma start (c) :
    (r.trail t rom c out i).start = r.start t rom c out i := by
  cases c <;> dsimp only [trail, Paving.start]
  · rw [Trail.append_start _ _ h.glue₂, Trail.append_start _ _ h.glue₁, cv_start, h.tile.enter_start]
  · rw [Trail.right_start, cv_start]; rfl

end

lemma cancel {G : Type} [Group G] (m p q e x s : G)
    (he : ∀ a, Commute e a) (hx : ∀ a, Commute x a) (hs : ∀ a, Commute s a) :
    x * (m * p⁻¹) * ((e * x * s)⁻¹ * q * (p * e)) = m * s⁻¹ * (p⁻¹ * q * p) := by
  -- Move e left across p,q. This consumes e, then x, leaving s⁻¹.
  rw [(he p).symm.eq, mul_assoc ((e * x * s)⁻¹), (he q).symm.left_comm]
  have pre (z) : (e * x * s)⁻¹ * (e * z) = (x * s)⁻¹ * z := by
    rw [mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [pre, (hx _).eq, mul_assoc, ← mul_assoc x]
  have trim : x * (x * s)⁻¹ = s⁻¹ := by
    rw [(hx s).eq, mul_inv_rev, mul_inv_cancel_left]
  rw [trim, mul_assoc, (hs p⁻¹).inv_left.symm.left_comm]
  simp only [mul_assoc]

lemma receipt :
    (r.trail t rom .deliver out i).stop = r.delivery t out i := by
  dsimp only [trail, delivery]
  rw [Trail.right_stop, cv_stop, paid, (drift_commute ..).eq, mul_inv_cancel_right]

include h in
lemma stop (c) :
    (r.trail t rom c out i).stop = r.stop t c out i * r.result t rom c out i := by
  cases c <;> dsimp only [Paving.stop, result]
  · dsimp only [trail]
    rw [Trail.append_stop, Trail.right_stop, cv_stop, h.tile.exit_stop, post, pre,
      seam, paid, H, drift_add, drift_add]
    apply cancel <;> intro <;> apply drift_commute
  · rw [receipt, one_mul]

/-! ## Counts -/

section
include h

lemma three {x y z : ℕ}
    (hx : ↑x ≤ scaleL i.1 ^ t.k.lo 31400)
    (hy : ↑y ≤ scaleL i.1 ^ t.k.lo 31400)
    (hz : ↑z ≤ scaleL i.1 ^ t.k.lo 31400) :
    ↑(x + y + z) ≤ scaleL i.1 ^ t.k.tiny := by
  rw [Nat.cast_add, Nat.cast_add]
  exact (add_le_add (add_le_add hx hy) hz).trans (by est [h.slack])

lemma one {x : ℕ} (hx : ↑x ≤ scaleL i.1 ^ t.k.lo 31400) :
    ↑x ≤ scaleL i.1 ^ t.k.tiny :=
  hx.trans (Real.rpow_le_rpow_of_exponent_le L (by let := h.strong; cost))

lemma positive (c) : 0 < (r.trail t rom c out i).len := by
  cases c
  · dsimp only [trail, Trail.append_len, Bridge.convert_len]
    exact Nat.add_pos_left (Nat.add_pos_left h.tile.enter_pos _) _
  · exact h.tile.send_pos

lemma short (c) :
    (r.trail t rom c out i).len ≤ scaleL i.1 ^ t.k.tiny := by
  cases c
  · let := h.strong
    exact h.three h.tile.enter.length
      (h.cal.length.trans (Real.rpow_le_rpow_of_exponent_le L (by cost)))
      h.tile.exit.length
  · exact h.one h.tile.send.length

end

/-! ## Charts -/

local notation "ρ" => h.b.x 1
local notation "σ" => chart t Arm.steer i 0

lemma big : 1 ≤ ρ := (by norm_num : (1 : ℝ) ≤ 3).trans h.large

lemma value : h.b.B ρ 1 (fun z : Loc D.d => z) := h.b.input le_rfl

lemma α (c p) :
    h.b.B ρ (-95990) (fun z => (chart t c i p z).1 - t.ref i) :=
  (((h.b.coin (-96000)).smul h.value.fst).mono (j := -95990)).congr fun _ =>
    add_sub_cancel_left ..

lemma box (c p) :
    ABound ρ (fun z => (chart t c i p z).1 - t.l.ref) 0 (t.l.rad / 2) :=
  h.half (a := fun z => (chart t c i p z).1) (h.α c p).mono

lemma position (c p) :
    h.b.B ρ (-95990) (fun z => (chart t c i p z).2.1) :=
  ((h.b.coin (-96000)).smul h.value.snd.fst).mono

lemma state :
    h.b.B ρ (-95990) (fun z => (σ z).2) :=
  ((h.b.coin (-96000)).smul h.value.snd).mono |>.congr fun _ =>
    Prod.ext rfl (zero_add _)

lemma delta (p) : h.b.B ρ (-100999) (fun z => (chart t .deliver i p z).2.2 - p) :=
  (((h.b.coin (-101000)).smul h.value.snd.snd).mono (j := -100999)).congr fun _ => add_sub_cancel_left ..

lemma delivery_momentum (p) (hp : r.Pivot t .deliver i p) :
    ABound ρ (fun z => (chart t .deliver i p z).2.2) 0 (min (r.thin i.1) 1) :=
  (((ABound.const p).add (h.delta p).mono.ab).mono (h.width p hp)).congr fun _ _ =>
    (add_sub_cancel ..).symm

lemma open_room : h.b.x (-94000) < scaleL i.1 ^ (-0.905 * t.k.A) :=
  (h.b.lt (by decide : (-94000 : ℤ) < -92000)).trans_le
    (h.afford (by let := h.strong; cost))

lemma basin_le : h.b.x (-91999) ≤ wide t.k i.1 :=
  h.afford (by let := h.strong; cost)

/-! ## Uniform helpers for a drift and a through run -/

variable {c : Loc D.d → Loc D.d}

lemma drift_ctrl {n : ℕ} (hn : n ≤ scaleL i.1 ^ t.k.tiny)
    (ha : ABound ρ (fun z => (c z).1 - t.l.ref) 0 (t.l.rad / 2))
    (hz : h.b.B ρ 0 (fun z => (c z).2)) (side) :
    Controlled (t.l.g i.1) (drift t.l side i.1 n) c 0 ρ ρ := by
  have hp : 0 < scaleL i.1 := zero_lt_one.trans_le L
  refine (h.calm.drift_control ha hz.ab _ _).mono
    (max_le (h.b.le (by decide))
      ((mul_le_mul_of_nonneg_right hn (Real.rpow_pos_of_pos hp _).le).trans ?_))
  rw [← Real.rpow_add hp]
  exact h.pay (by let := h.strong; cost)

local notation "fee" => scaleL (Prod.fst i) ^ (-10 : ℝ)

lemma through_on {p : Macro.StrictPath E} {u v}
    (hw : Bridge.Window t.k i.1 p u v)
    (ha : ABound ρ (fun z => (c z).1 - t.l.ref) 0 (t.l.rad / 2))
    (hq : ABound ρ (fun z => (c z).2.1) 0 u)
    (hp : ABound ρ (fun z => (c z).2.2) 0 v) :
    (cv p).On (t.l.track out i.1) c 0 1 ρ fee := by
  let := h.strong
  obtain ⟨δ, hδ, transfer⟩ := h.bridge
  exact ((transfer p out hw c 0 ρ (h.b.pos 1) ha hq hp).shrink hδ).mono
    (h.pay (by cost)) (Real.rpow_le_rpow_of_exponent_le L (by cost))

lemma right {a e} {p : Trail D.d (Lab.Tag E)}
    (ha : Controlled (t.l.g i.1) a c 0 ρ (h.b.x e))
    (hp : p.On (t.l.track out i.1) (a.eval ∘ c) 0 1 ρ fee)
    (he : max 1 e + 1 ≤ 10 := by decide) :
    (p.right a).On (t.l.track out i.1) c 0 1 (h.b.x 10) fee :=
  (hp.right (ha.shrink h.big)).mono ((h.b.sum 1 e).trans (h.b.le he)) le_rfl

/-! ## Steering -/

lemma total (u v w : ℤ) (le : max u v + 1 ≤ w := by decide) :
    h.b.x u + h.b.x v ≤ h.b.x w :=
  (h.b.sum u v).trans (h.b.le le)

lemma pre_ctrl :
    Controlled (t.l.g i.1) (r.pre t out i) σ 0 ρ (h.b.x 2) := by
  have d := h.drift_ctrl (c := σ) (h.one h.tile.enter.length) (h.box ..) h.state.mono out
  refine (Controlled.mul ?_ d).mono (h.total (-90000) 1 2)
  simp only [Function.comp_def, drift_eval]
  exact h.P_ctrl (h.α ..) h.state

lemma post_ctrl :
    Controlled (t.l.g i.1) (r.post t rom out i) σ 0 ρ (h.b.x 4) := by
  rw [post, mul_assoc, drift_inv]
  have core : Controlled (t.l.g i.1) (r.run rom out i).core ((r.pre t out i).eval ∘ σ) 0 ρ ρ := by
    simp only [Function.comp_def, pre_eval]
    exact h.core_ctrl (c := σ) (h.α ..) h.state
  have through := (core.mul h.pre_ctrl).mono (h.total 1 2 3)
  refine (Controlled.mul ?_ through).mono (h.total 1 3 4)
  simp only [Function.comp_def, Arr.eval_mul, pre_eval]
  exact h.drift_ctrl (c := (r.run rom out i).core.eval ∘ (r.P t out i).eval ∘ σ)
    (h.three h.tile.enter.length h.tile.exit.length h.tile.send.length)
    (h.box .steer 0) (h.core_z (c := σ) (h.α ..) h.state).mono _

lemma enter_on :
    (cv (r.enter out i)).On (t.l.track out i.1) σ 0 1 (h.b.x 10) fee :=
  let bound := h.state.mono.ab.mono h.basin_le
  (h.through_on (c := σ) h.tile.enter (h.box ..) bound.fst bound.snd).mono
    (h.b.le (by decide)) le_rfl

lemma reset_on :
    ((r.run rom out i).trail.right (r.pre t out i)).On (t.l.track out i.1) σ 0 1 (h.b.x 10) fee := by
  refine h.right h.pre_ctrl ?_
  simp only [Function.comp_def, pre_eval]
  have p := (h.P_in (c := σ) (h.α ..) h.state).ab
  have hp := h.cal.on.comp (f := (r.P t out i).eval ∘ σ) p h.open_room
  let := h.strong
  exact (hp.shrink h.big).mono (h.pay (by cost)) (Real.rpow_le_rpow_of_exponent_le L (by cost))

lemma exit_on :
    ((cv (r.exit out i)).right (r.post t rom out i)).On (t.l.track out i.1) σ 0 1 (h.b.x 10) fee := by
  refine h.right h.post_ctrl ?_
  simp only [Function.comp_def, post, drift_inv, Arr.eval_mul, pre_eval, drift_eval]
  have bound := (h.core_z (c := σ) (h.α ..) h.state).mono.ab.mono h.basin_le
  exact h.through_on (c := (r.run rom out i).core.eval ∘ (r.P t out i).eval ∘ σ)
    h.tile.exit (h.box .steer 0) bound.fst bound.snd

lemma steer :
    (r.trail t rom .steer out i).On (t.l.track out i.1) σ 0 1 (h.b.x 10) fee :=
  (h.enter_on.append h.reset_on h.glue₁).append h.exit_on h.glue₂

/-! ## Delivery -/

lemma deliver (p) (hp : r.Pivot t .deliver i p) :
    (r.trail t rom .deliver out i).On (t.l.track out i.1) (chart t .deliver i p) 0 1 (h.b.x 10) fee := by
  dsimp only [trail]
  rw [paid, drift_inv]
  have a := h.box .deliver p
  have q := h.position .deliver p
  have y := h.delivery_momentum p hp
  have state : h.b.B ρ 0 (fun z => (chart t .deliver i p z).2) :=
    ab_pair (q.mono (j := 0)).ab (y.mono ((min_le_right ..).trans h.b.zero.ge))
  refine h.right (h.drift_ctrl (c := chart t .deliver i p) (h.one h.tile.send.length) a state _) ?_
  simp only [Function.comp_def, drift_eval]
  exact h.through_on h.tile.send a (q.mono.ab.mono h.basin_le) (y.mono (min_le_left ..))

/-! ## Results -/

include h in
lemma route (c) : r.Route t rom c out i := by
  refine ⟨h.start c, h.stop c, h.positive c, h.short c, ?_, ?_⟩
  · intro p hp
    cases c
    · obtain rfl : p = 0 := hp
      exact h.steer
    · exact h.deliver p hp
  · intro p hp
    cases c
    · obtain rfl : p = 0 := hp
      have v := (h.H_ctrl (c := σ) (h.α ..) h.state).shrink h.big
      exact v.mono (h.b.le (by decide : (3 : ℤ) ≤ 10))
    · have v := (h.deliver p hp).stop
      rw [receipt] at v
      exact v

end Facts

end

/-- Nominal analysis of the steering and delivery legs. -/
public theorem Good.nominal [t.k.Strong] (hr : r.Good t rom) (ht : t.Good)
    (he : E.Spec) : r.Nominal t rom :=
  fun out => (eventually_facts hr ht he out).mono fun _ h => ⟨h.route, h.aimed⟩

/-! ## Radius checks for prediction -/

section
variable (r t rom out i)

/-- Admissible query at the reset. -/
public structure Fits (x : Loc D.d) : Prop where
  mem : x ∈ ResetPlan.domain t.l t.k i.1 (Kit.priv rom i)
  core : (r.run rom out i).core.Reg (t.l.g i.1) (t.l.g i.1) x
  step : ∀ j ≤ (r.run rom out i).trail.len,
    ((r.run rom out i).trail.loc j).Reg (t.l.g i.1) (t.l.g i.1) x

end

section
variable (t) (n : ℕ)

/-- A readout query with analytic margin for approximate inputs. -/
public structure Pocket (x : Loc D.d) (a : Arr D.d) : Prop where
  regular : a.Reg (t.l.g n) (t.l.g n) x
  bound : ABound (scaleL n ^ (-1 : ℝ)) (readout (t.l.g n) a) x (scaleL n ^ (1 : ℝ))
  margin : ABound (scaleL n ^ (-1 : ℝ)) (fun z => z.1 - t.l.ref) x (t.l.rad / 2)

end

section
variable (r t rom out i)

/-- Reduced point at the far side of the core. -/
@[expose] public def atExit (x : Loc D.d) : Loc D.d :=
  (r.run rom out i).core.eval ((r.P t out i).eval x)

/-- All the local queries for steering. The reset permits approximation on
its specified domain directly. Through paths, the two drifts and the two
shears instead have rate prediction via `RunsR` (arbitrary polynomial
bit precision) methods, so we want analytic margins to allow approximate queries. -/
public structure Steer (x : Loc D.d) : Prop where
  fits : r.Fits t rom out i ((r.P t out i).eval x)
  turn : Pocket t i.1 x (r.P t out i)
  drift₁ : Pocket t i.1 x (drift t.l out i.1 (r.enter out i).len)
  enter : ∀ j ≤ (r.enter out i).len,
    Pocket t i.1 x ((Bridge.convert t.l out i.1 (r.enter out i)).loc j)
  undo : Pocket t i.1 (r.atExit t rom out i x) (r.P t out i)⁻¹
  drift₂ : Pocket t i.1 (r.atExit t rom out i x)
    (drift t.l (!out) i.1 ((r.enter out i).len + (r.exit out i).len + (r.send out i).len))
  exit : ∀ j ≤ (r.exit out i).len, Pocket t i.1 (r.atExit t rom out i x)
    ((Bridge.convert t.l out i.1 (r.exit out i)).loc j)

/-- Local queries for delivery. -/
public structure Deliver (x : Loc D.d) : Prop where
  fee : Pocket t i.1 x (drift t.l (!out) i.1 (r.send out i).len)
  send : ∀ j ≤ (r.send out i).len,
    Pocket t i.1 x ((Bridge.convert t.l out i.1 (r.send out i)).loc j)

end

namespace Facts

open scoped FastNormed FastBox

variable (h : r.Facts t rom out i)
local notation "ρ" => h.b.x 1

/-- Test chart for local margin around an actual readout query. -/
def probe (x z : Loc D.d) := x + h.b.x (-110001) • z

variable {x : Loc D.d}

lemma restore {F : Type} [FastBox F] {f : Loc D.d → F} {v}
    (hf : ABound 1 (f ∘ h.probe x) 0 v) :
    ABound (scaleL i.1 ^ (-1 : ℝ)) f x v := by
  let a := h.b.x (-110001)
  have pos : 0 < a := h.b.pos _
  let zoom (z : Loc D.d) := a⁻¹ • (z - x)
  have bound := (ABound.const a⁻¹).smul
    (ABound.sub_center (x := x) (r := scaleL i.1 ^ (-1 : ℝ)))
  have small : ‖a⁻¹‖ * scaleL i.1 ^ (-1 : ℝ) < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr pos.le), inv_mul_lt_iff₀ pos, mul_one]
    exact lt_of_le_of_lt (h.pay (by let := h.strong; cost))
      (h.b.lt (by decide : (-120000 : ℤ) < -110001))
  have inv z : h.probe x (zoom z) = z := by
    change x + a • a⁻¹ • (z - x) = z
    rw [smul_inv_smul₀ pos.ne', add_sub_cancel]
  exact (hf.comp_zero (f := zoom) bound small).congr fun z _ => congrArg f (inv z).symm

lemma record {a}
    (ha : ABound ρ (fun z => (h.probe x z).1 - t.l.ref) 0 (t.l.rad / 2))
    (hc : Controlled (t.l.g i.1) a (h.probe x) 0 1 ρ) :
    Pocket t i.1 x a where
  regular := by
    have g := hc.regular 0 (Metric.mem_ball_self zero_lt_one)
    rwa [probe, smul_zero, add_zero] at g
  bound := (h.restore hc.bound).mono (h.afford (by let := h.strong; cost))
  margin := h.restore (ha.shrink h.big)

lemma shift : h.b.B ρ (-110000) (fun z : Loc D.d => h.b.x (-110001) • z) :=
  ((h.b.coin (-110001)).smul h.value).mono

lemma offset
    (hx : ‖x.1 - t.ref i‖ ≤ h.b.x (-95990)) :
    ABound ρ (fun z => (h.probe x z).1 - t.l.ref) 0 (t.l.rad / 2) :=
  h.half (a := fun z => (h.probe x z).1)
    ((((h.b.const hx).add h.shift.fst).mono (j := -95989)).congr fun _ => add_sub_right_comm ..)

lemma offset_state
    (hx : ‖x.2‖ ≤ h.b.x (-92000)) :
    h.b.B ρ (-91999) (fun z => (h.probe x z).2) :=
  ((h.b.const hx).add h.shift.snd).mono

lemma record_turn {w : ℝ} (hw : ‖w‖ ≤ h.b.x 1920)
    (ha : ABound ρ (fun z => (h.probe x z).1 - t.l.ref) 0 (t.l.rad / 2))
    (hz : h.b.B ρ (-91999) (fun z => (h.probe x z).2)) :
    Pocket t i.1 x (gate t i out w) :=
  h.record ha (((h.through (c := h.probe x) ha hw hz).1.shrink h.big).mono
    (h.b.le (by decide)))

lemma ball {z : Loc D.d} (hz : ‖z‖ ≤ 1 / 2) : z ∈ Metric.ball 0 ρ :=
  mem_ball_zero_iff.mpr (hz.trans_lt ((by norm_num : (1 / 2 : ℝ) < 1).trans_le h.big))

include h

lemma steering (z : Loc D.d) (hz : ‖z‖ ≤ 1 / 2) :
    r.Steer t rom out i (chart t .steer i 0 z) := by
  let c := chart t .steer i 0
  let x := c z
  let y := r.atExit t rom out i x
  have ha := h.α .steer 0
  have hx := ha.ab.bound z (h.ball hz)
  have a := h.offset (x := x) hx
  have a' := h.offset (x := y) hx
  have u := h.offset_state (x := x)
    ((h.state.mono (j := -92000)).ab.bound z (h.ball hz))
  have v := h.offset_state (x := y)
    ((h.core_z (c := c) ha h.state).ab.bound z (h.ball hz))
  constructor
  · have q := h.core_ctrl (c := c) ha h.state
    have pin := (h.P_in (c := c) ha h.state).ab.bound z (h.ball hz)
    have reached := mem_ball_iff_norm.mpr (pin.trans_lt h.open_room)
    exact ⟨Metric.ball_subset_closedBall reached, q.regular z (h.ball hz),
      fun j hj => (h.cal.on.control j hj).regular _ reached⟩
  · exact h.record_turn h.coeff_le a u
  · exact h.record a ((h.drift_ctrl (h.one h.tile.enter.length) a u.mono _).shrink h.big)
  · intro j hj
    have width := u.ab.mono h.basin_le
    exact h.record a ((h.through_on h.tile.enter a width.fst width.snd).control j hj)
  · rw [back]
    exact h.record_turn (by rw [norm_neg]; exact h.coeff_le) a' v
  · have sum := h.three h.tile.enter.length h.tile.exit.length h.tile.send.length
    exact h.record a' ((h.drift_ctrl sum a' v.mono _).shrink h.big)
  · intro j hj
    have width := v.ab.mono h.basin_le
    exact h.record a' ((h.through_on h.tile.exit a' width.fst width.snd).control j hj)

lemma delivery {p} (hp : r.Pivot t .deliver i p)
    (z : Loc D.d) (hz : ‖z‖ ≤ 1 / 2) :
    r.Deliver t out i (chart t .deliver i p z) := by
  let x := chart t .deliver i p z
  have a := h.offset (x := x) ((h.α .deliver p).ab.bound z (h.ball hz))
  have q : h.b.B ρ (-91999) (fun z => (h.probe x z).2.1) :=
    ((h.b.const ((h.position .deliver p).ab.bound z (h.ball hz))).add h.shift.snd.fst).mono
  have s : ABound ρ (fun z => (h.probe x z).2.2) 0 (min (r.thin i.1) 1) := by
    have offset :=
      ((h.b.const ((h.delta p).ab.bound z (h.ball hz))).add h.shift.snd.snd).mono (j := -100998)
    exact (((ABound.const p).add offset.ab).mono (h.width p hp)).congr fun _ _ =>
      ((add_assoc ..).symm.trans (congrArg (· + _) (add_sub_cancel ..))).symm
  constructor
  · have state : h.b.B ρ 0 (fun z => (h.probe x z).2) :=
      ab_pair (q.mono (j := 0)).ab (s.mono ((min_le_right ..).trans h.b.zero.ge))
    exact h.record a ((h.drift_ctrl (h.one h.tile.send.length) a state _).shrink h.big)
  · intro j hj
    exact h.record a ((h.through_on h.tile.send a (q.ab.mono h.basin_le)
      (s.mono (min_le_left ..))).control j hj)

end Facts

public theorem Good.pockets [t.k.Strong] (hr : r.Good t rom) (ht : t.Good)
    (he : E.Spec) (out : Side) :
    ∀ᶠ i in t.ctx.l,
      (∀ z, ‖z‖ ≤ 1 / 2 → r.Steer t rom out i (chart t .steer i 0 z)) ∧
      (∀ p, r.Pivot t .deliver i p → ∀ z, ‖z‖ ≤ 1 / 2 →
        r.Deliver t out i (chart t .deliver i p z)) :=
  (eventually_facts hr ht he out).mono fun _ h => ⟨h.steering, fun _ => h.delivery⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Paving
