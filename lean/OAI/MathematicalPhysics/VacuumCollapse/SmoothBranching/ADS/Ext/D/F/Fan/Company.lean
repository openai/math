module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Theater.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Chirp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import Mathlib.LinearAlgebra.Vandermonde
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Phases and dictionary at the final splitter (ADS demit)

* Axial price placement.
* Tuning for accurate eikonal and exact phase payments.
* Clause tables, phase signatures.
-/

/-!
# Axial price placement at the final splitter (ADS demit)

Prescribe all pitches as a large multiple of the seed weights, encoding
also the transaction ID at a smaller but still distinctive scale. Round
to the mesh and correct the marked pitch to pay for the target exactly.

Short-charge comparisons decode the charge (up to multiples of the
payment relation) and the transaction itself. This also globally
isolates each leg up to small harmonic multiples, for later emission.
To meet the small-height rational ratio condition there, we use seeds
with rational weights, giving leading ratios **exactly**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

noncomputable section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

section
open ZoomCalc E.Place T.Glide
open scoped Matrix

open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast]

namespace Theater

public section
open scoped ZoomCalc.KGrow

variable {t : Theater} {g : Gear}

section
variable (t)

/-- Leading axial unit. -/
@[expose] def principal := t.G * t.mz

/-- Encoding pitch. -/
@[expose] def code := mon (-3 * old t.y)

/-- Energy per axial pitch, at nominal axial velocity. -/
@[expose] def rate (r) :=
  t.coin (t.pane r) / (1 - t.S.vz r * t.l.τ^3)

/-- With prices paid. -/
structure Priced (g : Gear) : Prop extends t.Aim g where
  scale (r) : t.S.scale r = 2*K.pi*t.rate r*t.principal
  lift_pitch (i) : Lifts (fun a => t.S.pitch a i)
  pitch (a i) : IntK (t.S.pitch a i / t.mz)
  pay (a) : ∑ i, t.S.pitch a i = t.C.ax (t.S.pay a)
  coding : ∃ j : t.S.Tx → K,
    (∀ a, Price (-old t.y) (j a)) ∧
    (∀ a b, a ≠ b → Low 0 (j a - j b)) ∧
    ∀ a i, Price (-1.5 * old t.y)
      (t.S.pitch a i - (t.principal + t.code * j a)*t.S.weight i)

theorem old_gt : 1000*t.db < old t.y := by eprice [t.y.pos]

theorem old_pos : 0 < old t.y := by linarith [t.old_gt, t.db_pos]

theorem fast_gt : 10000*old t.y < fast t.y := by eprice [t.y.pos]

theorem fast_pos : 0 < fast t.y := by linarith [t.fast_gt, t.old_pos]

theorem freq_eq : t.ω = fast t.y + 2.6*t.db := by
  unfold Chance.ω fast Fan.d Chance.db
  rw [← db_mul]; ring

theorem eta_gt : 10 * old t.y < t.η := by eprice [t.y.pos]

theorem tilt_pos : 0 < tilt t.y := by eprice [t.y.pos]

end

namespace Session
variable (h : t.Session)
include h

theorem budget : t.w < 0.1*t.db := by linarith [h.lamp.small, h.lamp.nonneg]

theorem mesh_low : Low 0 t.mz := int_low h.valid.mz_int h.valid.mz_pos.ne'

theorem mesh_price : Price (-t.db) t.mz :=
  h.valid.mz_price.mono (by linarith [h.budget, t.db_pos])

theorem ℓ : 1/2 < t.b.ℓ t.b.pdag ∧ t.b.ℓ t.b.pdag < 2 := by
  have r := h.valid.regular
  exact r.ℓ_pos (r.pdag.trans_lt (by linarith [r.quiet_small, r.near_small, r.wide.pos]))

theorem cu_pos : 0 < t.b.cu t.b.pdag :=
  div_pos h.valid.regular.vz.pos ((by norm_num : (0:K) < 1/2).trans h.ℓ.1)

theorem cu : Price (-t.w) (t.b.cu t.b.pdag) ∧ Low t.w (t.b.cu t.b.pdag) := by
  unfold Spine.cu
  have v := h.valid.regular.vz
  zprice [v.pos, v.val, v.inv, show ExactPrice 0 (t.b.ℓ t.b.pdag) by kgrow [h.ℓ]]

theorem principal_pos : 0 < t.principal :=
  pos_of_mul_pos_left ((mon_pos _).trans_le h.valid.G_lo) h.cu_pos.le

theorem G_pos : 0 < t.G := pos_of_mul_pos_left h.principal_pos h.valid.mz_pos.le

theorem principal :
    Price (-fast t.y-3*t.db) t.principal ∧ Low (-fast t.y-2*t.db) t.principal := by
  have e : ExactPrice (-t.ω) (t.principal * t.b.cu t.b.pdag) := by
    unfold Theater.principal
    zprice +sign [h.valid.G_lo, h.valid.G_hi]
  zprice [e, h.cu, h.budget, t.freq_eq, t.db_pos]

end Session

namespace Dawn
variable (h : t.Dawn g)
include h

theorem vz (r) : Price 0 (t.S.vz r) :=
  (h.velocity r).1.mono t.tilt_pos.le

theorem denom (r) : ExactPrice 0 (1 - t.S.vz r*t.l.τ^3) := by
  zprice [h.session.τ, h.vz r, t.db_pos]

theorem denom_pos (r) : 0 < 1 - t.S.vz r*t.l.τ^3 := by
  zprice +sign [h.session.τ, h.vz r, t.db_pos]

theorem rate_pos (r) : 0 < t.rate r :=
  div_pos (h.ray r).coin_pos (h.denom_pos r)

theorem rate (r) : Price (2.59*t.db) (t.rate r) ∧ Low (2.61*t.db) (t.rate r) := by
  unfold Theater.rate
  zprice [(h.ray r).coin, h.denom r]

theorem lift_rate : Lifts t.rate := by
  unfold Theater.rate
  zmove [h.lifts_coin, h.lifts_velocity]
  exact fun _ _ => (h.denom _).ne_zero

theorem lift_pay : Lifts t.S.pay := (LiftsOn.fst .id).post h.target

theorem count_tx : Price (-100*t.db) (tabCard t.S.Tx) := by
  rw [tabCard_prod, tabCard_fin]
  norm_num
  zprice [h.count]

theorem weight (i) : ExactPrice 0 (t.S.weight i) := by
  rw [h.wt]
  kgrow [h.seed.nonzero i]

theorem weight_range (i) : 0.5 < |t.S.weight i| ∧ |t.S.weight i| < 4 := by
  rw [h.wt]
  kgrow [(h.seed.weight i).1, (h.seed.weight i).2]

theorem mass : ∑ i, t.S.weight i = 0 := by simp only [h.wt, ← map_sum, h.seed.mass, map_zero]

end Dawn

section Award
omit [Zoom] [Forecast]

variable {A : Type} [AddCommGroup A]

/-- Assign any imbalance at the mark. -/
@[expose] def award (x : A) (f : Leg → A) (i : Leg) : A :=
  f i + if i = mark then x - ∑ j, f j else 0

theorem sum_award (x : A) (f : Leg → A) : ∑ i, award x f i = x := by
  simp [award, Finset.sum_add_distrib]

theorem off_award {i} (e : i ≠ mark) (x : A) (f : Leg → A) : award x f i = f i := by
  simp [award, e]

/-- Deduce the last leg by balancing. -/
theorem award_last (P : A → Prop) (zero : P 0)
    (sub : ∀ x y, P x → P y → P (x-y)) {f : Leg → A}
    (away : ∀ i, i ≠ mark → P (f i)) (all : P (∑ i, f i)) (i) : P (f i) := by
  by_cases e : i = mark
  · subst i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mark)] at all
    rw [← add_sub_cancel_right (f mark) (∑ j ∈ Finset.univ.erase mark, f j)]
    refine sub _ _ all (Finset.sum_induction _ P (fun x y a b => ?_) zero
      (fun i h => away i (Finset.mem_erase.mp h).1))
    simpa using sub _ _ a (sub _ _ zero b)
  exact away _ e

theorem price_last [Prices A] [PriceGroup A] {f : Leg → A} {p}
    (away : ∀ i, i ≠ mark → Price p (f i)) (all : Price p (∑ i, f i)) (i) :
    Price p (f i) := award_last _ .zero (fun _ _ => Price.sub) away all i

end Award

omit [Forecast] in
theorem lifts_award {A R : Type} [Reps A R] {x : A → K} {f : A → Leg → K}
    (u : Lifts x) (v : ∀ i, Lifts (fun a => f a i)) (i : Leg) :
    Lifts (fun a => award (x a) (f a) i) := by
  by_cases e : i = mark <;> simp [award, e] <;> zmove [u, v]

theorem price : Next Aim Priced := by
  intro t g h
  obtain ⟨j, lj, ij, rj⟩ := TableTheory.enumerate (A := t.S.Tx)
  have ji (a) : IntK (j a) ∧ 0 ≤ j a ∧ j a < tabCard t.S.Tx :=
    Set.ext_iff.mp rj (j a) |>.mp ⟨a, rfl⟩
  let target (i) (a) := (t.principal + t.code * j a)*t.S.weight i
  have lt (i) : Lifts (fun a => target i a / t.mz) := by
    simp only [target, div_eq_mul_inv]
    zmove [lj]
  choose r lr er using fun i => round_table (lt i)
  let pitch (a) := award (t.C.ax (t.S.pay a)) (fun i => r i a * t.mz)
  have pay (a) : ∑ i, pitch a i = t.C.ax (t.S.pay a) := sum_award ..
  let t' := { t with S := { t.S with pitch, scale := fun w => 2*K.pi*t.rate w*t.principal } }
  have d : t'.Aim g := { h with clock := { h.clock with } }
  refine ⟨t'.S, t.choir, show t'.Priced g from ⟨d, fun _ => rfl, ?_, ?_, pay, j, ?_, ?_, ?_⟩⟩
  · exact lifts_award (h.lift_pay.post h.cast.published.ax)
      (fun i => (lr i).mul (.const t.mz))
  · intro a
    refine award_last IntK .zero (fun _ _ => IntK.sub)
      (f := fun i => pitch a i / t.mz) ?_ ?_
    · intro i e
      unfold pitch
      rw [off_award e, mul_div_cancel_right₀ _ h.valid.mz_pos.ne']
      exact (er i a).1
    · rw [← Finset.sum_div, pay]
      exact h.cast.ax _
  · intro a
    change Price (-old t.y) (j a)
    zprice +sign [(ji a).2, h.count_tx, t.old_gt, t.db_pos]
  · exact fun a b e => int_low ((ji a).1.sub (ji b).1) (sub_ne_zero.mpr (ij.ne e))
  · intro a
    have cost : -1.5*old t.y ≤ -t.db := by linarith [t.old_gt, t.db_pos]
    refine price_last (f := fun i => pitch a i - target i a) (p := -1.5*old t.y) ?_ ?_
    · intro i e
      unfold pitch
      rw [off_award e]
      have p : Price 0 (target i a / t.mz - r i a) := by zprice +sign [(er i a).2]
      have v := p.mul h.session.mesh_price
      rw [zero_add, sub_mul, div_mul_cancel₀ _ h.valid.mz_pos.ne'] at v
      simpa using (v.mono cost).neg
    · unfold target
      rw [Finset.sum_sub_distrib, pay, ← Finset.mul_sum, h.mass, mul_zero, sub_zero]
      exact (h.old_ax _).mono (by linarith [t.old_pos])

theorem code_price (t : Theater) : ExactPrice (-3*old t.y) t.code := by unfold code; zprice []

/-- Release sign. -/
@[expose] def sign (t : Theater) (i : Leg) : K := if t.S.weight i < 0 then -1 else 1

@[expose] def freq (t : Theater) (a i) := t.sign i * t.S.pitch a i

theorem sign_eq (t : Theater) (i) : t.sign i = -1 ∨ t.sign i = 1 := by
  unfold sign; split <;> simp

theorem sign_mul (t : Theater) (i) : t.sign i * t.S.weight i = |t.S.weight i| := by
  by_cases e : t.S.weight i < 0
  · simp [sign, e, abs_of_neg e]
  · simp [sign, e, abs_of_nonneg (not_lt.mp e)]

theorem sign_abs (t : Theater) (i) : |t.sign i| = 1 := by
  rcases t.sign_eq i with e|e <;> simp [e]

theorem sign_price (t : Theater) (i) : ExactPrice 0 (t.sign i) := by kgrow [t.sign_abs i]

namespace Priced
variable (h : t.Priced g)
include h

theorem lift_scale : Lifts t.S.scale := by
  rw [funext h.scale]
  zmove [h.lift_rate]

theorem scale_pos (r) : 0 < t.S.scale r := by
  rw [h.scale]
  exact mul_pos (mul_pos (mul_pos two_pos K.pi_pos) (h.rate_pos r)) h.session.principal_pos

theorem scale_price (r) :
    Price (-fast t.y-t.db) (t.S.scale r) ∧ Low (-fast t.y+t.db) (t.S.scale r) := by
  rw [h.scale]
  zprice [h.rate r, h.session.principal, t.db_pos]

theorem leading (a i) :
    Price (-4*old t.y) (t.S.pitch a i - t.principal*t.S.weight i) := by
  obtain ⟨j, b, _, e⟩ := h.coding
  specialize e a i
  rw [add_mul, ← sub_sub] at e
  zprice [e, b a, h.weight i, t.old_pos, t.code_price]

theorem normalized (a i) :
    Price (fast t.y-4*old t.y) (t.S.pitch a i / t.principal - t.S.weight i) := by
  rw [div_sub' h.session.principal_pos.ne']
  zprice [h.leading a i, h.session.principal, t.db_pos]

theorem pitch_price (a i) : Price (-fast t.y-3*t.db) (t.S.pitch a i) := by
  rw [← sub_add_cancel (t.S.pitch a i) (t.principal*t.S.weight i)]
  exact ((h.leading a i).mono
    (by linarith [t.fast_gt, t.old_pos, t.db_pos])).add
      (by simpa using h.session.principal.1.mul (h.weight i).1)

theorem comparable (a i) :
    t.freq a i / t.mz / t.G ∈ Set.Icc (1/10 : K) 10 := by
  have p : High 0 (t.freq a i / t.principal - |t.S.weight i|) := by
    rw [freq, mul_div_assoc, ← t.sign_mul, ← mul_sub]
    exact ((t.sign_price i).1.mul (h.normalized a i)).high (by linarith [t.fast_gt, t.old_pos])
  rw [←div_mul_eq_div_div, mul_comm]
  change t.freq a i / t.principal ∈ _
  constructor <;> kgrow [p, h.weight_range i]

theorem freq_pos (a i) : 0 < t.freq a i :=
  (div_pos_iff_of_pos_right h.valid.mz_pos).mp
    ((div_pos_iff_of_pos_right h.session.G_pos).mp
      ((by norm_num : (0:K)<1/10).trans_le (h.comparable a i).1))

theorem freq_int (a i) : IntK (t.freq a i / t.mz) := by
  have e : IntK (t.sign i) := by
    rcases t.sign_eq i with e|e
    · exact e.symm ▸ IntK.one.neg
    · exact e.symm ▸ IntK.one
  rw [freq, mul_div_assoc]
  exact e.mul (h.pitch a i)

theorem ratio (i) :
    ∃ n d, ∀ a, Choir.Ratio t.chance (t.freq a i) n d := by
  obtain ⟨q, e⟩ := h.seed.rational i
  let z := |q|
  have d : 0 < (z.den:K) := Nat.cast_pos.mpr z.den_pos
  have v : (z.num:K) = |t.S.weight i| * z.den := by
    rw [← div_eq_iff d.ne', ← Rat.cast_def, h.wt, ← e, map_ratCast, Rat.cast_abs]
  have hp := mul_pos (abs_pos.mpr (h.weight i).ne_zero) d
  have eta : 0 < t.η := by linarith [t.eta_gt, t.old_pos]
  refine ⟨z.num, z.den, fun a =>
    ⟨.intCast _, .natCast _, v.symm ▸ hp, d,
     (Price.intCast _).mono (neg_nonpos.mpr eta.le), (Price.natCast _).mono (neg_nonpos.mpr eta.le),
     ?_⟩⟩
  rw [v, ← t.sign_mul, freq, show _ - _ = z.den * t.sign i *
      ((t.S.pitch a i - t.principal*t.S.weight i)/t.mz) by
    have := h.valid.mz_pos.ne'
    unfold principal
    field_simp]
  exact (((Price.natCast _).mul (t.sign_price i).1).mul
    ((h.leading a i).div h.session.mesh_low)).mono (by linarith [t.eta_gt, t.old_pos])

end Priced

namespace Dawn

variable (h : t.Dawn g)
include h

theorem line_exact {k} (s : Small k (2 * tests t.y)) (n : trim k ≠ 0) :
    ExactPrice 0 (t.S.lineEnergy k) := by
  simp only [Stage.lineEnergy, h.wt, ← map_intCast K.real, ← map_mul, ← map_sum]
  kgrow [h.seed.long s n]

omit h in
theorem line_sub (t : Theater) (k l) :
    t.S.lineEnergy (k-l) = t.S.lineEnergy k - t.S.lineEnergy l := by
  simp [Stage.lineEnergy, sub_mul, Finset.sum_sub_distrib]

theorem line_same {k l} (e : trim k = trim l) :
    t.S.lineEnergy k = t.S.lineEnergy l := by
  apply sub_eq_zero.mp
  rw [← line_sub, Stage.lineEnergy]
  have d (i) : (k-l) i = k mark - l mark := by
    have := congrFun e i
    rw [Pi.sub_apply]
    unfold trim at this
    omega
  simp only [d, ← Finset.mul_sum, h.mass, mul_zero]

theorem line_inj {k l} (s : Small k (tests t.y)) (r : Small l (tests t.y))
    (d : High 0 (t.S.lineEnergy k - t.S.lineEnergy l)) :
    trim k = trim l := by
  rw [← line_sub] at d
  by_contra n
  have u := s.add r.neg
  rw [← sub_eq_add_neg, ← two_mul] at u
  exact (h.line_exact u (by rwa [sub_eq_add_neg, trim_add, trim_neg, ← sub_eq_add_neg, Ne, sub_eq_zero])).2 d

end Dawn

theorem line_price {a : t.S.Tx} {α : K} {p : ℝ}
    (e : ∀ i, Price p (t.S.pitch a i - α*t.S.weight i)) (k) :
    Price p (t.S.bill a k - α*t.S.lineEnergy k) := by
  rw [Stage.bill, Stage.lineEnergy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [mul_left_comm α, ← mul_sub]
  simpa using (Price.intCast (k i)).mul (e i)

namespace Priced

variable (h : t.Priced g)
include h

variable {a b : t.S.Tx} {k l : Charge}

/-- Short charge comparisons with the transaction tag. -/
theorem decode (sk : Small k (tests t.y)) (sl : Small l (tests t.y))
    (n : trim k ≠ 0)
    (d : Price (-1.5*old t.y) (t.S.bill a k - t.S.bill b l)) :
    trim k = trim l ∧ a = b := by
  have e : trim k = trim l := by
    apply h.line_inj sk sl
    have u := (line_price (h.leading a) k).sub (line_price (h.leading b) l)
    rw [sub_sub_sub_comm, ← mul_sub] at u
    zprice [d, u, h.session.principal.2, t.fast_gt, t.old_pos, t.db_pos]
  refine ⟨e, ?_⟩
  obtain ⟨j, _, ij, x⟩ := h.coding
  have u := (line_price (x a) k).sub (line_price (x b) l)
  rw [← h.line_same e, sub_sub_sub_comm, ← sub_mul, add_sub_add_left_eq_sub, ← mul_sub] at u
  by_contra ne
  have bill := (h.line_exact (sk.mono (by omega)) n).2
  have p := d.sub u
  rw [sub_sub_cancel] at p
  zprice [p, t.code_price, ij a b ne, bill, t.old_pos]

variable {i j : Leg} {n m : ℤ}

theorem pitch_unique (x : n.natAbs ≤ tests t.y) (y : m.natAbs ≤ tests t.y) (ne : n ≠ 0)
    (e : n * t.S.pitch a i = m * t.S.pitch b j) :
    a = b ∧ i = j := by
  have sm (i : Leg) {n : ℤ} (x : n.natAbs ≤ tests t.y) :
      Small (Pi.single i n) (tests t.y) := by
    intro j; by_cases a : j=i <;> simp [a, x]
  have z : trim (Pi.single i n) ≠ 0 := by
    rw [trim_single]
    exact fun g => ne (note_inj ne (g.trans (zero_smul ℤ (note i)).symm)).2
  have d := h.decode (a := a) (b := b) (sm i x) (sm j y) z (by simp [e])
  rw [trim_single, trim_single] at d
  exact ⟨d.2, (note_inj ne d.1).1⟩

theorem freq_unique (x : n.natAbs ≤ tests t.y) (y : m.natAbs ≤ tests t.y) (ne : n ≠ 0)
    (e : n * t.freq a i = m * t.freq b j) :
    a = b ∧ i = j := by
  rw [freq, freq] at e
  have f {m} := h.pitch_unique (a := a) (i := i) (b := b) (j := j) (m := m) x
  rcases t.sign_eq i with p|p <;> rcases t.sign_eq j with q|q <;> simp [p, q] at e
  · exact f y ne e
  · refine f (m := -m) (by simpa) ne ?_
    simpa using congr(-$e)
  · exact f (m := -m) (by simpa) ne (by simpa using e)
  · exact f y ne e

end Priced

namespace Aim

variable (h : t.Aim g)
include h

theorem seed_cert [Tree.Theory] [Gen.Frame] : t.S.Gaps t.y ∧ t.S.Rank := by
  choose s _ hs using h.shape
  let b := fun a : t.S.Tx => s a.1 + 10*a.2.val
  let q := fun r => t.tangent r - t.C.vx r
  refine h.seed.certify (fun i => q (t.S.onRay (i, 0))) b ?_ ?_ h.wt
    (fun r => (h.yaw r).1.high t.tilt_pos) (fun r => (h.yaw r).ne_zero)
  · intro a
    simp [b]
  rintro ⟨p, j⟩
  let r := t.S.onRay (p, j)
  have d : q r ≐ₖ[g.room] 1 := h.tangent_diff r
  change g.shape.Realized t.S (p, j) (q r) _
  refine ⟨h.wt, ?_, h.toExact d, h.exactε, ?_⟩
  · intro i
    simp only [b]
    rw [← add_assoc, ← hs, mul_comm, h.rise_mul]
    rw [add_comm]
    exact (sub_add_sub_cancel ..).symm
  · rw [shadows_zero_iff]
    intro e v
    kgrow [h.tiny, d, v]

theorem lift_old : Lifts (Stage.oldMom t.C) := by
  unfold Stage.oldMom
  simp only [Stage.beam_eq]
  zmove [h.cast.published.vx, h.cast.published.vz]

theorem lift_mom (i) : Lifts (fun a => t.S.mom a i) := by
  simp only [Stage.mom_eq, Stage.beam_eq]
  zmove [h.lifts_velocity, h.lifts_onRay, h.lifts]
  zside

theorem lift_row (i) : Lifts (fun r => t.S.payRow r i) := by
  unfold Stage.payRow Stage.yaw
  split <;> zmove [h.lifts_velocity, h.cast.published.vz]

theorem screen (i) : Lifts (fun r => Stage.screen t.C r i) := by
  unfold Stage.screen Gen.pol SW.pols EE.sym Matrix.vecMulVec SW.Rosen.co SW.Rosen.vec
  split <;> zmove [h.cast.published.vz, h.cast.published.vx]

theorem lift_column (d : t.S.Gaps t.y) (i) : Lifts (fun a => t.S.column a i) := by
  unfold Stage.column Tree.softFactor Tree.dot
  dsimp only
  zmove [h.lift_mom, h.lift_old, h.lift_row, h.screen, h.lifts_onRay]
  · zside
  · exact fun i _ a _ => mul_ne_zero two_ne_zero (d.delta a i).ne_zero
  · zside
  · intro a _
    unfold Stage.payRow
    split
    · exact pow_ne_zero _ (h.yaw _).ne_zero
    · exact (h.yaw _).ne_zero

theorem mix (d : t.S.Gaps t.y) : Lifts t.S.mix := by
  unfold Stage.mix
  zmove [h.lift_column d]
  zside

end Aim

end
end Theater

/-! ## Lattice subgroup -/

namespace Phase

omit [Request] [Design] [Forecast]

public section

/-- Phases and their companion axial pitches in the lattice. -/
@[expose] def lattice (b : Ann K) (l : Lamp) (g : Glass) (d : K) : AddSubgroup (Phase × K) where
  carrier := {x | x.1.Lattice b l g d x.2}
  zero_mem' := by
    refine ⟨0, .zero, fun _ _ => ?_⟩
    change 0 * _ + 0 * _ = 0 * _ * _ + (_ + 0 * _)/_
    simp
  add_mem' := by
    rintro ⟨x, a⟩ ⟨y, c⟩ ⟨m, h, r⟩ ⟨n, k, s⟩
    refine ⟨_, h.add k, fun u z => ?_⟩
    change (x.energy+y.energy)*u+(x.z+y.z)*z = (x.k+y.k)*_*_+ (_+(a+c)*_)/_
    linear_combination r u z + s u z
  neg_mem' := by
    rintro ⟨x, a⟩ ⟨m, h, r⟩
    refine ⟨_, h.neg, fun u z => ?_⟩
    change -x.energy*u + -x.z*z = -x.k*_*_+ (_+ -a*_)/_
    linear_combination -r u z

end
end Phase

/-! ## Leg energies and lattice -/

namespace Theater

public section

@[expose] section
variable (t : Theater)

/-- Old phase to pay. -/
def due (a) := t.C.phase (t.S.pay a)

/-- Energy. -/
def E (a) :=
  award (t.due a).energy (fun i => t.rate (t.S.onRay a)*t.S.pitch a i)

/-- Axial covector component. -/
def Z (a) :=
  award (t.due a).z (fun i => -(t.S.vz (t.S.onRay a) * t.E a i))

/-- Actual axial velocity. -/
def vel (a i) := -t.Z a i / t.E a i

/-- Twist. -/
def twist (a) :=
  award (t.due a).k
    (fun i => t.speed (t.pane (t.S.onRay a)) (t.E a i) (t.S.pitch a i)
      / (2*K.pi*t.l.M))

/-- Energy normalization factor. -/
def norm (r) := 2*K.pi/t.S.scale r

/-- Actual relative energy. -/
def B (a i) := t.norm (t.S.onRay a)*t.E a i

/-- Affine data fixed in the fitted transaction. -/
def fit (a i) (p : Glass.XS K) := Phase.mk (t.E a i) (t.Z a i) p (t.twist a i)

/-- Accuracy exponent for relative energy and axial planarity. -/
abbrev loud := fast t.y - 5*old t.y

end

variable {t : Theater} {g : Gear}

theorem loud_pos (t : Theater) : 0 < t.loud := by
  unfold loud
  linarith [t.fast_gt, t.old_pos]

theorem E_pay (t : Theater) (a) : ∑ i, t.E a i = (t.due a).energy := sum_award ..

theorem Z_pay (t : Theater) (a) : ∑ i, t.Z a i = (t.due a).z := sum_award ..

theorem fit_pay (t : Theater) (a) {p : Leg → Glass.XS K}
    (sp : ∑ i : Leg, p i = (t.due a).trans) :
    ∑ i, t.fit a i (p i) = t.due a := by
  apply Phase.ext
  · exact (map_sum Phase.energyHom _ _).trans (t.E_pay a)
  · exact (map_sum Phase.axialHom _ _).trans (t.Z_pay a)
  · exact (map_sum Phase.transHom _ _).trans sp
  · exact (map_sum Phase.kHom _ _).trans (sum_award ..)

namespace Dawn

variable (h : t.Dawn g)
include h

theorem due (a) : t.Head (t.pane (t.S.onRay a)) (t.due a) (t.C.ax (t.S.pay a)) :=
  h.old_head (h.positive _).ne'

theorem lift_due : Phase.Public t.due := by
  have p := h.cast.published.phase
  exact ⟨h.lift_pay.post p.energy, h.lift_pay.post p.z,
    fun _ => h.lift_pay.post (p.trans _), h.lift_pay.post p.k⟩

theorem dues (a) : Price (-1.01*old t.y) (t.due a).energy ∧
    Price (-1.01*old t.y) (t.due a).z := by
  have e : Price (-1.01*old t.y) (t.due a).energy := h.cast.energy _
  have z : Price 0 ((t.due a).energy⁻¹ * (t.due a).z) := ((h.due a).bounded _ zero_patch).apply 1
  exact ⟨e, by simpa [mul_inv_cancel_left₀ (h.due a).energy] using e.mul z⟩

end Dawn

namespace Priced

variable (h : t.Priced g)
include h

theorem norm (r) :
    Price (fast t.y-t.db) (t.norm r) ∧ Low (fast t.y+t.db) (t.norm r) := by
  unfold Theater.norm
  zprice [h.scale_price r]

theorem norm_rate (r) : t.norm r * t.rate r = t.principal⁻¹ := by
  rw [Theater.norm, h.scale]
  have := (h.rate_pos r).ne'
  have := h.session.principal_pos.ne'
  have := K.pi_pos.ne'
  field_simp

theorem B_close (a) : ∀ i, Price t.loud (t.B a i - t.S.weight i) := by
  refine price_last ?_ ?_
  · intro i n
    unfold B E
    rw [off_award n, ← mul_assoc, h.norm_rate, inv_mul_eq_div]
    exact (h.normalized a i).mono (by unfold loud; linarith [t.old_pos])
  · unfold B
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, t.E_pay, h.mass, sub_zero]
    exact ((h.norm _).1.mul (h.dues a).1).mono
      (by unfold loud; linarith [t.old_gt, t.db_pos])

theorem B_exact (a i) : ExactPrice 0 (t.B a i) := by
  zprice [h.B_close a i, h.weight i, t.loud_pos]

theorem E_price (a i) :
    Price (-fast t.y-t.db) (t.E a i) ∧ Low (-fast t.y+t.db) (t.E a i) := by
  have v := h.B_exact a i
  unfold B at v
  zprice [v, h.norm (t.S.onRay a)]

theorem E_ne (a i) : t.E a i ≠ 0 := (h.E_price a i).2.ne_zero

theorem vel_close (a i) : Price t.loud (t.vel a i - t.S.vz (t.S.onRay a)) := by
  have p : Price (-1.01*old t.y)
      (-t.Z a i - t.E a i*t.S.vz (t.S.onRay a)) := by
    refine price_last (f := fun i => -t.Z a i - t.E a i*t.S.vz (t.S.onRay a)) ?_ ?_ i
    · intro j n
      unfold Z
      rw [off_award n, neg_neg, mul_comm _ (t.E ..), sub_self]
      exact .zero
    · rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, t.Z_pay, t.E_pay]
      zprice [h.dues a, h.toDawn.vz (t.S.onRay a)]
  rw [vel, div_sub' (h.E_ne a i)]
  exact (p.div (h.E_price a i).2).mono (by unfold loud; linarith [t.old_gt, t.db_pos])

theorem vel_price (a i) : Price 0 (t.vel a i) := by
  simpa using ((h.vel_close a i).mono t.loud_pos.le).add (h.vz (t.S.onRay a))

theorem lift_norm : Lifts t.norm := LiftsOn.div (.const _) h.lift_scale
  (fun _ _ => (h.scale_pos _).ne')

theorem lift_E (i) : Lifts (fun a => t.E a i) :=
  lifts_award h.lift_due.energy
    (fun i => (h.lifts_onRay.post h.lift_rate).mul (h.lift_pitch i)) _

theorem lift_Z (i) : Lifts (fun a => t.Z a i) :=
  lifts_award h.lift_due.z
    (fun i => ((h.lifts_onRay.post h.lifts_velocity).mul (h.lift_E i)).neg) _

theorem lift_vel (i) : Lifts (fun a => t.vel a i) :=
  (h.lift_Z i).neg.div (h.lift_E i) (fun _ _ => h.E_ne _ _)

theorem lift_B (i) : Lifts (fun a => t.B a i) :=
  (h.lifts_onRay.post h.lift_norm).mul (h.lift_E i)

theorem lift_twist (i) : Lifts (fun a => t.twist a i) := by
  unfold twist
  refine lifts_award h.lift_due.k (fun j => ?_) i
  unfold speed Theater.pitch
  zmove [h.lift_E, h.lifts_onRay, h.lifts_B, h.lifts_A, h.lift_pitch]
  · zside
  · exact fun _ _ => (h.ray _).A.ne_zero

theorem speed_price (a i) :
    Price (-fast t.y-4*t.db)
      (t.speed (t.pane (t.S.onRay a)) (t.E a i) (t.S.pitch a i)) := by
  unfold speed Theater.pitch
  have τ : ExactPrice (3*t.db) (t.l.τ^15) := by
    convert h.session.τ.pow 15 using 1; norm_num; ring
  have r := h.ray (t.S.onRay a)
  zprice [τ, r.B, r.A, h.session.PU.1, h.pitch_price a i, (h.E_price a i).1, t.db_pos]

theorem twist (a) : ∀ i, Price (-10*fast t.y) (t.twist a i) := by
  refine price_last (f := t.twist a) ?_ ?_
  · intro i n
    unfold Theater.twist
    rw [off_award n]
    have τ : ExactPrice (2.4*t.db) (t.l.τ^12) := by
      convert h.session.τ.pow 12 using 1; norm_num; ring
    have m : Low 0 t.l.M := by zprice [τ, h.session.lamp.low, t.db_pos]
    exact ((h.speed_price a i).div (show Low 0 _ by zprice [m])).mono
      (by linarith [t.fast_gt, t.old_gt, t.db_pos])
  · unfold Theater.twist
    rw [sum_award]
    exact (h.cast.offset _).mono (by linarith [t.fast_gt, t.old_pos])

theorem lattice (a) {p : Leg → Glass.XS K} (sp : ∑ i, p i = (t.due a).trans) (i) :
    (t.fit a i (p i)).Lattice t.b t.l (t.pane (t.S.onRay a))
      t.y.time.inherited (t.S.pitch a i) := by
  let L := Phase.lattice t.b t.l (t.pane (t.S.onRay a)) t.y.time.inherited
  refine award_last (· ∈ L) L.zero_mem (fun _ _ => L.sub_mem)
    (f := fun i => (t.fit a i (p i), t.S.pitch a i)) ?_ ?_ i
  · intro j n
    refine (h.ray _).lattice_of_zero (f := t.fit a j (p j)) ?_ ?_
    · change t.E a j + t.Z a j * t.l.τ^3 = _
      rw [Z, off_award n, E, off_award n, Theater.rate]
      have := (h.denom (t.S.onRay a)).ne_zero
      field_simp; ring
    · change t.twist a j = _
      rw [Theater.twist, off_award n]
      rfl
  · rw [show ∑ i, (t.fit a i (p i), t.S.pitch a i) = (t.due a, t.C.ax (t.S.pay a)) from
      Prod.ext (by rw [Prod.fst_sum]; exact t.fit_pay a sp)
        (by rw [Prod.snd_sum]; exact h.pay a)]
    exact (h.due _).lattice

end Priced

/-- Remaining phase fit. -/
structure Score (t : Theater) (p : t.S.Tx → Leg → Glass.XS K) : Prop where
  pay (a) : ∑ i, p a i = (t.due a).trans
  degree (a i) : (p a i).totalDegree ≤ Design.c 33
  lifts (i v) : Lifts (fun a => (p a i).coeff v)
  plane (a i) :
    (t.fit a i (p a i)).Plane t.b t.l (t.pane (t.S.onRay a)) (Stage.newFee t.y)
      (t.S.vz (t.S.onRay a)) (t.S.vx a i)

/-- All transaction data posted. -/
structure Posted (t : Theater) (g : Gear) : Prop extends t.Priced g where
  lift_wave (i) : Phase.Public (fun a => t.S.wave a i)
  bank : t.S.Bank t.y t.b t.mz

theorem Priced.bank (h : t.Priced g) {p} (s : t.Score p)
    (e : t.S.wave = fun a i => t.fit a i (p a i)) : t.S.Bank t.y t.b t.mz where
  count := h.count
  pos := h.positive
  inj := h.inj
  len := h.len
  ample := h.ample
  pay a := by
    rw [e]; exact t.fit_pay a (s.pay a)
  pay_ax := h.pay
  pitch := h.pitch
  weight := h.weight
  scale_pos := h.scale_pos
  scale r := (h.scale_price r).1.mono (by linarith [t.fast_gt, t.old_gt, t.db_pos])
  low r := (h.scale_price r).2.mono (by linarith [t.fast_gt, t.old_gt, t.db_pos])
  energy a i := by
    rw [e, mul_div_right_comm]
    exact (h.B_close a i).mono (by
      change 0.08*t.db ≤ fast t.y - 5*old t.y
      linarith [t.fast_gt, t.old_gt, t.db_pos])
  plane := by rw [e]; exact s.plane
  lattice := by rw [e]; exact fun a => h.lattice a (s.pay a)
  degree := by rw [e]; exact s.degree
  tail := by rw [e]; exact h.twist

theorem post (can_score : ∀ t : Theater, ∀ g, t.Priced g → ∃ p, t.Score p) :
    Next Priced Posted := by
  intro t g h
  obtain ⟨p, s⟩ := can_score t g h
  let t' := { t with S := { t.S with wave := fun a i => t.fit a i (p a i) } }
  have d : t'.Priced g := { h with clock := { h.clock with } }
  have sc : t'.Score p := { s with }
  exact ⟨t'.S, t.choir, d,
    fun i => ⟨h.lift_E i, h.lift_Z i, s.lifts i, h.lift_twist i⟩, d.bank sc rfl⟩

end
end Theater
end

/-!
# Tuning split phases (ADS demit, F §F1)

After fixing pitches and the energies/twists, one must fit phases with
the given velocities, null to high accuracy and paying *exactly* for
each target. Use the Chirp interpolation theorem:

* Start with the plane covectors. By the seed cancellation and the
  enormous jump in frequency, the shortfall from exact payment
  (after accounting for the free constant) is very small relative to the
  scale. Enter that entire correction at one suitably high order,
  high enough to accommodate the old transverse polynomial.
* All velocities are distinct and all relative energies nonzero with
  good price, so we have a moment inverse with good price through
  sufficiently high order.
* Solve the eikonal in the formal cometric; get price estimates and
  evaluate; obtain lifts for all coefficients.

See `tuning`.
-/

section
open ZoomCalc E.Place T.Glide
open scoped Matrix

namespace Theater
open E.Place.Song MvPolynomial

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Orders -/

abbrev order : ℕ := 10 * c 30

abbrev insertion : ℕ := c 18

section
omit [Zoom] [Forecast]

theorem insertion_pos : 1 ≤ insertion := by price []

theorem enough : insertion ≤ order := by price []

theorem fit_due : c 17 ≤ cap insertion := by unfold cap; price []

theorem cap_order : cap order ≤ c 33 := by unfold cap; price []

theorem legs : cap order < arity := by unfold cap arity; price []
end

section
open scoped XPay
variable (t : Theater)

/-- Uniform price for knobs. -/
abbrev charge := 10000*(order : ℝ)*t.w

theorem order_cost : cost order * t.charge ≤ t.db / 100 := by
  unfold cost charge order
  push_cast
  xpay t.y.pos []

theorem order_gain : Stage.newFee t.y ≤
    -fast t.y - t.db + (order+1 : ℝ) * (0.16*t.db) := by
  unfold Stage.newFee order
  push_cast
  eprice [t.y.pos]

theorem insertion_gain : insertion * (t.db/5) < t.loud := by eprice [t.y.pos]
end

/-! ## Formal cometric -/

structure Model (t : Theater) (G : t.S.Tx → Song.Form K) : Prop where
  flat (a) : G a 0 = Glass.plane
  deg (a k u v) : (G a k u v).totalDegree ≤ 100*k
  price (a) (k : ℕ) (u v m) : Price (-10000*(k:ℝ)*t.w) ((G a k u v).coeff m)
  lift (k u v m) : Lifts (fun a => (G a k u v).coeff m)
  error (a) (n : ℕ) {q} : q ∈ Glass.patch → ∀ u v,
    Price ((n:ℝ)*(t.db/5 - 10000*t.w))
      (((t.pane (t.S.onRay a)).metric t.b t.l q)⁻¹ u v -
        ∑ k ∈ Finset.range n, t.l.τ^k * eval (Glass.xs q) (G a k u v))

variable {t : Theater} {g : Gear}

theorem Dawn.model (h : t.Dawn g) : ∃ G, t.Model G := by
  obtain ⟨c, _, p, r, _, f⟩ := h.cast.array
  let germ := fun a => (t.pane (t.S.onRay a)).tc.germ t.b t.lam
  have cf (a) := f.cofits _ (h.cast.eye (t.S.onRay a))
  have lg (i) : Lifts (fun a => germ a i) := by
    refine ((r.germ i).comp (h.lifts_onRay.post h.cast.published.eye)
      (fun _ _ => h.cast.eye _)).congr (fun a _ => ?_)
    dsimp only
    rw [← f.tc _ (h.cast.eye _)]
    rfl
  have lift (q : Glass.Recipe) : Lifts (fun a => aeval (germ a) q) := by
    induction q using MvPolynomial.induction_on with
    | C => simp only [aeval_C]; exact .const _
    | add _ _ u v => simpa only [map_add] using u.add v
    | mul_X _ i u => simpa only [map_mul, aeval_X] using u.mul (lg i)
  refine ⟨fun a k => Matrix.of (p.specialize (germ a) k), ?_, ?_, fun a => (cf a).coeff,
    ?_, fun a => (cf a).error⟩
  · intro a
    exact pattern_start _ _
  · intro a k u v
    exact le_trans (Finset.sup_mono (support_map_subset _ _)) (p.degree _ _ _)
  · intro k u v m
    simp only [Matrix.of_apply, Glass.Pattern.specialize, coeff_map]
    exact lift _

/-! ## Moment inverse -/

section

variable (t : Theater)

/-- Full transposed Vandermonde. -/
def V (a : t.S.Tx) : Matrix Leg Leg K := (Matrix.vandermonde fun i => -t.S.vx a i)ᵀ

/-- Column inclusion for n in range; arbitrary leg otherwise. -/
def which {n : ℕ} (j : Fin (n+1)) : Leg :=
  if h : j.val < arity then ⟨_, h⟩ else mark

omit [Zoom] [Forecast] in
theorem which_val {n : ℕ} (e : n ≤ cap order) (j : Fin (n+1)) : (which j).val = j.val := by
  have := legs
  rw [which, dite_eq_left (by omega)]

def rig (a : t.S.Tx) (n : ℕ) : Matrix Leg (Unit × Fin (n+1)) K :=
  Matrix.of fun i j => (t.V a)⁻¹ i (which j.2) / t.B a i

end

namespace Priced

variable (h : t.Priced g)
include h

theorem det (a) : ExactPrice 0 (t.V a).det := by
  rw [V, Matrix.det_transpose, Matrix.det_vandermonde]
  have mul (x y : K) (p : ExactPrice 0 x) (q : ExactPrice 0 y) : ExactPrice 0 (x*y) := by
    simpa using p.mul q
  refine Finset.prod_induction _ _ mul .one (fun i _ =>
    Finset.prod_induction _ _ mul .one (fun j ij => ?_))
  rw [neg_sub_neg]
  exact h.distinct_price a (Finset.mem_Ioi.mp ij).ne

theorem inv (a) : Price 0 (t.V a)⁻¹ := by
  have p : Price 0 (t.V a) := by
    intro i j
    rw [V, Matrix.transpose_apply, Matrix.vandermonde_apply]
    simpa using (h.vx_price a j).neg.pow i.val
  simpa using p.matrix_invZ (h.det a).2

theorem rig_price (a n i j) : Price 0 (t.rig a n i j) := by
  rw [rig, Matrix.of_apply]
  simpa using ((h.inv a).entry i _).div (h.B_exact a i).2

theorem lift_inv : Lifts (fun a => (t.V a)⁻¹) := by
  have e : Lifts t.V := by
    refine LiftsOn.matrix (fun i j => ?_)
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply]
    exact (h.lifts j).neg.pow _
  obtain ⟨f, e⟩ := e
  exact ⟨fun x => (f x)⁻¹, fun a ha _ hx => (e ha hx).inv_mat (h.det a).ne_zero⟩

theorem lift_rig (n i j) : Lifts (fun a => t.rig a n i j) :=
  (h.lift_inv.entry i _).div (h.lift_B i) (fun a _ => (h.B_exact a i).ne_zero)

theorem column_eq (a) {n} (e : n ≤ cap order) (k j : Unit × Fin (n+1)) :
    ∑ i, t.B a i * (-t.S.vx a i) ^ k.2.val * t.rig a n i j = if k = j then 1 else 0 := by
  calc
    _ = (t.V a * (t.V a)⁻¹) (which k.2) (which j.2) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [rig, Matrix.of_apply, mul_comm (t.B ..), mul_assoc,
        mul_div_cancel₀ _ (h.B_exact a i).ne_zero, V, Matrix.transpose_apply,
        Matrix.vandermonde_apply, which_val e]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ (h.det a).ne_zero.isUnit, Matrix.one_apply]
      have d : which k.2 = which j.2 ↔ k = j :=
        ⟨fun v => Prod.ext (Subsingleton.elim ..) (Fin.ext (by
          rw [← which_val e, v, which_val e])), by rintro rfl; rfl⟩
      simp only [d]

end Priced

/-! ## Plane and shortfall -/

omit [Request] [Design] [Forecast] in
/-- Transverse linear polynomial. -/
def line : K4 →ₗ[K] Glass.XS K where
  toFun v := v 2 • X 0 + v 3 • X 1
  map_add' x y := by simp [add_smul]; abel
  map_smul' k v := by simp [smul_add, mul_smul]

section
omit [Request] [Design] [Forecast]

theorem line_eq (v : K4) : line v = v 2 • X 0 + v 3 • X 1 := rfl

theorem degree_line (v : K4) : (line v).totalDegree ≤ 1 := by
  rw [line_eq]
  refine (totalDegree_add ..).trans (max_le ?_ ?_) <;>
    exact (totalDegree_smul_le ..).trans (by simp)

theorem price_line {p} {v : K4} (h : Price p v) (m) : Price p ((line v).coeff m) := by
  rw [line_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  apply Price.add
  all_goals
    rw [coeff_smul, coeff_X]
    split
    · rw [smul_eq_mul, mul_one]; exact h.apply _
    · rw [smul_zero]; exact .zero

theorem mom_eq (z x : K) : Song.mom x z = Stage.beam z x := by
  rw [Stage.beam_eq, Song.mom]
  rw [show (algebraMap ℝ K) (1/2) * (x^2 + z^2) = (z^2+x^2)/2 by
    rw [map_div₀, map_one, map_ofNat]; ring]

end

section
variable (t : Theater)

/-- Momentum with actual velocity. -/
def vec (a i) := Stage.beam (t.vel a i) (t.S.vx a i)

/-- Plane imbalance. -/
def miss (a) := ∑ i, t.B a i • t.vec a i

/-- Extra constant for the mark. -/
def fixed (a : t.S.Tx) : Glass.XS K := MvPolynomial.C ((t.due a).trans.coeff 0)

/-- Total shortfall. -/
def need (a) :=
  t.norm (t.S.onRay a) • ((t.due a).trans - t.fixed a) - line (t.miss a)

/-- Order-wise payment. -/
def owe (a : t.S.Tx) (k : ℕ) :=
  if k = insertion then (t.l.τ^insertion)⁻¹ • t.need a else 0

end

namespace Priced

variable (h : t.Priced g)
include h

theorem lift_vec (i) : Lifts (fun a => t.vec a i) := by
  simp only [vec, Stage.beam_eq]
  zmove [h.lifts, h.lift_vel]

theorem lift_fixed (m) : Lifts (fun a => (t.fixed a).coeff m) := by
  simp only [fixed, coeff_C]
  split
  · exact h.lift_due.trans _
  exact .const _

theorem lift_miss : Lifts t.miss := by
  unfold miss
  zmove [h.lift_B, h.lift_vec]

theorem lift_owe (k m) : Lifts (fun a => (t.owe a k).coeff m) := by
  unfold owe
  split
  · simp only [need, line_eq, coeff_smul, coeff_sub,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_eq_mul]
    zmove [h.lift_miss, h.lifts_onRay, h.lift_norm, h.lift_due.trans, h.lift_fixed]
    zside
  · exact .const _

theorem degree_owe (a k) : (t.owe a k).totalDegree ≤ cap k := by
  unfold owe
  split
  · subst k
    unfold need
    refine (totalDegree_smul_le ..).trans ((totalDegree_sub ..).trans (max_le
      ((totalDegree_smul_le ..).trans ((totalDegree_sub ..).trans (max_le
        ((h.cast.degree _).trans fit_due) ?_)))
      ((degree_line _).trans (by unfold cap; omega))))
    simp [fixed]
  · simp

theorem vec_close (a i) :
    Price t.loud (t.vec a i - Stage.beam (t.S.vz (t.S.onRay a)) (t.S.vx a i)) := by
  simp only [vec, Stage.beam_eq]
  intro j
  fin_cases j <;> simp
  · rw [add_comm, ← sub_eq_add_neg, ← neg_sub]
    exact (h.vel_close a i).neg
  · rw [← sub_div, add_sub_add_right_eq_sub, sq_sub_sq]
    zprice [h.vel_close a i, h.vel_price a i, h.vz (t.S.onRay a)]

theorem vec_price (a i) : Price 0 (t.vec a i) := by
  rw [vec, Stage.beam_eq]
  have v := h.vel_price a i
  have x := h.vx_price a i
  intro j
  fin_cases j <;> simp <;> zprice [v, x]

variable (d : t.S.Gaps t.y)
include d

theorem miss_price (a) : Price t.loud (t.miss a) := by
  rw [miss, ← sub_zero (∑ _, _), ← d.pay a, ← Finset.sum_sub_distrib]
  refine Price.sum (fun i _ => ?_)
  have e := (h.B_close a i).smul (h.vec_price a i)
  have x := (h.weight i).1.smul (h.vec_close a i)
  rw [add_zero, sub_smul] at e
  rw [zero_add, smul_sub] at x
  rw [Stage.mom_eq]
  simpa using e.add x

theorem need_price (a m) : Price t.loud ((t.need a).coeff m) := by
  rw [need, coeff_sub, coeff_smul, coeff_sub, fixed, coeff_C]
  refine Price.sub ?_ (price_line (h.miss_price d a) m)
  split
  · subst m; simp
  · rename_i ne
    rw [sub_zero]
    exact ((h.norm _).1.mul (h.cast.coeff _ (Ne.symm ne))).mono
      (by unfold loud; linarith [t.old_gt, t.db_pos])

theorem owe_price (a k m) : Price 0 ((t.owe a k).coeff m) := by
  unfold owe
  split
  · rw [coeff_smul]
    have p := h.session.lamp.price.pow insertion
    exact (p.2.inv.mul (h.need_price d a m)).mono
      (by linarith [t.insertion_gain])
  · simp

end Priced

/-! ## Chirp solution -/

section
variable (t : Theater) (G : t.S.Tx → Song.Form K)

def setup (a : t.S.Tx) : Song.Setup Leg Unit K where
  x := t.S.vx a
  z := t.vel a
  g := G a
  B := Matrix.of fun _ => t.B a
  q := fun k _ => t.owe a k
  rig := t.rig a
  free := 0

variable [E.Place.Chirp]

def jets (a) := (Chirp.score Leg Unit).tune (t.setup G a) order

def tail (a i) := total order t.l.τ (t.jets G a i)

end

variable {G : t.S.Tx → Song.Form K}

namespace Priced

variable (h : t.Priced g)
include h

theorem charge : 0 ≤ t.charge := by
  have := h.session.lamp.nonneg
  unfold Theater.charge
  positivity

variable (p : t.Model G)
include p

theorem good (a) : (t.setup G a).Good order where
  flat := p.flat a
  deg_g := fun _ => p.deg a _
  deg_q := fun _ _ _ => h.degree_owe _ _
  right := by
    intro n e v
    have r : (t.setup G a).mat n * (t.setup G a).rig n = 1 := by
      ext k j
      exact (h.column_eq a e k j).trans (Matrix.one_apply ..).symm
    rw [Matrix.mulVec_mulVec, r, Matrix.one_mulVec]

theorem lift_knob (k) : Lifts (fun a => (t.setup G a).reads order k) := by
  cases k with
  | x i => exact h.lifts i
  | z i => exact h.lift_vel i
  | B _ i => exact h.lift_B i
  | g k u v m =>
    simp only [Setup.reads]
    split
    · exact p.lift ..
    · exact .const _
  | q k _ m =>
    simp only [Setup.reads]
    split
    · exact h.lift_owe ..
    · exact .const _
  | rig n i r =>
    simp only [Setup.reads]
    split
    · exact h.lift_rig ..
    · exact .const _
  | free => simp [Setup.reads, setup]; exact .const _

theorem knob_price (d : t.S.Gaps t.y) (a k) :
    Price (-t.charge) ((t.setup G a).reads order k) := by
  have e := neg_nonpos.mpr h.charge
  cases k with
  | x i => exact (h.vx_price _ _).mono e
  | z i => exact (h.vel_price _ _).mono e
  | B _ i => exact (h.B_exact _ _).1.mono e
  | g k u v m =>
    rw [Setup.reads]
    split
    · rename_i r
      refine (p.price ..).mono ?_
      unfold Theater.charge
      rw [neg_mul, neg_mul]
      gcongr
      · exact h.session.lamp.nonneg
    · exact .zero
  | q k _ m =>
    rw [Setup.reads]
    split
    · exact (h.owe_price d ..).mono e
    · exact .zero
  | rig n i r =>
    rw [Setup.reads]
    split
    · exact (h.rig_price ..).mono e
    · exact .zero
  | free => simp [Setup.reads, setup]

variable [E.Place.Chirp]

theorem solved (a) : (t.setup G a).Solved order (t.jets G a) :=
  (Chirp.sound Leg Unit).solve (h.good p a)

theorem lift_jets (i k m) : Lifts (fun a => (t.jets G a i k).coeff m) :=
  Chirp.lifts _ (h.lift_knob p) ..

theorem lifts_tail (i m) : Lifts (fun a => (t.tail G a i).coeff m) := by
  simp only [tail, total, coeff_sum, coeff_smul, smul_eq_mul]
  zmove [h.lift_jets p]

theorem degree_tail (a i) : (t.tail G a i).totalDegree ≤ cap order := by
  unfold tail total

  refine totalDegree_finsetSum_le (fun k hk => (totalDegree_smul_le ..).trans ?_)
  obtain ⟨u, v⟩ := Finset.mem_Icc.mp hk
  exact ((h.solved p a).degree i u v).trans (by unfold cap; omega)

theorem tail_pay (a) : ∑ i, t.B a i • t.tail G a i = t.need a := by
  simp only [tail, total, Finset.smul_sum, smul_comm (t.B a _)]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ Finset.Icc 1 order, t.l.τ^k • t.owe a k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      obtain ⟨u, v⟩ := Finset.mem_Icc.mp hk
      rw [← Finset.smul_sum]
      exact congrArg _ ((h.solved p a).payment u v ())
    _ = _ := by
      have := h.session.lamp.pos.ne'
      simp [owe, apply_ite, insertion_pos, enough, smul_smul, this]

variable (d : t.S.Gaps t.y)
include d

theorem jet_price (a i) {k} (r : k ≤ order) (m) :
    Price (-t.db/100) ((t.jets G a i k).coeff m) := by
  refine (Chirp.price _ h.charge (h.knob_price p d a) i k m).mono ?_
  rw [neg_div, neg_le_neg_iff]
  refine le_trans ?_ t.order_cost
  unfold cost
  gcongr
  exact h.charge

theorem accurate (a i) {q} (hq : q ∈ Glass.patch) :
    Accurate order (t.S.vx a i) (t.vel a i) (t.jets G a i) t.db t.l.τ (Glass.xs q)
      (((t.pane (t.S.onRay a)).metric t.b t.l q)⁻¹) := by
  have l := h.session.lamp
  have m : 10000*t.w ≤ 0.01*t.db := by linarith [l.small, l.nonneg]
  have b : -t.db/200 ≤ 0 := by linarith [t.db_pos]
  refine Chirp.evaluate (g := G a) ⟨t.db_pos.le, l.price.1, ?_, (h.solved p a).null i,
    (h.vx_price a i).mono b, (h.vel_price a i).mono b,
    fun _ => h.jet_price p d a i, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hq.1
    · exact hq.2
  · intro k _ u v j
    refine (p.price ..).mono ?_
    linarith [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) k), t.db_pos]
  · intro u v
    refine (p.error a _ hq ..).mono ?_
    push_cast
    gcongr
    linarith

end Priced

/-! ## Final phase -/

variable [E.Place.Chirp]

def transverse (t : Theater) (G : t.S.Tx → Song.Form K) (a i) :=
  t.E a i • (line (t.vec a i) + t.tail G a i) +
    (if i = mark then t.fixed a else 0)

namespace Priced

variable (h : t.Priced g) (p : t.Model G)
include h p

theorem transverse_pay (a) : ∑ i, t.transverse G a i = (t.due a).trans := by
  simp only [transverse, Finset.sum_add_distrib]
  simp [-smul_add]
  apply eq_sub_iff_add_eq.mp
  apply (smul_right_inj (h.norm (t.S.onRay a)).2.ne_zero).mp
  rw [Finset.smul_sum]
  simp only [smul_smul, ← B.eq_def, smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum]
  rw [h.tail_pay p, need, miss, add_sub_cancel]

theorem transverse_degree (a i) : (t.transverse G a i).totalDegree ≤ c 33 := by
  unfold transverse
  apply le_trans _ cap_order
  refine (totalDegree_add ..).trans (max_le
    ((totalDegree_smul_le ..).trans ((totalDegree_add ..).trans (max_le
      ((degree_line _).trans (by unfold cap; omega))
      (h.degree_tail p a i)))) ?_)
  split <;> simp [fixed]

theorem transverse_lifts (i m) : Lifts (fun a => (t.transverse G a i).coeff m) := by
  simp only [transverse, line_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul,
    smul_eq_mul]
  apply LiftsOn.add
  · zmove [h.lift_E, h.lift_vec, h.lifts_tail p]
  · split
    · exact h.lift_fixed _
    exact .const _

section
omit [Request] [Design] [Forecast] [E.Place.Chirp] p h

theorem eval_scale (x : Fin 2 → K) (v : K) (P : Glass.XS K) :
    eval x (v • P) = v * eval x P := by simp [smul_eq_C_mul]

theorem eval_line (x : Fin 2 → K) (v : K4) :
    eval x (pderiv 0 (line v)) = v 2 ∧
    eval x (pderiv 1 (line v)) = v 3 := by
  simp [line_eq, pderiv_X]
end

omit p in
theorem transverse_eval (a i q) :
    (t.fit a i (t.transverse G a i)).normalized q =
      Song.cov order t.l.τ (t.S.vx a i) (t.vel a i) (t.jets G a i) (Glass.xs q) := by
  rw [Song.cov, mom_eq]
  change (t.E a i)⁻¹ •
      ![t.E a i, t.Z a i, eval (Glass.xs q) (pderiv 0 (t.transverse G a i)),
        eval (Glass.xs q) (pderiv 1 (t.transverse G a i))] =
    t.vec a i + fun j => eval (Glass.xs q) (Song.grad (t.tail G a i) j)
  have e (j) : eval (Glass.xs q) (pderiv j (t.transverse G a i)) =
      t.E a i * (eval (Glass.xs q) (pderiv j (line (t.vec a i))) +
        eval (Glass.xs q) (pderiv j (t.tail G a i))) := by
    rw [transverse, map_add, Derivation.map_smul]
    rw [show pderiv j (if i = mark then t.fixed a else 0) = 0 by split <;> simp [fixed]]
    rw [add_zero, eval_scale, map_add, map_add]
  have l := eval_line (Glass.xs q) (t.vec a i)
  ext j
  fin_cases j
  · simp [vec, Stage.beam_eq, grad, h.E_ne]
  · simp [vec, Stage.beam_eq, grad, vel, inv_mul_eq_div, neg_div]
  · simp [grad, e, l.1, inv_mul_cancel_left₀ (h.E_ne a i)]
  · simp [grad, e, l.2, inv_mul_cancel_left₀ (h.E_ne a i)]

theorem score (d : t.S.Gaps t.y) : Theater.Score t (t.transverse G) where
  pay := h.transverse_pay p
  degree := h.transverse_degree p
  lifts := h.transverse_lifts p
  plane a i := by
    constructor <;> intro q hq <;> rw [h.transverse_eval]
    · rw [← Stage.beam_eq]
      have v := (h.accurate p d a i hq).near
      rw [mom_eq, ← vec] at v
      have v₁ : Stage.newFee t.y ≤ 0.19*t.db := by
        change 0.08*t.db ≤ _
        linarith [t.db_pos]
      have v₂ : Stage.newFee t.y ≤ t.loud := by
        change 0.08*t.db ≤ fast t.y - _
        linarith [t.fast_gt, t.old_gt, t.db_pos]
      simpa using (v.mono v₁).add ((h.vec_close a i).mono v₂)
    · exact ((h.E_price a i).1.mul (h.accurate p d a i hq).defect).mono t.order_gain

end Priced

/-- Fit all transactions. -/
public theorem tuning [Tree.Theory] [Gen.Frame] : Next Priced Posted := by
  apply post
  intro t g h
  obtain ⟨G, p⟩ := h.model
  exact ⟨_, h.score p h.seed_cert.1⟩

end Theater
end

/-!
# The clause tables (ADS demit)

Clauses are sum phases at a ray, with a given old label and new charge for a
transaction on that ray. We use reduced charges (trimmed) only. For a pure
old label the charge is zero and there is no transaction. The arithmetic
of prices gives injectivity of the axial index at each ray in this encoding.
-/

open ZoomCalc E.Place T.Glide
open scoped Matrix

open scoped ZoomCalc.Tablet

variable [Zoom]

namespace Phase
variable {A R : Type} [Reps A R]

private theorem components {f : A → Phase}
    (h : ∀ e : Phase →+ K, (∀ g : A → Phase, Public g → Lifts (fun a => e (g a))) →
        Lifts (fun a => e (f a))) : Public f :=
  ⟨h energyHom (fun _ p => p.energy), h axialHom (fun _ p => p.z),
    fun v => h (((MvPolynomial.lcoeff K v).toAddMonoidHom).comp transHom)
      (fun _ p => p.trans v),
    h kHom (fun _ p => p.k)⟩

private theorem Public.mix {I : Type} [Fintype I] {f : A → Phase}
    {g : A → I → Phase} {k : A → I → ℤ}
    (u : Public f) (v : ∀ i, Public (fun a => g a i)) (m : Lifts k) :
    Public (fun a => f a + ∑ i, k a i • g a i) := by
  refine components (fun e w => ?_)
  simp only [map_add, map_sum, map_zsmul, zsmul_eq_mul]
  refine (w _ u).add (LiftsOn.sum (fun i _ => ((m.apply i).standard _).mul (w _ (v i))))

private theorem Public.comp {B S : Type} [Reps B S] {f : B → Phase} {g : A → B}
    (u : Public f) (v : Lifts g) : Public (fun a => f (g a)) :=
  ⟨v.post u.energy, v.post u.z, fun _ => v.post (u.trans _), v.post u.k⟩

private theorem Public.sum {f : A → Phase}
    (u : Public f) : Public (Sum.elim f (fun _ : Unit => 0)) :=
  ⟨.sum_cases (u.energy.mono (Set.subset_univ _)) (.const _),
   .sum_cases (u.z.mono (Set.subset_univ _)) (.const _),
   fun _ => .sum_cases ((u.trans _).mono (Set.subset_univ _)) (.const _),
   .sum_cases (u.k.mono (Set.subset_univ _)) (.const _)⟩

end Phase

variable [Request] [Design] [Forecast]

namespace Theater

public structure Company (t : Theater) (g : Gear) : Prop extends t.Posted g where
  public_ : t.S.Public
  roster : t.S.Roster t.y

public theorem long_le (t : Theater) : long t.y ≤ tests t.y := by eprice []

variable {t : Theater} {g : Gear}

namespace Album

section

variable (h : t.Posted g)
include h

theorem ax_int (x) : IntK (t.C.ax x) := by
  simpa [div_mul_cancel₀ _ h.valid.mz_pos.ne'] using (h.cast.ax x).mul h.valid.mz_int

omit h [Request] [Design] [Forecast] in
theorem detect {A R} [Reps A R] [DiscreteZ A] {f : A → K}
    (l : Lifts f) (z : ∀ x, IntK (f x)) :
    Lifts (fun x => f x = 0) := by
  have a := (lifts_sign l z).not.and (lifts_sign l.neg (fun x => (z x).neg)).not
  simpa only [not_lt, neg_nonpos, le_antisymm_iff.symm] using a

theorem neg :
    ∃ f : t.C.Label → t.C.Label, Lifts f ∧
      ∀ x, t.C.ray (f x) = t.C.ray x ∧ t.C.ax (f x) = -t.C.ax x ∧
        t.C.len (f x) = t.C.len x ∧ t.C.phase (f x) = -t.C.phase x := by
  cases isEmpty_or_nonempty t.C.Label
  · exact ⟨id, .id, fun x => isEmptyElim x⟩
  have l : Lifts (fun x : t.C.Label × t.C.Label =>
      t.C.ray x.2 = t.C.ray x.1 ∧ t.C.ax x.2 = -t.C.ax x.1) := by
    simp only [← add_eq_zero_iff_eq_neg]
    apply LiftsOn.and
    · apply LiftsOn.eq <;> zmove [h.cast.published.ray] <;> zside
    · apply detect
      · zmove [h.cast.published.ax] <;> zside
      · exact fun x => (ax_int h _).add (ax_int h _)
  obtain ⟨f, lf, m⟩ := (l.mono (Set.subset_univ (Set.univ ×ˢ Set.univ))).skolem_tab
  refine ⟨f, lf, fun x => ?_⟩
  obtain ⟨y, j, k, v⟩ := h.cast.closed.neg x
  obtain ⟨j', k'⟩ := m x trivial ⟨y, j, k⟩
  dsimp at j' k'
  rw [h.cast.closed.unique (j'.trans j.symm) (k'.trans k.symm)]
  exact ⟨j, k, v⟩

end

structure Frame (t : Theater) where
  flip : t.C.Label → t.C.Label
  use : t.C.Label → Prop

structure Good (d : Frame t) (g : Gear) : Prop extends t.Posted g where
  flip : Lifts d.flip
  use : Lifts d.use
  limit_use (x) : d.use x → t.C.len x ≤ 2*long t.y
  full (x) : t.C.len x ≤ long t.y → d.use x
  ray (x) : t.C.ray (d.flip x) = t.C.ray x
  ax (x) : t.C.ax (d.flip x) = -t.C.ax x
  len_eq (x) : t.C.len (d.flip x) = t.C.len x
  phase (x) : t.C.phase (d.flip x) = -t.C.phase x
  allowed {x} : d.use x → d.use (d.flip x)

theorem frame (h : t.Posted g) : ∃ d : Frame t, Good d g := by
  obtain ⟨f, lf, e⟩ := neg h
  obtain ⟨p, l, min, max⟩ := threshold ((LiftsOn.const (2*(long t.y:K))).sub h.cast.published.len)
  have full (x) (hx : t.C.len x ≤ long t.y) : p x := max x (by
    have v : 0 < (long t.y:K) := Nat.cast_pos.mpr (by eprice [])
    linarith)
  refine ⟨⟨f, fun x => p x ∧ p (f x)⟩, h, lf, l.and (lf.post l),
    fun x hx => sub_nonneg.mp (min x hx.1),
    fun x hx => ⟨full x hx, full (f x) (by rwa [(e x).2.2.1])⟩,
    fun x => (e x).1, fun x => (e x).2.1, fun x => (e x).2.2.1, fun x => (e x).2.2.2, ?_⟩
  intro x hx
  have u := h.cast.closed.unique ((e (f x)).1.trans (e x).1)
    (by rw [(e _).2.1, (e x).2.1, neg_neg])
  exact ⟨hx.2, show p (f (f x)) by rw [u]; exact hx.1⟩

section
variable (t : Theater)

abbrev Key := {k : Charge // Small k (long t.y) ∧ k mark = 0}

instance : Finite (Key t) :=
  (Shape.finite_tests _).subset (fun _ h => h.1)

instance : Tabular (Key t) := .finite

abbrev Tx := t.S.Tx ⊕ Unit

def opt : Tx t → Option t.S.Tx :=
  Sum.elim some (fun _ => none)

def pitch (i : Leg) : Tx t → K := Sum.elim (fun a => t.S.pitch a i) (fun _ => 0)

def wave (i : Leg) : Tx t → Phase := Sum.elim (fun a => t.S.wave a i) (fun _ => 0)

abbrev Pool := t.C.Label × Tx t × Key t

def freq (x : Pool t) : K :=
  t.C.ax x.1 + ∑ i, x.2.2.val i * pitch t i x.2.1

def phase (x : Pool t) : Phase :=
  t.C.phase x.1 + ∑ i, x.2.2.val i • wave t i x.2.1

end

def ok (d : Frame t) (x : Pool t) : Prop :=
  d.use x.1 ∧
  (opt t x.2.1 = none ↔ x.2.2.val = 0) ∧
  (∀ a, opt t x.2.1 = some a → t.C.ray x.1 = t.S.onRay a) ∧
  (opt t x.2.1 = none → t.C.ax x.1 ≠ 0)

def negKey (k : Key t) : Key t := ⟨-k.val, k.property.1.neg, by simp [k.property.2]⟩

def flip (d : Frame t) (x : Pool t) : Pool t :=
  (d.flip x.1, x.2.1, negKey x.2.2)

theorem lift_tx : Lifts (fun x : Pool t => opt t x.2.1) :=
  (LiftsOn.snd .id).fst.post (lifts_sum_elim (.opt_some .id) (.const _))

theorem lift_key : Lifts (fun x : Pool t => x.2.2.val) := (LiftsOn.snd .id).snd.val

theorem lift_neg : Lifts (fun x : Pool t => negKey x.2.2) := by
  refine LiftsOn.subtype_mk ?_ _
  apply LiftsOn.pi
  intro i
  exact (lift_key.apply i).standard Neg.neg

variable {d : Frame t} (h : Good d g)
include h

theorem lift_ok : Lifts (ok d) := by
  unfold ok
  simp only [iff_iff_implies_and_implies]
  have p := (lift_tx (t := t)).eq (.const none)
  have k := (lift_key (t := t)).eq (.const 0)
  refine LiftsOn.and ((LiftsOn.fst .id).post h.use) (((p.imp k).and (k.imp p)).and
    (LiftsOn.and ?_ (p.imp ?_)))
  · refine LiftsOn.all_tab
      (P := fun z : Pool t × t.S.Tx =>
        opt t z.1.2.1 = some z.2 → t.C.ray z.1.1 = t.S.onRay z.2) ?_
    exact (((LiftsOn.fst .id).post lift_tx).eq ((LiftsOn.snd .id).opt_some)).imp
      (((LiftsOn.fst .id).fst.post h.cast.published.ray).eq ((LiftsOn.snd .id).post h.lifts_onRay))
  · exact ((LiftsOn.fst .id).post
      (detect h.cast.published.ax (ax_int h.toPosted))).not

theorem lift_flip : Lifts (flip d) :=
  ((LiftsOn.fst .id).post h.flip).pair ((LiftsOn.snd .id).fst.pair lift_neg)

theorem lift_freq : Lifts (freq t) := by
  refine ((LiftsOn.fst .id).post h.cast.published.ax).add (LiftsOn.sum (fun i _ =>
    ((lift_key.apply i).standard (Int.cast : ℤ → K)).mul ?_))
  exact (LiftsOn.snd .id).fst.post (lifts_sum_elim (h.lift_pitch i) (.const _))

theorem lift_phase : Phase.Public (phase t) :=
  (h.cast.published.phase.comp (.fst .id)).mix
    (fun i => (h.lift_wave i).sum.comp (LiftsOn.snd .id).fst) lift_key

theorem flip_ok {x} (e : ok d x) : ok d (flip d x) := by
  simpa only [ok, flip, h.ray, h.ax, negKey, neg_eq_zero, ne_eq]
    using show d.use (d.flip x.1) ∧ _ from And.intro (h.allowed e.1) e.2

theorem flip_freq (x) : freq t (flip d x) = -freq t x := by
  simp [flip, freq, h.ax, negKey, Finset.sum_neg_distrib, add_comm]

theorem flip_phase (x) : phase t (flip d x) = -phase t x := by
  simp [flip, phase, h.phase, negKey, Finset.sum_neg_distrib, add_comm]

theorem cheap (x) : Price (-1.5*old t.y) (t.C.ax x) :=
  (h.old_ax x).mono (by linarith [t.old_pos])

omit h in
theorem key_trim (k : Key t) : trim k.val = k.val :=
  funext fun i => by rw [trim, k.property.2, sub_zero]

variable {x y : Pool t}

omit h in
theorem tx {u} {a} (e : opt t u = some a) : u = .inl a := by
  cases u <;> simp_all [opt]

omit h in
theorem old_data (ox : ok d x) (e : opt t x.2.1 = none) :
    freq t x = t.C.ax x.1 ∧ phase t x = t.C.phase x.1 := by
  simp [freq, phase, ox.2.1.mp e]

omit h in
theorem new_data (ox : ok d x) {a} (e : opt t x.2.1 = some a) :
    t.C.ray x.1 = t.S.onRay a ∧
    freq t x = t.C.ax x.1 + t.S.bill a x.2.2.val ∧
    phase t x = t.C.phase x.1 + t.S.song a x.2.2.val :=
  ⟨ox.2.2.1 a e, by rw [freq, tx e]; rfl, by rw [phase, tx e]; rfl⟩

omit h in
theorem significant (ox : ok d x) {a} (e : opt t x.2.1 = some a) :
    trim x.2.2.val ≠ 0 := by
  rw [key_trim, Ne, ← ox.2.1, e]; simp

omit h in
theorem limit (x : Pool t) : Small x.2.2.val (tests t.y) :=
  x.2.2.property.1.mono t.long_le

theorem cheap_iff (ox : ok d x) :
    opt t x.2.1 = none ↔ Price (-1.5*old t.y) (freq t x) := by
  constructor
  · intro e; rw [(old_data ox e).1]; exact cheap h _
  intro p
  cases e : opt t x.2.1 with
  | none => rfl
  | some a =>
    have n := significant ox e
    have := h.decode (a := a) (b := a) (limit x) (small_zero _) n (by
      rw [(new_data ox e).2.1] at p
      rw [Stage.bill_zero, sub_zero]
      simpa using p.sub (cheap h x.1))
    exact (n (this.1.trans trim_zero)).elim

theorem ne (ox : ok d x) : freq t x ≠ 0 := fun z =>
  let e := (cheap_iff h ox).mpr (by rw [z]; exact .zero)
  ox.2.2.2 e ((old_data ox e).1.symm.trans z)

omit h in
theorem none_eq {u} (e : opt t u = none) : u = Sum.inr () := by
  cases u <;> simp_all [opt]

theorem unique (ox : ok d x) (oy : ok d y) (r : t.C.ray x.1 = t.C.ray y.1)
    (e : freq t x = freq t y) : x = y := by
  have iff0 : opt t x.2.1 = none ↔ opt t y.2.1 = none := by
    rw [cheap_iff h ox, cheap_iff h oy, e]
  cases i : opt t x.2.1 with
  | none =>
    have j := iff0.mp i
    rw [(old_data ox i).1, (old_data oy j).1] at e
    exact Prod.ext (h.cast.closed.unique r e) (Prod.ext
      ((none_eq i).trans (none_eq j).symm) (Subtype.ext ((ox.2.1.mp i).trans (oy.2.1.mp j).symm)))
  | some a =>
    obtain ⟨b, j⟩ := Option.ne_none_iff_exists'.mp (mt iff0.mpr (by simp [i]))
    rw [(new_data ox i).2.1, (new_data oy j).2.1] at e
    obtain ⟨k, rfl⟩ := h.decode (a := a) (b := b) (limit x) (limit y) (significant ox i) (by
      convert (cheap h y.1).sub (cheap h x.1) using 1
      exact (sub_eq_sub_iff_add_eq_add.mpr (by rwa [add_comm _ (t.C.ax x.1)])))
    rw [key_trim, key_trim] at k
    rw [k] at e
    exact Prod.ext (h.cast.closed.unique r (add_right_cancel e))
      (Prod.ext ((tx i).trans (tx j).symm) (Subtype.ext k))

theorem add_old (x) (n : t.C.ax x ≠ 0) (b : t.C.len x ≤ long t.y) :
    ok d (x, .inr (), ⟨0, small_zero _, rfl⟩) := by simp [ok, h.full x b, opt, n]

theorem add_new (x a) (k : Key t) (b : t.C.len x ≤ long t.y) (r : t.C.ray x = t.S.onRay a)
    (n : k.val ≠ 0) :
    ok d (x, .inl a, k) := by simp [ok, h.full x b, opt, n, r]

theorem pool_count : Price (-200*t.db) (tabCard (Pool t)) := by
  classical
  let := Fintype.ofFinite (Key t)
  have k : Price 0 (tabCard (Key t)) := by rw [tabCard_fintype]; exact .natCast _
  have u : Price 0 (tabCard Unit) := by rw [tabCard_fintype]; exact .natCast _
  rw [tabCard_prod, tabCard_prod, tabCard_sum]
  have v : Price (-100*t.db) (tabCard t.C.Label) := h.cast.count_label
  simpa only [add_zero, ← add_mul, show (-100:ℝ)+ -100 = -200 by norm_num]
    using v.mul ((h.count_tx.add (u.mono (by linarith [t.db_pos]))).mul k)

/-- Clause table. -/
abbrev table : Tablet := (Tablet.of (Pool t)).filter (ok d) (lift_ok h)

theorem val : Lifts (fun x : table h => x.val) := LiftsOn.val .id

theorem count : Price (-200*t.db) (tabCard (table h)) :=
  (pool_count h).of_le tabCard_nonneg (tabCard_le_of_inj (val h) Subtype.val_injective)

def stage : Stage t.C :=
  { t.S with
    Clause := table h
    part := fun c => c.val.1
    atTx := fun c => opt t c.val.2.1
    key := fun c => c.val.2.2.val
    ax := fun c => freq t c.val
    phase := fun c => phase t c.val
    flip := fun c => ⟨_, flip_ok h c.property⟩ }

theorem publish : (stage h).Public where
  scale := h.lift_scale
  target := h.target
  slot := h.slot
  vx := h.lifts
  pitch := h.lift_pitch
  wave := h.lift_wave
  part := (val h).fst
  atTx := (val h).post lift_tx
  key := (val h).post lift_key
  ax := (val h).post (lift_freq h)
  phase := (lift_phase h).comp (val h)
  flip := ((val h).post (lift_flip h)).subtype_mk (fun c => flip_ok h c.property)

theorem roster : (stage h).Roster t.y where
  count := count h
  ne c := ne h c.property
  len c := h.limit_use _ c.property.1
  small c := c.val.2.2.property.1
  zero c := c.val.2.2.property.2
  bare c := c.property.2.1
  unique {c c'} r e := Subtype.ext (unique h c.property c'.property r e)
  old {c} := old_data c.property
  new {c} := new_data c.property
  old_cover x n b := ⟨⟨_, add_old h x n b⟩, rfl, rfl⟩
  new_cover a x k b r s z n := ⟨⟨_, add_new h x a ⟨k, s, z⟩ b r n⟩, rfl, rfl, rfl⟩
  flip_ray _ := h.ray _
  flip_ax c := flip_freq h c.val
  flip_len _ := h.len_eq _
  flip_atTx _ := rfl
  flip_key _ := rfl
  flip_phase c := flip_phase h c.val

end Album

public theorem company : Next Posted Company := by
  intro t g p
  obtain ⟨_, h⟩ := Album.frame p
  exact ⟨Album.stage h, t.choir, { p with clock := { p.clock with }, bank := { p.bank with } },
    Album.publish h, Album.roster h⟩

/-! ## Sound properties -/

public section

open MvPolynomial

private structure Permit (t : Theater) (r) (f : Phase) (ax : K) : Prop where
  index : IntK ax
  lattice : f.Lattice t.b t.l (t.pane r) t.y.time.inherited ax
  twist : Price (-10*fast t.y) f.k
  degree : f.trans.totalDegree ≤ Design.c 33

private def permit (t : Theater) (r : t.C.Ray) : AddSubgroup (Phase × K) where
  carrier := {x | Permit t r x.1 x.2}
  zero_mem' := by
    exact ⟨.zero, (Phase.lattice ..).zero_mem, Price.zero,
      show (0 : Glass.XS K).totalDegree ≤ _ by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d⟩ ⟨e, f, g, h⟩
    exact ⟨a.add e, (Phase.lattice ..).add_mem b f, c.add g,
      (totalDegree_add _ _).trans (max_le d h)⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d⟩
    exact ⟨a.neg, (Phase.lattice ..).neg_mem b, c.neg, (totalDegree_neg _).trans_le d⟩

namespace Company

variable (h : Company t g)
include h

theorem book : t.S.Book t.y :=
  ⟨h.cast.closed, h.roster, h.bank.pay, h.pay,
    fun _ => h.positive _, fun _ => h.len _⟩

private theorem permit_old (x) :
    Permit t (t.C.ray x) (t.C.phase x) (t.C.ax x) :=
  ⟨Album.ax_int h.toPosted x, h.cast.lattice x,
    (h.cast.offset _).mono (by linarith [t.fast_gt, t.old_pos]),
    (h.cast.degree x).trans (by eprice [])⟩

private theorem permit_leg (a i) :
    Permit t (t.S.onRay a) (t.S.wave a i) (t.S.pitch a i) :=
  ⟨by simpa [div_mul_cancel₀ _ h.valid.mz_pos.ne'] using
      (h.pitch a i).mul h.valid.mz_int,
    h.bank.lattice a i, h.bank.tail a i, h.bank.degree a i⟩

private theorem permit_clause (c) :
    Permit t (t.S.ray c) (t.S.phase c) (t.S.ax c) := by
  cases e : t.S.atTx c with
  | none =>
    rw [(h.roster.old e).1, (h.roster.old e).2]
    exact h.permit_old _
  | some a =>
    obtain ⟨r, x, p⟩ := h.roster.new e
    change (t.S.phase c, t.S.ax c) ∈ permit t _
    rw [x, p, ← Prod.mk_add_mk]
    refine AddSubgroup.add_mem _ (h.permit_old _) ?_
    rw [r]
    have s : ∑ i, t.S.key c i • (t.S.wave a i, t.S.pitch a i) ∈ permit t (t.S.onRay a) :=
      AddSubgroup.sum_mem _ (fun _ _ => AddSubgroup.zsmul_mem _ (h.permit_leg ..) _)
    convert s using 1
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

theorem overtone {x} (n : t.C.ax x ≠ 0) :
    t.Overtone (t.C.ray x) (t.C.phase x) :=
  ⟨by zprice [h.cast.energy_low n], by zprice [h.cast.energy x],
   h.cast.plane n, h.cast.offset x⟩

variable {c : t.S.Clause} {a : t.S.Tx}

theorem old_ax_ne (e : t.S.atTx c = none) :
    t.C.ax (t.S.part c) ≠ 0 :=
  (h.roster.old e).1 ▸ h.roster.ne c

theorem overtone_old (e : t.S.atTx c = none) :
    t.Overtone (t.S.ray c) (t.S.phase c) := by
  rw [(h.roster.old e).2]
  exact h.overtone (h.old_ax_ne e)

theorem overtone_new {i n} (e : t.S.Along c a i n) (d : ¬ t.S.Pure c a i n) :
    t.Overtone (t.S.ray c) (t.S.phase c - n • t.S.wave a i) := by
  obtain ⟨x, r, q, p⟩ := h.book.off_phase e d
  rw [(h.roster.new e.1).1, ← r, p, add_sub_cancel_left]
  exact h.overtone q

end Company

theorem fee_pos (t : Theater) : 0 < Stage.newFee t.y :=
  mul_pos (by norm_num) t.db_pos

/-- Normalized with a common frequency for the ray. -/
@[expose] def soundCov (t : Theater) (r : t.C.Ray) (z : K4) : Phase →+ K4 where
  toFun f := t.norm r • f.cov z
  map_zero' := by simp
  map_add' := by intros; rw [Phase.cov_add, smul_add]

theorem soundCov_unit (t : Theater) (r z f) :
    t.soundCov r z f 0 = t.norm r * f.energy := rfl

theorem soundCov_eq (t : Theater) (r z) {f} (e : Phase.energy f ≠ 0) :
    t.soundCov r z f = (t.norm r * f.energy) • f.normalized z := by
  rw [Phase.normalized, mul_smul, smul_inv_smul₀ e]
  rfl

namespace Company

variable (h : t.Company g)
include h

variable {c : t.S.Clause} {a : t.S.Tx} {z : K4}

theorem sound_old (x) (m : z ∈ Glass.patch) :
    Price (Stage.newFee t.y) (t.soundCov (t.C.ray x) z (t.C.phase x)) := by
  by_cases n : t.C.ax x = 0
  · rw [(h.book.label_zero n).2, map_zero]; exact .zero
  rw [soundCov_eq _ _ _ (h.old_head n).energy]
  exact (((h.norm _).1.mul (h.cast.energy x)).smul ((h.old_head n).bounded z m)).mono
    (by unfold Stage.newFee; linarith [t.fast_gt, t.old_gt, t.db_pos])

theorem energy_leg (a i) :
    Price (Stage.newFee t.y)
      (t.norm (t.S.onRay a) * (t.S.wave a i).energy - t.S.weight i) := by
  rw [Theater.norm, div_mul_eq_mul_div]
  exact h.bank.energy a i

theorem unit_leg (a i) :
    ExactPrice 0 (t.norm (t.S.onRay a) * (t.S.wave a i).energy) := by
  zprice [h.energy_leg a i, h.weight i, t.fee_pos]

theorem head_leg (a i) :
    t.Head (t.pane (t.S.onRay a)) (t.S.wave a i) (t.S.pitch a i) where
  lattice := h.bank.lattice a i
  energy := right_ne_zero_of_mul (h.unit_leg a i).ne_zero
  bounded := plane_bounded (t := t) (h.bank.plane a i) t.fee_pos.le (h.vz _) (h.vx_price a i)

theorem sound_leg (a i) (m : z ∈ Glass.patch) :
    Price (Stage.newFee t.y)
      (t.soundCov (t.S.onRay a) z (t.S.wave a i) - t.S.mom a i) := by
  rw [soundCov_eq _ _ _ (h.head_leg a i).energy, Stage.mom_eq, Stage.beam_eq,
      ← sub_add_sub_cancel _ (t.S.weight i • (t.S.wave a i).normalized z),
      ← sub_smul, ← smul_sub]
  apply Price.add
  · simpa using (h.energy_leg a i).smul ((h.head_leg a i).bounded z m)
  · simpa using (h.weight i).1.smul ((h.bank.plane a i).close z m)

theorem mom (a i) : Price 0 (t.S.mom a i) := by
  rw [Stage.mom_eq, Stage.beam_eq]
  simpa using (h.weight i).1.smul (price_momentum (h.vz (t.S.onRay a)) (h.vx_price a i))

theorem chord (a k) : Price 0 (t.S.chord a k) :=
  Price.sum fun i _ => by simpa only [zero_add, Int.cast_smul_eq_zsmul] using (Price.intCast (A:=K) (k i)).smul (h.mom a i)

omit h in
theorem chord_unit (a k) : t.S.chord a k 0 = t.S.lineEnergy k := by
  simp [Stage.chord, Stage.mom_eq, Stage.beam_eq, Stage.lineEnergy]

theorem sound_chord (e : t.S.atTx c = some a) (m : z ∈ Glass.patch) :
    Price (Stage.newFee t.y)
      (t.soundCov (t.S.ray c) z (t.S.phase c) - t.S.chord a (t.S.key c)) := by
  obtain ⟨r, -, p⟩ := h.roster.new e
  rw [p, map_add, map_sum, add_sub_assoc, Stage.chord, ←Finset.sum_sub_distrib]
  refine (h.sound_old _ m).add (Price.sum fun i _ => ?_)
  rw [map_zsmul, ← smul_sub, r]
  simpa only [zero_add, Int.cast_smul_eq_zsmul] using (Price.intCast (A:=K) (t.S.key c i)).smul (h.sound_leg a i m)

theorem key_small (c) : Small (t.S.key c) (2*tests t.y) :=
  (h.roster.small c).mono (t.long_le.trans (by omega))

theorem key_trim (c) : trim (t.S.key c) = t.S.key c :=
  funext fun i => by rw [trim, h.roster.zero, sub_zero]

theorem line_exact (e : t.S.atTx c = some a) :
    ExactPrice 0 (t.S.lineEnergy (t.S.key c)) :=
  h.toDawn.line_exact (h.key_small _) (by rw [h.key_trim, Ne, ← h.roster.bare, e]; simp)

theorem unit (e : t.S.atTx c = some a) :
    ExactPrice 0 (t.norm (t.S.ray c) * (t.S.phase c).energy) := by
  have v := (h.sound_chord e zero_patch).apply 0
  rw [Pi.sub_apply, soundCov_unit, chord_unit] at v
  zprice [v, h.line_exact e, t.fee_pos]

theorem sound_price (e : t.S.atTx c = some a) (m : z ∈ Glass.patch) :
    Price 0 (t.soundCov (t.S.ray c) z (t.S.phase c)) := by
  simpa using ((h.sound_chord e m).mono t.fee_pos.le).add (h.chord a (t.S.key c))

theorem head (c) :
    t.Head (t.pane (t.S.ray c)) (t.S.phase c) (t.S.ax c) := by
  cases e : t.S.atTx c with
  | none =>
    rw [(h.roster.old e).2, (h.roster.old e).1]
    exact h.old_head (h.old_ax_ne e)
  | some a =>
    have u := h.unit e
    have n := right_ne_zero_of_mul u.ne_zero
    refine ⟨(h.permit_clause c).lattice, n, fun z m => ?_⟩
    have p := (u.inv.price).smul (h.sound_price e m)
    rwa [soundCov_eq _ _ _ n, inv_smul_smul₀ u.ne_zero, neg_zero, zero_add] at p

omit h in
theorem energy_le {E r} (u : ExactPrice 0 (t.norm r * E))
    (p : Price (fast t.y-t.db) (t.norm r)) (m : Low (fast t.y+t.db) (t.norm r)) :
    Price (-fast t.y-t.db) E ∧ Low (-fast t.y+t.db) E := by zprice [u, p, m]

theorem leg_low (a i) :
    Low (-10*t.db) (t.S.wave a i).energy :=
  (energy_le (h.unit_leg a i) (h.norm _).1 (h.norm _).2).2.mono
    (by linarith [t.old_gt, t.db_pos, t.fast_gt])

theorem phase_energy (c) :
    Price (-1.01*t.slow c) (t.S.phase c).energy ∧
    Low (-0.99*t.slow c) (t.S.phase c).energy := by
  unfold slow
  cases e : t.S.atTx c with
  | none =>
    rw [(h.roster.old e).2]
    exact ⟨h.cast.energy _, h.cast.energy_low (h.old_ax_ne e)⟩
  | some a =>
    obtain ⟨p, l⟩ := energy_le (h.unit e) (h.norm _).1 (h.norm _).2
    simp
    exact ⟨p.mono (by linarith [t.old_gt, t.fast_gt, t.db_pos]),
      l.mono (by linarith [t.old_gt, t.fast_gt, t.db_pos])⟩

omit h in
theorem slow (t : Theater) (c) : 1000*t.db ≤ t.slow c := by
  unfold Theater.slow
  split <;> linarith [t.old_gt, t.fast_gt, t.old_pos]

theorem window (r) : t.window r = Glass.window t.db (t.pane r).y := by
  obtain ⟨_, _, _, _, _, a⟩ := h.cast.array
  unfold pane Cast.pane
  rw [a.at_eye _ (h.cast.eye r)]

theorem carrier [ArcTheory] (c) : t.Carrier c where
  index := (h.permit_clause c).index
  ax_low := ((h.head c).ax_low (h.ray _) (h.phase_energy c).2).mono
    (by linarith [slow t c, t.db_pos])
  ax_price := ((h.head c).ax_price (h.ray _) (h.phase_energy c).1).mono
    (by linarith [slow t c, t.db_pos])
  energy_low := by unfold energy phase; zprice [(h.phase_energy c).2]
  energy_price := by unfold energy phase; zprice [(h.phase_energy c).1]
  pos := (mul_pos_iff_of_pos_left (mul_pos two_pos K.pi_pos)).trans ((h.head c).sign (h.ray _))
  lattice := (h.permit_clause c).lattice
  twist := (h.permit_clause c).twist
  degree := (h.permit_clause c).degree
  bounded := (h.head c).bounded _
  slope m := (h.head c).slope (h.ray _) ((h.window _).subset m)

omit h [Request] [Design] [Forecast] in
theorem compare_sq {p : ℝ} {x y : K4} {G} (hp : 0 < p)
    (u : Price 0 x) (v : Price 0 y) (w : Price p (x-y))
    (e : Price p (G-Stage.flat))
    (b : ExactPrice 0 (Tree.sq Stage.flat y)) :
    ExactPrice 0 (x ⬝ᵥ (G *ᵥ x)) := by
  rw [Tree.sq, Tree.dot, Stage.flat_inv] at b
  have d : Price p (x ⬝ᵥ (G *ᵥ x) - y ⬝ᵥ (Stage.flat *ᵥ y)) := by
    rw [← sub_add_sub_cancel _ (x ⬝ᵥ (Stage.flat *ᵥ y)), ← sub_dotProduct,
      ← dotProduct_sub, ← sub_add_sub_cancel _ (Stage.flat *ᵥ x),
      ← Matrix.sub_mulVec, ← Matrix.mulVec_sub]
    have j := Releasing.dot_price u
      ((add_zero p ▸ e.mulVec u : Price p _).add (zero_add p ▸ flat_price.mulVec w))
    have l := Releasing.dot_price w (flat_price.mulVec v)
    exact (zero_add p ▸ j : Price p _).add (by simpa using l)
  zprice [b, d, hp]

theorem mixed (gp : t.S.Gaps t.y) (e : t.S.Mixed c) (m : z ∈ Glass.patch) :
    ExactPrice 0 ((t.S.phase c).normalized z ⬝ᵥ
      (t.co (t.pane (t.S.ray c)) z *ᵥ (t.S.phase c).normalized z)) := by
  obtain ⟨a, w⟩ := Option.ne_none_iff_exists'.mp e.1
  have gap := gp.transverse a _ (h.key_small c)
    (by rw [h.key_trim]; exact fun i n k => e.2 a i n ⟨w, k⟩)
  have close := (h.co_close (t.S.ray c) m).mono
    (show Stage.newFee t.y ≤ _ by unfold Stage.newFee; linarith [t.db_pos])
  have v := compare_sq t.fee_pos (h.sound_price w m) (h.chord _ _) (h.sound_chord w m)
    close gap
  rw [soundCov_eq _ _ _ (h.head c).energy, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at v
  zprice [v, h.unit w]

variable [Tree.Theory] [Gen.Frame]

theorem stage : t.S.Clear t.y t.b t.mz :=
  ⟨h.public_, h.clock, h.chart, h.bank, h.roster, h.seed_cert.1, h.seed_cert.2⟩

variable [ArcTheory]

theorem base : t.Base := h.toDawn.base h.stage h.book

theorem sound : t.Sound where
  carrier := h.carrier
  old := h.overtone_old
  new := h.overtone_new
  chord e _ m := h.sound_chord e m
  mixed e _ m := h.mixed h.stage.gaps e m
  yaw := h.yaw
  screen := h.screen
  mix := h.mix h.stage.gaps

theorem ready (o : t.Out) : t.Ready :=
  ⟨h.base, h.separation h.base, h.ruling h.book, h.sound, o⟩

end Company

theorem Company.change (h : t.Company g) (choir) :
    Company { t with choir } g := { h with }

end
end Theater

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
