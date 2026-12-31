module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live.Reed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Live controls: tuning

This is the side complementary to the return analysis (`Live.Reed`).
We have:

1. Tools (`Pouch`) for slot averaging and Fourier writing.
2. Exact launch synthesis (`Press`) to write a demanded profile.
3. Price ladder (`Mend`) to repair all old receipts given
   the decisive rebate for each full-page response.

See `Live.Matinee` for the rebate, combining the sides.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay KArith

open ZoomCalc
open scoped Matrix

/-! ## Analysis tools for two-slot control

Crossing from periodized to localized averages;
a scalar Fourier device for writing exact demands on packet lines.
-/

namespace Pouch

variable [Zoom]

/-! ### A smooth cut with integral two -/

/-- Smooth unit cut. -/
def cut (x : K) : K :=
  K.smoothTransition (50*(x+1)) - K.smoothTransition (50*(x+(-1)))

theorem rent_cut (x) : Price 0 (cut x) := (Price.smoothTransition _).sub (Price.smoothTransition _)

theorem filled {x} (h : |x| ≤ 0.98) : cut x = 1 := by
  obtain ⟨l, r⟩ := abs_le.mp h
  rw [cut, K.smoothTransition.one_of_one_le (by karith [l]),
    K.smoothTransition.zero_of_nonpos (by karith [r]), sub_zero]

theorem tight {x} (h : cut x ≠ 0) : |x| ≤ 1.02 := by
  rw [abs_le]
  constructor <;> by_contra! g <;> apply h
  · rw [cut, K.smoothTransition.zero_of_nonpos (by karith [g]),
      K.smoothTransition.zero_of_nonpos (by karith [g]), sub_self]
  · rw [cut, K.smoothTransition.one_of_one_le (by karith [g]),
      K.smoothTransition.one_of_one_le (by karith [g]), sub_self]

theorem full {x} (h : High 0 x) : cut x = 1 :=
  filled <| (h.abs_lt (show Low 0 (0.98 : K) by zprice [])).le.trans
    (abs_of_pos (by norm_num)).le

theorem narrow {x} (h : cut x ≠ 0) : Price 0 x :=
  (show Price 0 (1.02 : K) by zprice []).of_abs_le ((tight h).trans (le_abs_self _))

private def ramp (x : K) : K := K.smoothTransition (50*x)

private theorem ramp_lifts : Lifts ramp :=
  ((LiftsOn.const _).mul LiftsOn.id).smoothTransition

theorem cut_lifts : Lifts cut :=
  ((LiftsOn.id.add (.const _)).post ramp_lifts).sub
    ((LiftsOn.id.add (.const _)).post ramp_lifts)

theorem cut_hol [ElemTheory] (x) : Hol cut (disc 0 x) := by
  have k (a : K) : Hol (fun y => ramp (y+a)) (disc 0 x) := by
    refine (hol_smoothTransition (50*(x+a))).comp
      ((Hol.const _).mul (Hol.id.add (.const a))) ?_
    intro y hy
    rw [mem_disc, ← mul_sub, add_sub_add_right_eq_sub]
    zprice [hy]
  exact (k _).sub (k _)

private theorem area [IntegrationTheory] : integralZ volumeZ cut = 2 := by
  have m {s} : LiftsOn ramp s := ramp_lifts.mono (Set.subset_univ _)
  have lo : integralZ (boxZ (-3) (-1)) ramp = 0 := by
    rw [← integralZ_zero (boxZ (-3 : K) (-1))]
    apply integralZ_congr
    rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)]
    exact fun _ h => K.smoothTransition.zero_of_nonpos (by karith [h.2])
  have hi : integralZ (boxZ 1 3) ramp = 2 := calc
    _ = ∫ᶻ _ in (1:K)..3, (1:K) := by
      apply integralZ_congr
      rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)]
      exact fun _ h => K.smoothTransition.one_of_one_le (by karith [h.1])
    _ = _ := by rw [integralZ_const, boxZ_mass_k]; norm_num
  rw [volumeZ_eq_boxZ (a := -2) (b := 2) cut_lifts (by intro; change (-2:K) ≤ 2; norm_num) (by
    intro x hx
    rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)]
    exact abs_le.mp ((tight hx).trans (by norm_num)))]
  change integralZ _ (fun x => ramp (x+1)-ramp (x+(-1))) = _
  rw [integralZ_sub, boxZ_translate m, boxZ_translate m]
  norm_num
  rw [← boxZ_add_k (b := 1) m, ← boxZ_add_k (a := -3) (b := -1) m, lo, hi]
  abel

section

variable [IntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [IntegrationTheory] in
theorem dim : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp

omit [IntegrationTheory] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem bounded {f : K → A} {p t} (small : ∀ x, f x ≠ 0 → Price p (x-t)) :
    BoundSupportZ f := by
  obtain ⟨q, hq⟩ := exists_price t
  refine ⟨min p q, fun x h => ?_⟩
  simpa using ((small x h).mono (min_le_left _ q)).add
    (hq.mono (min_le_right p _))

theorem rent_integral {f : K → A} {p q t}
    (hf : Lifts f) (small : ∀ x, f x ≠ 0 → Price p (x-t)) (rent : ∀ x, Price q (f x)) :
    Price (q+p) (integralZ volumeZ f) := by
  rw [← volumeZ_translate t (integrableZ_volumeZ.mpr ⟨hf, bounded small⟩)]
  simpa only [dim, Nat.cast_one, one_mul] using price_volumeZ (p := p)
    ((LiftsOn.id.add (.const t)).post hf) (fun _ => rent _)
    (fun x h => by simpa using small _ h)

theorem affine {f : K → A} (hf : IntegrableZ f volumeZ)
    {a} (ha : a ≠ (0:K)) (b) :
    |a| • (∫ᶻ x, f (a*x+b) ∂volumeZ) = integralZ volumeZ f := by
  obtain ⟨l, p, s⟩ := integrableZ_volumeZ.mp hf
  have g : IntegrableZ (fun x => f (x+b)) volumeZ :=
    integrableZ_volumeZ.mpr ⟨(LiftsOn.id.add (.const b)).post l,
      bounded (p := p) (t := -b) (fun x h => by simpa using s _ h)⟩
  simpa only [dim, pow_one, smul_eq_mul, volumeZ_translate b hf] using volumeZ_scale g ha

end

/-- Unit integral, radius half the price scale. -/
def nut (q : ℝ) (x : K) : K := mon (-q) * cut (2 * mon (-q) * x)

theorem nut_lifts (q) : Lifts (nut q) :=
  (LiftsOn.const _).mul (((LiftsOn.const _).mul LiftsOn.id).post cut_lifts)

theorem rent_nut (q x) : Price (-q) (nut q x) := by
  rw [nut]
  simpa only [add_zero] using (Price.mon (-q)).mul (rent_cut _)

theorem nut_small {q x} (h : nut q x ≠ 0) : Price q x ∧ cut (mon (-q) * x) = 1 := by
  have n := right_ne_zero_of_mul h
  constructor
  · zprice [narrow n]
  · apply filled
    have b := tight n
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:K)<2)] at b
    karith [b]

theorem nut_hol [ElemTheory] (q x) : Hol (nut q) (disc q x) :=
  (Hol.const _).mul ((cut_hol (2 * mon (-q)*x)).comp ((Hol.const _).mul Hol.id)
    (by intro y hy; rw [mem_disc, ← mul_sub]; zprice [hy]))

theorem nut_area [IntegrationTheory] (q) : integralZ volumeZ (nut q) = 1 := by
  have a : 0 < 2 * mon (-q) := mul_pos (by norm_num) (mon_pos _)
  have e := volumeZ_scale (integrableZ_volumeZ.mpr ⟨cut_lifts, 0, fun _ => narrow⟩) a.ne'
  simp only [dim, pow_one, abs_of_pos a, smul_eq_mul, area] at e
  unfold nut
  rw [integralZ_const_mul]
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  rw [← mul_assoc, e, mul_one]

/-! ### Splitting periodized defect between two slot integrals -/

section

variable [Request] [Design] [Forecast]
variable (p : SetUp) (a : p.S.Pair)
open Finset

/-- Slot at slit scale. -/
def Lip (j : Fin 2) (η : K) : Prop := Price (slit p.t.y) (η - p.S.slot (a, j))

/-- Cut into slot j. -/
private def lip (j : Fin 2) (η : K) : K := cut (p.t.ticket⁻¹ * (η - p.S.slot (a, j)))

private theorem regular (j) : Lifts (lip p a j) :=
  ((LiftsOn.const _).mul (LiftsOn.id.sub (.const _))).post cut_lifts

variable {p a}

theorem Lip.tiny {j η} (h : Lip p a j η) :
    High 0 (p.t.ticket⁻¹ * (η - p.S.slot (a, j))) := by
  rw [Theater.ticket, ← mon_neg]
  exact ((Price.mon _).mul h).high (by xpay p.t.y.pos [])

theorem Lip.small {j η} (h : Lip p a j η) : |η - p.S.slot (a, j)| ≤ 2 * p.t.ticket :=
  ((h.high (show 0.00015 * p.t.db < slit p.t.y by xpay p.t.y.pos [])).abs_lt_mon.le).trans
    (le_mul_of_one_le_left (mon_pos _).le (by norm_num))

private theorem Lip.filled {j η} (h : Lip p a j η) : lip p a j η = 1 := full h.tiny

private theorem unique (ok : p.OK) {η ν j k} (h : Lip p a j η)
    (deck : IntK (ν-η)) (n : lip p a k ν ≠ 0) : k = j ∧ ν = η := by
  have t : 0 < p.t.ticket := mon_pos _
  have b : |ν - p.S.slot (a, k)| ≤ 2 * p.t.ticket := by
    have z := (tight n).trans (show (1.02 : K) ≤ 2 by norm_num)
    rw [abs_mul, abs_of_pos (inv_pos.mpr t), inv_mul_le_iff₀ t] at z
    exact z.trans (mul_comm _ _).le
  have diff : |p.S.slot (a, j) - p.S.slot (a, k) + (ν-η)| ≤ 4 * p.t.ticket := by
    have w := (abs_sub _ _).trans (add_le_add b h.small)
    convert w using 1
    · congr 1; abel
    · karith
  obtain ⟨e, w⟩ := ok.ready.separation.slot_unique (a := (a, j)) (b := (a, k)) rfl deck diff
  exact ⟨congrArg Prod.snd e.symm, sub_eq_zero.mp w⟩

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

variable (p a) in
structure Stowed (f : K → A) : Prop where
  lifts : Lifts f
  deck : PeriodicZ f
  slots (η) : f η ≠ 0 → ∃ j ν, IntK (ν-η) ∧ Lip p a j ν

variable {f : K → A} (ok : p.OK) (h : Stowed p a f)
include ok h

omit [Prices A] [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
private theorem small (j η) (b : lip p a j η • f η ≠ 0) : Lip p a j η := by
  obtain ⟨n, w⟩ := smul_ne_zero_iff.mp b
  obtain ⟨k, ν, d, l⟩ := h.slots η w
  obtain ⟨rfl, rfl⟩ := unique ok l (by simpa using d.neg) n
  exact l

variable [IntegrationTheory]

private theorem rejoin (x) : (∑ j, ∫ᶻ z, lip p a j (x+z) • f (x+z) ∂gridZ) = f x := by
  by_cases b : f x = 0
  · rw [b]
    refine sum_eq_zero fun j _ => ?_
    rw [gridZ_eq_single (x := 0) .zero]
    · simp [b]
    · intro y i _
      rw [h.deck _ _ i, b, smul_zero]
  obtain ⟨k, ν, d, l⟩ := h.slots x b
  have e (j) : (∫ᶻ z, lip p a j (x+z) • f (x+z) ∂gridZ) = lip p a j ν • f x := by
    rw [gridZ_eq_single (cartInt_k.mpr d)]
    · rw [h.deck _ _ (cartInt_k.mpr d), add_sub_cancel]
    · intro y i n
      have z : lip p a j (x+y) = 0 := by
        by_contra nz
        have g : IntK (x+y-ν) := by
          rw [show x+y-ν = y-(ν-x) by abel]
          exact (cartInt_k.mp i).sub d
        exact n (by rw [← (unique ok l g nz).2]; abel)
      rw [z, zero_smul]
  rw [sum_eq_single_of_mem k (mem_univ _), e k, l.filled, one_smul]
  · intro j _ n
    have z : lip p a j ν = 0 :=
      by_contra fun nz => n (unique ok l (by rw [sub_self]; exact .zero) nz).1
    rw [e j, z, zero_smul]

private theorem split :
    integralZ unitZ f = ∑ j, ∫ᶻ η, lip p a j η • f η ∂volumeZ := by
  have i (j) : IntegrableZ (fun η => lip p a j η • f η) volumeZ :=
    integrableZ_volumeZ.mpr ⟨(regular _ _ j).smul h.lifts, bounded (small ok h j)⟩
  simp_rw [fun j => volumeZ_tile (i j)]
  rw [← integralZ_sum]
  exact integralZ_congr (fun x _ => (rejoin ok h x).symm)

variable {q : ℝ}

theorem stowed_approx {g : Fin 2 → K → A} (gl : ∀ j, Lifts (g j))
    (gs : ∀ j η, g j η ≠ 0 → Lip p a j η)
    (pay : ∀ j η, Lip p a j η → Price q (f η - g j η)) :
    Price (q + slit p.t.y) (integralZ unitZ f - ∑ j, integralZ volumeZ (g j)) := by
  rw [split ok h, ← sum_sub_distrib]
  apply Price.sum
  intro j _
  rw [← integralZ_sub]
  have e (η) (b : ¬Lip p a j η) : lip p a j η • f η - g j η = 0 :=
    sub_eq_zero.mpr ((not_ne_iff.mp (mt (small ok h j η) b)).trans
      (not_ne_iff.mp (mt (gs j η) b)).symm)
  apply rent_integral (((regular _ _ j).smul h.lifts).sub (gl j))
    (t := p.S.slot (a, j)) (fun η n => by_contra fun b => n (e η b))
  intro η
  by_cases b : Lip p a j η
  · rw [b.filled, one_smul]; exact pay j η b
  · rw [e η b]; exact Price.zero

theorem stowed_rent (pay : ∀ j η, Lip p a j η → Price q (f η)) :
    Price (q + slit p.t.y) (integralZ unitZ f) := by
  simpa [integralZ_zero] using stowed_approx ok h (fun _ => LiftsOn.const 0)
    (by simp) (by simpa using pay)

end

/-! ### Fourier writing device -/

/-- One-dimensional transform for cycle frequency and inverse without
a prefactor. -/
def write (f : K → KC) (k : K) : KC :=
  (2*K.pi*fourierScale K) • fourierZ f (2*K.pi*k)

variable {f : K → KC} {p q : ℝ}

theorem write_nonzero {k} (h : write f k ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! g
  simp [write, funext g, fourierZ_zero] at h

section

variable [FourierTheory]

theorem write_rent (h : PhaseBand p q f) (fee : ∀ x, Price p (f x)) (k) : Price 0 (write f k) := by
  have g := price_fourierZ h.lifts h.support fee (2*K.pi*k)
  rw [dim, Nat.cast_one, one_mul, add_neg_cancel] at g
  rw [write]
  zprice [g, ExactPrice.fourierScale K]

theorem write_price (h : PhaseBand p q f) {k} (ne : write f k ≠ 0) : Price (-q) k := by
  have g := h.fourierZ.support _ (smul_ne_zero_iff.mp ne).2
  zprice [g]

theorem write_lifts {A R : Type} [Reps A R] {g : A → K → KC} {k : A → K}
    (hg : Lifts (Function.uncurry g)) (supp : ∀ a x, g a x ≠ 0 → Price p x) (hk : Lifts k) :
    Lifts (fun a => write (g a) (k a)) :=
  (LiftsOn.const _).smul (liftsOn_fourierZ (hg.mono (Set.subset_univ _))
    ⟨p, fun a _ => supp a⟩ ((LiftsOn.const _).mul hk))

variable [IntegrationTheory]

/-- Exact after testing a transverse cycle by a slot transform. -/
theorem read (h : PhaseBand p q f) {r : K} (hr : 0 < r) (b x : K) :
    (r : KC) * (∫ᶻ η, write f (r*(η-b)) * KC.wave (r*(η-b)*x) ∂volumeZ) = f x := by
  let a (y : K) := KC.phase (pairZ x y) * fourierZ f y

  have l : Lifts (fun y => KC.phase (pairZ x y)) := by
    simp only [pairZ_k]
    exact ((LiftsOn.const _).mul LiftsOn.id).phase
  have ia : IntegrableZ a volumeZ :=
    integrableZ_volumeZ.mpr ⟨l.mul h.fourierZ.lifts, -q,
      fun y n => h.fourierZ.support y (right_ne_zero_of_mul n)⟩
  have c : 0 < 2*K.pi*r := mul_pos (mul_pos (by norm_num) K.pi_pos) hr
  have e (η) : write f (r*(η-b)) * KC.wave (r*(η-b)*x) =
      (2*K.pi*fourierScale K) • a (2*K.pi*r*η+(-(2*K.pi*r*b))) := by
    rw [← sub_eq_add_neg, ← mul_sub, mul_assoc (2*K.pi)]
    unfold a
    rw [write, smul_mul_assoc, KC.wave, pairZ_k, mul_comm x, mul_assoc (2*K.pi), mul_comm (KC.phase _)]
  have k : fourierScale K • integralZ volumeZ a = f x :=
    (fourierInvZ_apply _ _).symm.trans (congrFun h.softZ.fourierInvZ_fourierZ x)
  rw [funext e, integralZ_smul, ← k, ← affine ia c.ne' (-(2*K.pi*r*b)),
    abs_of_pos c, ← KC.smul_def, smul_smul, smul_smul]
  congr 1; karith

end

theorem write_hol [IntegrationTheory] [ElemTheory]
    {A : Type} [Arcs A] {U : Set A} {g : A → K → KC} {k : A → K} {b : K}
    (ga : ∀ y, Hol (fun a => g a y) U) (gl : ∀ a, Lifts (g a))
    (gs : ∀ a y, g a y ≠ 0 → Price p y)
    (kh : Hol k U) (ks : ∀ a ∈ U, High (-p) (k a-b)) :
    Hol (fun a => write (g a) (k a)) U := by
  simp only [write, fourierZ_apply, pairZ_k, smul_eq_mul]
  refine (Hol.const _).smul ((Hol.const _).smul (hol_integralZ (fun y _ => ?_) (fun a _ => ?_)))
  · by_cases h : Price p y
    · refine ((hol_phase (-(2*K.pi*b*y))).comp
        ((((Hol.const _).mul kh).mul (Hol.const _)).neg) ?_).mul (ga y)
      intro a ha
      rw [mem_disc, neg_sub_neg, ← sub_mul, ← mul_sub]
      zprice [h, ks a ha]
    · have e (a) := not_ne_iff.mp (mt (gs a y) h)
      simp only [e, mul_zero]
      exact Hol.const _
  · exact integrableZ_volumeZ.mpr ⟨(((LiftsOn.const _).mul LiftsOn.id).neg.phase).mul (gl a), p,
      fun y n => gs a y (right_ne_zero_of_mul n)⟩

end Pouch

/-! ## Exact slot-writing with one marked leg

Given normalized `Demand` per transaction (a profile on the
old-ray lines), auxiliary-price controls (`glyph`) are launched on
the legs. It's **only at the mark** that demand enters. Then
the product across legs realizes the demand exactly after integration
against the secondary clock and old-ray depth (see `paid`).

Two legs — mark and second — have narrow footprints; their offset
pair determines the old offset. We thus want the demanded value as
a function of these two offsets. We use a unit integral bump on
the second and Fourier resolution in it. Secondary-clock slot
coordinate parameterizes the frequency; the mark launches the
transform while the second leg carries the wave. Fourier support
is exact in the priced setting.
-/

namespace Press
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

open SetUp Pouch

variable [Zoom] [Request] [Design] [Forecast]

abbrev Recto := KV 5
abbrev Verso := KV 4

variable (p : SetUp)

/-- Box widths. -/
def rwide : Fin 5 → ℝ :=
  ![time p.t.y, time p.t.y, width p.t.y, width₂ p.t.y, width p.t.y]

def vwide : Fin 4 → ℝ :=
  ![time p.t.y, time p.t.y, width p.t.y, width p.t.y]

abbrev Need := p.S.Tx → Verso → KC

structure Demand (D : Need p) : Prop where
  lifts : Lifts (Function.uncurry D)
  rent (t z) : Price 0 (D t z)
  support {t z} : D t z ≠ 0 → p.t.Foot (p.S.onRay t) (z 2) (z 3)
  deck {u v} : p.refrain u v → ∀ t z, D t (z + ![u, v, 0, 0]) = D t z
  hol (t z) : Hol (D t) (box (vwide p) z)

abbrev rate : K := mon (-extra p.t.y - slit p.t.y)

variable {p}
variable (h : p.OK) (t : p.S.Tx)

/-- Velocity crossing. -/
private def cross (i : Leg) : K := p.C.vx (p.S.onRay t) - p.S.vx t i

private def gap := cross t mark - cross t second

/-- Old offset recovered from mark and second offsets. -/
private def blend (a b : K) := (cross t mark*b - cross t second*a) / gap t

omit [Forecast] [Zoom] in
private theorem ms : mark ≠ second := fun e =>
  Nat.zero_ne_one (congrArg Fin.val e)

section
include h

private theorem xact (i) : ExactPrice 0 (cross t i) := by
  simpa [cross] using (h.ready.cutting.delta t i).neg

private theorem sep : ExactPrice 0 (gap t) := by
  rw [gap, cross, cross, sub_sub_sub_cancel_left]
  exact h.ready.cutting.distinct t ms.symm

private theorem blend_high {a b a' b' q}
    (x : High q (a'-a)) (y : High q (b'-b)) :
    High q (blend t a' b' - blend t a b) := by
  rw [blend, blend, ← sub_div, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  zprice [x, y, xact h t mark, xact h t second, sep h t]

private theorem recover {a b q} (f : Price q (blend t a b)) (g : Price q b) : Price q a := by
  rw [blend] at f
  have e := f.mul (sep h t).1
  rw [div_mul_cancel₀ _ (sep h t).ne_zero, add_zero] at e
  zprice [e, g, xact h t mark, xact h t second]

end

/-! ### Encoding -/

private def front (x : Verso) (y : K) : Verso :=
  ![x 0, x 1, x 2, blend t (x 3) y]

private def face (z : Recto) : Verso := ![z 0, z 1, z 2, z 4]

variable {t}

private def ink (D : Need p) (t : p.S.Tx) (x : Verso) (y : K) : KC :=
  (|cross t second| * nut (pinch p.t.y) y) • D t (front t x y)

private def letter (D : Need p) (t : p.S.Tx) (z : Recto) : KC :=
  write (ink D t (face z)) (p.S.keyFreq p.t.y t (z 3))

variable {D : Need p} (d : Demand p D)

private theorem ink_support (t x y) (n : ink D t x y ≠ 0) :
    nut (pinch p.t.y) y ≠ 0 ∧ D t (front t x y) ≠ 0 := by
  obtain ⟨a, b⟩ := smul_ne_zero_iff.mp n
  exact ⟨right_ne_zero_of_mul a, b⟩

private theorem ink_small (t x y) (n : ink D t x y ≠ 0) : Price (pinch p.t.y) y :=
  (nut_small (ink_support t x y n).1).1

include d in
private theorem letter_deck {u v} (a : p.refrain u v) (t z) :
    letter D t (z+![u, v, 0, 0, 0]) = letter D t z := by
  have e (y) : front t (face (z+![u, v, 0, 0, 0])) y =
      front t (face z) y + ![u, v, 0, 0] := by
    ext i; fin_cases i <;> simp [front, face]
  have f : ink D t (face (z+![u, v, 0, 0, 0])) = ink D t (face z) := funext fun y => by
    rw [ink, e, d.deck a, ink]
  rw [letter, f, Pi.add_apply]
  change write _ (p.S.keyFreq _ _ (_+0)) = _
  rw [add_zero, letter]

include h in
private theorem on_lifts : Lifts p.S.onRay := by
  have a : Lifts p.C.ray := h.ready.cast.published.ray
  have b : Lifts p.S.target := h.ready.stage.public_.target
  unfold Stage.onRay Stage.pay
  exact (LiftsOn.id.fst.post b).post a

include h in
private theorem cross_lifts (i) : Lifts (fun t => cross (p := p) t i) := by
  have a : Lifts p.C.vx := h.ready.cast.published.vx
  exact ((on_lifts h).post a).sub (h.ready.stage.public_.vx _)

include h d in
private theorem ink_lifts {A R : Type} [Reps A R] {u : A → p.S.Tx} {x : A → Verso}
    {y : A → K} (hu : Lifts u) (hx : Lifts x) (hy : Lifts y) :
    Lifts (fun a => ink D (u a) (x a) (y a)) := by
  have z (i) : Lifts (fun a => cross (u a) i) := hu.post (cross_lifts h _)
  have l : Lifts (fun a => blend (u a) (x a 3) (y a)) :=
    (((z _).mul hy).sub ((z _).mul (hx.apply 3))).div
      ((z _).sub (z _)) (fun _ _ => (sep h _).ne_zero)
  have f : Lifts (fun a => front (u a) (x a) (y a)) := by
    unfold front
    zmove
    · exact hx.apply 0
    · exact hx.apply 1
    · exact hx.apply 2
    · exact l
  exact (((z _).abs).mul (hy.post (nut_lifts _))).smul
    ((hu.pair f).post d.lifts)

include h d in
private theorem ink_rent (t x y) : Price (-pinch p.t.y) (ink D t x y) := by
  rw [ink]
  zprice [xact h t second, rent_nut (pinch p.t.y) y, d.rent t (front t x y)]

section
include h d
variable [ElemTheory]

private theorem ink_hol {A : Type} [Arcs A] {U : Set A} {x : A → Verso} {y : A → K}
    {x₀ y₀} (hx : Hol x U) (hy : Hol y U)
    (a : Set.MapsTo x U (box (vwide p) x₀)) (b : Set.MapsTo y U (disc (width p.t.y) y₀)) (t) :
    Hol (fun u => ink D t (x u) (y u)) U := by
  refine ((Hol.const _).mul ((nut_hol _ y₀).comp hy ?_)).smul
    ((d.hol t (front t x₀ y₀)).comp ?_ ?_)
  · intro u hu
    rw [mem_disc]
    exact (mem_disc.mp (b hu)).mono (by xpay p.t.y.pos [])
  · unfold front blend
    simp only [div_eq_mul_inv]
    zmove [hx, hy]
    zside
  · intro u hu
    have g := mem_box.mp (a hu)
    apply mem_box.mpr
    intro i
    fin_cases i
    · exact g 0
    · exact g 1
    · exact g 2
    · exact blend_high h t (g 3) (b hu)

private theorem band (t x) :
    PhaseBand (-pinch p.t.y) (width p.t.y) (ink D t x) :=
  ⟨ink_lifts h d (.const t) (.const x) .id, by simpa using ink_small (D := D) t x,
    fun y => ink_hol h d (x₀ := x) (.const x) .id (fun _ _ => by simp) (fun _ e => e) t⟩

private theorem letter_hol [IntegrationTheory] (t z) :
    Hol (letter D t) (box (rwide p) z) := by
  refine write_hol (fun y => ink_hol h d (x := face) (x₀ := face z) (y₀ := y) ?_ (.const y) ?_
      (fun _ _ => by simp) t) (fun _ => (band h d t _).lifts) (fun _ => ink_small t _)
    ?_ (b := p.S.keyFreq p.t.y t (z 3)) ?_
  · unfold face; zmove
  · intro x hx
    apply mem_box.mpr
    intro i
    have g := mem_box.mp hx
    fin_cases i
    · exact g 0
    · exact g 1
    · exact g 2
    · exact g 4
  · unfold Stage.keyFreq; zmove
  · intro x hx
    rw [Stage.keyFreq, Stage.keyFreq, ← mul_sub, sub_sub_sub_cancel_right]
    exact ((Price.mon _).mul_high
      (show High (width₂ p.t.y) _ from mem_box.mp hx 3)).mono (by xpay p.t.y.pos [])

end

include h d in
private theorem letter_lifts [FourierTheory] : Lifts (Function.uncurry (letter D)) := by
  have a : Lifts p.S.slot := h.ready.stage.public_.slot
  apply write_lifts (p := pinch p.t.y)
  · refine ink_lifts h d LiftsOn.id.fst.fst ?_ LiftsOn.id.snd
    unfold face
    zmove
  · exact fun _ => ink_small _ _
  · exact (LiftsOn.const _).mul ((LiftsOn.id.snd.apply 3).sub (LiftsOn.id.fst.post a))

section
include h d
variable [ElemTheory] [FourierTheory]

private theorem letter_rent (t z) : Price 0 (letter D t z) :=
  write_rent (band h d _ _) (ink_rent h d _ _) _

private theorem narrow_key {z} (n : letter D t z ≠ 0) :
    Price (-width p.t.y) (p.S.keyFreq p.t.y t (z 3)) :=
  write_price (band h d ..) n

private theorem letter_slit {z} (n : letter D t z ≠ 0) :
    High (slit p.t.y) (z 3 - p.S.slot t) := by
  have f := narrow_key h d n
  rw [Stage.keyFreq] at f
  have g := f.div ((ExactPrice.mon (-extra p.t.y - slit p.t.y)).2)
  rw [mul_div_cancel_left₀ _ (mon_pos _).ne'] at g
  exact g.high (by xpay p.t.y.pos [])

private theorem letter_support {z} (n : letter D t z ≠ 0) :
    p.S.Foot p.t.y t mark (z 2) (z 3) (z 4) := by
  obtain ⟨y, b⟩ := write_nonzero n
  have g := d.support (ink_support _ _ _ b).2
  refine ⟨?_, (letter_slit h d n).price, ?_⟩

  · rw [Stage.radius, ite_eq_left rfl]
    exact g.1
  · rw [Stage.footprint, ite_eq_left (Or.inl rfl)]
    exact recover h t g.2 (ink_small _ _ _ b)

end

/-! ### Reusable unmarked controls -/

private def sel (t : p.S.Tx) (x : K) : K :=
  cut ((0.85 * pulse p.t.y)⁻¹ * (x - p.C.slot (p.S.onRay t)))

private def edge (t : p.S.Tx) (i : Leg) (x y : K) : K :=
  sel t x * cut (mon (-Stage.footprint p.t.y i) * y)

private def watch (t : p.S.Tx) (x : K) : K :=
  cut (mon (-slit p.t.y) * (x - p.S.slot t))

private def blank (t : p.S.Tx) (i : Leg) (z : Recto) : K :=
  edge t i (z 2) (z 4) * watch t (z 3)

/-- Secondary frequency wave on the second leg. -/
def flag (t : p.S.Tx) (i : Leg) (z : Recto) : KC :=
  if i = second then KC.wave (p.S.keyFreq p.t.y t (z 3) * z 4) else 1

/-- Fee-normalized leg launch depending on demand at the mark only. -/
@[no_expose] def glyph (D : Need p) (t : p.S.Tx) (i : Leg) (z : Recto) : KC :=
  if i = mark then letter D t z else blank t i z • flag t i z

private theorem scale_pos (p : SetUp) : 0 < 0.85 * pulse p.t.y :=
  mul_pos (by norm_num) (mon_pos _)

private theorem sel_bound {x} (n : sel t x ≠ 0) (e : ℝ) (he : 0.90 < e) :
    |x - p.C.slot (p.S.onRay t)| ≤ K.real e * pulse p.t.y := by
  have b := tight n
  rw [abs_mul, abs_of_pos (inv_pos.mpr (scale_pos p)), inv_mul_le_iff₀ (scale_pos p)] at b

  rw [mul_right_comm] at b
  exact b.trans (mul_le_mul_of_nonneg_right ((by norm_num [map_ofNat] :
    (0.85:K)*1.02 ≤ K.real 0.90).trans (K.real_strictMono he).le) (mon_pos _).le)

private theorem sel_one {x y} (a : p.t.Foot (p.S.onRay t) x y) : sel t x = 1 := by
  apply filled
  rw [abs_mul, abs_of_pos (inv_pos.mpr (scale_pos p)), inv_mul_le_iff₀ (scale_pos p), mul_right_comm]
  exact (a.1 0.82 (by norm_num)).trans (mul_le_mul_of_nonneg_right
    (by norm_num [map_ofNat]) (mon_pos _).le)

variable {i : Leg}

private theorem blank_support {z} (m : i ≠ mark) (n : blank t i z ≠ 0) :
    p.S.Foot p.t.y t i (z 2) (z 3) (z 4) := by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp n
  obtain ⟨v, w⟩ := mul_ne_zero_iff.mp a
  constructor
  · rw [Stage.radius, ite_eq_right m]
    exact sel_bound v
  · zprice [narrow b]
  · zprice [narrow w]

private theorem blank_rent (z) : Price 0 (blank t i z) := by
  rw [blank, edge, sel, watch]
  exact add_zero (0:ℝ) ▸ (add_zero (0:ℝ) ▸ (rent_cut _).mul (rent_cut _)).mul (rent_cut _)

private theorem curtain [ElemTheory] (p : SetUp) (z : Recto) (i) {a : K} {r} (b : K)
    (ha : Price (-r) a) (le : r ≤ rwide p i) :
    Hol (fun y : Recto => cut (a * (y i-b))) (box (rwide p) z) := by
  refine (cut_hol (a*(z i-b))).comp ?_ ?_
  · zmove
  · intro x hx
    rw [mem_disc, ← mul_sub, sub_sub_sub_cancel_right]
    exact neg_add_cancel r ▸ ha.mul_high ((mem_box.mp hx i).mono le)

private theorem blank_hol [ElemTheory] (z) : Hol (blank t i) (box (rwide p) z) := by
  refine Hol.mul (Hol.mul ?_ ?_) ?_
  · apply curtain
    · rw [pulse]
      apply Low.inv
      simpa only [zero_add] using (by zprice [] : Low 0 (0.85 : K)).mul
        (ExactPrice.mon (p.t.f / p.t.m.v 242.4)).2
    · change _ ≤ width _
      xpay p.t.y.pos []
  · simpa only [sub_zero] using curtain p z 4 0
      (Price.mon (-Stage.footprint p.t.y i)) (by
        change Stage.footprint _ _ ≤ width _
        unfold Stage.footprint; split <;> xpay p.t.y.pos [])
  · exact curtain p z 3 _ (Price.mon (-slit p.t.y)) (by
      change _ ≤ width₂ _; xpay p.t.y.pos [])

theorem other (D D' : Need p) (m : i ≠ mark) : glyph D t i = glyph D' t i :=
  funext fun _ => by rw [glyph, glyph, ite_eq_right m, ite_eq_right m]

theorem hits {z} (n : glyph D t mark z ≠ 0) : ∃ x, D t x ≠ 0 := by
  rw [glyph, ite_eq_left rfl] at n
  obtain ⟨y, b⟩ := write_nonzero n
  exact ⟨_, (ink_support _ _ _ b).2⟩

include d in
theorem deck {u v} (a : p.refrain u v) (t i z) :
    glyph D t i (z+![u, v, 0, 0, 0]) = glyph D t i z := by
  rw [glyph, glyph]
  split
  · exact letter_deck d a ..
  · simp [blank, flag, Pi.add_apply]

include h d in
theorem lifts [FourierTheory] (i) : Lifts (fun x : p.S.Tx × Recto => glyph D x.1 i x.2) := by
  by_cases e : i = mark
  · simp only [glyph, ite_eq_left e]
    exact letter_lifts h d
  simp only [glyph, ite_eq_right e]
  have a := (LiftsOn.id (U := Set.univ (α := p.S.Tx × Recto))).fst
  have b := a.post h.ready.stage.public_.slot
  have c := (a.post (on_lifts h)).post h.ready.cast.published.slot
  apply LiftsOn.smul
  · unfold blank edge sel watch
    zmove [cut_lifts]
    · exact c
    · zside
    · zside
    · exact b
    · zside
  · unfold flag Stage.keyFreq
    split <;> zmove
    exact b

section

include h d
variable [ElemTheory]

theorem hol [IntegrationTheory] (t i z) :
    Hol (fun y => (flag t i y)⁻¹ * glyph D t i y) (box (rwide p) z) := by
  by_cases m : i = mark
  · subst i
    simpa only [flag, ite_eq_right ms, glyph, ↓reduceIte, inv_one, one_mul] using letter_hol h d t z
  have f (y) : flag t i y ≠ 0 := by unfold flag; split <;> simp
  simp only [glyph, ite_eq_right m, mul_smul_comm, inv_mul_cancel₀ (f _)]
  exact (blank_hol _).smul (.const _)

variable [FourierTheory]

theorem rent (t i z) : Price 0 (glyph D t i z) := by
  rw [glyph]
  split
  · exact letter_rent h d _ _
  · have f : Price 0 (flag t i z) := by rw [flag]; split <;> zprice []
    simpa only [add_zero] using (blank_rent z (t := t) (i := i)).smul f

theorem support {z} (n : glyph D t i z ≠ 0) :
    p.S.Foot p.t.y t i (z 2) (z 3) (z 4) := by
  rw [glyph] at n
  split at n
  · subst i; exact letter_support h d n
  · rename_i m
    exact blank_support m (smul_ne_zero_iff.mp n).1

theorem key {z} (n : glyph D t mark z ≠ 0) :
    Price (-width p.t.y) (p.S.keyFreq p.t.y t (z 3)) := by
  rw [glyph, ite_eq_left rfl] at n
  exact narrow_key h d n

end

/-! ### Old-line profile recovery -/

/-- Air record on old line. -/
def point (p : SetUp) (r : p.C.Ray) (z : Verso) (s η : K) : Air :=
  ![z 0, z 1, z 2, η, p.t.oldX r (z 3) s, s]

/-- New-launch address at air record. -/
def address (t : p.S.Tx) (i : Leg) (w : Air) : Recto :=
  ![w 0, w 1, w 2, w 3, p.S.offset t i (stub w)]

/-- Product of glyphs at simultaneous meeting. -/
def impression (D : Need p) (t : p.S.Tx) (w : Air) : KC :=
  ∏ i, glyph D t i (address t i w)

variable (t) (z : Verso) (s : K)

private def wipe := ![0, 0, p.t.oldX (p.S.onRay t) (z 3) s, s]

private def pos (i) := p.S.offset t i (wipe t z s)

private theorem home : p.C.offset (p.S.onRay t) (wipe t z s) = z 3 := by
  change p.t.oldX _ (z 3) s - _ * s - _ = _
  rw [Theater.oldX, add_sub_cancel_right, add_sub_cancel_right]

private theorem pos_eq (i) :
    pos t z s i = z 3 + cross t i * (s - p.S.meeting (p.S.onRay t)) := by
  rw [pos, Stage.offset, cross, Stage.core]
  change p.t.oldX _ _ s - _ - _ * (s-_) = _
  rw [Theater.oldX]
  karith

private def line : Verso := ![z 0, z 1, z 2, pos t z s mark]

include h in
private theorem line_front : front t (line t z s) (pos t z s second) = z := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  change blend t (pos t z s mark) _ = z 3
  rw [blend, pos_eq, pos_eq, div_eq_iff (sep h t).ne_zero, gap]
  karith

private def mat : KC :=
  ∏ i, if i = mark then 1 else (↑(edge t i (z 2) (pos t z s i)) : KC)

private def arg (D : Need p) (η) :=
  write (ink D t (line t z s)) (p.S.keyFreq p.t.y t η)

private def wave (η) :=
  KC.wave (p.S.keyFreq p.t.y t η * pos t z s second)

private theorem marked (η) :
    glyph D t mark (address t mark (point p (p.S.onRay t) z s η)) = arg t z s D η := by
  rw [glyph, ite_eq_left rfl]
  rfl

include h d in
private theorem spread [ElemTheory] [FourierTheory] (η) :
    impression D t (point p (p.S.onRay t) z s η) =
      mat t z s * (arg t z s D η * wave t z s η) := by
  let a (i) := address t i (point p (p.S.onRay t) z s η)
  unfold impression mat
  by_cases b : arg t z s D η = 0
  · rw [b, zero_mul, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ mark) ((marked ..).trans b)
  have w : watch t η = 1 :=
    full (neg_add_cancel (slit p.t.y) ▸ (Price.mon _).mul_high
      (show High (slit p.t.y) (η - p.S.slot t) from letter_slit h d (z := a mark) b))
  have e (i) :
      glyph D t i (address t i (point p (p.S.onRay t) z s η)) =
      (if i = mark then 1 else (↑(edge t i (z 2) (pos t z s i)) : KC)) *
        ((if i = mark then arg t z s D η else 1) *
          if i = second then wave t z s η else 1) := by
    split
    · subst i
      rw [marked, ite_eq_right ms, mul_one, one_mul]
    · rename_i n
      rw [glyph, ite_eq_right n, KC.smul_def, blank, show watch t (a i 3) = 1 from w, mul_one, one_mul, flag]
      split
      · subst i; rfl
      · rfl
  simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

include h in
private theorem mat_one (a : p.t.Foot (p.S.onRay t) (z 2) (z 3))
    (b : nut (pinch p.t.y) (pos t z s second) ≠ 0) : mat t z s = 1 := by
  have near := h.ready.cutting.both (nut_small b).1 ((home t z s).symm ▸ a.2)
  apply Finset.prod_eq_one
  intro i _
  split
  · rfl
  rename_i m
  have e : cut (mon (-Stage.footprint p.t.y i) * pos t z s i) = 1 := by
    rw [Stage.footprint]
    split
    · rename_i n
      rw [n.resolve_left m]
      exact (nut_small b).2
    · exact full (((Price.mon _).mul (h.ready.cutting.new near i)).high (by xpay p.t.y.pos []))
  rw [edge, sel_one a, e, mul_one]
  simp

/-- Rate-weighted impression integrated over the slot variable. -/
def loaded (D : Need p) (t : p.S.Tx) (z : Verso) (s : K) : KC :=
  (rate p : KC) * (∫ᶻ η, impression D t (point p (p.S.onRay t) z s η) ∂volumeZ)

section
variable [ElemTheory] [IntegrationTheory] [FourierTheory]
include h d

private theorem wet :
    loaded D t z s = (|cross t second| * nut (pinch p.t.y) (pos t z s second)) • D t z := by
  have r :
      (rate p : KC) * (∫ᶻ η, arg t z s D η * wave t z s η ∂volumeZ)
          = ink D t (line t z s) (pos t z s second) :=
    read (band h d _ _) (mon_pos _) (p.S.slot t) _
  rw [loaded, funext (spread h t d z s), integralZ_const_mul_c, mul_left_comm, r,
     ink, line_front h]
  by_cases a : D t z = 0
  · simp [a]
  by_cases b : nut (pinch p.t.y) (pos t z s second) = 0
  · simp [b]
  rw [mat_one h t z s (d.support a) b, one_mul]

variable {t z}

theorem wet_lifts : Lifts (loaded D t z) := by
  rw [funext (fun s => wet h t d z s)]
  simp_rw [pos_eq]
  zmove [nut_lifts]
  zside

theorem paid : integralZ volumeZ (loaded D t z) = D t z := by
  let b := z 3 - cross t second * p.S.meeting (p.S.onRay t)
  have e (s) : pos t z s second = cross t second*s + b := by
    rw [pos_eq, mul_sub]
    unfold b; abel
  have a := affine (integrableZ_volumeZ.mpr
    ⟨nut_lifts (pinch p.t.y), _, fun _ n => (nut_small n).1⟩) (xact h t second).ne_zero b
  rw [smul_eq_mul, nut_area] at a
  rw [funext (fun s => wet h t d z s)]
  simp_rw [e]
  rw [integralZ_smul_const, integralZ_const_mul, a, one_smul]

end

/-- Lifts when integrating in η. -/
theorem impression_lifts [FourierTheory] (h : p.OK) (d : Demand p D) :
    Lifts (fun η => impression D t (point p (p.S.onRay t) z s η)) := by
  let f (i : Leg) (η) := glyph D t i (address t i (point p (p.S.onRay t) z s η))
  have j (i) : Lifts (f i) := by
    have a : Lifts (fun η => address t i (point p (p.S.onRay t) z s η)) := by
      change Lifts (fun η => ![z 0, z 1, z 2, η, pos t z s i])
      zmove
    exact ((LiftsOn.const t).pair a).post (lifts h d i)
  suffices ∀ U : Finset Leg, Lifts (fun η => ∏ i ∈ U, f i η) from this _
  intro U
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i U e ih =>
    simp only [Finset.prod_insert e]
    exact (j i).mul ih

variable {t z s}

include h d in
/-- Impression support at slots and at an actual old site. -/
theorem event [ElemTheory] [FourierTheory] {η}
    (n : impression D t (point p (p.S.onRay t) z s η) ≠ 0) :
    Price (slit p.t.y) (η - p.S.slot t) ∧
    ∀ c, p.S.atTx c = none → p.S.ray c = p.S.onRay t →
      p.OnAir c (point p (p.S.onRay t) z s η) := by
  have f (i) : p.S.Foot p.t.y t i (z 2) η (pos t z s i) :=
    support h d (Finset.prod_ne_zero_iff.mp n i (Finset.mem_univ i))
  have a := f mark
  refine ⟨a.slot₂, fun c e g => ?_⟩
  have m := a.offset
  have b := (f second).offset
  rw [Stage.footprint, ite_eq_left (Or.inl rfl)] at m
  rw [Stage.footprint, ite_eq_left (Or.inr rfl)] at b
  have near := h.ready.cutting.pair m b ms
  have foot : p.t.Foot (p.S.onRay t) (z 2) (z 3) :=
    ⟨by simpa [Stage.radius] using a.slot,
      by rw [← home t z s]; exact h.ready.cutting.old near⟩
  have ex : ExactPrice 0 (p.S.ε^3) := by
    have k : ExactPrice 0 p.S.ε := h.ready.stage.chart.exact
    zprice [k]
  have q : |s - p.S.meeting (p.S.onRay t)| ≤ p.S.ε^3 :=
    (((near.1.high (by xpay p.t.y.pos [])).abs_lt ex.2).le.trans
      (abs_of_pos (pow_pos h.ready.stage.chart.pos _)).le)
  obtain ⟨patch, works, old⟩ := h.ready.ruling.hinge foot q
  refine ⟨patch, ?_, fun _ => ?_, fun _ v => ?_⟩
  · rw [pane, g]; exact works
  · rw [g]; exact old
  · rw [e] at v; contradiction

end Press

/-! ## Repair ladder: paying all old receipts from full-page responses

Algebraic control step. A plan indexes the marked-leg demands we
will use up the ladder. Receipts return two components per old clause
as profiles on old-ray lines. The full-page response approximates
the negative of a pointwise invertible transfer (`credit`). The
inverse leads to admissible demands: in particular, at step k we
invert on targets, while prior receipts already vanish beyond the
step k length allowance. And `Ticket`'s grade rules show that any
other receipt newly counted — other than this page — already earns
the next price.

Thus this is a finite correction argument by price and support,
requiring neither a norm nor any implicit limit or iteration inside
the wave estimates. `tune` clears all receipts in total.
-/

namespace Mend

open Press Reed Finset

variable [Zoom] [Request] [Design] [Forecast]

variable (p : SetUp)

abbrev Plan := p.Step → Need p

/-- Length admissibility at a ladder step. -/
def Short (k : p.Step) (D : Need p) : Prop :=
  ∀ t z, D t z ≠ 0 → p.C.len (p.S.pay t) ≤ p.length k

def Good (a : Plan p) : Prop :=
  ∀ k, Demand p (a k) ∧ Short p k (a k)

abbrev Duo := Fin 2 → KC

abbrev Receipt := p.S.Clause → Verso → Duo

structure Proper (r : Receipt p) : Prop where
  lifts : Lifts (Function.uncurry r)
  deck {u v} : p.refrain u v → ∀ c z, r c (z+![u, v, 0, 0]) = r c z
  hol (c z) : Hol (r c) (box (vwide p) z)
  support {c z} : r c z ≠ 0 → p.S.atTx c = none ∧ p.t.Foot (p.S.ray c) (z 2) (z 3)

/-- c paid by pair b. -/
def To (b : p.S.Pair) (c : p.S.Clause) : Prop :=
  p.S.atTx c = none ∧ p.S.part c = p.S.target b

variable {p}

/-- Leading credit (column by column). -/
def credit (D : Need p) (b : p.S.Pair) (z : Verso) (i : Fin 2) : KC :=
  KC.I / 4 * ∑ j : Fin 2,
    D (b, j) z * ↑(p.S.action (b, j)) * ↑(p.S.column (b, j) i)

open scoped ComplexConjugate

/-- Algebraic information required about price responses. -/
structure Office (R : Plan p → p.Deg → Receipt p) : Prop where
  proper {a d} : Good p a → d.size ≤ p.s.cap → Proper p (R a d)
  pair {a d} : Good p a → d.size ≤ p.s.cap →
    ∀ c z i, conj (R a d c z i) = R a (p.s.flip d) (p.S.flip c) z i
  badge {a d} : Good p a → d.size ≤ p.s.cap →
    ∀ c, R a d c ≠ 0 → Stage.Letter.ink c ∈ p.badge d
  rent {a d} : Good p a → d.size ≤ p.s.cap → Price (p.cost d) (R a d)
  causal {a a' k d} : Good p a → Good p a' → (∀ l : p.Step, l.val < k → a l = a' l) →
    d.size ≤ p.s.cap → p.Before k d → R a d = R a' d
  rebate {a b c} : Good p a → To p b c → ∀ (k : p.Step) z i,
    Price p.raise (coin (-p.goal k) * R a (p.page k univ) c z i + credit (a k) b z i)

variable (h : p.OK)

abbrev perch (b : p.S.Pair) (j : Fin 2) (h : p.OK) : Reed p :=
  ⟨h, (b, j)⟩

def letter (b : p.S.Pair) : p.S.Clause := (perch b 0 h).cl univ

theorem address (b) : To p b (letter h b) := (perch b 0 h).paid

variable {b : p.S.Pair} {c : p.S.Clause}

theorem To.ray (u : To p b c) (j : Fin 2) : p.S.ray c = p.S.onRay (b, j) := by
  rw [Stage.ray, u.2]; rfl

theorem To.eq (u : To p b c) : c = letter h b := by
  have v := address h b
  exact h.book.roster.unique ((u.ray 0).trans (v.ray 0).symm) (by
    rw [(h.book.roster.old u.1).1, (h.book.roster.old v.1).1, u.2, v.2])

theorem target (j) : (perch b j h).cl univ = letter h b :=
  To.eq h (b := b) (perch b j h).paid

private theorem letter_lifts [Nonempty p.S.Pair] : Lifts (letter h) := by
  let : Nonempty p.S.Clause := ⟨letter h (Classical.ofNonempty)⟩
  have a := h.ready.stage.public_
  have f : LiftsOn (Function.uncurry (To p)) (Set.univ ×ˢ Set.univ) :=
    ((LiftsOn.id.snd.post a.atTx).eq (.const none)).and
      ((LiftsOn.id.snd.post a.part).eq (LiftsOn.id.fst.post a.target))
  obtain ⟨g, k, l⟩ := f.skolem_tab
  have e : g = letter h := funext fun b => To.eq h (l b trivial ⟨_, address h b⟩)
  exact e ▸ k

/-! ### Inverting the credit map -/

private def mix (b : p.S.Pair) : Matrix (Fin 2) (Fin 2) KC :=
  (algebraMap K KC).mapMatrix (p.S.mix b)

private def fee (t : p.S.Tx) : KC := KC.I / 4 * ↑(p.S.action t)

include h in
private theorem det (b) : ExactPrice 0 (mix b (p := p)).det := by
  rw [mix, ← RingHom.map_det]
  exact (h.ready.stage.rank.det _).ofK

include h in
private theorem affordable (t : p.S.Tx) : ExactPrice 0 (fee t) := by
  have a : ExactPrice 0 (p.S.action t) := h.ready.stage.rank.action _
  rw [fee]; zprice [a]

include h in
private theorem invert_rent (b : p.S.Pair) : Price 0 (mix b)⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  have k : Price 0 (mix b).det⁻¹ := by zprice [det h b]
  have e (i j) : Price 0 (mix b i j) := (h.ready.stage.rank.column _ _).ofK
  refine add_zero (0:ℝ) ▸ k.smul ?_
  intro i j
  fin_cases i <;> fin_cases j
  · exact e 1 1
  · exact (e 0 1).neg
  · exact (e 1 0).neg
  · exact e 0 0

include h in
private theorem invert_lifts : Lifts (fun b : p.S.Pair => (mix b)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  have e (i j) : Lifts (fun b : p.S.Pair => mix b i j) :=
    (h.ready.sound.mix.entry i j).ofK
  refine LiftsOn.matrix fun i j => LiftsOn.mul (LiftsOn.inv ?_ (fun b _ => (det h b).ne_zero)) ?_
  · simp only [Matrix.det_fin_two]
    exact ((e _ _).mul (e _ _)).sub ((e _ _).mul (e _ _))
  · fin_cases i <;> fin_cases j
    · exact e 1 1
    · exact (e 0 1).neg
    · exact (e 1 0).neg
    · exact e 0 0

variable {r : Receipt p} {t : p.S.Tx} {z : Verso}

private def order (r : Receipt p) : Need p := fun (b, i) z =>
  (fee (b, i))⁻¹ * ((mix b)⁻¹ *ᵥ r (letter h b) z) i

private theorem order_lifts (g : Proper p r) : Lifts (Function.uncurry (order h r)) := by
  cases isEmpty_or_nonempty p.S.Pair
  · have e : Function.uncurry (order h r) = fun _ => 0 := funext fun x => isEmptyElim x.1.1
    rw [e]; exact .const _
  · have f : Lifts (fee (p := p)) := (LiftsOn.const _).mul h.ready.stage.rank.lift.ofK
    have x := (LiftsOn.id (U := Set.univ (α := p.S.Tx × Verso)))
    have i := x.fst.fst
    exact ((x.fst.post f).inv (fun _ _ => (affordable h _).ne_zero)).mul
      (((i.post (invert_lifts h)).mulVec
        (((i.post (letter_lifts h)).pair x.snd).post g.lifts)).index x.fst.snd)

private theorem hits (n : order h r t z ≠ 0) : r (letter h t.1) z ≠ 0 := by
  intro e
  apply n
  simp [order, e]

private theorem demand (g : Proper p r) (hr : ∀ b z, Price 0 (r (letter h b) z)) :
    Demand p (order h r) where
  lifts := order_lifts h g
  rent t z := by
    have m := (invert_rent h t.1).mulVec (hr t.1 z)
    simpa [order] using ((affordable h t).2.inv).mul (m.apply t.2)
  support {t z} n := by
    have v := (g.support (hits h n)).2
    rw [(address h t.1).ray t.2] at v
    exact v
  deck d t z := by simp only [order, g.deck d]
  hol t z := (Hol.const _).mul
    (Hol.sum (s := univ) fun j _ =>
      (Hol.const ((mix t.1)⁻¹ t.2 j)).mul ((g.hol (letter h t.1) z).apply j))

private theorem repayment (b i) :
    credit (order h r) b z i = r (letter h b) z i := by
  let v := (mix b)⁻¹ *ᵥ r (letter h b) z
  have e (j) : KC.I / 4 * (order h r (b, j) z * ↑(p.S.action (b, j))) = v j := by
    rw [mul_comm (order ..), ← mul_assoc]
    exact mul_inv_cancel_left₀ (affordable h (b, j)).ne_zero (v j)
  calc
    _ = ((mix b) *ᵥ v) i := by
      rw [credit, mul_sum, Matrix.mulVec, dotProduct]
      exact sum_congr rfl fun j _ => by rw [← mul_assoc, e, mul_comm]; rfl
    _ = _ := by rw [show v = _ from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det h b).ne_zero), Matrix.one_mulVec]

/-! ### The ladder -/

open scoped Classical

variable (p) in
private def floor (k : ℕ) : Finset p.Deg :=
  (MI.cap p.s.cap).filter (p.Before k)

variable {x : p.Deg}

private theorem mem {k} : x ∈ floor p k ↔ x.size ≤ p.s.cap ∧ p.Before k x := by
  simp [floor, MI.mem_cap]

private theorem grows (k) : floor p k ⊆ floor p (k+1) := fun _ u =>
  mem.mpr ⟨(mem.mp u).1, fun _ i => (mem.mp u).2 _ (Nat.le_of_succ_le i)⟩

private theorem new {k : p.Step} (u : x ∈ floor p (k+1) \ floor p k) :
    0 < x (p.top k) := by
  obtain ⟨a, n⟩ := mem_sdiff.mp u
  obtain ⟨s, b⟩ := mem.mp a
  refine Nat.pos_of_ne_zero fun w => n (mem.mpr ⟨s, fun i l => ?_⟩)
  rcases l.eq_or_lt with e|e
  · rw [← Fin.ext e]; exact w
  · exact b i e

include h in
private theorem main (k : p.Step) :
    p.page k univ ∈ floor p (k+1) \ floor p k := by
  rw [mem_sdiff, mem]
  refine ⟨⟨h.cap_page k _, p.before_page _ _ _ (Nat.lt_succ_self _)⟩, fun m => ?_⟩
  simpa using (mem.mp m).2 _ le_rfl

variable {R : Plan p → p.Deg → Receipt p}

private def purse (R : Plan p → p.Deg → Receipt p) (a : Plan p) (k : ℕ) :
    Receipt p := fun c z => coin (-p.goal k) • ∑ x ∈ floor p k, R a x c z

variable (O : Office R) {a : Plan p}

private theorem one {k} (n : purse R a k c z ≠ 0) :
    ∃ x ∈ floor p k, R a x c z ≠ 0 := by
  by_contra! g
  exact n (by rw [purse, sum_eq_zero g, smul_zero])

include O in
private theorem purse_proper (u : Good p a) (k) : Proper p (purse R a k) := by
  have g : ∀ x ∈ floor p k, Proper p (R a x) := fun x m => O.proper u (mem.mp m).1
  constructor
  · exact (LiftsOn.const _).smul (LiftsOn.sum fun x m => (g x m).lifts)
  · intro _ _ d c z
    exact congrArg (coin (-p.goal k) • ·) (sum_congr rfl fun x m => (g x m).deck d c z)
  · intro c z
    have w := Hol.sum fun x m => (g x m).hol c z
    exact hol_pi_iff.mpr fun i => (Hol.const (coin (-p.goal k))).mul (w.apply i)
  · intro c z n
    obtain ⟨x, m, j⟩ := one n
    exact (g x m).support j

include h O in
private theorem short (u : Good p a) (k : p.Step) : Short p k (order h (purse R a k)) := by
  rintro ⟨b, j⟩ z n
  obtain ⟨x, m, e⟩ := one (hits h n)
  obtain ⟨l, before⟩ := mem.mp m
  have s := h.span_bound before l
  have f := (O.badge u l _ (fun v => e (congrFun v z))).1
  change p.C.len (p.S.part (letter h b)) ≤ _ at f
  rw [(address h b).2] at f
  exact f.trans (by exact_mod_cast s)

/-- Clearance measured on paid pairs only. -/
private def Clear (R : Plan p → p.Deg → Receipt p) (h : p.OK) (k : ℕ) (a : Plan p) : Prop :=
  ∀ b z, Price (p.goal k) (∑ x ∈ floor p k, R a x (letter h b) z)

include h O in
private theorem request {k : p.Step} (u : Good p a) (c : Clear R h k a) :
    Demand p (order h (purse R a k)) ∧ Short p k (order h (purse R a k)) :=
  ⟨demand h (purse_proper O u _) (fun b z => pay (c b z)), short h O u k⟩

include h O in
private theorem charged (u : Good p a) (l : x.size ≤ p.s.cap) (b z) {q : ℝ}
    (fee : ¬p.Thin x → q ≤ p.cost x) : Price q (R a x (letter h b) z) := by
  by_cases n : R a x (letter h b) = 0
  · rw [n]; exact Price.zero
  have e := O.badge u l _ n
  exact ((O.rent u l).apply _ |>.apply z).mono (fee fun g => by
    have j := h.badge_label (a := .ink _) (address h b).1 e g
    contradiction)

include h O in
private theorem begin (u : Good p a) : Clear R h 0 a :=
  fun b z => Price.sum fun _ m => charged h O u (mem.mp m).1 b z (p.cost_start (mem.mp m).2)

include h O in
private theorem offset {k : p.Step} (u : Good p a) (r : a k = order h (purse R a k)) (b z) :
    Price (p.goal (k+1)) (R a (p.page k univ) (letter h b) z +
      ∑ x ∈ floor p k, R a x (letter h b) z) := by
  rw [p.goal_succ]
  apply earn_more
  rw [smul_add]
  intro i
  have f := O.rebate u (address h b) k z i
  rw [r, repayment] at f
  exact f

include h O in
private theorem advance {k : p.Step} (u : Good p a) (r : a k = order h (purse R a k)) :
    Clear R h (k+1) a := by
  intro b z
  rw [← sum_sdiff (grows k), ← sum_erase_add _ _ (main h k), add_assoc]
  refine (Price.sum ?_).add (offset h O u r b z)
  intro x m
  obtain ⟨n, f⟩ := mem_erase.mp m
  exact charged h O u (mem.mp (mem_sdiff.mp f).1).1 b z (fun g => p.cost_return (new f) g n)

theorem good_zero : Good p 0 := fun _ => by
  refine ⟨⟨LiftsOn.const _, fun _ _ => Price.zero, fun n => (n rfl).elim,
    fun _ _ _ => rfl, fun _ _ => .const _⟩, fun _ _ n => (n rfl).elim⟩

include h O in
private theorem rise (k : p.Step) (u : Good p a) (e : Clear R h k a) :
    ∃ a', Good p a' ∧ Clear R h (k+1) a' := by
  let d := order h (purse R a k)
  let a' (l) := if l = k then d else a l
  have v : Good p a' := by
    intro l
    unfold a'
    split
    · subst l; exact request h O u e
    · exact u l
  refine ⟨a', v, advance h O v ?_⟩
  have f (l : p.Step) (n : l < k) : a' l = a l := ite_eq_right n.ne
  have j : purse R a' k = purse R a k := by
    funext c z
    unfold purse
    congr 1
    exact sum_congr rfl fun x m => by rw [O.causal v u f (mem.mp m).1 (mem.mp m).2]
  rw [j]; exact ite_eq_left rfl

include h O in
private theorem climb {k : ℕ} (l : k ≤ p.steps) : ∃ a, Good p a ∧ Clear R h k a := by
  induction k with
  | zero => exact ⟨0, good_zero, begin h O good_zero⟩
  | succ k ih =>
    obtain ⟨a, u, e⟩ := ih (Nat.le_of_succ_le l)
    exact rise h O ⟨k, l⟩ u e

private theorem last : floor p p.steps = MI.cap p.s.cap :=
  Finset.ext fun _ => by rw [mem, MI.mem_cap, and_iff_left (SetUp.OK.before_all p _)]

include h O in
private theorem pos_total (u : Good p a) (g : Clear R h p.steps a) (pos : 0 < p.S.ax c) :
    Price (p.goal p.steps) (∑ x ∈ MI.cap p.s.cap, R a x c z) := by
  by_cases n : ∃ x ∈ MI.cap p.s.cap, R a x c z ≠ 0
  swap
  · push Not at n
    rw [sum_eq_zero n]; exact Price.zero
  obtain ⟨x, m, f⟩ := n
  have l := MI.mem_cap.mp m
  have v := ((O.proper u l).support f).1
  have len := (O.badge u l c (fun e => f (congrFun e z))).1
  rw [(h.book.roster.old v).1] at pos
  have k := (h.span_bound (SetUp.OK.before_all p x) l).trans (SetUp.OK.shoot_bound le_rfl)
  obtain ⟨b, e⟩ := h.ready.stage.bank.ample (p.S.part c) (len.trans (by exact_mod_cast k)) pos
  rw [To.eq h (b := b) ⟨v, e.symm⟩, ← last]
  exact g b z

include h O in
private theorem total_flip (u : Good p a) (c z i) :
    conj (∑ x ∈ MI.cap p.s.cap, R a x c z i) =
      ∑ x ∈ MI.cap p.s.cap, R a x (p.S.flip c) z i := by
  have v (x : p.Deg) : x ∈ MI.cap p.s.cap → p.s.flip x ∈ MI.cap p.s.cap := by
    simp [MI.mem_cap, h.mint.size_flip]
  have f := h.mint.flip_twice (σ := p.Stub)
  rw [map_sum]
  exact sum_bij' (fun x _ => p.s.flip x) (fun x _ => p.s.flip x)
    v v (fun x _ => f x) (fun x _ => f x) (fun _ m => O.pair u (MI.mem_cap.mp m) c z i)

include h O in
/-- Tune the plan to clear all receipts in total. -/
theorem tune :
    ∃ a, Good p a ∧ Price (p.goal p.steps) (∑ x ∈ MI.cap p.s.cap, R a x) := by
  obtain ⟨a, u, g⟩ := climb h O le_rfl
  have f (c z i) (e : 0 < p.S.ax c) :
      Price (p.goal p.steps) (∑ x ∈ MI.cap p.s.cap, R a x c z i) := by
    rw [← Finset.sum_apply]
    exact (pos_total h O u g e).apply i
  refine ⟨a, u, fun c z i => ?_⟩
  simp only [Finset.sum_apply]
  rcases lt_or_gt_of_ne (h.book.roster.ne c) with w | w
  · rw [← h.book.flip_flip c, ← total_flip h O u]
    exact (f _ _ _ (by rwa [h.book.roster.flip_ax, neg_pos])).conj
  · exact f _ _ _ w

/-! ### Running a plan

Specify launches explicitly per tagged degree. Only leaf degrees
are used. -/

variable {k : p.Step} {i : Leg}

/-- Launch all plans. The unmarked leg launch does not depend on k. -/
def fire (a : Plan p) (x : p.Deg) (t : p.S.Tx) (i : Leg) (z : Recto) : Duo :=
  if g : ∃ k, x = p.page k {i} then
    coin (p.award g.choose.val i) • lane (glyph (a g.choose) t i z)
  else 0

theorem firing (e : x = p.page k {i}) (t z) :
    fire a x t i z = coin (p.award k.val i) • lane (glyph (a k) t i z) := by
  have g : ∃ l, x = p.page l {i} := ⟨_, e⟩
  rw [fire, dite_eq_left g]
  by_cases m : i = mark
  · subst i
    have f := congrFun (e.symm.trans g.choose_spec) (p.top k)
    have r : g.choose = k := by simpa [eq_comm] using f
    rw [r]
  · rw [other _ (a k) m, SetUp.award, SetUp.award, ite_eq_right m, ite_eq_right m]

private theorem silent (g : ¬∃ k, x = p.page k {i}) (t z) : fire a x t i z = 0 :=
  dite_eq_right g

theorem fire_causal {a' : Plan p} {n : ℕ} (f : ∀ l : p.Step, l.val < n → a l = a' l)
    (u : p.Before n x) : fire a x = fire a' x := by
  funext t i z
  by_cases g : ∃ k, x = p.page k {i}
  swap
  · rw [silent g, silent g]
  obtain ⟨k, e⟩ := g
  rw [firing e, firing e]
  by_cases m : i = mark
  · have w : k.val < n := lt_of_not_ge fun l => by simpa [e, m] using u k l
    rw [f k w]
  · rw [other _ (a' k) m]

include h in
private theorem fixed : p.s.flip (p.page k {i}) = p.page k {i} := by
  rw [p.page_singleton, h.mint.flip_basis, SetUp.leaf]
  split <;> rfl

include h in
theorem fire_flip : fire a (p.s.flip x) = fire a x := by
  funext t i z
  by_cases g : ∃ k, x = p.page k {i}
  · obtain ⟨k, rfl⟩ := g; rw [fixed h]
  rw [silent g]
  apply silent
  rintro ⟨k, e⟩
  apply g
  exact ⟨k, by rw [← h.mint.flip_twice x, e, fixed h]⟩

theorem unused {P} (g : ¬(p.slate P).Bills x) : fire a x = 0 := by
  funext t i z
  refine silent ?_ t z
  rintro ⟨k, rfl⟩
  exact g (p.page_billed (singleton_nonempty _))

omit [Request] [Design] [Forecast] in
private theorem lane_zero : lane 0 = 0 := by funext i; fin_cases i <;> simp [lane]

private theorem fire_active {y} (n : fire a x t i y ≠ 0) :
    ∃ k, x = p.page k {i} ∧ glyph (a k) t i y ≠ 0 := by
  have g : ∃ k, x = p.page k {i} := by_contra fun f => n (silent f t y)
  obtain ⟨k, e⟩ := g
  exact ⟨k, e, fun v => n (by rw [firing e, v, lane_zero, smul_zero])⟩

variable (u : Good p a)
include u

include h in
theorem fire_badge {n : ℤ} (j : fire a x t i ≠ 0)
    (g : p.S.Pure c t i n) (b : n.natAbs = 1) : Stage.Letter.ink c ∈ p.badge x := by
  obtain ⟨y, ny⟩ : ∃ y, fire a x t i y ≠ 0 := by
    by_contra! v; exact j (funext v)
  obtain ⟨k, rfl, f⟩ := fire_active ny
  have w : i = mark → p.C.len (p.S.pay t) ≤ p.length k := by
    rintro rfl
    obtain ⟨z, e⟩ := Press.hits f
    exact (u k).2 t z e
  rw [p.page_singleton]
  rcases show n = 1 ∨ n = -1 by omega with rfl|rfl
  · exact h.badge_launch g w
  · have l : p.S.Pure (p.S.flip c) t i 1 := by
      simp [Stage.Pure, Stage.Along, h.book.roster.flip_atTx, h.book.roster.flip_key,
        h.book.roster.flip_ax, g.1.1, g.1.2, g.2]
    simpa [h.book.flip_flip] using h.badge_neg (h.badge_launch l w)

theorem fire_deck {q v} (d : p.refrain q v) (t i y) :
    fire a x t i (y+![q, v, 0, 0, 0]) = fire a x t i y := by
  rw [fire, fire]
  split
  · rw [Press.deck (u _).1 d]
  · rfl

include h

theorem fire_lifts [FourierTheory] (i) :
    Lifts (fun z : p.S.Tx × Recto => fire a x z.1 i z.2) := by
  by_cases g : ∃ k, x = p.page k {i}
  · obtain ⟨k, e⟩ := g
    simp only [firing e]
    refine (LiftsOn.const _).smul (LiftsOn.pi fun j => ?_)
    fin_cases j
    · exact Press.lifts h (u k).1 i
    · exact .const _
  simp only [silent g]
  exact .const _

variable [ElemTheory]

theorem fire_hol [IntegrationTheory] (t i y) :
    Hol (fun y' => (flag t i y')⁻¹ • fire a x t i y') (box (rwide p) y) := by
  by_cases g : ∃ k, x = p.page k {i}
  · obtain ⟨k, e⟩ := g
    apply hol_pi_iff.mpr
    intro j
    simp only [firing e, mul_left_comm (flag _ _ _)⁻¹ (coin _), Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · exact (Hol.const _).mul (Press.hol h (u k).1 ..)
    · simp [lane]; exact .const _
  simp only [silent g, smul_zero]
  exact .const _

variable [FourierTheory]

theorem fire_support {y} (n : fire a x t i y ≠ 0) :
    p.S.Foot p.t.y t i (y 2) (y 3) (y 4) := by
  obtain ⟨k, -, e⟩ := fire_active n
  exact Press.support h (u k).1 e

theorem fire_key {y} (n : fire a x t mark y ≠ 0) :
    Price (-width p.t.y) (p.S.keyFreq p.t.y t (y 3)) := by
  obtain ⟨k, -, e⟩ := fire_active n
  exact Press.key h (u k).1 e

theorem fire_award (e : x = p.page k {i}) : Price (p.award k i) (fire a x t i) := by
  intro y
  rw [firing e]
  have m : Price 0 (lane (glyph (a k) t i y)) := by
    intro j
    fin_cases j
    · exact Press.rent h (u k).1 t i y
    · exact Price.zero
  simpa only [add_zero] using (rent_coin (p.award k i)).smul m

theorem fire_price : Price (p.cost x + p.cut) (fire a x) := by
  intro t i
  by_cases g : ∃ k, x = p.page k {i}
  · obtain ⟨k, e⟩ := g
    have f : p.cost x + p.cut = p.award k i := by simp [e]
    rw [f]; exact fire_award h u e
  · intro y; rw [silent g]; exact Price.zero

end Mend

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live
