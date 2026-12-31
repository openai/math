module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Localized iteration estimates

The sharp estimates are obtained by running the same graph iteration
under more precise bounds. A `Scope` packages region, startup weight,
and structural condition; the cost estimates use these and pass to
limits directly (even with vanishing weights). Thus, rather than
invert operators in the disparate bound spaces, we exploit convergence
already proved using crude bounds.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

variable [Scale]

variable {τ : Tile 𝓡}

/-- Setting for estimates. -/
structure Scope (τ : Tile 𝓡) where
  R : Set (𝓡 × 𝓡)
  w : 𝓡 × 𝓡 → Wt
  admits : Sheet τ → Prop
  closure : TaylorInvariant (fun f : Unit → _ => admits (f ())) univ

namespace Scope

/-- Structural condition along with local size estimate. -/
structure Bnd (q : Scope τ) (f : Sheet τ) (b : ℝ) : Prop where
  ok : q.admits f
  nonneg : 0 ≤ b
  bound : WOver f q.w q.R (.const b)

variable {q : Scope τ} {f g y : Sheet τ} {a b : ℝ}

theorem sub_ok (hf : q.admits f) (hg : q.admits g) : q.admits (f - g) :=
  q.closure.sub (f := fun _ => f) (g := fun _ => g) hf hg

theorem displacement_ok (hy : q.admits y) : q.admits (y - half) :=
  sub_ok hy q.closure.half

namespace Bnd

theorem mono (hf : q.Bnd f a) (le : a ≤ b) : q.Bnd f b :=
  ⟨hf.ok, hf.nonneg.trans le, hf.bound.mono ⟨le, le, le⟩⟩

theorem zero (h : 0 ≤ b) : q.Bnd 0 b :=
  ⟨q.closure.zero, h, WOver.zero.mono ⟨h, h, h⟩⟩

theorem one : q.Bnd 1 1 :=
  ⟨q.closure.one, zero_le_one, WOver.one.mono ⟨le_rfl, zero_le_one, zero_le_one⟩⟩

theorem neg (hf : q.Bnd f a) : q.Bnd (-f) a :=
  ⟨q.closure.neg (f := fun _ => f) hf.ok, hf.nonneg, hf.bound.neg⟩

theorem add (hf : q.Bnd f a) (hg : q.Bnd g a) : q.Bnd (f + g) a :=
  ⟨q.closure.add (f := fun _ => f) (g := fun _ => g) hf.ok hg.ok, hf.nonneg,
    hf.bound.add_same hg.bound⟩

theorem sub (hf : q.Bnd f a) (hg : q.Bnd g a) : q.Bnd (f - g) a :=
  ⟨sub_ok hf.ok hg.ok, hf.nonneg, hf.bound.sub_same hg.bound⟩

theorem smul (hf : q.Bnd f a) {c : 𝓒} (hr : star c = c) (hb : ‖c‖ ≤ b) :
    q.Bnd (c • f) (b * a) :=
  ⟨q.closure.smul (f := fun _ => f) c hr hf.ok,
    mul_nonneg ((norm_nonneg _).trans hb) hf.nonneg, hf.bound.smul_bound hb⟩

theorem factor (hf : q.Bnd f a) (n : ℕ) : q.Bnd ((n + 1 : 𝓒)⁻¹ • f) a := by
  simpa only [one_mul] using hf.smul (by simp) (norm_factor n).le

theorem half : q.Bnd half 1 := by
  rw [ExteriorPotential.half, show (2 : 𝓒) = (↑(1 : ℕ) : 𝓒) +
    1 from by rw [Nat.cast_one, one_add_one_eq_two]]
  exact one.factor 1

theorem two_mul (hf : q.Bnd f a) : q.Bnd (2 * f) a := by
  rw [_root_.two_mul]
  exact hf.add hf

theorem da (hf : q.Bnd f a) : q.Bnd (da f) a :=
  ⟨q.closure.da (f := fun _ => f) hf.ok, hf.nonneg, hf.bound.da⟩

theorem mul (hf : q.Bnd f a) (hg : q.Bnd g b) : q.Bnd (f * g) (a * b) :=
  ⟨q.closure.mul (f := fun _ => f) (g := fun _ => g) hf.ok hg.ok,
    mul_nonneg hf.nonneg hg.nonneg, hf.bound.cmul hg.bound⟩

theorem pow (hf : q.Bnd f a) (n : ℕ) : q.Bnd (f ^ n) (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem limit {u : ℕ → Sheet τ} (hf : Tendsto u atTop (𝓝 f)) (hu : ∀ n, q.Bnd (u n) a) :
    q.Bnd f a :=
  ⟨q.closure.lim (fun n _ => u n) (g := fun _ => f) (fun n => (hu n).ok) (fun _ _ => hf),
    (hu 0).nonneg, WOver.limit hf (.of_forall fun n => (hu n).bound)⟩

theorem of_sum {u : ℕ → Sheet τ} (hf : HasSum u f) (hu : ∀ n, q.Bnd (u n) a) :
    q.Bnd f a := by
  refine limit hf.tendsto_sum_nat (fun n => ?_)
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact zero (hu 0).nonneg
  | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (hu n)

end Bnd

structure Height (q : Scope τ) (y : Sheet τ) (h : ℝ) : Prop where
  valid : Valid y
  small : h ≤ Real.exp (-0.30)
  size : q.Bnd (y - half) h

theorem Height.le_one (hy : q.Height y a) : a ≤ 1 := hy.small.trans (by tfast)

theorem Height.bound (hy : q.Height y a) : q.Bnd y 1 := by
  rw [← sub_add_cancel y half]
  exact (hy.size.mono hy.le_one).add .half

abbrev Speed (q : Scope τ) (v : Dir → Sheet τ) (A : ℝ) : Prop :=
  ∀ d, q.Bnd (v d) A

variable [Vacuum]

/-- Operator costs for the velocity iteration. -/
structure Control (q : Scope τ) (s : Side) (k m : ℝ) : Prop where
  k1 : 1 ≤ k
  kup : k ≤ ‖K‖
  m1 : 1 ≤ m
  mup : m ≤ ‖Λ‖
  axial {f A} : q.Bnd f A → q.Bnd (dz f) (k * A)
  gz {f A} : q.Bnd f A → q.Bnd (gz f) (k * A)
  flat {f A} : q.Bnd f A → q.Speed (flatVel s f) (m * A)

namespace Control
open Balcony

variable {s : Side} {k m h A : ℝ} {v : Dir → Sheet τ} (c : q.Control s k m)
include c

theorem k0 : 0 ≤ k := zero_le_one.trans c.k1
theorem m0 : 0 ≤ m := zero_le_one.trans c.m1

theorem lift (hf : q.Bnd f A) : q.Bnd f (k * A) :=
  hf.mono (le_mul_of_one_le_left hf.nonneg c.k1)

theorem ratio (hy : q.Height y h) : k * h ≤ 1 :=
  (mul_le_mul c.kup hy.small hy.size.nonneg (norm_nonneg _)).trans (by tfast)

theorem total (hy : q.Height y h) : k * h * m ≤ 1 :=
  (mul_le_mul (mul_le_mul c.kup hy.small hy.size.nonneg (norm_nonneg _))
    c.mup c.m0 (by positivity)).trans (by tfast)

theorem ratio_pow (hy : q.Height y h) (n : ℕ) : (k * h) ^ n ≤ 1 :=
  pow_le_one₀ (mul_nonneg c.k0 hy.size.nonneg) (c.ratio hy)

theorem coeff (hv : q.Speed v A) (n) : q.Speed (taylorFrom v n) (k ^ n * A) := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact hv
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    intro d
    cases d with
    | z => exact (c.axial (ih .w)).factor n
    | a => exact c.lift (((ih .w).da.factor n).sub (ih .a).two_mul)
    | w =>
      exact (((c.axial (ih .z)).neg.sub (c.lift (ih .a).da)).factor n).sub
        (c.lift (ih .w).two_mul)

theorem term (hy : q.Height y h) (hv : q.Speed v A) (d n l) :
    q.Bnd (term (balcony y) v d (n + l)) ((k * h) ^ l * A) := by
  refine ((hy.size.pow (n + l)).mul (c.coeff hv (n + l) d)).mono ?_
  rw [← mul_assoc, mul_comm (h ^ _), ← mul_pow, pow_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (pow_nonneg (mul_nonneg c.k0 hy.size.nonneg) l)
      (c.ratio_pow hy n)) (hv d).nonneg

theorem intTerm (hy : q.Height y h) (hv : q.Speed v A) (d n l) :
    q.Bnd (intTerm (balcony y) v d (n + l)) (h * ((k * h) ^ l * A)) := by
  rw [Balcony.intTerm, pow_succ', mul_assoc]
  exact (hy.size.mul (c.term hy hv d n l)).factor (n + l)

variable [FrameCap (τ.prod zTile)]

theorem val (hy : q.Height y h) (hv : q.Speed v A) : q.Speed (val (balcony y) v) A :=
  fun d => .of_sum (hy.valid.reach.hasSum_val v d) fun n => by
    simpa only [pow_zero, one_mul, add_zero] using c.term hy hv d n 0

theorem prim (hy : q.Height y h) (hv : q.Speed v A) : q.Speed (prim (balcony y) v) (h * A) :=
  fun d => .of_sum (hy.valid.reach.hasSum_prim v d) fun n => by
    simpa only [pow_zero, one_mul, add_zero] using c.intTerm hy hv d n 0

/-! ### Graph conversion -/

private theorem update_sub (hy : q.Height y h) (f) (hv : q.Speed (flatVel s g) A) :
    q.Bnd (update s y f g - f) (k * h * A) := by
  rw [update, add_assoc, add_sub_cancel_left, flatInt, mul_assoc]

  have hi := c.prim hy hv
  exact (c.gz (hi .z)).add (c.lift (hi .a).da)

omit [FrameCap (τ.prod zTile)] in
private theorem transfer (hy : q.Height y h) (hv : q.Speed (flatVel s f) A)
    (hg : q.Bnd (g - f) (k * h * A)) : q.Speed (flatVel s g) A := by
  rw [← sub_add_cancel g f, flatVel_add]
  intro d
  refine ((c.flat hg d).mono ?_).add (hv d)
  rw [← mul_assoc, mul_comm m]
  exact mul_le_of_le_one_left (hv d).nonneg (c.total hy)

variable [WallLaws]

theorem cvt_sub (hy : q.Height y h) (hv : q.Speed (flatVel s f) A) :
    q.Bnd (cvt s y f - f) (k * h * A) := by
  refine .limit ((tendsto_cvt s hy.valid f).sub_const f) fun n => ?_
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, sub_self]
    exact .zero (mul_nonneg (mul_nonneg c.k0 hy.size.nonneg) (hv .z).nonneg)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact c.update_sub hy f (c.transfer hy hv ih)

theorem converted (hy : q.Height y h) (hv : q.Speed (flatVel s f) A) :
    q.Speed (flatVel s (cvt s y f)) A :=
  c.transfer hy hv (c.cvt_sub hy hv)

theorem vel (hy : q.Height y h) (hv : q.Speed (flatVel s f) A) : q.Speed (vel s y f) A := by
  rw [vel_series]; exact c.val hy (c.converted hy hv)

theorem intVel (hy : q.Height y h) (hv : q.Speed (flatVel s f) A) :
    q.Speed (intVel s y f) (h * A) := by
  rw [intVel_series]; exact c.prim hy (c.converted hy hv)

theorem cvt (hy : q.Height y h) (hf : q.Bnd f A) : q.Bnd (cvt s y f) A := by
  rw [← sub_add_cancel (ExteriorPotential.cvt s y f) f]
  refine ((c.cvt_sub hy (c.flat hf)).mono ?_).add hf
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hf.nonneg (c.total hy)

end Control

theorem flat_sub (s) (f g : Sheet τ) :
    flatVel s (f - g) = flatVel s f - flatVel s g := by
  rw [eq_sub_iff_add_eq, ← flatVel_add, sub_add_cancel]

end Scope

/-!
## Changing graph: Lipschitz estimates

For low applications we only need the case with no frequency losses.
This simplifies bookkeeping of geometric decay: powers are simply
bounded uniformly (convergence from the cruder bounds).

A difference of converted inputs can itself be written as conversion
with an input computed from a change of integration domain, by the
same divergence correction.
-/

namespace Scope

open Balcony

variable [Vacuum] {q : Scope τ} {s : Side}
  {f g y y' : Sheet τ} {v v' : Dir → Sheet τ} {h h' A δ : ℝ}

omit [Vacuum] in
private theorem pow_sub (hy : q.Height y h) (hy' : q.Height y' h')
    (hd : q.Bnd (y - y') δ) (n : ℕ) :
    q.Bnd ((y - half) ^ n - (y' - half) ^ n) δ := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact .zero hd.nonneg
  | succ n ih =>
    rw [pow_succ, pow_succ, ← sub_add_sub_cancel _ ((y' - half) ^ n * (y - half)),
      ← sub_mul, ← mul_sub, sub_sub_sub_cancel_right]
    have hl := ih.mul (hy.size.mono hy.le_one)
    have hr := ((hy'.size.mono hy'.le_one).pow n).mul hd
    rw [mul_one] at hl
    rw [one_pow, one_mul] at hr
    exact hl.add hr

variable [FrameCap (τ.prod zTile)] (c : q.Control s 1 1)
include c

variable (hy : q.Height y h) (hy' : q.Height y' h') (hd : q.Bnd (y - y') δ)
include hy hy' hd

theorem Control.val_y
    (hv : q.Speed v A) (d) : q.Bnd
      (Balcony.val (balcony y) v d - Balcony.val (balcony y') v d) (δ * A) := by
  refine .of_sum ((hy.valid.reach.hasSum_val v d).sub (hy'.valid.reach.hasSum_val v d)) fun n => ?_
  rw [Balcony.term, Balcony.term, balcony_board, balcony_board, ← sub_mul]
  simpa only [one_pow, one_mul, balcony_lift] using (pow_sub hy hy' hd n).mul (c.coeff hv n d)

theorem Control.prim_y
    (hv : q.Speed v A) (d) : q.Bnd
      (Balcony.prim (balcony y) v d - Balcony.prim (balcony y') v d) (δ * A) := by
  refine .of_sum ((hy.valid.reach.hasSum_prim v d).sub (hy'.valid.reach.hasSum_prim v d)) fun n => ?_
  rw [Balcony.intTerm, Balcony.intTerm, balcony_board, balcony_board, ← smul_sub, ← sub_mul]
  apply Bnd.factor
  simpa only [one_pow, one_mul, balcony_lift] using (pow_sub hy hy' hd (n + 1)).mul (c.coeff hv n d)

omit c hy hy' hd [FrameCap (τ.prod zTile)] in
private def jump (s : Side) (y y' g : Sheet τ) :=
  gz (flatInt s y g .z - flatInt s y' g .z) + da (flatInt s y g .a - flatInt s y' g .a)

private theorem jump_bound
    (hv : q.Speed (flatVel s g) A) : q.Bnd (jump s y y' g) (δ * A) := by
  have hi := c.prim_y hy hy' hd hv
  have hz := c.gz (hi .z)
  rw [one_mul] at hz
  exact hz.add (hi .a).da

variable [WallLaws]

omit c hy hy' hd in
private theorem jump_cvt (s) (hy : Valid y) (hy' : Valid y') (f) :
    cvt s y f - cvt s y' f = cvt s y' (jump s y y' (cvt s y f)) := by
  rw [sub_eq_iff_eq_add, ← cvt_add s hy']
  symm
  apply cvt_unique s hy'
  refine Eq.trans ?_ (update_cvt s hy f)
  rw [jump, map_sub, map_sub, update, update]
  abel

theorem Control.cvt_y
    (hv : q.Speed (flatVel s f) A) :
    q.Bnd (ExteriorPotential.cvt s y f - ExteriorPotential.cvt s y' f) (δ * A) := by
  rw [jump_cvt s hy.valid hy'.valid]
  exact c.cvt hy' (jump_bound c hy hy' hd (c.converted hy hv))

private theorem flat_y
    (hv : q.Speed (flatVel s f) A) :
    q.Speed (flatVel s (cvt s y f) - flatVel s (cvt s y' f)) (δ * A) := by
  rw [← flat_sub]
  simpa only [one_mul] using c.flat (c.cvt_y hy hy' hd hv)

theorem Control.vel_y
    (hv : q.Speed (flatVel s f) A) (d) :
    q.Bnd (ExteriorPotential.vel s y f d - ExteriorPotential.vel s y' f d) (δ * A) := by
  rw [vel_series, vel_series,
    ← sub_add_cancel (flatVel s (ExteriorPotential.cvt s y f))
      (flatVel s (ExteriorPotential.cvt s y' f)),
    hy.valid.reach.val_add, add_sub_assoc]
  exact (c.val hy (flat_y c hy hy' hd hv) d).add
    (c.val_y hy hy' hd (c.converted hy' hv) d)

theorem Control.intVel_y
    (hv : q.Speed (flatVel s f) A) (d) :
    q.Bnd (ExteriorPotential.intVel s y f d - ExteriorPotential.intVel s y' f d) (δ * A) := by
  rw [intVel_series, intVel_series, flatInt, flatInt,
    ← sub_add_cancel (flatVel s (ExteriorPotential.cvt s y f))
      (flatVel s (ExteriorPotential.cvt s y' f)),
    hy.valid.reach.prim_add, add_sub_assoc]
  have hyf := flat_y c hy hy' hd hv
  exact ((c.prim hy hyf d).mono (mul_le_of_le_one_left (hyf d).nonneg hy.le_one)).add
    (c.prim_y hy hy' hd (c.converted hy' hv) d)

end Scope

/-!
## Quadratic precision of Taylor at graph

We want the quadratic terms in terms of the original input, not the
converted one. For the velocity trace there is additionally a flat
contribution from the change of datum itself.
-/

namespace Scope

open Balcony

variable [Vacuum] {q : Scope τ} {s : Side}
  {k h A : ℝ} (c : q.Control s k 1) {y f : Sheet τ}

include c

theorem Control.sharp_flat (hf : q.Bnd f A) : q.Speed (flatVel s f) A := by
  simpa only [one_mul] using c.flat hf

variable [FrameCap (τ.prod zTile)] [WallLaws] (hy : q.Height y h)
  (hv : q.Speed (flatVel s f) A)

include hy hv

private theorem flat_error (d) :
    q.Bnd (flatVel s (cvt s y f) d - flatVel s f d) (k * h * A) := by
  rw [← Pi.sub_apply, ← flat_sub]
  exact c.sharp_flat (c.cvt_sub hy hv) d

private theorem shift_val (d : Dir) (l : ℕ) :
    q.Bnd (vel s y f d - ∑ n ∈ Finset.range l, vTerm s y (cvt s y f) d n) ((k * h) ^ l * A) := by
  apply Bnd.of_sum _ (fun n => c.term hy (c.converted hy hv) d n l)
  rw [hasSum_nat_add_iff]
  change HasSum (vTerm s y (cvt s y f) d)
    (_ + ∑ n ∈ Finset.range l, vTerm s y (cvt s y f) d n)
  rw [sub_add_cancel]
  exact hasSum_vel s hy.valid f d

theorem vel_sub (d) : q.Bnd (vel s y f d - flatVel s f d) (k * h * A) := by
  have h₁ := shift_val c hy hv d 1
  rw [Finset.sum_range_one, vTerm, pow_zero, one_mul, coeff_zero, pow_one] at h₁
  rw [← sub_add_sub_cancel _ (flatVel s (cvt s y f) d)]
  exact h₁.add (flat_error c hy hv d)

theorem vel_error (d) :
    q.Bnd (vel s y f d - flatVel s (cvt s y f) d - (y - half) * coeff s f 1 d)
      (k ^ 2 * h ^ 2 * A) := by
  let v := flatVel s (cvt s y f)
  let w := flatVel s f
  have e : taylorFrom (v - w) 1 = taylorFrom v 1 - taylorFrom w 1 := by
    rw [eq_sub_iff_add_eq, ← Reach.coeff_add, sub_add_cancel]
  have h₁ := shift_val c hy hv d 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, vTerm, pow_zero,
    one_mul, pow_one, coeff_zero, ← sub_sub, mul_pow] at h₁
  rw [← sub_add_sub_cancel (vel s y f d - _) ((y - half) * coeff s (cvt s y f) 1 d),
    ← mul_sub]
  apply h₁.add
  rw [coeff, coeff, ← Pi.sub_apply, ← e]
  rw [show k ^ 2 * h ^ 2 * A = h * (k ^ 1 * (k * h * A)) by ring]
  exact hy.size.mul (c.coeff (v := v - w) (flat_error c hy hv) 1 d)

theorem intVel_sub (d) :
    q.Bnd (intVel s y f d - (y - half) * flatVel s f d) (k * h ^ 2 * A) := by
  rw [← sub_add_sub_cancel _ ((y - half) * flatVel s (cvt s y f) d),
    ← mul_sub, show k * h ^ 2 * A = h * (k * h * A) by ring]
  refine Bnd.add ?_ (hy.size.mul (flat_error c hy hv d))
  rw [← pow_one (k * h)]
  apply Bnd.of_sum _ (fun n => c.intTerm hy (c.converted hy hv) d n 1)

  have e : intTerm (balcony y) (flatVel s (cvt s y f)) d 0 =
    (y - half) * flatVel s (cvt s y f) d := by
    simp [intTerm, taylorFrom, balcony_board, balcony_lift]
  rw [hasSum_nat_add_iff, Finset.sum_range_one, e, sub_add_cancel]
  exact hasSum_intVel s hy.valid f d

end Scope

end HarmonicTransfer.ExteriorPotential

end

end OAI.MathematicalPhysics.NavierStokes
