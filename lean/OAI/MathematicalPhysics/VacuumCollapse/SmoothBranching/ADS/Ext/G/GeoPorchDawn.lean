module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dawning: geometry in the AdS iteration

Absolute bounds for pointwise geometry, optical seat motion and the numerics of pulse crossings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
# Pointwise geometry and nondegeneracy

We prove a collection of **absolute** bounds in the working zoom
field. This makes the numerics a bit particular: we cannot just
discard the errors in price calculations, as they need not tend to
zero. We work at two precisions: coarse concrete bounds, and
constants bounded by powers of 10 well below the size available from
one power of the `slack`.

Main results:

* `Breeze.bank`, `Solid.firm`: conditions for the firmness report
  (including the pointwise test required by `PorchTheory`).
* Results in namespace `Spark`: numerical controls involving the
  pencil differential: e.g. speed close to -1 or +1 and
  nondegenerate neighboring chords cross-wise.
* `Airborne.from_band`, `Airborne.safe`: criteria for the safety
  report (also including the pointwise test).
-/

section
namespace Porch
open scoped KArith.Vector
open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

/-! ## Some absolute cap arithmetic -/

class Caps (A : Type) [AddCommGroup A] [Module K A] where
  bound : K → A → Prop
  relax {b c x} : bound b x → b ≤ c → bound c x
  zero : bound 0 0
  neg {b x} : bound b x → bound b (-x)
  add {b c x y} : bound b x → bound c y → bound (b+c) (x+y)
  smul {b c} {u : K} {x} : |u| ≤ b → bound c x → bound (b*c) (u • x)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Caps A]
variable {b c : K} {x y z : A}

def Cap (b : K) (x : A) := Caps.bound b x

instance : Caps K where
  bound b x := |x| ≤ b
  relax h := le_trans h
  zero := le_of_eq abs_zero
  neg h := (abs_neg _).trans_le h
  add h k := (abs_add_le _ _).trans (add_le_add h k)
  smul h k := (abs_mul _ _).trans_le
    (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h))

instance {ι : Type} : Caps (ι → A) where
  bound b x := ∀ i, Cap b (x i)
  relax h k i := Caps.relax (h i) k
  zero _ := Caps.zero
  neg h i := Caps.neg (h i)
  add h k i := Caps.add (h i) (k i)
  smul h k i := Caps.smul h (k i)

instance {ι J : Type} : Caps (Matrix ι J A) :=
  inferInstanceAs (Caps (ι → J → A))

namespace Cap

lemma mono (h : Cap b x) (l : b ≤ c) : Cap c x := Caps.relax h l
lemma zero : Cap 0 (0 : A) := Caps.zero
lemma neg (h : Cap b x) : Cap b (-x) := Caps.neg h
lemma add (h : Cap b x) (k : Cap c y) : Cap (b+c) (x+y) := Caps.add h k

lemma sub (h : Cap b x) (k : Cap c y) : Cap (b+c) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma smul {u : K} (h : Cap b u) (k : Cap c x) : Cap (b*c) (u • x) :=
  Caps.smul h k

lemma rev (h : Cap b (x-y)) : Cap b (y-x) := (neg_sub x y) ▸ h.neg

lemma chain (h : Cap b (x-y)) (k : Cap c (y-z)) : Cap (b+c) (x-z) :=
  sub_add_sub_cancel x y z ▸ h.add k

lemma plus (h : Cap b (x-y)) (k : Cap c y) : Cap (b+c) x :=
  sub_add_cancel x y ▸ h.add k

section Scalars

variable {u v : K}

lemma abs (h : Cap b u) : |u| ≤ b := h

lemma lo (h : Cap b u) : -b ≤ u := (abs_le.mp h).1
lemma hi (h : Cap b u) : u ≤ b := (abs_le.mp h).2
lemma nonneg (h : Cap b u) : 0 ≤ b := (abs_nonneg _).trans h.abs

lemma both (l : -b ≤ u) (r : u ≤ b) : Cap b u :=
  abs_le.mpr ⟨l, r⟩

lemma mul (h : Cap b u) (k : Cap c v) : Cap (b*c) (u*v) := h.smul k

end Scalars

lemma sum {ι : Type} {f : ι → A} (s : Finset ι) (h : ∀ i, Cap b (f i)) :
    Cap (s.card*b) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact ((h i).add ih).mono (by karith)

variable {m n k : ℕ} {u v : KV n} {S : KMat m n} {T : KMat n k}

lemma entry (h : Cap b S) (i j) : Cap b (S i j) := h i j

lemma row (h : Cap b S) (i) : Cap b (S i) := h i

lemma transpose (h : Cap b S) : Cap b Sᵀ := fun i j => h j i

lemma dot (h : Cap b u) (g : Cap c v) : Cap (n * (b*c)) (u ⬝ᵥ v) := by
  have t := sum Finset.univ fun i => (h i).mul (g i)
  rw [Finset.card_univ, Fintype.card_fin] at t
  exact t

lemma mv (h : Cap b S) (g : Cap c u) : Cap (n * (b*c)) (S *ᵥ u) :=
  fun i => (h i).dot g

lemma matMul (h : Cap b S) (g : Cap c T) : Cap (n * (b*c)) (S*T) :=
  fun i j => (h i).dot (g.transpose.row j)

lemma of_quad (hu : u ⬝ᵥ u ≤ b^2) (hb : 0 ≤ b) : Cap b u := by
  intro i
  have h : u i * u i ≤ u ⬝ᵥ u := Finset.single_le_sum (f := fun j => u j * u j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq (by rw [sq_abs, sq]; exact h.trans hu) hb

lemma of_unit (hu : u ⬝ᵥ u = 1) : Cap 1 u :=
  of_quad (hu.trans_le (by karith)) (by karith)

lemma attained {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → K) :
    ∃ i, Cap |f i| f :=
  let ⟨i, _, h⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) Finset.univ_nonempty
  ⟨i, fun _ => h _ (Finset.mem_univ _)⟩

lemma peak [NeZero m] [NeZero n] (S : KMat m n) : ∃ i j, Cap |S i j| S :=
  let ⟨(i, j), h⟩ := attained (fun x : Fin m × Fin n => S x.1 x.2)
  ⟨i, j, fun k l => h (k, l)⟩

end Cap
end

/-! ## Stability of the determinant and inverse -/

lemma Cap.pairMul {b c d e x y u v : K} (p : Cap d (x-y)) (q : Cap e (u-v))
    (m : Cap b y) (n : Cap c u) : Cap (d*c+b*e) (x*u-y*v) := by
  rw [show x*u-y*v = (x-y)*u + y*(u-v) by karith]
  exact (p.mul n).add (m.mul q)

lemma Cap.prod4 {u v : KV 4} {b e : K} (h : Cap b u) (k : Cap b v) (p : Cap e (u-v)) :
    Cap (4*b^3*e) (∏ i, u i - ∏ i, v i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  have w (i) : Cap e (u i - v i) := p i
  have a := (w 0).pairMul (w 1) (k 0) (h 1)
  have c := (k 0).mul (k 1)
  exact (((a.pairMul (w 2) c (h 2)).pairMul (w 3) (c.mul (k 2)) (h 3))).mono (by karith)

lemma Cap.det4 {m n : KMat 4 4} {b e : K} (h : Cap b m) (k : Cap b n) (p : Cap e (m-n)) :
    Cap (96*b^3*e) (m.det - n.det) := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (Cap.sum (b:=4*b^3*e) _ ?_).mono ?_
  · intro σ
    rw [← smul_sub]

    have c := prod4 (u:=fun i => m (σ i) i) (v:=fun i => n (σ i) i)
      (fun i => h _ _) (fun i => k _ _) (fun i => p _ _)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t
    · rw [t, one_smul]; exact c
    · rw [t, Units.smul_def, Units.val_neg, neg_smul, Units.val_one, one_smul]
      exact c.neg
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, show Nat.factorial 4 = 24 from rfl]
    karith

lemma Cap.inverse4 {m n r : KMat 4 4} {b e : K} (h : Cap b r)
    (rn : r*n = 1) (p : Cap e (m-n)) (q : 32*(b*e) ≤ 1) (u : m.det ≠ 0) :
    Cap (32*b^2*e) (m⁻¹-r) := by
  obtain ⟨i, j, k⟩ := peak m⁻¹
  have step {s : K} (a : Cap s m⁻¹) : Cap (16*b*e*s) (m⁻¹-r) := by
    rw [show m⁻¹-r = r*(n-m)*m⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, rn, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr u), Matrix.mul_one]]
    exact ((h.matMul p.rev).matMul a).mono (by karith)
  have f := (((step k).plus h) i j).abs
  have g : |m⁻¹ i j| ≤ 2*b := by karith [f, q * (abs_nonneg (m⁻¹ i j))]
  exact (step (k.mono g)).mono (by karith)

/-! ## The spherical form -/

open KerrK (square)

lemma square_mv (v w : KV 4) : square v *ᵥ w = (v ⬝ᵥ w) • v := by
  rw [KerrK.square, Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm _ _

/-- Spectral form with respect to time, a spatial unit vector, and their complement. -/
def plate (n : KV 4) (a b c : K) : KMat 4 4 :=
  c • (1 : KMat 4 4) + (a-c) • square dt + (b-c) • square n

structure Radial (n : KV 4) : Prop where
  time : n 0 = 0
  dot : n ⬝ᵥ n = 1

variable {n : KV 4}

namespace Radial

lemma small (h : Radial n) : Cap 1 n := .of_unit h.dot

lemma det_shift {v : KV 4} (d : v ⬝ᵥ v = 1) (a : K) :
    (1 + a • square v).det = 1+a := by
  have e : a • square v = Matrix.replicateCol Unit (a • v) * Matrix.replicateRow Unit v := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_unique]
    exact (mul_assoc a _ _).symm
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, d, smul_eq_mul, mul_one]

lemma mv [AxK.Theory] (a b c : K) (v : KV 4) :
    plate n a b c *ᵥ v =
      c • v + ((a-c)*v 0) • dt + ((b-c)*(n ⬝ᵥ v)) • n := by
  simp only [plate, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, square_mv,
    dt_dotProduct, smul_smul]

variable [AxK.Theory]

lemma dt_unit : dt ⬝ᵥ dt = 1 := by rw [dt_dotProduct, dt_zero]

lemma dt_small : Cap 1 dt := .of_unit dt_unit

lemma orth (h : Radial n) : dt ⬝ᵥ n = 0 := by rw [dt_dotProduct, h.time]
lemma orth' (h : Radial n) : n ⬝ᵥ dt = 0 := by rw [dotProduct_comm, h.orth]

lemma mv_dt (h : Radial n) (a b c : K) :
    plate n a b c *ᵥ dt = a • dt := by rw [mv, dt_zero, h.orth']; kmodule K

lemma mv_n (h : Radial n) (a b c : K) :
    plate n a b c *ᵥ n = b • n := by rw [mv, h.time, h.dot]; kmodule K

lemma mul_plate (h : Radial n) (a b c a' b' c' : K) :
    plate n a b c * plate n a' b' c' = plate n (a*a') (b*b') (c*c') := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, mv a', Matrix.mulVec_add, Matrix.mulVec_add]
  simp only [Matrix.mulVec_smul]
  rw [h.mv_dt, h.mv_n, mv, mv]
  kmodule K

lemma det (h : Radial n) (a b c : K) (hc : c ≠ 0) :
    (plate n a b c).det = a*b*c^2 := by
  have e : plate n a b c = plate n (a/c) 1 1 * plate n 1 (b/c) 1 * plate n c c c := by
    rw [h.mul_plate, h.mul_plate, mul_one, one_mul, one_mul, one_mul,
      div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc]
  rw [e, Matrix.det_mul, Matrix.det_mul]
  simp only [plate, one_smul, sub_self, zero_smul, add_zero, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin]
  rw [det_shift dt_unit, det_shift h.dot]
  let ea := div_mul_cancel₀ a hc
  let eb := div_mul_cancel₀ b hc
  karith [ea * (b/c * c^3), eb * (a*c^2)]

lemma tt (h : Radial n) (a b c : K) : plate n a b c 0 0 = a := by
  change (plate n a b c).col 0 0 = _
  rw [← Matrix.mulVec_single_one, ← dt_eq, h.mv_dt]
  change a * dt 0 = _
  rw [dt_zero, mul_one]

lemma cap (h : Radial n) {a b c : K} (ha : Cap 4 a) (hc : Cap 4 c)
    (d : Cap 4 (b-c)) : Cap 8 (plate n a b c) := by
  intro i j
  by_cases s : i=0 ∧ j=0
  · rw [s.1, s.2, h.tt]; exact ha.mono (by karith)
  change Cap 8 (c*(1 : KMat 4 4) i j + (a-c)*(dt i * dt j) + (b-c)*(n i * n j))
  have z : dt i * dt j = 0 := by
    rw [dt_eq]
    rcases not_and_or.mp s with w|w
    · rw [Pi.single_eq_of_ne w, zero_mul]
    · rw [Pi.single_eq_of_ne w, mul_zero]
  rw [z, mul_zero, add_zero, Matrix.one_apply]
  have e : Cap 1 (if i=j then (1:K) else 0) := by split <;> exact .both (by karith) (by karith)
  exact ((hc.mul e).add (d.mul ((h.small i).mul (h.small j)))).mono (by karith)

lemma energy (a b c : K) (v : KV 4) :
    v ⬝ᵥ (plate n a b c *ᵥ v) =
      c * (v ⬝ᵥ v) + (a-c)*v 0^2 + (b-c)*(n ⬝ᵥ v)^2 := by
  rw [mv, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_comm v dt, dt_dotProduct, dotProduct_comm v n]
  simp only [smul_eq_mul]
  karith

end Radial
/-! ## Spherical comparison range -/

lemma piL : 3.14 ≤ K.pi := by kgrow [Real.pi_gt_d2]
lemma piU : K.pi ≤ 3.15 := by kgrow [Real.pi_lt_d2]

lemma sine {r : K} (hp : 0 < r) (hu : r ≤ 1.6) : r.sin ∈ Icc (0.57*r) r := by
  have h := Reads.rep r
  have p := (Reads.zero.ev_lt h hp)
  have six : Reads (6:K) 6 := .ofNat _
  have v := (h.sub ((h.pow 3).div six (by karith))).le h.sin
    (p.mono fun t => Real.sin_ge_sub_cube t.le)
  have u : r^2 ≤ 1.6^2 := pow_le_pow_left₀ hp.le hu 2
  exact ⟨by karith [v, u * hp, hp], h.sin.le h (p.mono fun t => Real.sin_le t.le)⟩

/-- Squared angular ratio to flat polar. -/
def belt (x : KV 4) := (K.sin (srad x) / srad x)^2

lemma belt_spec {x : KV 4} (l : 0 < srad x) (h : srad x ≤ 1.6) :
    belt x ∈ Icc 0.3 1 := by
  have a := (le_div_iff₀ l).mpr (sine l h).1
  have b := (div_le_one l).mpr (sine l h).2
  exact ⟨le_trans (by karith) (pow_le_pow_left₀ (by karith) a 2),
    (pow_le_pow_left₀ (by karith [a]) b 2).trans (by karith)⟩

structure Bank (b : Ticks K) (x : KV 4) : Prop where
  breeze : Breeze b
  lower : 2.9*b.m ≤ srad x
  upper : srad x ≤ 1.6

variable {b : Ticks K}

lemma Breeze.bank (h : Breeze b) {x e} (l : -1 ≤ e) (hx : x ∈ b.Dom e) : Bank b x where
  breeze := h
  lower := le_trans (by
    have j : 0 ≤ 8 + e/2 := by karith [l]
    karith [j * h.ticks.gap_pos * h.ticks.m_pos, h.ticks.m_pos]) hx.1
  upper := by karith [hx.2, piU, h.ticks.halo_le, l * h.ticks.halo_pos]

namespace Bank

variable {x : KV 4}

lemma rad (h : Bank b x) : 0 < srad x := by karith [h.lower, h.breeze.ticks.m_pos]

lemma radial [AxK.Theory] (h : Bank b x) : Radial (dr x) where
  time := rfl
  dot := dr_dot_self h.rad

lemma ratio (h : Bank b x) : belt x ∈ Icc 0.3 1 := belt_spec h.rad h.upper

lemma pos (h : Bank b x) : 0 < belt x := by karith [h.ratio.1]

lemma red (h : Bank b x) : b.lapse x ∈ Icc 0.3 1 := by
  have p : 2*b.m/srad x ≤ 0.7 :=
    (div_le_iff₀ h.rad).mpr (by karith [h.lower, h.breeze.ticks.m_pos])
  exact ⟨by rw [Ticks.lapse]; karith [p], sub_le_self _
    (div_nonneg (by karith [h.breeze.ticks.m_pos]) h.rad.le)⟩

lemma light (h : Bank b x) : 0 < b.lapse x := by karith [h.red.1]

lemma span {z : K} (l : z ∈ Icc 0.3 1) : z⁻¹ ∈ Icc 1 4 := by
  have p : 0 < z := by karith [l.1]
  constructor
  · karith [mul_inv_cancel₀ p.ne', l.2 * (inv_pos.mpr p)]
  · karith [mul_inv_cancel₀ p.ne', l.1 * (inv_pos.mpr p)]

lemma time (h : Bank b x) : (b.lapse x)⁻¹ ∈ Icc 1 4 := span h.red

lemma long (h : Bank b x) : (belt x)⁻¹ ∈ Icc 1 4 := span h.ratio

lemma sch : b.sch x = plate (dr x) (-b.lapse x) (b.lapse x)⁻¹ (belt x) := by
  unfold Ticks.sch plate belt; dsimp only; kmodule K

def backs (b : Ticks K) (x : KV 4) : KMat 4 4 :=
  plate (dr x) (-(b.lapse x)⁻¹) (b.lapse x) (belt x)⁻¹

variable [AxK.Theory]

lemma cap_sch (h : Bank b x) : Cap 8 (b.sch x) := by
  rw [sch]
  exact h.radial.cap (.both (by karith [h.red.2]) (by karith [h.light]))
    (.both (by karith [h.pos]) (by karith [h.ratio.2]))
    (.both (by karith [h.time.1, h.ratio.2]) (by karith [h.time.2, h.pos]))

lemma cap_backs (h : Bank b x) : Cap 8 (backs b x) :=
  h.radial.cap (.both (by karith [h.time.2]) (by karith [h.time.1]))
    (.both (by karith [h.long.1]) h.long.2)
    (.both (by karith [h.red.1, h.long.2]) (by karith [h.red.2, h.long.1]))

lemma backs_mul (h : Bank b x) : backs b x * b.sch x = 1 := by
  rw [backs, sch, h.radial.mul_plate, neg_mul_neg, inv_mul_cancel₀ h.light.ne',
    mul_inv_cancel₀ h.light.ne', inv_mul_cancel₀ h.pos.ne', plate, sub_self,
    one_smul, zero_smul, zero_smul, add_zero, add_zero]

lemma det_sch (h : Bank b x) : (b.sch x).det = -(belt x ^ 2) := by
  rw [sch, h.radial.det _ _ _ h.pos.ne', neg_mul, mul_inv_cancel₀ h.light.ne', neg_one_mul]

end Bank

/-! ## Near the spherical metric -/

def fleck (b : Ticks K) : K := b.slack ^ 5

lemma Breeze.fleck_pos (h : Breeze b) : 0 < fleck b :=
  pow_pos h.ticks.slack_pos 5

lemma Breeze.pow_le (h : Breeze b) {k : ℕ} (hk : k ≤ 1000) : b.slack ≤ (1/10)^k :=
  h.slack.trans (pow_le_pow_of_le_one (by karith) (by karith) hk)

lemma Breeze.fine (h : Breeze b) : fleck b ≤ 1/10^120 :=
  (pow_le_pow_left₀ h.ticks.slack_pos.le (h.pow_le (k:=24) (by decide)) 5).trans (by karith)

lemma Breeze.shrink (h : Breeze b) : 10^120 * fleck b ≤ b.slack^4 := by
  unfold fleck
  karith [h.pow_le (k:=120) (by decide) * (pow_pos h.ticks.slack_pos 4)]

structure Solid (b : Ticks K) (x : KV 4) (m : KMat 4 4) : Prop extends Bank b x where
  close : NearSch b x m

namespace Solid

variable {x : KV 4} {m : KMat 4 4}

lemma cap_sub (h : Solid b x m) : Cap (fleck b) (m - b.sch x) := h.close.2

variable [AxK.Theory]

lemma cap (h : Solid b x m) : Cap 10 m :=
  (h.cap_sub.plus h.cap_sch).mono (by karith [h.breeze.fine])

lemma det (h : Solid b x m) : -m.det ∈ Icc 0.01 10 := by
  have d := h.cap.det4 (h.cap_sch.mono (by karith)) h.cap_sub
  rw [h.det_sch] at d
  exact ⟨by karith [d.hi, pow_le_pow_left₀ (by karith) h.ratio.1 2, h.breeze.fine],
    by karith [d.lo, pow_le_pow_left₀ h.pos.le h.ratio.2 2, h.breeze.fine]⟩

lemma cap_inv_sub (h : Solid b x m) :
    Cap (3000*fleck b) (m⁻¹ - Bank.backs b x) :=
  (h.cap_backs.inverse4 h.backs_mul h.cap_sub (by karith [h.breeze.fine])
    (by karith [h.det.1])).mono (by karith [h.breeze.fleck_pos])

lemma cap_inv (h : Solid b x m) : Cap 10 m⁻¹ :=
  (h.cap_inv_sub.plus h.cap_backs).mono (by karith [h.breeze.fine])

lemma slice (h : Solid b x m) (v : KV 4) (hv : v 0 = 0) :
    0.1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (m *ᵥ v) := by
  obtain ⟨i, a⟩ := Cap.attained v
  have bnd : |v i|^2 ≤ v ⬝ᵥ v := by
    rw [sq_abs, sq]
    exact Finset.single_le_sum (f:=fun j => v j * v j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have z := (sq_nonneg _).trans bnd
  have e := a.dot (h.cap_sub.mv a)
  rw [Matrix.sub_mulVec, dotProduct_sub, Bank.sch, Radial.energy, hv] at e
  have c : 0 ≤ (b.lapse x)⁻¹ - belt x := sub_nonneg.mpr (h.ratio.2.trans h.time.1)
  karith [e.lo, c * sq_nonneg (dr x ⬝ᵥ v), h.ratio.1 * z, z, bnd,
    h.breeze.fine * sq_nonneg |v i|]

lemma tt (h : Solid b x m) : m 0 0 ≤ -0.1 := by
  have d : m 0 0 - b.sch x 0 0 ≤ fleck b := (h.cap_sub 0 0).hi
  rw [Bank.sch, h.radial.tt] at d
  karith [d, h.red.1, h.breeze.fine]

lemma itt (h : Solid b x m) : m⁻¹ 0 0 ≤ -0.1 := by
  have d : m⁻¹ 0 0 - Bank.backs b x 0 0 ≤ 3000*fleck b := (h.cap_inv_sub 0 0).hi
  rw [Bank.backs, h.radial.tt] at d
  karith [d, h.time.1, h.breeze.fine]

lemma rr (h : Solid b x m) : 0.1 ≤ dr x ⬝ᵥ (m⁻¹ *ᵥ dr x) := by
  have d := h.radial.small.dot (h.cap_inv_sub.mv h.radial.small)
  rw [Matrix.sub_mulVec, dotProduct_sub, Bank.backs, h.radial.mv_n, dotProduct_smul,
    h.radial.dot, smul_eq_mul, mul_one] at d
  karith [d.lo, h.red.1, h.breeze.fine]

lemma firm (h : Solid b x m) : Firm x m where
  symm := h.close.1
  bound := h.cap
  inv_bound := h.cap_inv
  det_bound := h.det
  price i j := (Price.ofNat 10).of_abs_le
    ((h.cap i j).abs.trans (le_abs_self _))
  inv i j := (Price.ofNat 10).of_abs_le
    ((h.cap_inv i j).abs.trans (le_abs_self _))
  det := by kgrow [h.det.1, h.det.2]
  slice := h.slice
  tt_neg := h.tt
  inv_tt_neg := h.itt
  inv_tt := by kgrow [h.itt, (h.cap_inv 0 0).abs]
  rr_pos := h.rr
  rr := by
    have u : |dr x ⬝ᵥ (m⁻¹ *ᵥ dr x)| ≤ 200 :=
      ((h.radial.small.dot (h.cap_inv.mv h.radial.small)).mono (by karith)).abs
    kgrow [h.rr, u]

end Solid

/-! ## Ray calculations -/

lemma sign_abs (i) : |legSign i| = 1 := by cases i <;> simp [legSign]

lemma sign_cap (i) : Cap 1 (legSign i) := (sign_abs i).le

structure Spark (b : Ticks K) (x : KV 4) (m : KMat 4 4) (i : Bool) (u : KV 4) : Prop
    extends Solid b x m where
  phase : NearDQ b x i u

namespace Spark

def lead (b : Ticks K) (x : KV 4) (i : Bool) :=
  dt - (legSign i * (b.lapse x)⁻¹) • dr x

variable {x : KV 4} {m : KMat 4 4} {i : Bool} {u : KV 4}

lemma gap (h : Spark b x m i u) : Cap (fleck b) (u - lead b x i) := by
  rw [lead, ← div_eq_mul_inv]
  exact h.phase

lemma inv_red (h : Spark b x m i u) : Cap 4 ((b.lapse x)⁻¹) :=
  .both (by karith [h.time.1]) h.time.2

variable [AxK.Theory]

lemma bright (h : Spark b x m i u) : Cap 5 (lead b x i) :=
  (Radial.dt_small.sub (((sign_cap _).mul h.inv_red).smul h.radial.small)).mono (by karith)

lemma small (h : Spark b x m i u) : Cap 6 u :=
  (h.gap.plus h.bright).mono (by karith [h.breeze.fine])

lemma time_gap (h : Spark b x m i u) : Cap (fleck b) (u 0 - 1) := by
  have e : lead b x i 0 = 1 := by
    rw [lead, Pi.sub_apply, dt_zero, Pi.smul_apply, h.radial.time, smul_zero, sub_zero]
  rw [← e]; exact h.gap 0

lemma transv (h : Spark b x m i u) {t} (ht : Cap (fleck b) (t-dt)) :
    (u ⬝ᵥ t) ∈ Icc 0.9 2 := by
  have d := h.small.dot ht
  rw [dotProduct_sub, dotProduct_comm u dt, dt_dotProduct] at d
  have e := (d.chain h.time_gap).mono (c:=0.1) (by karith [h.breeze.fine])
  exact ⟨by karith [e.lo], by karith [e.hi]⟩

lemma radial_gap (h : Spark b x m i u) :
    Cap (4*fleck b) (dr x ⬝ᵥ u + legSign i * (b.lapse x)⁻¹) := by
  have d := h.radial.small.dot h.gap
  rw [dotProduct_sub, lead, dotProduct_sub, dotProduct_smul, h.radial.dot, h.radial.orth',
    smul_eq_mul, mul_one, sub_sub_eq_add_sub, sub_zero] at d
  exact d.mono (by karith)

def flame (b : Ticks K) (x : KV 4) (i : Bool) :=
  (-(b.lapse x)⁻¹) • dt - legSign i • dr x

lemma lit (h : Spark b x m i u) : Cap 5 (flame b x i) :=
  ((h.inv_red.neg.smul Radial.dt_small).sub ((sign_cap _).smul h.radial.small)).mono (by karith)

lemma fire (h : Spark b x m i u) :
    Bank.backs b x *ᵥ lead b x i = flame b x i := by
  rw [Bank.backs, lead, Matrix.mulVec_sub, Matrix.mulVec_smul, h.radial.mv_dt,
    h.radial.mv_n, smul_smul, mul_assoc, inv_mul_cancel₀ h.light.ne', mul_one, flame]

lemma drift (h : Spark b x m i u) : Cap (10^5*fleck b) (m⁻¹ *ᵥ u - flame b x i) := by
  have l := h.cap_inv_sub.mv h.bright
  rw [Matrix.sub_mulVec, h.fire] at l
  have r := h.cap_inv.mv h.gap
  rw [Matrix.mulVec_sub] at r
  exact (r.chain l).mono (by karith [h.breeze.fleck_pos])

lemma slow (h : Spark b x m i u) : Cap 6 (m⁻¹ *ᵥ u) :=
  (h.drift.plus h.lit).mono (by karith [h.breeze.fine])

lemma wave (h : Spark b x m i u) :
    Cap (10^6*fleck b) (dr x ⬝ᵥ (m⁻¹ *ᵥ u) + legSign i) := by
  have d := h.radial.small.dot h.drift
  rw [dotProduct_sub, flame, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    h.radial.orth', h.radial.dot, smul_zero, smul_eq_mul, mul_one, zero_sub, sub_neg_eq_add] at d
  exact d.mono (by karith [h.breeze.fleck_pos])

lemma tight (h : Spark b x m i u) :
    |dr x ⬝ᵥ (m⁻¹ *ᵥ u) + legSign i| ≤ b.slack^4 :=
  h.wave.abs.trans (by karith [h.breeze.shrink, h.breeze.fleck_pos])

lemma fast (h : Spark b x m i u) :
    |dr x ⬝ᵥ (m⁻¹ *ᵥ u)| ∈ Icc 0.99 1.01 := by
  have e := h.wave.mono (c:=0.01) (by karith [h.breeze.fine])
  have w := abs_abs_sub_abs_le_abs_sub (dr x ⬝ᵥ (m⁻¹ *ᵥ u)) (-legSign i)
  rw [abs_neg, sign_abs, sub_neg_eq_add] at w
  have ⟨l, r⟩ := abs_le.mp (w.trans e.abs)
  exact ⟨by karith [l], by karith [r]⟩

lemma sharp (h : Spark b x m i u) :
    ExactPrice 0 (dr x ⬝ᵥ (m⁻¹ *ᵥ u)) := by kgrow [h.fast.1, h.fast.2]

lemma quick (h : Spark b x m i u) : Cap 1.02 (dr x ⬝ᵥ (m⁻¹ *ᵥ u))⁻¹ := by
  change |_⁻¹| ≤ _
  rw [abs_inv, ← one_div]
  exact (div_le_iff₀ (lt_of_lt_of_le (by karith) h.fast.1)).mpr (by karith [h.fast.1])

lemma jump (h : Spark b x m true u) {v} (g : Spark b x m false v) :
    ExactPrice 0 (dr x ⬝ᵥ (u - v)) := by
  rw [dotProduct_sub]
  have d := h.radial_gap.sub g.radial_gap
  simp only [legSign, Bool.cond_true, Bool.cond_false] at d
  have l : -10 ≤ dr x ⬝ᵥ u - dr x ⬝ᵥ v := by karith [d.lo, h.time.2, h.breeze.fine]
  have r : dr x ⬝ᵥ u - dr x ⬝ᵥ v ≤ -1 := by karith [d.hi, h.time.1, h.breeze.fine]
  kgrow [l, r]

lemma cross (h : Spark b x m true u) {v} (g : Spark b x m false v) :
    ExactPrice 0 (u ⬝ᵥ (m⁻¹ *ᵥ v)) := by
  have r := h.small.dot g.drift
  rw [dotProduct_sub] at r
  have l := h.gap.dot g.lit
  rw [sub_dotProduct] at l
  have d := (r.chain l).mono (c:=0.1) (by karith [h.breeze.fine])
  rw [lead, flame] at d
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    h.radial.orth, h.radial.orth', h.radial.dot, Radial.dt_unit,
    smul_eq_mul, legSign, Bool.cond_false, Bool.cond_true] at d
  have l : -10 ≤ u ⬝ᵥ (m⁻¹ *ᵥ v) := by karith [d.lo, h.time.2]
  have r : u ⬝ᵥ (m⁻¹ *ᵥ v) ≤ -1 := by karith [d.hi, h.time.1]
  kgrow [l, r]

end Spark

end Porch
end

/-!
# Safety at the seat

Pointwise numeric criteria ensure nondegeneracy and a lower
bound on an optical transport divisor. In the mixed variables
we have a base flight vector V in compact units; in Cartesian
seat coordinates (compact units) this gives `J V`, J the polar Jacobian.

To get bounds, instead of writing a fully explicit root formula in
the spherical model, we use a definite form on zero-time vectors,
and note:
* the φ-column of J pairs nontrivially with momentum;
* the radial column pairs very little.
We control the discriminant via an energy identity, bound the
flight vector and conclude radial velocity is small.
-/

section
namespace Porch
open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

lemma transpose_pair {m n : ℕ} (A : KMat m n) (v : KV m) (u : KV n) :
    v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma sym_pair {n : ℕ} {A : KMat n n} (h : A.IsSymm) (v u : KV n) :
    v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
  rw [transpose_pair, h.eq, dotProduct_comm]

lemma dt_mv [AxK.Theory] (A : KMat 4 4) : (A *ᵥ dt) 0 = A 0 0 := by
  rw [dt_eq, Matrix.mulVec_single_one]; rfl

lemma pair_up {n : ℕ} (v : KV n) (i) : v i ^2 ≤ v ⬝ᵥ v := by
  rw [sq]
  exact Finset.single_le_sum (f:=fun j => v j * v j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma Cap.scalar {u : K} {b : K} (h : Cap b u) (k : Price 0 b) : Price 0 u :=
  k.of_abs_le (h.abs.trans (le_abs_self _))

/-- A seat configuration. `m` here is the **matrix** (compactified).
The m scale for this object is b.m. -/
structure Lilt where
  b : Ticks K
  x : KV 4
  m : KMat 4 4
  J : KMat 4 4
  p : KV 3
  solid : Solid b x m
  t_col : Jᵀ *ᵥ dt = dt
  r_col : J.col 2 = dr x
  small : Cap 10 J

  regular : ExactPrice 0 J.det
  momentum : Price 0 p
  axial : p 0 ≤ -0.3
  slim : Cap (2*fleck b) (p 1)

namespace Lilt
variable (l : Lilt)

def M : KMat 4 4 := l.Jᵀ * l.m * l.J
def H := l.M⁻¹
def a := l.H 0 0

lemma symm : l.H.IsSymm := by
  rw [H]
  apply Matrix.IsSymm.inv
  rw [M, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    l.solid.close.1.eq, Matrix.mul_assoc]

variable [AxK.Theory]

lemma regular_polar : ExactPrice 0 l.M.det := by
  rw [M, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simpa only [add_zero] using (l.regular.mul l.solid.firm.det).mul l.regular

lemma price_H : Price 0 l.H := by
  have t : Price 0 l.J := fun i j => (l.small i j).scalar (.ofNat _)
  have p : Price 0 l.M := by
    have u : Price 0 l.Jᵀ := fun i j => t j i
    exact ((u.matMul l.solid.firm.price).matMul t).mono (by karith)
  exact (p.matrix_invZ l.regular_polar.low).mono (by karith)

lemma pair_time (v : KV 4) : (l.J *ᵥ v) 0 = v 0 := by
  rw [← dt_dotProduct (l.J *ᵥ v), transpose_pair, l.t_col, dt_dotProduct]

lemma cone (v : KV 4) : l.Jᵀ *ᵥ (l.m *ᵥ (l.J *ᵥ (l.H *ᵥ v))) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← M, H, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr l.regular_polar.ne_zero),
    Matrix.one_mulVec]

lemma raise_dt : l.J *ᵥ (l.H *ᵥ dt) = l.m⁻¹ *ᵥ dt := by
  have r : IsUnit (l.Jᵀ.det) := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr l.regular.ne_zero
  calc
    _ = l.m⁻¹ *ᵥ ((l.Jᵀ)⁻¹ *ᵥ (l.Jᵀ *ᵥ (l.m *ᵥ (l.J *ᵥ (l.H *ᵥ dt))))) := by
      rw [Matrix.mulVec_mulVec _ (l.Jᵀ)⁻¹, Matrix.nonsing_inv_mul _ r, Matrix.one_mulVec,
        Matrix.mulVec_mulVec _ l.m⁻¹, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr l.solid.firm.det.ne_zero), Matrix.one_mulVec]
    _ = _ := by
      rw [l.cone, show (l.Jᵀ)⁻¹ *ᵥ dt = dt by
        rw [show (l.Jᵀ)⁻¹ *ᵥ dt = (l.Jᵀ)⁻¹ *ᵥ (l.Jᵀ *ᵥ dt) by rw [l.t_col],
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ r, Matrix.one_mulVec]]

lemma coeff : l.a = l.m⁻¹ 0 0 := by
  rw [a, ← dt_mv l.H, ← l.pair_time (l.H *ᵥ dt), l.raise_dt, dt_mv]

lemma negative : l.a ≤ -0.1 := by rw [l.coeff]; exact l.solid.itt

lemma abs_a : Cap 10 l.a := by rw [l.coeff]; exact l.solid.cap_inv 0 0

lemma abs_ainv : Cap 10 (l.a)⁻¹ := by
  change |_⁻¹| ≤ _
  rw [abs_inv, abs_of_nonpos (by karith [l.negative]), ← one_div,
    div_le_iff₀ (by karith [l.negative])]
  karith [l.negative]

def h (v : KV 3) := (l.H *ᵥ ktx 0 v) 0

def D (v : KV 3) : K :=
  (l.h v)^2 - l.a * (ktx 0 v ⬝ᵥ (l.H *ᵥ ktx 0 v))

/-!
The trick is to project the momentum covector off dt by forming PA.
Then U is its corresponding spatial vector, Z this vector in
Cartesian seat coordinates. Its energy is tied to the discriminant
D, and is nontrivial thanks to the φ component.
-/

def PA := l.a • ktx 0 l.p - l.h l.p • dt
def U := l.H *ᵥ l.PA
def Z := l.J *ᵥ l.U
def S := K.sqrt (l.D l.p)

lemma priceD : Price 0 (l.D l.p) := by
  have p : Price 0 (ktx 0 l.p) := Price.zero.ktx l.momentum
  have q := (l.price_H.mulVec p).mono (q:=0) (by karith)
  have b : Price 0 (l.h l.p) := q 0
  exact ((b.pow 2).mono (by karith)).sub
    (((l.price_H 0 0).mul (p.dotZ q)).mono (by karith))

lemma Ut : l.U 0 = 0 := by
  rw [U, PA, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, dt_mv, h, a]
  exact sub_eq_zero.mpr (mul_comm _ _)

lemma col_pair (i : Fin 4) : l.J.col i ⬝ᵥ (l.m *ᵥ l.Z) = l.PA i :=
  congrFun (l.cone l.PA) i

lemma energy :
    l.Z ⬝ᵥ (l.m *ᵥ l.Z) = -l.a * l.D l.p := by
  have e : l.Jᵀ *ᵥ (l.m *ᵥ l.Z) = l.PA := l.cone l.PA
  have t : dt ⬝ᵥ l.U = 0 := by rw [dt_dotProduct, l.Ut]

  rw [dotProduct_comm, show (l.m *ᵥ l.Z) ⬝ᵥ l.Z = l.PA ⬝ᵥ l.U by
    rw [← e, ← transpose_pair]; rfl,
    PA, sub_dotProduct, smul_dotProduct, smul_dotProduct, t, smul_zero, sub_zero,
    U, sym_pair l.symm, PA, sub_dotProduct, smul_dotProduct, smul_dotProduct, dt_dotProduct,
    D, h]
  simp only [smul_eq_mul]
  karith

lemma work : 0.1 * (l.Z ⬝ᵥ l.Z) ≤ -l.a * l.D l.p := by
  rw [← l.energy]
  exact l.solid.slice _ (by rw [Z, l.pair_time, l.Ut])

lemma axial_work : 0.03 ≤ l.J.col 1 ⬝ᵥ (l.m *ᵥ l.Z) := by
  rw [l.col_pair, PA, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, show dt 1 = 0 from rfl,
    smul_zero, sub_zero]
  change 0.03 ≤ l.a * l.p 0
  karith [l.negative, l.axial, l.negative * l.axial]

lemma value : 1/10^16 ≤ l.D l.p := by
  obtain ⟨i, q⟩ := Cap.attained l.Z
  have v : Cap 10 (l.J.col 1) := l.small.transpose 1
  have r := (v.dot (l.solid.cap.mv q)).hi
  have h : 1/10^6 ≤ |l.Z i| := by karith [r, l.axial_work]
  have u := pow_le_pow_left₀ (by karith) h 2
  rw [sq_abs] at u
  apply le_of_not_gt
  intro d
  have t : 0 < -l.a := by karith [l.negative]
  karith [u, pair_up l.Z i, l.work, d * t, l.abs_a.lo]

lemma Dpos : 0 < l.D l.p := lt_of_lt_of_le (by karith) l.value
lemma Dex : ExactPrice 0 (l.D l.p) := by kgrow [l.value, l.priceD]
lemma Spos : 0 < l.S := K.sqrt_pos.mpr l.Dpos
lemma Seq : l.S^2 = l.D l.p := K.sq_sqrt l.Dpos.le

lemma invS : Cap (10^8) l.S⁻¹ := by
  have v : 1/10^8 ≤ l.S := le_of_sq_le_sq (by rw [l.Seq]; karith [l.value]) l.Spos.le
  rw [← one_div]
  exact .both ((le_div_iff₀ l.Spos).mpr (by karith [v])) ((div_le_iff₀ l.Spos).mpr (by karith [v]))

/-!
The velocity vector is V, carried to W at the seat. Its form
is convenient for checking boundedness. Then we can look at
the radial contraction to show small radial velocity.
-/

def V := l.a⁻¹ • ((l.H *ᵥ dt) + l.S⁻¹ • l.U)
def W := l.J *ᵥ l.V

lemma Vt : l.V 0 = 1 := by
  rw [V, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, l.Ut, smul_zero, add_zero, dt_mv, smul_eq_mul]
  exact inv_mul_cancel₀ (by karith [l.negative] : l.a ≠ 0)

lemma Wt : l.W 0 = 1 := by rw [W, l.pair_time, l.Vt]

lemma speed_Z : Cap (10*l.S) l.Z :=
  .of_quad (by
    karith [l.work, l.Seq, l.abs_a.lo * l.Dpos])
    (by karith [l.Spos])

lemma bound : Cap 500 l.W := by
  rw [W, V, Matrix.mulVec_smul, Matrix.mulVec_add, l.raise_dt, Matrix.mulVec_smul]
  have q : Cap l.S⁻¹ l.S⁻¹ := le_of_eq (abs_of_pos (inv_pos.mpr l.Spos))
  exact (l.abs_ainv.smul ((l.solid.cap_inv.mv Radial.dt_small).add
    (q.smul l.speed_Z))).mono (by karith [inv_mul_cancel₀ l.Spos.ne'])

lemma normal :
    dr l.x ⬝ᵥ (l.m *ᵥ l.W) = l.S⁻¹ * l.p 1 := by
  rw [← l.r_col]
  change (l.Jᵀ *ᵥ (l.m *ᵥ l.W)) 2 = _
  have e (v) (c : K) : c • (l.H *ᵥ v) = l.H *ᵥ (c • v) :=
    (Matrix.mulVec_smul ..).symm
  rw [W, V, U, e, ← Matrix.mulVec_add, e, l.cone, PA]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    show dt 2 = 0 from rfl, mul_zero, sub_zero, zero_add]
  rw [show ktx 0 l.p 2 = l.p 1 from rfl]
  karith [inv_mul_cancel₀ (by karith [l.negative] : l.a ≠ 0) * (l.S⁻¹ * l.p 1)]

lemma slow :
    Cap (10^10 * fleck l.b) ((l.b.lapse l.x)⁻¹ * (dr l.x ⬝ᵥ l.W)) := by
  have g := l.solid.radial.small.dot (l.solid.cap_sub.mv l.bound)
  rw [Matrix.sub_mulVec, dotProduct_sub, l.normal, Bank.sch, Radial.mv] at g
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    l.solid.radial.orth', l.solid.radial.dot] at g

  simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at g
  have r := l.invS.mul l.slim
  exact .both (by karith [r.lo, g.hi, l.solid.breeze.fleck_pos])
    (by karith [r.hi, g.lo, l.solid.breeze.fleck_pos])

lemma kick {i u} (h : NearDQ l.b l.x i u) :
    Cap (l.b.slack^4) (u ⬝ᵥ l.W - 1) := by
  have d : Spark l.b l.x l.m i u := ⟨l.solid, h⟩
  have r := d.gap.dot l.bound
  rw [sub_dotProduct, Spark.lead, sub_dotProduct, smul_dotProduct, dt_dotProduct, l.Wt,
    smul_eq_mul, mul_assoc] at r
  have s := (sign_cap i).mul l.slow
  exact .both (by karith [r.lo, s.hi, d.breeze.fleck_pos, d.breeze.shrink])
    (by karith [r.hi, s.lo, d.breeze.fleck_pos, d.breeze.shrink])

/-!
Agreement with velocity from `Flight`: direct differentiation
of the root at the given momentum. In fact the momentum derivatives
of D are proportional to the components of U.
-/

omit [AxK.Theory] in
lemma push (p v : KV 3) : HasDifZ (ktx 0) p v (ktx 0 v) := by
  refine hasDifZ_pi_iff.mpr fun j => ?_
  cases j using Fin.cases with
  | zero => exact .const 0
  | succ i =>
    simp only [ktx_succ]
    exact (HasDifZ.id (x:=p) (v:=v)).apply i

omit [AxK.Theory] in
lemma prod (v : KV 3) :
    HasDifZ (fun p => l.H *ᵥ ktx 0 p) l.p v (l.H *ᵥ ktx 0 v) :=
  ((HasDifZ.const l.H).mulVecZ (push l.p v)).congr_value (by rw [Matrix.zero_mulVec, zero_add])

lemma derivative_h (v : KV 3) :
    HasDifZ l.h l.p v (ktx 0 v ⬝ᵥ (l.H *ᵥ dt)) := by
  rw [sym_pair l.symm, dt_dotProduct]
  exact (l.prod v).apply 0

lemma derivative_D (v : KV 3) :
    HasDifZ l.D l.p v (-2 * (ktx 0 v ⬝ᵥ l.U)) := by
  refine (((l.derivative_h v).pow 2).sub
    ((HasDifZ.const l.a).mul ((push l.p v).dotZ (l.prod v)))).congr_value ?_
  rw [sym_pair l.symm (ktx 0 l.p) (ktx 0 v), U, PA, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, Nat.reduceSub, pow_one]
  karith

lemma ray [ElemTheory] (v : KV 3) :
    HasDifZ (OpticK.root l.M) l.p v (ktx 0 v ⬝ᵥ l.V) := by
  change HasDifZ (fun q => (l.h q - (l.D q).sqrt)/l.a) _ _ _
  simp only [div_eq_mul_inv]
  refine (((l.derivative_h v).sub ((l.derivative_D v).sqrt l.Dpos)).mul (.const _)).congr_value ?_
  rw [V, dotProduct_smul, dotProduct_add, dotProduct_smul]
  simp only [smul_eq_mul, S, div_eq_mul_inv, mul_inv]
  karith

lemma flight [ElemTheory] (i : Fin 3) :
    difZ (OpticK.root l.M) l.p (Pi.single i 1) = l.V i.succ := by
  rw [(l.ray _).difZ]
  simp only [dotProduct, Fin.sum_univ_succ, ktx_zero, zero_mul, zero_add, ktx_succ]
  change Pi.single i 1 ⬝ᵥ (fun j => l.V j.succ) = _
  rw [single_dotProduct, one_mul]

end Lilt

/-! ## Flight on the band -/

lemma cos_lower {y : K} (h : |y| ≤ 1.55) : 0.01 ≤ K.cos y := by
  have e : K.sin (K.pi/2 + -|y|) = K.cos y := by
    rw [K.sin_add, K.cos_pi_div_two, K.sin_pi_div_two, one_mul, zero_mul, add_zero, K.cos_neg]
    rcases abs_choice y with q|q
    · rw [q]
    · rw [q, K.cos_neg]
  rw [← e]
  exact le_trans (by karith [h, piL])
    (sine (by karith [h, piL]) (by karith [abs_nonneg y, piU])).1

structure Airborne (b : Ticks K) (z d : TS K) : Prop where
  breeze : Breeze b
  r : z.loc 2 ∈ Icc 2.9 3.1
  y : |z.loc 3| ≤ 1.55
  target : 0.01 ≤ cosTarget z d
  momentum : Price 0 (z.2.2 + d.2.1)
  axial : (z.2.2 + d.2.1) 0 ≤ -0.3
  slim : Cap (2*fleck b) ((z.2.2 + d.2.1) 1)

namespace Airborne

lemma norm_nonneg (z : TS K) : 0 ≤ z.I := K.sqrt_nonneg _

lemma angles {z : TS K} (hy : |z.2.1 2| ≤ 1.55) :
    -z.2.2 0 ≤ z.I ∧ Cap z.I (z.2.2 2) := by
  let c := K.cos (z.2.1 2)
  have t : 0 < c := lt_of_lt_of_le (by karith) (cos_lower hy)
  have e : z.I^2 = (z.2.2 0 / c)^2 + z.2.2 2 ^2 :=
    K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

  have lo : -(z.2.2 0 / c) ≤ z.I :=
    le_of_sq_le_sq (by rw [neg_sq, e]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  rw [← neg_div, div_le_iff₀ t] at lo
  exact ⟨lo.trans (mul_le_of_le_one_right (norm_nonneg _) (abs_le.mp (K.abs_cos_le_one _)).2),
    le_of_sq_le_sq (by rw [sq_abs, e]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)⟩

lemma scale {b} (w : Breeze b) : b.scale ≤ fleck b :=
  w.tiny.scale.trans (pow_le_pow_of_le_one w.ticks.slack_pos.le
    (by karith [w.ticks.slack_le]) (by decide))

lemma from_band {b : Booth K} {A : TS K → K} (w : Breeze b.toTicks) {e : K}
    (he : -1 ≤ e) (p : Prism b A e (fleck b.toTicks)) {z} (hz : z ∈ b.Band e) :
    Airborne b.toTicks z (gradTS A z) := by
  let d := gradTS A z
  have space : Cap (fleck b.toTicks) d.2.1 := p.space z hz
  have mom : Cap (fleck b.toTicks) d.2.2 := p.mom z hz
  obtain ⟨⟨phl, phu⟩, y, t, h, r⟩ := hz
  have hy : |z.2.1 2| ≤ 1.55 := by karith [he, y]
  obtain ⟨g, v⟩ := angles hy
  have i : 0 < z.I := by karith [g, phl, he]
  have cp : 0 ≤ z.c := by karith [t, he]
  have cu : z.c ≤ 1 := (div_le_one i).mpr g
  rw [TS.c, le_div_iff₀ i] at t
  have im : z.I ≤ 40 := by karith [t, he, phu, he*i]

  have hp := w.ticks.scale_pos
  have U : (0.003 - 0.001*e)*b.scale ≤ 0.004*fleck b.toTicks := by
    karith [he * hp, scale w]
  have rad : Cap (fleck b.toTicks) (z.2.2 1) := r.trans (by
    karith [U*i, im*w.fleck_pos, w.fleck_pos])
  have q : Cap 40 z.2.2 := by
    intro j
    fin_cases j
    · show Cap 40 (z.2.2 0)
      exact .both (by karith [he, phu]) (by karith [he, phl])
    · exact rad.mono (by karith [w.fine])
    · exact v.mono im
  refine ⟨w, ?_, hy, ?_, ?_, ?_, ?_⟩
  · have g := abs_le.mp (p.boost _ (hy.trans (by karith)))
    show z.2.1 1 ∈ Icc 2.9 3.1
    exact ⟨by karith [(abs_le.mp h).1, U, w.fine, g.2, hp*cp],
      by karith [(abs_le.mp h).2, U, w.fine, g.1, hp*cu, scale w]⟩
  · apply cos_lower
    exact (abs_add_le _ _).trans ((add_le_add y (mom 2).abs).trans
      (by karith [he, w.fine]))
  · have g := (q.add space).mono (c:=41) (by karith [w.fine])
    exact fun j => (g j).scalar (.ofNat _)
  · show z.2.2 0 + d.2.1 0 ≤ -0.3
    karith [phl, he, (space 0).hi, w.fine]
  · exact (rad.add (space 1)).mono (by karith)

lemma coord {a b x : K} (ha : Cap 4 a) (hb : Cap 1 b) (hx : Cap 1 x) :
    Cap 10 (a*b*x) := ((ha.mul hb).mul hx).mono (by karith)

variable {b : Ticks K} {z d : TS K}

lemma jac (h : Airborne b z d) : Cap 10 (polarJac z.loc) := by
  have r : Cap 4 (z.loc 2) := .both (by karith [h.r.1]) (by karith [h.r.2])
  have c : Cap 1 (K.cos (z.loc 3)) := K.abs_cos_le_one _
  have s : Cap 1 (K.sin (z.loc 3)) := K.abs_sin_le_one _
  have C : Cap 1 (K.cos (z.loc 1)) := K.abs_cos_le_one _
  have S : Cap 1 (K.sin (z.loc 1)) := K.abs_sin_le_one _
  have z : Cap 10 (0:K) := .both (by karith) (by karith)
  have o : Cap 10 (1:K) := .both (by karith) (by karith)
  intro i j
  fin_cases i <;> fin_cases j
  · exact o
  · exact z
  · exact z
  · exact z
  · exact z
  · exact coord r.neg c S
  · exact (c.mul C).mono (by karith)
  · exact coord r.neg s C
  · exact z
  · exact coord r c C
  · exact (c.mul S).mono (by karith)
  · exact coord r.neg s S
  · exact z
  · exact z
  · exact s.mono (by karith)
  · exact (r.mul c).mono (by karith)

variable [AxK.Theory]

lemma regular (h : Airborne b z d) : ExactPrice 0 (polarJac z.loc).det := by
  rw [det_polarJac]
  kgrow [h.r.1, h.r.2, cos_lower h.y]

lemma t_col (q : KV 4) : (polarJac q)ᵀ *ᵥ dt = dt := by
  nth_rw 1 [dt_eq]
  rw [Matrix.mulVec_single_one]
  funext i; fin_cases i <;> rfl

lemma radial_smul (x : KV 4) {r : K} (hr : 0 ≤ r) :
    srad (r • x) = r * srad x := by
  refine (sq_eq_sq₀ (srad_nonneg _) (mul_nonneg hr (srad_nonneg _))).mp ?_
  rw [srad_sq, mul_pow, srad_sq]
  simp only [Pi.smul_apply, smul_eq_mul]
  karith

lemma seat (h : Airborne b z d) : srad (b.seat z) = b.m * z.loc 2 := by
  have t : z.loc ∈ polarDom := ⟨by karith [h.r.1], by karith [h.y, piL]⟩
  rw [Ticks.seat, radial_smul _ h.breeze.ticks.m_pos.le, srad_polar t]

lemma around (h : Airborne b z d) :
    srad (b.seat z) ∈ Icc (2.9*b.m) (3.1*b.m) := by
  rw [h.seat]
  exact ⟨by karith [h.r.1*h.breeze.ticks.m_pos], by karith [h.r.2*h.breeze.ticks.m_pos]⟩

lemma bank (h : Airborne b z d) : Bank b (b.seat z) :=
  ⟨h.breeze, h.around.1, by karith [h.around.2, h.breeze.ticks.m_le]⟩

lemma r_col (h : Airborne b z d) : (polarJac z.loc).col 2 = dr (b.seat z) := by
  have n := h.bank.rad.ne'
  rw [dr, h.seat, Ticks.seat, ksp_smul, polar, ksp_ktx, smul_smul b.m, inv_smul_smul₀]
  · funext i; fin_cases i <;> rfl
  · rwa [← h.seat]

lemma dseat [ArcTheory] (h : Airborne b z d) (v : TS K) :
    b.m⁻¹ • difZ b.seat z v = polarJac z.loc *ᵥ v.loc := by
  have f : HasDifZ TS.loc z v v.loc := by
    refine hasDifZ_pi_iff.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => exact HasDifZ.id.fst
    | succ i =>
      simp only [TS.loc, ktx_succ]
      exact HasDifZ.id.snd.fst.apply i
  have e : HasDifZ b.seat z v (b.m • difZ polar z.loc v.loc) :=
    (f.comp (g:=polar) ⟨_, hol_polar _⟩).const_smul _
  rw [e.difZ, inv_smul_smul₀ h.breeze.ticks.m_pos.ne', difZ_polar]

lemma safe [ArcTheory] [ElemTheory] (h : Airborne b z d) {m : KMat 4 4}
    (hm : NearSch b (b.seat z) m) :
    Safe b z m d := by
  let l : Lilt := {
    b, x := b.seat z, m, J := polarJac z.loc
    p := z.2.2 + d.2.1
    solid := ⟨h.bank, hm⟩
    t_col := t_col _
    r_col := h.r_col
    small := h.jac
    regular := h.regular
    momentum := h.momentum
    axial := h.axial
    slim := h.slim }
  have motion {V} (t : Flight z m d V) : b.m⁻¹ • difZ b.seat z V = l.W := by
    have c : V.loc = l.V := by
      funext i
      cases i using Fin.cases with
      | zero => exact t.1.trans l.Vt.symm
      | succ i =>
        rw [TS.loc, ktx_succ]
        exact (t.2 i).trans (l.flight i)

    rw [h.dseat, c]
    rfl
  exact {
    radius := h.around
    det := l.regular_polar
    upper := by
      change ExactPrice 0 l.a
      rw [l.coeff]
      exact l.solid.firm.inv_tt
    cos := by
      have y : Price 0 (cosTarget z d) := Price.cos _
      kgrow [h.target, y]
    discr_price := l.Dex
    discr_pos := l.Dpos
    seat := fun g => by
      rw [motion g]
      exact fun i => (l.bound i).scalar (.ofNat _)
    kick := fun g k => by
      rw [motion g]
      exact l.kick k }

end Airborne

end Porch
end

/-!
# Exterior day: basic estimates, windows and chords

Set up the hypotheses (`Scene`) for the ground report.
Here we do the basic pointwise estimates for the metric and
pencil crossings and at optical seats. We also check:

* the chord relation (crossings of pulses at small radius
  are only between neighboring beats),
* periodicity and zone membership tests.
-/

namespace Porch

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

structure Scene where
  b : Booth K
  g : KV 4 → KMat 4 4
  f : Fleet K
  e : K
  ok : Ground b g f e

namespace Scene

variable (s : Scene)

abbrev Dom := s.b.Dom s.e
abbrev Close := s.b.Close s.e
abbrev p := s.f.pen
abbrev flat := s.p .flat

variable {x : KV 4} {t : Tilt} {i : Bool}

lemma ticks : s.b.Good := s.ok.ticks

lemma fair (t) : Fair s.b (s.p t) s.e (s.b.slack ^ 6) := s.ok.fleet.fair t

lemma breeze : Breeze s.b.toTicks := ⟨s.ticks, s.ok.tiny, s.ok.slack⟩

lemma range : s.e ∈ Icc (-1) 1 := ⟨by karith [s.ok.mem.1], s.ok.mem.2⟩

lemma bank (hx : x ∈ s.Dom) : Bank s.b.toTicks x := s.breeze.bank s.range.1 hx

lemma tol : s.b.slack ^ 6 ≤ fleck s.b.toTicks :=
  pow_le_pow_of_le_one s.ticks.slack_pos.le (by karith [s.ticks.slack_le]) (by decide)

lemma near (hx : x ∈ s.Dom) : NearSch s.b.toTicks x (s.g x) := by
  have d := s.ok.poised.ann x hx 0 (by decide) Fin.elim0
  exact ⟨s.ok.symm _, fun i j => (d i j).trans s.tol⟩

lemma solid (hx : x ∈ s.Dom) : Solid s.b.toTicks x (s.g x) :=
  ⟨s.bank hx, s.near hx⟩

lemma spark (hx : x ∈ s.Dom) (hc : s.Close ((s.p t).q i x)) :
    Spark s.b.toTicks x (s.g x) i ((s.p t).dq i x) :=
  ⟨s.solid hx, fun j => ((s.fair t).dq i x hx hc j).trans s.tol⟩

section
variable [AxK.Theory]

lemma metric (hx : x ∈ s.Dom) : Firm x (s.g x) := (s.solid hx).firm

lemma transv (hx : x ∈ s.Dom) (hc : s.Close ((s.p t).q i x)) :
    ((s.p t).dq i x ⬝ᵥ s.b.T x) ∈ Icc 0.9 2 :=
  (s.spark hx hc).transv fun j => (s.ok.poised.T x hx j).trans s.tol

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ground.transverse {b : Booth K} {g f e} (h : Ground b g f e)
    {x t i} (hx : x ∈ b.Dom e) (hc : b.Close e ((f.pen t).q i x)) :
    0.9 ≤ (f.pen t).dq i x ⬝ᵥ b.T x :=
  (Scene.transv ⟨_, _, _, _, h⟩ (t:=t) (i:=i) hx hc).1

lemma cross {t'} (hx : x ∈ s.Dom) (ha : s.Close ((s.p t).q true x))
    (hb : s.Close ((s.p t').q false x)) :
    Cross s.g (s.p t) (s.p t') x :=
  ⟨(s.spark hx ha).jump (s.spark hx hb), (s.spark hx ha).cross (s.spark hx hb)⟩

end

lemma m_price : ExactPrice 0 s.b.m := by kgrow [s.ticks.m_pos, s.ticks.m_le, s.ok.frugal.m]

lemma radius (hx : x ∈ s.Dom) : ExactPrice 0 (srad x) := by
  kgrow [(s.bank hx).lower, (s.bank hx).upper, s.m_price, s.ticks.m_pos]

lemma pitch : ExactPrice 0 s.b.pitch := by
  kgrow [s.ticks.pitch_pos, s.ticks.pitch_le, s.ok.frugal.pitch]

lemma slack : ExactPrice 0 s.b.slack := by
  kgrow [s.ticks.slack_pos, s.ticks.slack_le, s.ok.frugal.slack]

/-! ## Optical band -/

lemma band_mono {e d : K} (ed : e ≤ d) : s.b.Band d ⊆ s.b.Band e := by
  rintro z ⟨⟨l, r⟩, a, b, c, p⟩
  exact ⟨⟨by karith [ed, l], by karith [ed, r]⟩, a.trans (by karith [ed]),
    by karith [ed, b], c.trans (by karith [ed * s.ticks.scale_pos]),
    p.trans (by karith [ed * s.ticks.scale_pos * Airborne.norm_nonneg z])⟩

lemma reel [AxK.Theory] [ArcTheory] [ElemTheory] {A : TS K → K}
    (h : Prism s.b A (-1/8) (s.b.slack ^ 6)) {d} (hd : d ∈ Icc s.e 1)
    {z} (hz : z ∈ s.b.Reel d) :
    s.b.seat z ∈ s.Dom ∧ Safe s.b.toTicks z (s.g (s.b.seat z)) (gradTS A z) := by
  obtain ⟨δ, v, hBand, lo, hi⟩ := hz
  have vv : δ < 1/8 := by kgrow [v]
  have low : -1/8 ≤ d-δ := by karith [hd.1, s.ok.mem.1, vv]
  have seat : s.b.seat z ∈ s.Dom := by
    refine ⟨le_trans ?_ lo, hi.trans ?_⟩
    · have d : 8 + s.e / 2 ≤ 10 + (d - δ) := by karith [low, s.range.2]
      karith [d*s.ticks.gap_pos*s.ticks.m_pos]
    · karith [s.range.2*s.ticks.halo_pos, s.ticks.halo_pos]

  have p : Prism s.b A (-1/8) (fleck s.b.toTicks) :=
    ⟨fun y a => (h.boost y a).trans s.tol,
     fun z a => (h.time z a).trans s.tol,
     fun z a i => (h.space z a i).trans s.tol,
     fun z a i => (h.mom z a i).trans s.tol⟩
  have f := Airborne.from_band s.breeze (by karith) p (s.band_mono low hBand)
  exact ⟨seat, f.safe (s.near seat)⟩

/-! ## Windows -/

lemma beats : IntK s.b.beats := by
  have w := s.ticks.beats_int
  exact (show s.b.beats/2 + s.b.beats/2 = s.b.beats by karith) ▸ w.add w

lemma period : s.b.step * s.b.beats = s.b.period :=
  div_mul_cancel₀ _ (by karith [s.ticks.beats_ge])

lemma step : s.b.step ∈ Icc 3.1 3.2 := by
  have e : s.b.step = s.b.lam * K.pi := by
    rw [Ticks.step, s.ticks.period_eq]
    exact (div_eq_iff (by karith [s.ticks.beats_ge])).mpr (by karith)
  have l : 0 < s.b.lam := by karith [s.ticks.lam_mem.1]
  rw [e]
  exact ⟨by karith [l * piL, s.ticks.lam_mem.1], by karith [l * piU, s.ticks.lam_mem.2]⟩

lemma q_gap (hx : x ∈ s.Dom) (hr : srad x ≤ 6 * s.b.m) (t t') :
    (s.p t).q true x - (s.p t').q false x ∈ Icc 3 3.2 := by
  have u := s.tol.trans s.breeze.fine
  obtain ⟨a, b⟩ := abs_le.mp ((s.fair t).q true x hx)
  obtain ⟨c, d⟩ := abs_le.mp ((s.fair t').q false x hx)
  simp only [legSign, Bool.cond_true, Bool.cond_false] at a b c d
  exact ⟨by karith [a, d, u, hr, s.ticks.m_le, piL], by karith [b, c, u, (s.bank hx).rad, piU]⟩

lemma chords {j j' t'} (hx : x ∈ s.Dom) (hr : srad x ≤ 6 * s.b.m)
    (a : IntK j) (b : IntK j') (u : s.b.Near j 2 ((s.p t).q true x))
    (v : s.b.Near j' 2 ((s.p t').q false x)) :
    ∃ k, IntK k ∧ j - j' = 1 + k * s.b.beats := by
  obtain ⟨n, an, p⟩ := u
  obtain ⟨m, bm, q⟩ := v
  refine ⟨m-n, bm.sub an, ?_⟩
  let l := j-j' - (m-n)*s.b.beats
  have w : IntK l := (a.sub b).sub ((bm.sub an).mul s.beats)

  have r : l * s.b.step ∈ Icc 2 4 := by
    rw [Ticks.center, ← s.period] at p q
    have g := s.q_gap hx hr t t'
    dsimp only [l]
    exact ⟨by karith [(abs_le.mp p).2, (abs_le.mp q).1, g.1, s.ticks.pitch_le],
      by karith [(abs_le.mp p).1, (abs_le.mp q).2, g.2, s.ticks.pitch_le]⟩
  apply sub_eq_iff_eq_add.mp
  have d : 0 < s.b.step := by karith [s.step.1]
  change l = 1
  rcases lt_trichotomy l 1 with h|h|h
  · karith [r.1, d * w.add_one_le IntK.one h]
  · exact h
  · karith [r.2, d * IntK.one.add_one_le w h, s.step.1]

/-- Time-period shift. -/
def drift (j : K) : KV 4 := (j*s.b.period) • dt

section

variable [AxK.Theory] {j : K}

lemma slide (a : IntK j) : Slides s.b.spacePer (s.drift j) := by
  intro i
  unfold drift
  rw [Pi.smul_apply, smul_eq_mul, dt_eq]
  by_cases h : i = 0
  · subst i
    exact ⟨j, a, by rw [Pi.single_eq_same, mul_one]; rfl⟩
  · exact ⟨0, .zero, by rw [Pi.single_eq_of_ne h, mul_zero, zero_mul]⟩

lemma P_shift (a : IntK j) (t i x) :
    (s.p t).P i (x+s.drift j) = (s.p t).P i x + s.drift j := by
  have h := congrFun ((s.ok.fleet.send t).tile (s.slide a) x) i
  simp only [Pencil.send, add_comm x _, ← sub_sub, sub_left_inj] at h
  rw [add_comm x _]
  exact sub_eq_iff_eq_add.mp h

lemma Q_shift (a : IntK j) (t i x) :
    (s.p t).Q i (x+s.drift j) = (s.p t).Q i x + s.drift j := by
  have h := congrFun ((s.ok.fleet.recv t).tile (s.slide a) x) i
  simp only [Pencil.recv, add_comm x _, ← sub_sub, sub_left_inj] at h
  rw [add_comm x _]
  exact sub_eq_iff_eq_add.mp h

lemma drift_rad (x j) : srad (x+s.drift j) = srad x := by
  rw [drift, ← shiftT_eq_add_smul, srad_shiftT]

lemma drift_time (x j) : (x+s.drift j) 0 = x 0 + j*s.b.period := by
  rw [drift, Pi.add_apply, Pi.smul_apply, dt_zero, smul_eq_mul, mul_one]

lemma q_shift (a : IntK j) (t i x) :
    (s.p t).q i (x+s.drift j) = (s.p t).q i x + j*s.b.period := by
  rw [Pencil.q, s.Q_shift a, s.drift_time]; rfl

lemma dom_drift (hx : x ∈ s.Dom) (j) : x+s.drift j ∈ s.Dom :=
  ⟨by rw [s.drift_rad]; exact hx.1, by rw [s.drift_rad]; exact hx.2⟩

lemma speaks (hx : x ∈ s.Dom) (m : x ∈ mouth s.b s.f) :
    x ∈ zone s.b s.f ∧ ∀ t, s.b.Near 0 0.02 ((s.p t).q true x) := by
  obtain ⟨j, a, time, rad⟩ := m
  have t' : |(x+s.drift (-j)) 0 / s.b.m - s.f.speaker| ≤ 10000 := by
    rw [s.drift_time, neg_mul, ← sub_eq_add_neg]
    exact time.trans (by karith)

  have r' : srad (x+s.drift (-j)) ≤ 6*s.b.m := by
    rw [s.drift_rad]
    karith [rad, s.ticks.m_pos]
  have task (t) {c : K} (l : 0.01 ≤ c) : s.b.Near 0 c ((s.p t).q true x) := by
    have h := s.ok.fleet.band t _ (s.dom_drift hx _) r' t'
    change |(s.p t).q true _ - _| ≤ _ at h
    rw [s.q_shift a.neg, neg_mul, ← sub_eq_add_neg, sub_right_comm] at h
    refine ⟨j, a, ?_⟩
    rw [Ticks.center, zero_mul, add_zero]
    exact h.trans (mul_le_mul_of_nonneg_right l s.ticks.pitch_pos.le)
  exact ⟨task .flat (by karith), fun t => task t (by karith)⟩

end

lemma in_zone (h : x ∈ zone s.b s.f) (t) : s.Close ((s.p t).q true x) := by
  change s.b.Near 0 0.1 (s.flat.q true x) at h
  obtain ⟨j, a, d⟩ := h
  rw [Ticks.center, zero_mul, add_zero, ← s.period] at d
  have p : Price 1.8 ((s.p t).q true x - s.flat.q true x) :=
    (s.ok.fleet.near t).Q true x 0
  have w : |(s.p t).q true x - s.flat.q true x| ≤ 0.5*s.b.pitch := by
    kgrow [p, s.pitch, s.ticks.pitch_pos]
  refine ⟨_, a.mul s.beats, ?_⟩
  rw [Ticks.center, abs_le]
  exact ⟨by karith [(abs_le.mp w).1, (abs_le.mp d).1, s.range.2*s.ticks.pitch_pos,
    s.ticks.pitch_pos], by karith [(abs_le.mp w).2, (abs_le.mp d).2, s.range.2*s.ticks.pitch_pos,
    s.ticks.pitch_pos]⟩

end Scene
end Porch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
