module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Porch.Porch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Coffer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan

/-!
# Third derivative bounds for the porch

Estimate `ride` at the centered launch point by literal formula,
using the arc and chain rule APIs. No use of geodesic evolution
except via the black-box endpoint estimate in `Fresh`. Several
arguments (e.g. the longitude) need not be bounded economically;
we track their derivatives in a separate class of jets.

We have a very large power available. For accounting use a
**depth** d for each estimate: arithmetic operations (and also
arbitrary compositions) typically cost one level up from the
maximum depth of the inputs. The total allowed depth is 1024;
we won't need anything like that much.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Porch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped KArith
open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ Arch Filter
open scoped FastAdd Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-! ## Paying by depth -/

structure Bank where
  B : K
  big : 100 ≤ B

namespace Bank

variable (w : Bank) {n : ℕ}

def cap (n : ℕ) := w.B ^ (2^(4*n) : ℕ)

lemma cap_zero : w.cap 0 = w.B := pow_one _

lemma one_le : 1 ≤ w.B := by karith [w.big]
lemma pos : 0 < w.B := zero_lt_one.trans_le w.one_le
lemma inverse_pos : 0 < w.B⁻¹ := inv_pos.mpr w.pos

lemma mono : Monotone w.cap := fun _ _ h =>
  pow_le_pow_right₀ w.one_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 4 h))

lemma base : w.B ≤ w.cap n := w.cap_zero ▸ w.mono (Nat.zero_le n)

lemma hundred : 100 ≤ w.cap n := w.big.trans w.base

lemma one : 1 ≤ w.cap n := w.one_le.trans w.base

lemma nonneg : 0 ≤ w.cap n := zero_le_one.trans w.one

lemma step (n k : ℕ) (c : K) (hk : k < 16) (hc : c ≤ 100) :
    c * (w.cap n)^k ≤ w.cap (n+1) := calc
  _ ≤ w.cap n * (w.cap n)^k :=
    mul_le_mul_of_nonneg_right (hc.trans w.hundred) (pow_nonneg w.nonneg _)
  _ ≤ (w.cap n)^16 := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ w.one hk
  _ = _ := by
    unfold cap
    rw [← pow_mul, Nat.mul_succ 4 n, pow_add]
    rfl

lemma sum (n : ℕ) : w.cap n + w.cap n ≤ w.cap (n+1) := by
  karith [w.step n 1 2 (by decide) (by karith)]

end Bank

/-! ## Two types of jets

We assume the same three foundation APIs for all the auxiliary lemmas
(where convenient).
-/
set_option linter.unusedSectionVars false

variable {X A D : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]

/-- Bounds on the first three derivatives but not necessarily the value. -/
structure Tall (w : Bank) (x : X) (n : ℕ) (f : X → A) : Prop where
  hol : HolAt f x
  cost : Bounded3 (w.cap n) f x

/-- Bounds including the value. -/
structure Short (w : Bank) (x : X) (n : ℕ) (f : X → A) : Prop where
  box : Coffer 1 f x (w.cap n)

variable [ArcTheory] [ElemTheory] [GenericTheory]
variable {w : Bank} {x : X} {n m : ℕ} {f : X → A}

lemma Tall.pad (h : Tall w x n f) (e : n ≤ m) : Tall w x m f :=
  ⟨h.hol, fun k b v a => (h.cost k b v a).trans (w.mono e)⟩

lemma Short.pad (h : Short w x n f) (e : n ≤ m) : Short w x m f :=
  ⟨h.box.mono (w.mono e)⟩

lemma Short.congr {g : X → A} (h : Short w x n f) (e : f =ᶠ[nhdsZ x] g) :
    Short w x n g :=
  ⟨h.box.congr e⟩

lemma Short.tall (h : Short w x n f) : Tall w x n f := by
  refine ⟨h.box.hol, ?_⟩
  rintro k ⟨a,b⟩ v hv
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl
  · rw [iterZ_one]
    exact h.box.coin.dif_unit ((size_apply_le v 0).trans hv)
  · exact h.box.coin.iter_unit hv
  · exact (h.box.third v hv).trans_eq (mul_one _)

lemma Tall.shorten (h : Tall w x n f) (b : size (f x) ≤ w.cap n) :
    Short w x n f :=
  ⟨le_rfl, w.one,
    Coin.of_unit h.hol b (fun _ hv => h.cost.one hv) (h.cost 2 (by decide)),
    fun v hv => (h.cost 3 (by decide) v hv).trans_eq (mul_one _).symm⟩

lemma Tall.base (w : Bank) (h : HolAt f x) (d : Bounded3 w.B f x) :
    Tall w x 0 f := ⟨h, by rw [w.cap_zero]; exact d⟩

namespace Tall

lemma comp {g : A → D} (k : Tall w (f x) m g) (h : Tall w x n f) :
    Tall w x (max m n + 1) (fun y => g (f y)) := by
  have d := Bounded3.comp h.hol k.hol (h.pad (le_max_right m n)).cost
    (k.pad (le_max_left m n)).cost (le_trans (by karith) w.hundred)
  have e := w.step (max m n) 10 1 (by decide) (by karith)
  rw [one_mul] at e
  exact ⟨k.hol.comp h.hol, fun i a v b => (d i a v b).trans e⟩

lemma const (w : Bank) (x : X) (a : A) : Tall w x 0 (fun _ => a) := by
  refine ⟨.const a, ?_⟩
  rintro (_|n) ⟨b,_⟩ v _
  · cases b
  · rw [iterZ_const_succ, size_zero]
    exact w.nonneg

lemma id (w : Bank) (x : X) : Tall w x 0 (fun y => y) := by
  refine ⟨.id, ?_⟩
  rintro k ⟨a,b⟩ v hv
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl
  · rw [iterZ_one, difZ_id]
    exact ((size_apply_le v 0).trans hv).trans w.one
  · simp only [ZoomCalc.iterZ_two, difZ_id, difZ_const, size_zero]
    exact w.nonneg
  · simp only [ZoomCalc.iterZ_three, difZ_id, difZ_const, size_zero]
    exact w.nonneg

lemma apply {ι : Type} [Finite ι] {f : X → ι → A} (h : Tall w x n f) (i : ι) :
    Tall w x n (fun y => f y i) := by
  refine ⟨h.hol.apply i, fun k a v b => ?_⟩
  rw [h.hol.iterZ_apply]
  exact (size_apply_le _ i).trans (h.cost k a v b)

lemma pi {ι : Type} [Finite ι] [Nonempty ι] {f : X → ι → A}
    (h : ∀ i, Tall w x n (fun y => f y i)) : Tall w x n f := by
  have H := holAt_pi_iff.mpr fun i => (h i).hol
  refine ⟨H, fun k a v b => size_pi_le_iff.mpr fun i => ?_⟩
  rw [← H.iterZ_apply]
  exact (h i).cost k a v b

lemma fst {f : X → A × D} (h : Tall w x n f) :
    Tall w x n (fun y => (f y).1) := by
  refine ⟨h.hol.fst, fun k a v b => ?_⟩
  rw [h.hol.iterZ_fst]
  exact (size_fst_le _).trans (h.cost k a v b)

lemma pair {g : X → D} (h : Tall w x n f) (r : Tall w x m g) :
    Tall w x (max n m) (fun y => (f y, g y)) := by
  refine ⟨h.hol.pair r.hol, fun k a v b => ?_⟩
  rw [h.hol.iterZ_pair r.hol]
  exact size_prod_le ((h.pad (le_max_left ..)).cost k a v b)
    ((r.pad (le_max_right ..)).cost k a v b)

lemma neg (h : Tall w x n f) : Tall w x n (fun y => -f y) := by
  refine ⟨h.hol.neg, fun k a v b => ?_⟩
  rw [h.hol.iterZ_neg, size_neg]
  exact h.cost k a v b

lemma add {g : X → A} (h : Tall w x n f) (r : Tall w x m g) :
    Tall w x (max n m + 1) (fun y => f y + g y) := by
  refine ⟨h.hol.add r.hol, fun k a v b => ?_⟩
  rw [h.hol.iterZ_add r.hol]
  exact ((size_add_le ..).trans (add_le_add
    ((h.pad (le_max_left ..)).cost k a v b)
    ((r.pad (le_max_right ..)).cost k a v b))).trans (w.sum _)

lemma scale {c : K} (h : Tall w x n f) (b : |c| ≤ w.B) :
    Tall w x (n+1) (fun y => c • f y) := by
  refine ⟨(HolAt.const _).smul h.hol, fun k a v hv => ?_⟩
  rw [h.hol.iterZ_const_smul, size_smul]
  have r := w.step n 2 1 (by decide) (by karith)
  rw [one_mul, pow_two] at r
  exact (mul_le_mul (b.trans w.base) (h.cost k a v hv) (size_nonneg _) w.nonneg).trans r

end Tall

namespace Short

lemma comp {g : A → D} (k : Short w (f x) m g) (h : Tall w x n f) :
    Short w x (max m n + 1) (fun y => g (f y)) :=
  (k.tall.comp h).shorten
    (k.box.coin.val.trans (w.mono ((le_max_left ..).trans (Nat.le_succ _))))

lemma const (w : Bank) (x : X) {a : A} (h : size a ≤ w.B) :
    Short w x 0 (fun _ => a) :=
  ⟨.const le_rfl w.one (h.trans w.base)⟩

lemma scalar (w : Bank) (x : X) {a : K} (h : |a| ≤ w.B) :
    Short w x 0 (fun _ => a) :=
  ⟨.scalar le_rfl w.one (h.trans w.base)⟩

lemma zero (w : Bank) (x : X) : Short w x 0 (fun _ => (0 : K)) :=
  scalar w x (abs_zero.trans_le w.pos.le)

lemma one (w : Bank) (x : X) : Short w x 0 (fun _ => (1 : K)) :=
  scalar w x (abs_one.trans_le w.one_le)

lemma apply {ι : Type} [Finite ι] {f : X → ι → A} (h : Short w x n f) (i : ι) :
    Short w x n (fun y => f y i) :=
  ⟨h.box.apply i⟩

lemma pi {ι : Type} [Finite ι] [Nonempty ι] {f : X → ι → A}
    (h : ∀ i, Short w x n (fun y => f y i)) : Short w x n f :=
  ⟨.pi fun i => (h i).box⟩

lemma neg (h : Short w x n f) : Short w x n (fun y => -f y) :=
  ⟨h.box.neg⟩

lemma add {g : X → A} (h : Short w x n f) (r : Short w x m g) :
    Short w x (max n m + 1) (fun y => f y + g y) :=
  ⟨((h.pad (le_max_left n m)).box.add
    (r.pad (le_max_right n m)).box).mono (w.sum _)⟩

lemma sub {g : X → A} (h : Short w x n f) (r : Short w x m g) :
    Short w x (max n m + 1) (fun y => f y - g y) :=
  (h.add r.neg).congr (.of_forall fun _ => (sub_eq_add_neg ..).symm)

lemma smul {g : X → K} (r : Short w x m g) (h : Short w x n f) :
    Short w x (max m n + 1) (fun y => g y • f y) := by
  have b := w.step (max m n) 2 8 (by decide) (by karith)
  rw [pow_two, ← mul_assoc] at b
  exact ⟨((r.pad (le_max_left m n)).box.smul (h.pad (le_max_right m n)).box).mono b⟩

end Short

/-! ## Scalar arithmetic -/

section Scalar
variable {s t : X → K}

lemma Tall.short (h : Tall w x n s) (b : |s x| ≤ w.B) : Short w x n s :=
  h.shorten ((size_k _).trans_le (b.trans w.base))

namespace Short

lemma val (h : Short w x n s) : |s x| ≤ w.cap n :=
  (size_k _).symm.trans_le h.box.coin.val

lemma mul (h : Short w x n s) (r : Short w x m t) :
    Short w x (max n m + 1) (fun y => s y * t y) :=
  h.smul r

lemma sq (h : Short w x n s) :
    Short w x (n+1) (fun y => s y ^ 2) := by
  simpa only [pow_two,max_self] using h.mul h

lemma inv (h : Short w x n s) (z : w.B⁻¹ ≤ |s x|) :
    Short w x (n+1) (fun y => (s y)⁻¹) := by
  have p := abs_pos.mp (w.inverse_pos.trans_le z)
  have q : |(s x)⁻¹| ≤ w.cap n := by
    rw [abs_inv]
    exact (inv_le_inv₀ (w.inverse_pos.trans_le z) w.inverse_pos |>.mpr z).trans
      ((inv_inv _).trans_le w.base)
  refine ⟨(h.box.inv w.one p q).mono ?_⟩
  karith [w.step n 7 30 (by decide) (by karith)]

lemma div (h : Short w x n s) (r : Short w x m t) (z : w.B⁻¹ ≤ t x) :
    Short w x (max n (m+1) + 1) (fun y => s y / t y) :=
  ⟨(h.mul (r.inv (z.trans (le_abs_self _)))).box.div_mul⟩

lemma sqrt (h : Short w x n s) (z : w.B⁻¹ ≤ K.sqrt (s x)) :
    Short w x (n+1) (fun y => K.sqrt (s y)) := by
  have p := K.sqrt_pos.mp (w.inverse_pos.trans_le z)
  have q : K.sqrt (s x) ≤ w.cap n := by
    rw [K.sqrt_le_left w.nonneg]
    exact (le_abs_self _).trans (h.val.trans (le_self_pow₀ w.one (by decide)))
  have r : w.B⁻¹ ≤ 2*K.sqrt (s x) := by karith [z,w.inverse_pos]
  have e := (inv_le_inv₀ (w.inverse_pos.trans_le r) w.inverse_pos |>.mpr r)
  rw [inv_inv] at e
  refine ⟨(h.box.sqrt w.one p q (e.trans w.base)).mono ?_⟩
  karith [w.step n 8 60 (by decide) (by karith)]

lemma sqrt' (h : Short w x n s) (z : w.B⁻¹ ≤ s x) :
    Short w x (n+1) (fun y => K.sqrt (s y)) := by
  apply h.sqrt
  have p : (w.B⁻¹)^2 ≤ w.B⁻¹ := by
    rw [pow_two]
    exact mul_le_of_le_one_right w.inverse_pos.le (inv_le_one_of_one_le₀ w.one_le)
  exact (K.sqrt_sq w.inverse_pos.le).symm.trans_le (K.sqrt_mono (p.trans z))

end Short

lemma Tall.sin (h : Tall w x n s) :
    Short w x (n+1) (fun y => K.sin (s y)) := by
  have hp : Short w (s x) 0 K.sin := ⟨(Coffer.sine le_rfl _).mono w.one⟩
  simpa only [Nat.zero_max] using hp.comp h

lemma Tall.cos (h : Tall w x n s) :
    Short w x (n+1) (fun y => K.cos (s y)) := by
  have hp : Short w (s x) 0 K.cos := ⟨(Coffer.cosine le_rfl _).mono w.one⟩
  simpa only [Nat.zero_max] using hp.comp h

namespace Short

lemma of_deriv {g g' : K → K} {a : K} (hg : HolAt g a)
    (hv : |g a| ≤ w.cap n)
    (hd : ∀ y, HasDifZ g y 1 (g' y))
    (k : Short w a n g') :
    Short w a n g := by
  have e := Eventually.of_forall (f := nhdsZ a) hd
  refine ⟨.of_deriv le_rfl w.one ?_ k.box.coin e⟩
  exact Coin.of_scalar hg e (k.tall.hol.hasDifZ 1) hv k.val
    ((size_k _).symm.trans_le (k.box.coin.dif_unit ((size_k _).trans_le abs_one.le)))

lemma arctan (h : Short w x n s) :
    Short w x (n+4) (fun y => K.arctan (s y)) := by
  have a : Short w (s x) n (fun y => y) :=
    ((Tall.id w _).pad (Nat.zero_le n)).shorten h.box.coin.val
  have r := (one w _).add a.sq
  rw [Nat.zero_max] at r
  have z : w.B⁻¹ ≤ |1+(s x)^2| :=
    (inv_le_one_of_one_le₀ w.one_le).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _))
  have k := of_deriv (holAt_arctan _)
    ((K.abs_arctan_le_abs _).trans ((h.pad (Nat.le_add_right n 3)).val))
    (fun y => (hasDifZ_arctan y 1).congr_value (one_div _)) (r.inv z)
  have d := k.comp h.tall
  rw [max_eq_left (Nat.le_add_right n 3)] at d
  exact d

end Short
end Scalar

/-! ## Vectors and matrices -/

namespace Short

lemma dot {i : ℕ} {s t : X → Fin i → K} (h : Short w x n s)
    (r : Short w x m t) (d : i ≤ 4) :
    Short w x (max n m + 1) (fun y => s y ⬝ᵥ t y) := by
  have hi : (Fintype.card (Fin i) : K) ≤ 4 := by
    rw [Fintype.card_fin, ← Nat.cast_ofNat]
    exact Nat.cast_le.mpr d
  refine ⟨((h.pad (le_max_left n m)).box.dot (r.pad (le_max_right n m)).box
    (by karith) hi).mono ?_⟩
  karith [w.step (max n m) 2 32 (by decide) (by karith)]

local notation "Mat" => Matrix (Fin 4) (Fin 4) K
variable {s t : X → Mat}

lemma mat
    (h : ∀ i j, Short w x n (fun y => s y i j)) : Short w x n s :=
  pi (f := fun y i j => s y i j) fun i => pi (h i)

lemma row (h : Short w x n s) (i : Fin 4) : Short w x n (fun y => s y i) :=
  apply (f := fun y i j => s y i j) h i

lemma transpose (h : Short w x n s) : Short w x n (fun y => (s y)ᵀ) :=
  mat fun i j => (h.row j).apply i

lemma mv {v : X → Fin 4 → K} (h : Short w x n s) (r : Short w x m v) :
    Short w x (max n m + 1) (fun y => s y *ᵥ v y) :=
  pi fun i => (h.row i).dot r le_rfl

lemma mm (h : Short w x n s) (r : Short w x m t) :
    Short w x (max n m + 1) (fun y => s y * t y) :=
  mat fun i j => (h.row i).dot (r.transpose.row j) le_rfl

/-! For the inversion we can specialize to the depth-12 inputs we need. -/

lemma minor (h : Short w x 12 s) (i j : Fin 3 → Fin 4) :
    Short w x 19 (fun y => ((s y).submatrix i j).det) := by
  have e (a b) := (h.row (i a)).apply (j b)
  have r (a b c d r p) := ((e a b).mul (e c d)).mul (e r p)
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  exact (((((r 0 0 1 1 2 2).sub (r 0 0 1 2 2 1)).sub (r 0 1 1 0 2 2)).add
    (r 0 1 1 2 2 0)).add (r 0 2 1 0 2 1)).sub (r 0 2 1 1 2 0)

lemma parity (w : Bank) (x : X) (n : ℕ) : Short w x 0 (fun _ => (-1 : K)^n) :=
  scalar w x (by rw [abs_pow, abs_neg, abs_one, one_pow]; exact w.one_le)

lemma adj (h : Short w x 12 s) : Short w x 20 (fun y => (s y).adjugate) := by
  refine mat (fun i j => ?_)
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact (parity w x _).mul (h.minor _ _)

lemma det (h : Short w x 12 s) : Short w x 23 (fun y => (s y).det) := by
  have e (j : Fin 4) :=
    ((parity w x j).mul ((h.row 0).apply j)).mul (h.minor Fin.succ j.succAbove)
  refine ((((e 0).add (e 1)).add (e 2)).add (e 3)).congr (.of_forall fun y => ?_)
  symm
  exact (Matrix.det_succ_row_zero (s y)).trans (Fin.sum_univ_four _)

lemma inverse (h : Short w x 12 s) (z : w.B⁻¹ ≤ |(s x).det|) :
    Short w x 25 (fun y => (s y)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.det.inv z).smul h.adj

end Short

section Pack
variable {i j : ℕ} {a b c d : X → A}

lemma Tall.four (ha : Tall w x n a) (hb : Tall w x m b)
    (hc : Tall w x i c) (hd : Tall w x j d) :
    Tall w x (max (max n m) (max i j)) (fun y => vec4 (a y) (b y) (c y) (d y)) := by
  apply Tall.pi
  intro r
  fin_cases r
  · exact ha.pad ((le_max_left ..).trans (le_max_left ..))
  · exact hb.pad ((le_max_right ..).trans (le_max_left ..))
  · exact hc.pad ((le_max_left ..).trans (le_max_right ..))
  · exact hd.pad ((le_max_right ..).trans (le_max_right ..))

lemma Short.four (ha : Short w x n a) (hb : Short w x m b)
    (hc : Short w x i c) (hd : Short w x j d) :
    Short w x (max (max n m) (max i j)) (fun y => vec4 (a y) (b y) (c y) (d y)) := by
  apply Short.pi
  intro r
  fin_cases r
  · exact ha.pad ((le_max_left ..).trans (le_max_left ..))
  · exact hb.pad ((le_max_right ..).trans (le_max_left ..))
  · exact hc.pad ((le_max_left ..).trans (le_max_right ..))
  · exact hd.pad ((le_max_right ..).trans (le_max_right ..))

lemma Short.three (ha : Short w x n a) (hb : Short w x m b) (hc : Short w x i c) :
    Short w x (max (max n m) i) (fun y => vec3 (a y) (b y) (c y)) := by
  apply Short.pi
  intro r
  fin_cases r
  · exact ha.pad ((le_max_left ..).trans (le_max_left ..))
  · exact hb.pad ((le_max_right ..).trans (le_max_left ..))
  · exact hc.pad (le_max_right ..)

end Pack

/-! ## Socket calculation -/

open Geod DSL

namespace Short

lemma packVec {s : X → Launch K} {t : X → K} (h : Short w x n s)
    (r : Short w x m t) : Short w x (max n m) (fun y => Geod.pack (s y) (t y)) := by
  apply pi
  intro i
  fin_cases i
  · exact (h.apply 0).pad (le_max_left ..)
  · exact (h.apply 1).pad (le_max_left ..)
  · exact (h.apply 2).pad (le_max_left ..)
  · exact r.pad (le_max_right ..)

lemma root {d : X → Socket K}
    (E : Short w x 12 (fun y => (d y).E)) (g : Short w x 12 (fun y => (d y).g))
    (k : Short w x 12 (fun y => (d y).k))
    (eE : w.B⁻¹ ≤ |(d x).E.det|) (eg : w.B⁻¹ ≤ |(d x).g.det|)
    (eb : w.B⁻¹ ≤ (d x).b) (ed : w.B⁻¹ ≤ (d x).delta) :
    Short w x 36 (fun y => (d y).root) := by
  have Et := (E.inverse eE).transpose
  have u := g.inverse eg
  have z : Short w x 0 (fun _ => (0 : Launch K)) :=
    pi (fun _ => zero w x)
  have P : Short w x 26 (fun y => (d y).P) :=
    Et.mv (k.packVec (zero w x))
  have N : Short w x 26 (fun y => (d y).n) :=
    Et.mv (z.packVec (one w x))
  have A : Short w x 28 (fun y => (d y).a) :=
    N.dot (u.mv N) le_rfl
  have B : Short w x 28 (fun y => (d y).b) :=
    (N.dot (u.mv P) le_rfl).neg
  have C : Short w x 28 (fun y => (d y).c) :=
    P.dot (u.mv P) le_rfl
  have D : Short w x 30 (fun y => (d y).delta) :=
    B.sq.sub (A.mul C)
  have c := C.div (B.add (D.sqrt' ed)) (eb.trans
    (le_add_of_nonneg_right (K.sqrt_nonneg _)))
  simp only [Socket.root_def]
  exact P.add (c.smul N)

end Short

/-! ## Cost of the launches -/

open Silo Stave Stage

lemma three (w : Bank) (q : K4) : Short w q 0 (fun _ => (3 : K)) :=
  Short.scalar w q ((abs_of_pos (by karith)).trans_le (by karith [w.big]))

namespace Fresh

variable [Grain] {k : Keel K} {d : Ledger K} {q : K4} {lam : K}
  (h : Fresh k d q lam w.B)
include h

lemma spinCost : Short w q 0 (fun _ => k.spin) :=
  Short.scalar w q ((abs_of_pos (w.inverse_pos.trans_le h.spin.1)).trans_le
    (h.spin.2.trans w.one_le))

lemma radiusFee : Short w q 1 (fun y => k.spin * y 2) :=
  h.spinCost.mul (((Tall.id w q).apply 2).short h.radial)

open AxK in
lemma polar_data :
    Tall w q 4 k.anchor ∧ Short w q 4 (fun y => polarJac (k.pier y)) := by
  have z : Tall w q 0 (fun y => k.pier y 1) := (Tall.id w q).apply 1
  have u : Tall w q 0 (fun y => k.pier y 3) := Tall.const w q (k.σ*k.lat)
  have r : Short w q 2 (fun y => k.pier y 2) :=
    (three w q).add h.radiusFee
  have s := u.sin
  have c := u.cos
  have t := z.sin
  have b := z.cos
  constructor
  · have X := r.mul (c.mul b)
    have Y := r.mul (c.mul t)
    have Z := r.mul s
    apply Tall.pi
    intro i
    fin_cases i
    · exact ((Tall.id w q).apply 0).pad (by decide)
    · exact X.tall.pad (by decide)
    · exact Y.tall.pad (by decide)
    · exact Z.tall.pad (by decide)
  · have Z := Short.zero w q
    have h0 := Short.four (Short.one w q) Z Z Z
    have h1 := Short.four Z ((r.neg.mul c).mul t) (c.mul b) ((r.neg.mul s).mul b)
    have h2 := Short.four Z ((r.mul c).mul b) (c.mul t) ((r.neg.mul s).mul t)
    have h3 := Short.four Z Z s (r.mul c)
    exact Short.four h0 h1 h2 h3

lemma basePoint :
    Tall w q 4 (fun y => (k.guide d).q (k.label y).1) := by
  simp only [k.point d]
  exact h.polar_data.1

lemma basis :
    Short w q 5 (fun y => (k.socket d y).E) := by
  obtain ⟨A,a,e⟩ := h.ready.frame
  change Short w q 5 (fun y => (k.guide d).frame (k.label y).1)
  simp only [e,k.oval_label]
  exact h.polar_data.2.mm (Short.const w q a)

lemma metric :
    Short w q 5 (fun y => (k.socket d y).g) :=
  ((Tall.base w h.ready.hol h.ready.cost).shorten (h.ready.metric.trans w.base)).comp
    (f := fun y => (k.guide d).q (k.label y).1) h.basePoint

lemma angle : Short w q 3 (fun y => k.angle d (k.label y).1) := by
  obtain ⟨c,v,μ,f,hc,hm,hf,e⟩ := h.turns
  have e' (x) : Short w x 0 f :=
    (Tall.base w (hf x).2.1 (hf x).2.2).short (hf x).1
  have p := Tall.id w q
  have y := Tall.four (Tall.const w q v) ((p.apply 0).scale hm) (p.apply 1) (p.apply 2)
  exact ((Short.scalar w q hc).mul ((e' _).comp y)).congr (.of_forall fun z => (e z).symm)

lemma diff : Short w q 0 (fun _ => k.diff) := by
  have p : Grain.p ≤ 1 := Grain.tiny.trans (div_le_one_of_le₀
    (one_le_pow₀ (by norm_num)) (pow_nonneg (by norm_num) _))
  have h1 : (reserve : K) ≤ 1 :=
    (K.real_strictMono.monotone (pow_le_one₀ Grain.pos.le p)).trans_eq (map_one K.real)
  exact Short.scalar w q ((abs_of_pos k.diff_pos).trans_le
    (by karith [k.diff_mem.2,h1,w.big]))

lemma gapCost : Short w q 3 (fun y => k.gap (k.label y).1) := by
  have c : Short w q 0 (fun _ => ((10 : K)^5)⁻¹) :=
    Short.scalar w q ((abs_of_pos (by karith)).trans_le (by karith [w.big]))
  refine (h.diff.add (h.radiusFee.mul c)).congr ?_
  -- The cutoff is inactive as the labels vary in a neighborhood.
  have hol : HolAt k.label q := ⟨0, fun _ hp _ => enc_arc _ _ hp⟩
  have clear : Keel.clear (k.label q).1 := Keel.clear_of_small h.ready.radial
  filter_upwards [hol.fst.contAtZ.tendsto.eventually (eventually_high_nhdsZ 0)] with y hy
  rw [k.gap_aim (fun z hz => clear z (disc_subset hy hz)), div_eq_mul_inv]

lemma restriction : Short w q 6 (fun y => (k.socket d y).k) := by
  have nine : Short w q 0 (fun _ => (9 : K)) :=
    Short.scalar w q ((abs_of_pos (by karith)).trans_le (by karith [w.big]))
  have gap := h.gapCost
  have tilt := (nine.mul h.diff).div gap h.ready.gap
  exact tilt.smul
    (Short.three (Short.one w q) ((Short.scalar w q h.pitch).add gap) h.angle)

lemma momentum : Short w q 36 (fun y => (k.socket d y).root) :=
  Short.root (d := k.socket d)
    (h.basis.pad (by decide)) (h.metric.pad (by decide)) (h.restriction.pad (by decide))
    h.ready.det h.ready.regular h.ready.b h.ready.delta

lemma launch : Tall w q 37 (fromLabel k d lam) := by
  have l := Short.scalar w q h.rate.2
  have p := (l.inv h.rate.1).smul h.momentum
  have t := ((Tall.id w q).apply 3).scale h.rate.2
  exact (h.basePoint.pair p.tall).pair t

lemma hereTall : Tall w q 38 (here k d lam) :=
  ((Tall.base w h.hol h.cost).comp h.launch).fst.fst

/-! ## Unwrap at the endpoint -/

lemma spatial : Short w q 38 (fun y => ksp (here k d lam y)) := by
  have a : Tall w q 38 (fun y => ksp (here k d lam y)) :=
    Tall.pi fun i => h.hereTall.apply i.succ
  exact a.shorten (h.space.trans w.base)

open AxK

lemma latitude_fee : Short w q 47 (fun y => latitude (here k d lam y)) := by
  have s := h.spatial
  have rho : Short w q 41 (fun y => cylrad (here k d lam y)) :=
    ((s.apply 0).sq.add (s.apply 1).sq).sqrt h.cyl
  exact ((s.apply 2).div rho h.cyl).arctan

lemma longitude_fee : Tall w q 47 (fun y => longitude (y 1) (here k d lam y)) := by
  have x := h.spatial.apply 0
  have y := h.spatial.apply 1
  have z := (Tall.id w q).apply 1
  have c := z.neg.cos
  have s := z.neg.sin
  have X : Short w q 40 (fun p => rot (-p 1) (here k d lam p) 1) :=
    (c.mul x).sub (s.mul y)
  have Y : Short w q 40 (fun p => rot (-p 1) (here k d lam p) 2) :=
    (s.mul x).add (c.mul y)
  exact z.add (Y.div X h.view).arctan.tall

lemma final_fee : Tall w q 47 (ride k d lam) := by
  have s := h.spatial
  have r : Short w q 40 (fun y => srad (here k d lam y)) :=
    (s.dot s (by decide)).sqrt h.radius
  have r' := (r.sub (three w q)).div h.spinCost h.spin.1
  exact Tall.four (h.hereTall.apply 0) h.longitude_fee r'.tall h.latitude_fee.tall

end Fresh

end

open ZoomCalc

public theorem provider [ArcTheory] [ElemTheory] [GenericTheory] : Theory where
  fees := by
    intro _ _ k d q lam B h
    have t := h.final_fee (w := ⟨B,h.big⟩)
    have e : Bank.cap ⟨B,h.big⟩ 1024 = B^power := by
      unfold Bank.cap power
      rw [show 4 * (1024 : ℕ) = 4096 from rfl]
    rw [← e]
    exact (t.pad (by decide : 47 ≤ 1024)).cost

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Porch.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Porch
