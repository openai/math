module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint
import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Bounds

/-!
# Radix matrices and actions
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape C04 Filter OAI.NumberTheory.HeckeWeil.AR

variable {x y : DI} {s t : ℝ}

lemma di_induct {P : DI → Prop} (hx : 0 ≤ x) (zero : P 0)
    (step : ∀ p s y, 0 ≤ s → 0 ≤ y → P y → P (Finsupp.single p s + y)) : P x :=
  IndexLegal.induction (DI.legal_iff (G := fun _ => True) |>.mpr ⟨hx, by simp⟩)
    zero (fun y p s hy _ _ hs _ ih => by rw [add_comm]; exact step p s y hs.le hy.nonneg ih)

lemma combined_pos (x : DI) (i : ℕ) : 0 < combined x i :=
  Finset.prod_pos fun _ _ => Modulus.pos ..

lemma combined_ne (x : DI) :
    ∀ᶠ i in limFilter, (combined x i : KB) ≠ 0 :=
  .of_forall fun i => Nat.cast_ne_zero.mpr (combined_pos x i).ne'

lemma combined_zero (i : ℕ) : combined 0 i = 1 := by simp [combined]

lemma combined_single (p s i) : combined (Finsupp.single p s) i = (radix p s).val i :=
  Finsupp.prod_single_index (h := fun p s => (radix p s).val i) (radix_zero ..)

lemma combined_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ i in limFilter, combined (x+y) i = combined x i * combined y i := by
  let S := x.support ∪ y.support
  have h : ∀ᶠ i in limFilter, ∀ p ∈ S,
      (radix p (x p + y p)).val i = (radix p (x p)).val i * (radix p (y p)).val i :=
    (eventually_all_finset S).mpr fun p _ => eventually_radix_add p (hx p) (hy p)
  filter_upwards [h] with i hi
  have aux (z : DI) (hz : z.support ⊆ S) :
      combined z i = ∏ p ∈ S, (radix p (z p)).val i :=
    Finsupp.prod_of_support_subset z hz (fun p s => (radix p s).val i) (fun _ _ => radix_zero ..)
  rw [aux _ Finsupp.support_add, aux _ Finset.subset_union_left, aux _ Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl hi

namespace IMat
variable {M : WeightPlan} {K : NF} {d e : Dim M}

lemma digits_zero : digitsMat d 0 = one d := by
  simp [digitsMat, combined_zero, scalar_one]

lemma digits_single (p s) : digitsMat d (Finsupp.single p s) = radixMat d p s := by
  simp [digitsMat, combined_single, radixMat]

lemma digits_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ i in limFilter,
      digitsMat d (x+y) i = (digitsMat d x).mul (digitsMat d y) i := by
  filter_upwards [combined_add hx hy] with i hi
  rw [digitsMat, digitsMat, digitsMat, scalar_mul_scalar]
  simp [scalar, hi]

lemma small_radix (p) (hs : 0 ≤ s) : (radixMat d p s).Small K s := by
  apply small_scalar
  · exact .of_forall fun _ => ⟨natCast_mem .., isIntegral_natCast _⟩
  · intro ε hε
    have := (radix p s).growth
    rw [width_radix p hs] at this
    filter_upwards [this ε hε] with i hi σ
    rwa [map_natCast, Complex.norm_natCast]

lemma small_digits (hx : 0 ≤ x) : (digitsMat d x).Small K (DI.wt x) := by
  refine di_induct (P := fun x => (digitsMat d x).Small K (DI.wt x)) hx ?_ ?_
  · rw [digits_zero, map_zero]
    exact small_one
  · intro p s y hs hy ih
    rw [map_add, DI.wt_single]
    apply Small.congr (h := (digits_add (Finsupp.single_nonneg.mpr hs) hy).mono
      (fun _ h => h.symm))
    rw [digits_single]
    exact (small_radix p hs).mul ih

lemma full_digits (x : DI) : (digitsMat d x).Full :=
  full_scalar (combined_ne x)

lemma full_radix (p s) : (radixMat d p s).Full := by
  rw [← digits_single]
  exact full_digits _

lemma digits_comm (x) (A : IMat d e) :
    (digitsMat d x).mul A = A.mul (digitsMat e x) :=
  scalar_comm _ A

lemma radix_comm (p s) (A : IMat d e) :
    (radixMat d p s).mul A = A.mul (radixMat e p s) :=
  scalar_comm _ A

end IMat

variable (T : First) {d e : Dim T.M} {w u r v : ℝ}

lemma dig_zero (d : Dim T.M) (w u) : T.dig d 0 w u = T.drop d w u := by
  rw [dig, IMat.digits_zero, drop]

lemma dig_single (d : Dim T.M) (p s w u) :
    T.dig d (Finsupp.single p s) w u = T.rad d p s w u := by
  rw [dig, IMat.digits_single, rad]

lemma rad_zero (d : Dim T.M) (p w u) : T.rad d p 0 w u = T.drop d w u := by
  rw [← T.dig_single, Finsupp.single_zero, T.dig_zero]

section Comp
variable [Act T]

lemma mat_drop {A : IMat d e} (hA : A.Integral T.K) (hr : 0 ≤ r) (hu : r ≤ u)
    (z : T.L d w) :
    (T.drop e u r).map ((T.mat A w u).map z) = (T.mat A w r).map z := by
  rw [drop, T.mat_comp hA (IMat.small_one.mono (sub_nonneg.mpr hu)) hr, IMat.mul_one]

lemma drop_mat {A : IMat d e} (hA : A.Small T.K (u-r)) (hr : 0 ≤ r) (z : T.L d w) :
    (T.mat A u r).map ((T.drop d w u).map z) = (T.mat A w r).map z := by
  rw [drop, T.mat_comp IMat.integral_one hA hr, IMat.one_mul]

lemma drop_drop (hr : 0 ≤ r) (hu : r ≤ u) (z : T.L d w) :
    (T.drop d u r).map ((T.drop d w u).map z) = (T.drop d w r).map z :=
  T.mat_drop IMat.integral_one hr hu z

lemma dig_add (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hu : r + DI.wt y ≤ u)
    (z : T.L d w) :
    (T.dig d (x+y) w r).map z = (T.dig d y u r).map ((T.dig d x w u).map z) := by
  unfold dig
  rw [T.mat_comp (IMat.small_digits hx).toIntegral ((IMat.small_digits hy).mono (by linarith)) hr,
    T.mat_congr (IMat.digits_add hx hy)]

lemma rad_add (p) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : r+t ≤ u)
    (z : T.L d w) :
    (T.rad d p (s+t) w r).map z = (T.rad d p t u r).map ((T.rad d p s w u).map z) := by
  simp only [← T.dig_single, Finsupp.single_add]
  exact T.dig_add (Finsupp.single_nonneg.mpr hs) (Finsupp.single_nonneg.mpr ht) hr
    (by simpa using hu) z

lemma mat_dig_comm {A : IMat d e} (hA : A.Small T.K (v-r)) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hu : r + DI.wt x ≤ u) (z : T.L d w) :
    (T.dig e x u r).map ((T.mat A w u).map z) =
      (T.mat A v r).map ((T.dig d x w v).map z) := by
  unfold dig
  rw [T.mat_comp hA.toIntegral ((IMat.small_digits hx).mono (by linarith)) hr,
    T.mat_comp (IMat.small_digits hx).toIntegral hA hr, IMat.digits_comm]

lemma mat_rad_comm {A : IMat d e} (hA : A.Small T.K (v-r)) (p) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hu : r+s ≤ u) (z : T.L d w) :
    (T.rad e p s u r).map ((T.mat A w u).map z) =
      (T.mat A v r).map ((T.rad d p s w v).map z) := by
  simp only [← T.dig_single]
  exact T.mat_dig_comm hA (Finsupp.single_nonneg.mpr hs) hr (by simpa using hu) z

end Comp

section Epi
variable [Drawing T]

lemma epi_dig (d : Dim T.M) (hx : 0 ≤ x) (hu : 0 ≤ u) (hw : u + DI.wt x ≤ w) :
    (T.dig d x w u).Epi :=
  T.epi_mat ((IMat.small_digits hx).mono (by linarith)) (IMat.full_digits x) hu
    (by linarith [DI.wt_nonneg hx])

lemma epi_rad (d : Dim T.M) (p) (hs : 0 ≤ s) (hu : 0 ≤ u) (hw : u+s ≤ w) :
    (T.rad d p s w u).Epi := by
  rw [← T.dig_single]
  exact T.epi_dig d (Finsupp.single_nonneg.mpr hs) hu (by simpa using hw)

lemma dig_paint (hx : 0 ≤ x) {B : Box} (hu : B.mass ≤ u) (hw : u + DI.wt x ≤ w)
    (g) {P : ℝ → Row d} (hP : Portrait T.K B.h P) :
    (T.dig d x w u).map (T.paint w B g P) = T.paint u B g P :=
  T.map_paint_scalar ((IMat.small_digits hx).mono (by linarith)) (combined_ne x)
    hu (by linarith [DI.wt_nonneg hx]) g hP

lemma rad_paint (p) (hs : 0 ≤ s) {B : Box} (hu : B.mass ≤ u) (hw : u+s ≤ w)
    (g) {P : ℝ → Row d} (hP : Portrait T.K B.h P) :
    (T.rad d p s w u).map (T.paint w B g P) = T.paint u B g P := by
  rw [← T.dig_single]
  exact T.dig_paint (Finsupp.single_nonneg.mpr hs) hu (by simpa using hw) g hP

end Epi

lemma subsingleton_L [Act T] (d : Dim T.M) (hw : w ≤ 0) : Subsingleton (T.L d w) := by
  apply subsingleton_of_bot_eq_top
  apply eq_of_len_eq bot_le
  rw [len_bot, len_top, T.total_L, max_eq_right hw, mul_zero]

lemma ker_drop_same [Act T] (d : Dim T.M) (w) : (T.drop d w w).ker = ⊥ := by
  rw [← T.map_drop_same (T.drop d w w).ker, Pull.map_ker]

lemma len_ker_drop [Act T] [Drawing T] (d : Dim T.M) (hu : 0 ≤ u) (hw : u ≤ w) :
    len (T.drop d w u).ker = T.factor d * (w-u) := by
  rw [(T.epi_drop d hu hw).len_ker, T.total_L_of_nonneg d (hu.trans hw),
    T.total_L_of_nonneg d hu, mul_sub]

end OAI.NumberTheory.BSD.RADCOM.First
