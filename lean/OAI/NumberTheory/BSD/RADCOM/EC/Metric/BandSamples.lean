module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandForward
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Sampling four inverse images

Take dyadic torsion with nonzero double.
For any four halves we use the triangular-power test matrix.
Its determinant is Vandermonde, bounded below via the chord identity.
Cost polynomial in the allowance from the forward estimate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Lattes

variable {E : Curve} {r : RP} {v : Abs r} {M : ℝ} {h : ℕ} {P T : E.Point KB}

structure Test (P : E.Point KB) (h : ℕ) : Prop where
  grid : P ∈ net E h
  double : (2:ℕ) • P ≠ 0

namespace Test

lemma ne (t : Test P h) : P ≠ 0 := fun e => t.double (by rw [e, smul_zero])

lemma neg (t : Test P h) : Test (-P) h :=
  ⟨(net ..).neg_mem t.grid, by simpa using t.double⟩

lemma child (t : Test T h) (e : (2:ℕ) • P = T) : Test P (h+1) := by
  refine ⟨?_, e.trans_ne t.ne⟩
  rw [net, mem_grid, show h+1+2 = h+2+1 by omega, pow_succ, mul_smul, e]
  exact t.grid

lemma exists_test (E : Curve) (h : ℕ) : ∃ P : E.Point KB, Test P h := by
  by_contra! no
  have le : E.grid 4 ≤ E.grid 2 := by
    intro P hp
    rw [mem_grid]
    by_contra hd
    exact no P ⟨E.grid_mono (pow_dvd_pow (2:ℕ) (show 2 ≤ h+2 by omega)) hp, hd⟩
  have := Fintype.card_le_of_injective _ (AddSubgroup.inclusion_injective le)
  rw [card_grid, card_grid] at this
  omega

lemma toProj_x (t : Test P h) : P.toProj.x = P.x := by
  rw [← Point.affine_xy t.ne]
  rfl

lemma toProj_y (t : Test P h) : P.toProj.y = P.y := by
  rw [← Point.affine_xy t.ne]
  rfl

lemma toProj_z (t : Test P h) : P.toProj.z = 1 := by
  rw [← Point.affine_xy t.ne]
  rfl

end Test

namespace Ready
variable (w : Ready E v M h)
include w

lemma low' (t : Test P h) : (E.greenV v P)⁻¹ ≤ M := w.low _ t.grid

lemma affine_x (t : Test P h) : v.abs P.x ≤ M^3 := by
  have := w.x P
  rw [Bound, t.toProj_x] at this
  have := (le_inv_mul_iff₀ (pow_pos (E.greenV_pos ..) _)).mpr this
  rw [← inv_pow, pow_one] at this
  rw [pow_succ]
  exact this.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (E.greenV_pos ..).le) (w.low' t) _) w.pos.le)

lemma delta_low (hp : P ∈ net E h) (hne : P ≠ 0) :
    M⁻¹ ≤ E.deltaV v P := by
  rw [← E.greenV_of_ne _ hne]
  exact (inv_le_comm₀ w.pos (E.greenV_pos ..)).mpr (w.low _ hp)

/-- Lose at most M^j when removing j powers of G at a test point. -/
lemma shrink (t : Test P h) {a : ℝ} {B : ℝ} (hb : 0 ≤ B) {d d' j : ℕ}
    (h₁ : d' ≤ d) (h₂ : d ≤ d'+j)
    (ha : E.greenV v P ^ d * a ≤ B) :
    E.greenV v P ^ d' * a ≤ M^j * B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h₁
  rw [Nat.add_comm, pow_add, mul_assoc] at ha
  have := (le_inv_mul_iff₀ (pow_pos (E.greenV_pos ..) _)).mpr ha
  rw [← inv_pow] at this
  exact this.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (inv_nonneg.mpr (E.greenV_pos ..).le)
      (w.low' t) _).trans (pow_le_pow_right₀ w.one (by omega))) hb)

lemma double_y (t : Test P h) : (M^5)⁻¹ ≤ v.abs (2 * P.y) := by
  rw [← mul_le_mul_iff_of_pos_right (pow_pos w.pos 4),
    pow_succ' M, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ w.pos.ne'), mul_one]
  have hd := w.delta_low ((net ..).nsmul_mem t.grid 2) t.double
  rw [E.deltaV_double, ← E.greenV_of_ne _ t.ne] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (E.greenV_pos ..).le (w.g _) _) (v.abs.nonneg _))

lemma sep (t : Test P h) (s : Test T h) (ne : P ≠ T) (ne' : P + T ≠ 0) :
    (M^6)⁻¹ ≤ v.abs (P.x - T.x) := by
  rw [← mul_le_mul_iff_of_pos_left (pow_pos w.pos 4),
      show (6:ℕ)=4+2 from rfl, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ w.pos.ne'), one_mul, ← inv_pow, sq]
  have hp := w.delta_low ((net ..).add_mem t.grid s.grid) ne'
  have hm := w.delta_low ((net ..).sub_mem t.grid s.grid) (sub_ne_zero.mpr ne)
  have := mul_le_mul hp hm (inv_nonneg.mpr w.pos.le) ((inv_pos.mpr w.pos).le.trans hp)
  rw [← E.deltaV_chord v t.ne s.ne, ← E.greenV_of_ne _ t.ne, ← E.greenV_of_ne _ s.ne] at this
  rw [show (4:ℕ)=2+2 from rfl, pow_add]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (v.abs.nonneg _))
  gcongr <;> first | exact (E.greenV_pos ..).le | exact w.g _

end Ready

open Matrix

/-- Triangular interpolation tests. -/
def shape (d i : ℕ) (x y : KB) : KB :=
  if i ≤ d%4 then x^i else x^i - 4*y*x^(i-1)

private def tri (d : ℕ) (y : KB) : Matrix (Fin 4) (Fin 4) KB :=
  1 - Matrix.of fun i j : Fin 4 => if d%4 < (j:ℕ) ∧ (i:ℕ)+1 = j then 4*y else 0

private lemma tri_det (d y) : (tri d y).det = 1 := by
  rw [det_of_isUpperTriangular]
  · simp [tri]
  · intro i j h
    change j < i at h
    have : (i:ℕ)+1 ≠ j := by omega
    simp [tri, this, ne_of_gt h]

private lemma det_shape (d : ℕ) (x : Fin 4 → KB) (y : KB) :
    (Matrix.of (fun j i : Fin 4 => shape d i (x j) y)).det =
      (vandermonde x).det := by
  conv => rhs; rw [← mul_one (vandermonde x).det, ← tri_det d y, ← det_mul]
  congr 1
  rw [tri, Matrix.mul_sub, Matrix.mul_one]
  ext j i
  simp only [Matrix.of_apply, Matrix.sub_apply, mul_apply, vandermonde_apply, shape]
  split
  · rename_i h
    simp [not_lt.mpr h]
  rename_i h
  let a : Fin 4 := ⟨i-1,by omega⟩
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [ite_eq_left ⟨by omega,by dsimp [a]; omega⟩, mul_comm (_ ^ (a:ℕ))]
  · intro b _ ne
    rw [ite_eq_right, mul_zero]
    exact fun hh => ne (Fin.ext (by dsimp [a]; omega))

private lemma det_le {A : Matrix (Fin 4) (Fin 4) KB} {B : Fin 4 → ℝ}
    (h : ∀ i j, v.abs (A i j) ≤ B j) :
    v.abs A.det ≤ archLoss r 24 * (∏ j, B j) := by
  rw [det_apply]
  rw [show (24:ℝ) = (Finset.univ : Finset (Equiv.Perm (Fin 4))).card by
    norm_num [Fintype.card_perm, Nat.factorial]]
  apply v.sum_le
  · exact Finset.prod_nonneg fun j _ => (v.abs.nonneg _).trans (h 0 j)
  intro σ _
  have : v.abs (∏ i, A (σ i) i) ≤ ∏ j, B j := by
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => v.abs.nonneg _) (fun _ _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e]

private lemma cramer_le (w : Ready E v M h)
    {A : Matrix (Fin 4) (Fin 4) KB} {z : Fin 4 → KB} {B : ℝ}
    (ha : ∀ i j, v.abs (A i j) ≤ M^16)
    (hd : (M^96)⁻¹ ≤ v.abs A.det)
    (hz : ∀ i, v.abs ((A *ᵥ z) i) ≤ B) (j) :
    v.abs (z j) ≤ M^145 * B := by
  let b (i) := if i=j then B else M^16
  have hc : ∀ k i, v.abs (A.updateCol j (A *ᵥ z) k i) ≤ b i := by
    intro k i
    by_cases hi : i = j
    · subst i; simpa [b] using hz k
    · simpa [b, hi] using ha k i
  have hm := det_le hc
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul] at hm
  have eb : (∏ i, b i) = M^48 * B := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      Finset.prod_congr rfl (g := fun _ => M^16) (fun _ hi => ite_eq_right (Finset.mem_erase.mp hi).1),
      Finset.prod_const, ← pow_mul]
    simp [b]
  rw [eb] at hm
  rw [show (145:ℕ) = 96 + (1+48) by rfl, pow_add, mul_assoc,
    ← inv_mul_le_iff₀ (pow_pos w.pos _), pow_add, pow_one, mul_assoc]
  exact (mul_le_mul_of_nonneg_right hd (v.abs.nonneg _)).trans
    (hm.trans (mul_le_mul_of_nonneg_right w.arch
      (mul_nonneg (pow_nonneg w.pos.le _) ((v.abs.nonneg _).trans (hz j)))))

private lemma prod_low (w : Ready E v M h) (k : ℕ) {s : Finset (Fin 4)} {f : Fin 4 → KB}
    (hf : ∀ i ∈ s, (M^k)⁻¹ ≤ v.abs (f i)) :
    (M^(k*4))⁻¹ ≤ v.abs (∏ i ∈ s, f i) := by
  rw [map_prod]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (pow_nonneg w.pos.le _)) hf)
  rw [Finset.prod_const, inv_pow, pow_mul]
  exact inv_anti₀ (pow_pos (pow_pos w.pos _) _)
    (pow_le_pow_right₀ (one_le_pow₀ w.one) (by simpa using Finset.card_le_univ s))

lemma Ready.shape_le (w : Ready E v M h) {x y : KB}
    (hx : v.abs x ≤ M^3) (hy : v.abs y ≤ M^3)
    (d : ℕ) (i : Fin 4) :
    v.abs (shape d i x y) ≤ M^16 := by
  have bx : w.Bound 0 0 x 3 := by simpa [Bound]
  have by' : w.Bound 0 0 y 3 := by simpa [Bound]
  have p : w.Bound 0 0 (x^(i:ℕ)) 15 := (bx.pow i).as (by simp) (by omega)
  have q : w.Bound 0 0 (4*y*x^((i:ℕ)-1)) 15 := by
    have c := w.num 0 (show 4 ≤ 24 by decide)
    rw [Nat.cast_ofNat] at c
    exact ((c.mul by').mul (bx.pow _)).as (by simp) (by omega)
  have : w.Bound 0 0 (shape d i x y) 16 := by
    unfold shape
    split
    · exact p.mono (by decide)
    · exact p.sub q
  simpa [Bound]

lemma Ready.interpolate (w : Ready E v M (h+1)) (t : Test T h)
    (d : ℕ) {z : Fin 4 → KB} {B : ℝ}
    (hz : ∀ P : E.Point KB, (2:ℕ) • P = T →
      v.abs (∑ i : Fin 4, shape d (i:ℕ) P.x T.x * z i) ≤ B) (i) :
    v.abs (z i) ≤ M^145 * B := by
  obtain ⟨Q,hQ⟩ := E.nsmul_surjective (show 0 < 2 by decide) T
  let f : Fin 4 ≃ E.grid 2 := (Fintype.equivFinOfCardEq (card_grid E 2)).symm
  let P j := Q + (f j).val
  have ep (j) : (2:ℕ) • P j = T := by
    rw [smul_add, hQ, E.mem_grid.mp (f j).property, add_zero]
  have tp (j) := t.child (ep j)
  apply cramer_le w (A := Matrix.of fun j (k : Fin 4) => shape d k (P j).x T.x)
  · exact fun j k => w.shape_le (w.affine_x (tp j))
      ((w.lower (Nat.le_succ h)).affine_x t) d k
  · rw [det_shape, det_vandermonde]
    refine prod_low w 24 fun j _ => prod_low w 6 fun k hk => ?_
    refine w.sep (tp k) (tp j) ?_ ?_
    · intro e
      exact (Finset.mem_Ioi.mp hk).ne'
        (f.injective (Subtype.ext (add_left_cancel e)))
    · intro e
      apply t.double
      have := congrArg ((2:ℕ) • ·) e
      rwa [smul_add, ep, ep, smul_zero, ← two_nsmul] at this
  · exact fun j => hz _ (ep j)

end OAI.NumberTheory.BSD.RADCOM.Curve.Lattes
