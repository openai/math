module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace

/-!
# Square isomorphism for twice theta

The biquadratic matrix factors as the outer product of the coordinate
pairs for the sum and difference, times a unit. This gives an explicit
square isomorphism. The unit is 1 if either argument is zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {E : Curve}

namespace Proj

variable {R : Type} [CommRing R]

private theorem outer {x y : Bool → R} {M : Bool → Bool → R}
    (hx : ∃ i, IsUnit (x i))
    (hcol : ∀ j, ∃ c, ∀ i, M i j = x i * c)
    (hrow : ∀ i, ∃ d, ∀ j, M i j = y j * d)
    (hprim : ∃ j i, IsUnit (M i j)) :
    ∃ u : Rˣ, ∀ i j, M i j = ↑u * (x i * y j) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨d,hd⟩ := hrow k
  let a := ↑hk.unit⁻¹ * d
  have he (i j) : M i j = a * (x i * y j) := by
    obtain ⟨c,hc⟩ := hcol j
    have e : c = a * y j := by
      apply hk.mul_left_cancel
      rw [← hc, hd, ← mul_assoc]
      unfold a
      rw [← mul_assoc, hk.mul_val_inv, one_mul, mul_comm]
    rw [hc, e, mul_left_comm]
  obtain ⟨j,i,hij⟩ := hprim
  rw [he] at hij
  exact ⟨(isUnit_of_mul_isUnit_left hij).unit, he⟩

variable [IsLocalRing R] [E.Smooth R] (P Q : E.Proj R)

theorem sqFactor_exists :
    ∃ u : Rˣ, ∀ i j, (P.col Q j).pair i =
      ↑u * ((P+Q).kum.pair i * (P-Q).kum.pair j) := by
  apply outer (M := fun i j => (P.col Q j).pair i) (P+Q).kum_prim
    (y := (P-Q).kum.pair) _ _ (exists_col_prim P Q)
  · intro j
    obtain ⟨c,hc⟩ := addRel P Q j
    exact ⟨c, fun i => by rw [hc, Kum.scale_pair]⟩
  · intro i
    obtain ⟨d,hd⟩ := addRel P (-Q) i
    refine ⟨d, fun j => ?_⟩
    rw [← col_neg_pair, hd, Kum.scale_pair, sub_eq_add_neg]

/-- Unit multiplier in the biquadratic matrix law. -/
def sqFactor : Rˣ := (sqFactor_exists P Q).choose

theorem col_pair (i j) :
    (P.col Q j).pair i =
      (P.sqFactor Q : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j) :=
  (sqFactor_exists P Q).choose_spec i j

theorem sqFactor_eq {u : Rˣ}
    (h : ∀ i j, (P.col Q j).pair i =
      (u : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j)) :
    P.sqFactor Q = u := by
  obtain ⟨i,hi⟩ := (P+Q).kum_prim
  obtain ⟨j,hj⟩ := (P-Q).kum_prim
  apply Units.ext
  apply (hi.mul hj).mul_right_cancel
  rw [← col_pair, h]

@[simp] theorem sqFactor_zero : P.sqFactor 0 = 1 :=
  sqFactor_eq _ _ fun i j => by simp [col_zero]

theorem sqFactor_comm : P.sqFactor Q = Q.sqFactor P :=
  sqFactor_eq _ _ fun i j => by
    rw [col_comm, col_pair, add_comm P, ← neg_sub Q P, pair_neg]

@[simp] theorem zero_sqFactor : (0 : E.Proj R).sqFactor P = 1 := by
  rw [sqFactor_comm, sqFactor_zero]

@[simp] theorem sqFactor_neg : P.sqFactor (-Q) = P.sqFactor Q :=
  sqFactor_eq _ _ fun i j => by
    rw [col_neg_pair, col_pair, sub_neg_eq_add, ← sub_eq_add_neg,
      mul_comm ((P+Q).kum.pair j)]

theorem square_xx :
    (P.sqFactor Q : R) * ((P+Q).x * (P-Q).x) =
      Kum.g (E.a : R) E.b P.kum Q.kum :=
  (P.col_pair Q false false).symm

theorem square_xu :
    (P.sqFactor Q : R) * ((P+Q).x * (P-Q).z ^ 2) =
      Kum.h (E.a : R) E.b P.kum Q.kum - 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair Q false true).symm

theorem square_ux :
    (P.sqFactor Q : R) * ((P+Q).z ^ 2 * (P-Q).x) =
      Kum.h (E.a : R) E.b P.kum Q.kum + 2 * ((P.y * P.z) * (Q.y * Q.z)) :=
  (P.col_pair Q true false).symm

theorem square_uu :
    (P.sqFactor Q : R) * ((P+Q).z ^ 2 * (P-Q).z ^ 2) =
      (P.x * Q.z ^ 2 - Q.x * P.z ^ 2)^2 :=
  (P.col_pair Q true true).symm

theorem dup_x :
    (P.sqFactor P : R) * (P+P).x =
      P.x^4 - 2 * E.a * P.x^2 * P.z^4 -
        8 * E.b * P.x * P.z^6 + (E.a : R)^2 * P.z^8 := by
  have h := P.square_xx P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.g, kum_x, kum_u]
  ring

theorem dup_u :
    (P.sqFactor P : R) * (P+P).z ^ 2 = 4 * (P.y * P.z)^2 := by
  have h := P.square_ux P
  rw [sub_self, x_zero, mul_one] at h
  rw [h, Kum.h, kum_x, kum_u]
  linear_combination -2 * P.z^2 * P.eqn

end Proj

open CategoryTheory AG AG.Space

variable {A : Type} [CommRing A] {Y : Space A}

def sk (E : Curve) (A : Type) [CommRing A] (i : Bool) : (E.X A).Fn :=
  fun _ P => P.kum.pair i

@[simp] theorem sk_apply (i) {R : LR A} (P : E.X A R) :
    E.sk A i P = P.kum.pair i := rfl

theorem sk_mem (E : Curve) (A : Type) [CommRing A] (i) :
    E.sk A i ∈ (2 • E.theta A).sects := by
  cases i
  · exact E.sx_mem A
  · exact Line.pow_mem (E.sz_mem A) 2

def kumMatrix (p q : Y ⟶ E.X A) (i j : Bool) : Y.Fn :=
  fun _ y => ((p y).col (q y) j).pair i

@[simp] theorem kumMatrix_apply (p q : Y ⟶ E.X A) (i j) {R : LR A} (y : Y R) :
    kumMatrix p q i j y = ((p y).col (q y) j).pair i := rfl

theorem kumMatrix_mem (p q : Y ⟶ E.X A) (i j) :
    kumMatrix p q i j ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q).sects := by
  rw [Line.mem_sects_grid]
  intro ι R S g y
  let P := fun k => p (y k)
  let Q := fun k => q (y k)
  rw [kumMatrix_apply, p.natural, q.natural, Line.add_act, Line.nsmul_act, Line.nsmul_act]
  have e := congrArg (fun K => K.pair i) (Proj.grid_col g P Q j)
  rw [Kum.map_pair, Kum.scale_pair] at e
  have he : (Kum.pi fun k => (P k).col (Q k) j).pair i =
      fun k => kumMatrix p q i j (y k) :=
    funext fun _ => Kum.pi_pair ..
  rw [← he, e]
  change ((Proj.grid g P).col (Proj.grid g Q) j).pair i =
    (((Proj.gridFactor g P)⁻¹ ^ 4 * (Proj.gridFactor g Q)⁻¹ ^ 4 : Sˣ) : S) * _
  rw [mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, inv_pow, ← mul_inv, Units.inv_mul, mul_one]

private theorem factor_mem {L M : Line Y} {v : Y.Fn}
    (h : ∀ {R} (y : Y R), ∃ s ∈ L.sects, IsUnit (s y) ∧ v * s ∈ M.sects) :
    v ∈ (M-L).sects := by
  have e : M = (M-L)+L := (sub_add_cancel ..).symm
  intro R t
  obtain ⟨s,hs,hu,hv⟩ := h (Y.map t.grid t.x)
  rw [e] at hv
  change IsUnit (t.tgt s) at hu
  apply hu.mul_right_cancel
  rw [← map_mul, hv t, Line.add_act, map_mul, hs t, Units.val_mul, mul_mul_mul_comm]

variable [E.Smooth A]

def sqFactor (p q : Y ⟶ E.X A) : Y.Fn :=
  fun _ y => (p y).sqFactor (q y)

@[simp] theorem sqFactor_apply (p q : Y ⟶ E.X A) {R : LR A} (y : Y R) :
    sqFactor p q y = (p y).sqFactor (q y) := rfl

theorem sqFactor_isUnit (p q : Y ⟶ E.X A) : IsUnit (sqFactor p q) := by
  rw [Fn.isUnit_iff]
  exact fun y => Units.isUnit _

theorem sqFactor_mem (p q : Y ⟶ E.X A) :
    sqFactor p q ∈
      (4 • (E.theta A).pull p + 4 • (E.theta A).pull q -
       (2 • (E.theta A).pull (p+q) + 2 • (E.theta A).pull (p-q))).sects := by
  apply factor_mem
  intro R y
  obtain ⟨i,hi⟩ := ((p+q) y).kum_prim
  obtain ⟨j,hj⟩ := ((p-q) y).kum_prim
  rw [← Line.pull_nsmul, ← Line.pull_nsmul]
  refine ⟨_, Line.mul_mem
    (Line.comap_mem _ (p+q) (E.sk_mem A i))
    (Line.comap_mem _ (p-q) (E.sk_mem A j)), hi.mul hj, ?_⟩
  have e :
      sqFactor p q * ((p+q).comap (E.sk A i) * (p-q).comap (E.sk A j)) =
        kumMatrix p q i j :=
    Fn.ext _ _ fun x => ((p x).col_pair (q x) i j).symm
  rw [e]
  exact kumMatrix_mem ..

theorem dupFactor_mem (p : Y ⟶ E.X A) :
    sqFactor p p ∈
      (8 • (E.theta A).pull p - 2 • (E.theta A).pull (p+p)).sects := by
  rw [show (8:ℕ) = 4+4 from rfl, add_nsmul]
  simpa using sqFactor_mem p p

end OAI.NumberTheory.BSD.RADCOM.Curve
