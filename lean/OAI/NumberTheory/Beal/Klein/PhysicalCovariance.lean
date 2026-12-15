module

public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.Lattice
import OAI.NumberTheory.Beal.Klein.Map
import OAI.NumberTheory.Beal.Klein.PhysicalPackTactic
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein

open Mat Pack

/-! ### Congruence and dual transformations -/

/-- Congruence by X, with weight g. -/
private def cong (X : Mat ℝ) (g : ℝ) (M : Mat ℝ) :=
  (X.transpose * M * X).scale g

private def dual (X : Mat ℝ) (g : ℝ) (w : Vec ℝ) :=
  (X.transpose.mulVec w).scale g

section
variable (X : Mat ℝ) (g t : ℝ) (M : Mat ℝ) (v w : Vec ℝ)

private lemma dual_dot :
    (dual X g v).dot w = g * v.dot (X.mulVec w) := by
  rw [dual, Vec.scale_dot, dot_mulVec]

private lemma cong_apply :
    (cong X g M).mulVec v = dual X g (M.mulVec (X.mulVec v)) := by
  simp [cong, dual, scale_mulVec, ← mulVec_mulVec]

private lemma cross_dual :
    X.mulVec ((dual X g v).cross (dual X t w)) =
      (v.cross w).scale (g*t*X.det) := by
  rw [dual, dual, Vec.scale_cross, Vec.cross_scale, mulVec_cross, adj_transpose,
    transpose_transpose, mulVec_scale, mulVec_scale, mulVec_mulVec, mul_adj_self, scale_mulVec,
    one_mulVec, Vec.scale_scale, Vec.scale_scale, mul_assoc]

private lemma sandwich :
    X * (cong X g M).adj * X.transpose =
      M.adj.scale (g^2 * X.det^2) := by
  rw [cong, adj_scale, adj_mul, adj_mul, mul_scale, scale_mul, ← mul_assoc, mul_adj_self,
    scale_mul, scale_mul, one_mul, mul_assoc, adj_mul_self, mul_scale, det_transpose,
    mul_one, scale_scale, scale_scale]
  congr 1
  ring

private lemma adj_dual :
    X.mulVec ((cong X g M).adj.mulVec (dual X t w)) =
      (M.adj.mulVec w).scale (t * (g^2 * X.det^2)) := by
  rw [dual, mulVec_scale, mulVec_scale, mulVec_mulVec, mulVec_mulVec, sandwich,
    scale_mulVec, Vec.scale_scale]

private lemma dot_left (A B C : Mat ℝ) :
    (A * B).transpose.dot C = A.transpose.dot (B * C) := by
  quartic_pack (mat A ++ mat B ++ mat C) ⟨[.slot 9, .slot 9, .slot 9], 256⟩

private lemma dot_right (A B C : Mat ℝ) :
    (A * B).transpose.dot C = B.transpose.dot (C * A) := by
  quartic_pack (mat A ++ mat B ++ mat C) ⟨[.slot 9, .slot 9, .slot 9], 256⟩

private lemma dot_scale (A B : Mat ℝ) (s : ℝ) :
    A.dot (B.scale s) = s * A.dot B := by
  simp [dot, Vec.dot_scale, mul_add]

private lemma scale_dot (A B : Mat ℝ) (s : ℝ) :
    (A.scale s).dot B = s * A.dot B := by
  simp [dot, Vec.scale_dot, mul_add]

private lemma mixed_det (N : Mat ℝ) :
    (cong X g M).adj.transpose.dot (cong X g N) =
      g^3 * X.det^2 * M.adj.transpose.dot N := by
  change (cong X g M).adj.transpose.dot ((X.transpose * N * X).scale g) = _
  rw [dot_scale, ← dot_right, ← dot_left, sandwich, transpose_scale, scale_dot]
  ring

private lemma vec_ext {a b : Vec ℝ} (h : ∀ v, a.dot v = b.dot v) : a = b := by
  ext
  · simpa [Vec.dot] using h .e1
  · simpa [Vec.dot] using h .e2
  · simpa [Vec.dot] using h .e3

private lemma mat_ext {A B : Mat ℝ} (h : ∀ v, A.mulVec v = B.mulVec v) : A = B := by
  ext1
  · simpa using h .e1
  · simpa using h .e2
  · simpa using h .e3

end

/-! ### Quartic tensor under basis change -/

namespace Form

/- Packing plan for the key tensor identity.
Variables are A (tensor), u,v (vectors), X (column-major), g (scalar).
Each output entry is checked separately. On a monomial, let e be the
matrix of exponents for X.

* Row sums of e are given by the index counts of the A-entry in that
  monomial: e.g., xxyz gives (2,1,1).
* Column sums are determined by which u and v entries it uses (and which
  output entry we are checking).

Thus after packing A,u,v (linear groups), we only need to pack the upper
left 2×2 block of X. Moreover we only need radix 3, not 5: with the row
and column totals fixed, each exponent's spread is at most 2. Certify
using that twice an entry minus the row sum minus the column sum has
spread at most 4.
-/

private def tensorPlan : Plan :=
  -- 4 minus x, y counts respectively
  let x := [0,1,1,2,2,2,3,3,3,3,4,4,4,4,4]
  let y := [4,3,4,2,3,4,1,2,3,4,0,1,2,3,4]
  let cu := [0,1,1,0,1,1]
  let cv := [1,0,1,1,0,1]
  let cw := [1,1,0,1,1,0]
  let z := fun n => List.replicate n 0
  ⟨[.slot 15, .slot 3, .slot 3,
    .place 2 2 (x ++ cu), .place 2 2 (y ++ cu), skip (z 15 ++ cu ++ [1,1]),
    .place 2 2 (x ++ cv), .place 2 2 (y ++ cv), skip (z 15 ++ cv ++ z 3 ++ [1,1]),
    skip (x ++ z 6 ++ [1,0,0,1]), skip (y ++ z 6 ++ [0,1,0,0,1]),
    skip (z 15 ++ cw ++ z 6 ++ [1,1]), skip []], 4096⟩

private def changeBasis (A : Form ℝ) (X : Mat ℝ) (g : ℝ) :=
  (A.pull X).scale g

section
variable (A : Form ℝ) (X : Mat ℝ) (g : ℝ) (u v : Vec ℝ)

private lemma pair_change :
    (A.changeBasis X g).pair u v =
      cong X g (A.pair (X.mulVec u) (X.mulVec v)) := by
  quartic_pack (form A ++ vec u ++ vec v ++ mat X ++ [g]) tensorPlan

private lemma eval_change (w x : Vec ℝ) :
    (A.changeBasis X g).eval u v w x =
      g * A.eval (X.mulVec u) (X.mulVec v) (X.mulVec w) (X.mulVec x) := by
  rw [eval, pair_change, cong_apply, dual_dot, eval]

private lemma q_eval :
    A.q u = A.eval u u u u / 2 := by
  quartic_pack (vec u ++ form A) ⟨[deg 4, deg 4, skip [1,1], .slot 15], 512⟩

private lemma q_change :
    (A.changeBasis X g).q u = g * A.q (X.mulVec u) := by
  rw [q_eval, q_eval, eval_change, mul_div_assoc]

private lemma pull_change (Y : Mat ℝ) :
    (A.changeBasis X g).pull Y = A.changeBasis (X*Y) g := by
  rw [pull]
  simp only [q_change, eval_change]
  rfl

private lemma pull_scalar (r : ℝ) :
    A.pull (Mat.scale r 1) = A.scale (r^4) := by
  quartic_pack (form A ++ [r]) ⟨[.slot 15, skip []], 16⟩

private lemma change_scale (r : ℝ) :
    A.changeBasis (X.scale r) g = (A.changeBasis X g).scale (r^4) := by
  simpa only [pull_scalar, mul_scale, mul_one] using
    (A.pull_change X g (Mat.scale r 1)).symm

private lemma scale_scale (r : ℝ) :
    (A.scale g).scale r = A.scale (r*g) := by
  simp [scale, map, mul_assoc]

private lemma scale_inj {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (scale r) := by
  apply Function.LeftInverse.injective (g := scale r⁻¹)
  intro B
  rw [scale_scale, inv_mul_cancel₀ hr]
  simp [scale, map]

end

/-! ### Covariants -/

section
variable {R : Type} [CommRing R]

private def contractVec (A : Form R) (S : Mat R) (u : Vec R) : Vec R :=
  (A.partials u).map (fun P => -(S.dot P))

private def contract (A : Form R) (S : Mat R) : Mat R :=
  ⟨A.contractVec S .e1, A.contractVec S .e2, A.contractVec S .e3⟩

/-- Contract the tensor against minus adjugate of M. -/
private def N (A : Form R) (u : Vec R) : Mat R :=
  A.contract (A.M u).adj.transpose

private def d (A : Form R) (u : Vec R) : Vec R := (A.M u).mulVec u

-- At volume 1, kCol is 3k, wCol is 3w.
private def kCol (A : Form R) (u : Vec R) : Vec R := (A.M u).adj.mulVec (A.g3 u)

private def wCol (A : Form R) (u : Vec R) : Vec R := (A.d u).cross (A.g3 u)

private def extra (A : Form R) (u : Vec R) : Vec R := (A.N u).adj.mulVec (A.d u)

-- At volume 1, 9l. (The two terms separately covariant.)
private def lCol (A : Form R) (u : Vec R) : Vec R :=
  (A.extra u).scale (-1) + u.scale (-351*A.q u*A.h u)

end

section
variable (A : Form ℝ) (X : Mat ℝ) (g : ℝ) (u : Vec ℝ)

private lemma contract_apply (S : Mat ℝ) :
    (A.contract S).mulVec u = A.contractVec S u := by
  quartic_pack (form A ++ mat S ++ vec u) ⟨[.slot 15, .slot 9, .slot 3], 512⟩

private lemma contract_dot (S : Mat ℝ) (v : Vec ℝ) :
    ((A.contract S).mulVec u).dot v = -(S.dot (A.pair u v)) := by
  quartic_pack (form A ++ mat S ++ vec u ++ vec v) ⟨[.slot 15, .slot 9, .slot 3, .slot 3], 512⟩

private lemma M_change :
    (A.changeBasis X g).M u = cong X g (A.M (X.mulVec u)) :=
  pair_change ..

private lemma h_change :
    (A.changeBasis X g).h u = g^3 * X.det^2 * A.h (X.mulVec u) := by
  rw [h, h, M_change, cong, det_scale, det_mul, det_mul, det_transpose]
  ring

private lemma d_change :
    (A.changeBasis X g).d u = dual X g (A.d (X.mulVec u)) := by
  rw [d, M_change, cong_apply, d]

private lemma N_change :
    (A.changeBasis X g).N u = cong X (g^3*X.det^2) (A.N (X.mulVec u)) := by
  refine mat_ext (fun v => vec_ext (fun w => ?_))
  rw [cong_apply, dual_dot, N, N, contract_dot, contract_dot,
    M_change, pair_change, mixed_det, mul_neg]

private lemma g3_eq : A.g3 u = (A.N u).mulVec u :=
  (A.contract_apply u _).symm

private lemma g3_change :
    (A.changeBasis X g).g3 u = dual X (g^3*X.det^2) (A.g3 (X.mulVec u)) := by
  rw [g3_eq, N_change, cong_apply, g3_eq]

private lemma kCol_change :
    X.mulVec ((A.changeBasis X g).kCol u) =
      (A.kCol (X.mulVec u)).scale (g^5 * X.det^4) := by
  rw [kCol, M_change, g3_change, adj_dual, kCol]
  congr 1
  ring

private lemma wCol_change :
    X.mulVec ((A.changeBasis X g).wCol u) =
      (A.wCol (X.mulVec u)).scale (g^4 * X.det^3) := by
  rw [wCol, d_change, g3_change, cross_dual, wCol]
  congr 1
  ring

private lemma extra_change :
    X.mulVec ((A.changeBasis X g).extra u) =
      (A.extra (X.mulVec u)).scale (g^7 * X.det^6) := by
  rw [extra, N_change, d_change, adj_dual, extra]
  congr 1
  ring

private lemma t9_change :
    (A.changeBasis X g).t9 u = g^8 * X.det^6 * A.t9 (X.mulVec u) := by
  have eqn (B : Form ℝ) (v : Vec ℝ) : B.t9 v = (B.g3 v).dot (B.kCol v) := rfl
  rw [eqn, eqn, g3_change, dual_dot, kCol_change, Vec.dot_scale]
  ring

end

/-! ### Integral formulas -/

section
variable {R S : Type} [CommRing R] [CommRing S] {f : R → S} (H : IsMap f)
  (A : Form R) (u : Vec R)
include H

private lemma d_map :
    (A.d u).map f = (A.map f).d (u.map f) := by
  simp only [d, H.mulVec, H.M]

private lemma contractVec_map (B : Mat R) :
    (A.contractVec B u).map f = (A.map f).contractVec (B.map f) (u.map f) := by
  simp only [contractVec, ← H.partials]
  simp only [Vec.map, H.neg, H.mat_dot]

private lemma N_map :
    (A.N u).map f = (A.map f).N (u.map f) := by
  unfold N contract
  rw [Mat.map]
  simp only [contractVec_map H, map_transpose, H.adj, H.M]
  simp [Vec.e1, Vec.e2, Vec.e3, Vec.map, H.zero, H.one]

private lemma kCol_map :
    (A.kCol u).map f = (A.map f).kCol (u.map f) := by
  simp only [kCol, H.mulVec, H.g3, H.adj, H.M]

private lemma wCol_map :
    (A.wCol u).map f = (A.map f).wCol (u.map f) := by
  simp only [wCol, H.cross, d_map H, H.g3]

private lemma lCol_map :
    (A.lCol u).map f = (A.map f).lCol (u.map f) := by
  simp only [lCol, extra, H.vec_add, H.vec_scale, H.mul, H.neg, H.ofNat, H.one, H.q, H.h,
    H.mulVec, H.adj, N_map H, d_map H]

end

end Form

/-! ### Specializing to the Klein tensor -/

namespace Phys

private lemma tensor_q (v : Vec ℝ) : tensor.q v = q v := by
  quartic_pack (vec v) (ternary 4 32)

private lemma tensor_h (v : Vec ℝ) : delta^2 * tensor.h v = h v := by
  quartic_pack (vec v) (ternary 6 32)

private lemma tensor_t (v : Vec ℝ) : delta^6 * tensor.t9 v = 9 * t v := by
  quartic_pack (vec v) (ternary 14 64)

private lemma tensor_k (v : Vec ℝ) :
    (tensor.kCol v).scale (delta^4) = (k v).scale 3 := by
  quartic_pack (vec v) (ternary 9 64)

private lemma tensor_w (v : Vec ℝ) :
    (tensor.wCol v).scale (delta^3) = (w v).scale 3 := by
  quartic_pack (vec v) (ternary 8 64)

private lemma tensor_l (v : Vec ℝ) :
    ((tensor.extra v).scale (delta^6)).scale (-1) +
      v.scale (-351 * q v * h v) = (l v).scale 9 := by
  quartic_pack (vec v) (ternary 11 64)

public theorem eval_model {X : Mat ℝ} {g} {A} (m : Model X g A) (u : Vec ℝ) :
    A.q u = g * q (X.mulVec u) ∧
    A.h u = g^3 * X.vol^2 * h (X.mulVec u) ∧
    A.t9 u = 9 * g^8 * X.vol^6 * t (X.mulVec u) := by
  change tensor.changeBasis X g = A at m
  rw [← m, Form.q_change, Form.h_change, Form.t9_change, tensor_q, ← vol_mul_delta]
  refine ⟨rfl, ?_, ?_⟩
  · rw [← tensor_h]; ring
  · calc
      _ = g^8 * X.vol^6 * (delta^6 * tensor.t9 (X.mulVec u)) := by ring
      _ = _ := by rw [tensor_t]; ring

public theorem changeModel {X Y P : Mat ℝ} {r g : ℝ} {A B}
    (nr : r ≠ 0) (rel : X * P = Y.scale r)
    (m : Model X 1 A) (coeffs : (A.pull P).scale g = B.scale (r^4)) :
    Model Y g B := by
  change tensor.changeBasis X 1 = A at m
  change tensor.changeBasis Y g = B
  apply Form.scale_inj (pow_ne_zero 4 nr)
  rw [← coeffs, ← m, Form.pull_change, rel, ← Form.change_scale,
    Form.changeBasis, Form.changeBasis, Form.scale_scale, mul_one]

public theorem frameQ {L : Mat ℝ} {A : Form ℤ} {v}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v) :
    InQ L (k v) ∧ InQ L (w v) ∧ InQ L (l v) := by
  obtain ⟨u,rfl⟩ := hv
  have det := det_of_vol vol
  have H := IsMap.intCast ℝ
  change tensor.changeBasis L 1 = A.map Int.cast at m
  refine ⟨⟨3, by decide, A.kCol u, ?_⟩, ⟨3, by decide, A.wCol u, ?_⟩,
    ⟨9, by decide, A.lCol u, ?_⟩⟩ <;> unfold Vec.cast
  · rw [Form.kCol_map H, ← m, Form.kCol_change, det]
    simp [tensor_k]
  · rw [Form.wCol_map H, ← m, Form.wCol_change, det]
    simp [tensor_w]
  · rw [Form.lCol_map H, ← m, Form.lCol, mulVec_add, mulVec_scale, mulVec_scale,
      Form.extra_change, Form.q_change, Form.h_change, det]
    simp only [one_pow, one_mul, tensor_q, tensor_h, tensor_l, Int.cast_ofNat]

end Phys
end OAI.NumberTheory.Beal.Klein
