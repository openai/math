module

public import OAI.NumberTheory.Beal.Edwards.Spec

import OAI.NumberTheory.Beal.Edwards.Bounds
import OAI.NumberTheory.Beal.Edwards.Lift
import OAI.NumberTheory.Beal.Tactic.PackedRing
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Descent to a small obstruction (see Form for context/credits)

* Call a frame (P,Q) in the physical real plane "good" if its determinant
  is ±1, the binary form Z is integral in this frame (with our polar
  convention), and some point of its lattice (with coprime coordinates)
  gives a target solution under (Z,Y).
* A target solution lifts to a physical point P, and our formulas with
  rotated gradients allow us to embed P into a good frame.
* Reduce (shorten) this frame preserving goodness.
* The reduced frame gives an obstruction in the sense of Spec.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

noncomputable section

/-- Frame goodness. -/
structure Good (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  integral : ∃ v : Form ℤ, v.map Int.cast = polar P Q
  hit : ∃ m n z y : ℤ, IsCoprime m n ∧ Bad z y ∧
    Z (add (dil m P) (dil n Q)) = z ∧ Y (add (dil m P) (dil n Q)) = y

lemma dil_one (P : Point) : dil 1 P = P := by
  ext <;> exact one_mul _

lemma integral_of_scales {v : Form ℝ} {s t : ℤ} {v₁ v₂ : Form ℤ}
    (cp : IsCoprime s t) (hs : v₁.map Int.cast = v.scale s)
    (ht : v₂.map Int.cast = v.scale t) :
    ∃ w : Form ℤ, w.map Int.cast = v := by
  have claim (i : Slot) : ∃ z : ℤ, (z:ℝ) = v.get i := by
    have e₁ := congrArg (·.get i) hs
    have e₂ := congrArg (·.get i) ht
    simp only [Form.get_map, Form.get_scale] at e₁ e₂
    obtain ⟨a, b, e⟩ := (cp.pow : IsCoprime (s^i.deg) (t^i.deg))
    refine ⟨a * v₁.get i + b * v₂.get i, ?_⟩
    have ee := congrArg (Int.cast (R := ℝ)) e
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one] at ee
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, e₁, e₂,
      ← mul_assoc, ← mul_assoc, ← add_mul, ee, one_mul]
  refine ⟨Form.ofFn (fun i => (claim i).choose), Form.ext fun i => ?_⟩
  rw [Form.get_map, Form.get_ofFn]
  exact (claim i).choose_spec

lemma good_partner {P : Point} {a b z y x : ℤ} (bad : Bad z y)
    (hZ : Z P = z) (hY : Y P = y) (hX : X P = x)
    (bez : a*z + b*y = 1) :
    Good P (partner P a b) := by
  have bez' : (a:ℝ)*Z P + (b:ℝ)*Y P = 1 := by
    rw [hZ, hY]
    exact_mod_cast bez
  constructor
  · rw [det_partner, bez', one_pow]
  · refine integral_of_scales (v₁ := (chartZ x y z).shear (-b*x))
      (v₂ := (chartY x y z).shear (a*x)) ⟨a,b,bez⟩ ?_ ?_
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartZ,
        Int.cast_mul, Int.cast_neg, ← hX, ← hY, ← hZ,
        ← scale_polar, Z_partner, bez', dil_one, shear_polar, polar_WZ]
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartY,
        Int.cast_mul, ← hX, ← hY, ← hZ,
        ← scale_polar, Y_partner, bez', dil_one, shear_polar, polar_WY]
  · refine ⟨1,0,z,y, ⟨1,0, by simp⟩, bad, ?_⟩
    have e (Q : Point) : add (dil 1 P) (dil 0 Q) = P := by
      ext <;> simp [add,dil]
    rw [Int.cast_one, Int.cast_zero, e]
    exact ⟨hZ, hY⟩

lemma exists_good {z y : ℤ} (h : Bad z y) : ∃ P Q, Good P Q := by
  obtain ⟨u, _, eqn⟩ := h.equation
  obtain ⟨a, b, bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h.primitive
  have eqn' : (z:ℝ)^5 + (y:ℝ)^3 + ((u:ℝ)^2)^2 = 0 := by
    rw [← pow_mul]; exact_mod_cast eqn
  obtain ⟨P, hZ, hY, hX⟩ := lift_real (by exact_mod_cast h.nonzeroZ) (sq_nonneg _) eqn'
  exact ⟨_,_, good_partner (x := -(u:ℤ)^2) h hZ hY
    (by simpa only [Int.cast_neg, Int.cast_pow, Int.cast_natCast] using hX) bez⟩

namespace Good

variable {P Q : Point}

/- Changes of frame -/

lemma swap (h : Good P Q) : Good Q P := by
  constructor
  · rw [show det Q P = -det P Q by unfold det; packed_ring, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.swap, by rw [Form.map_swap, e, ← swap_polar]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨n,m,z,y,cp.symm,bad,?_⟩
    rw [show add (dil n Q) (dil m P) = add (dil m P) (dil n Q) by
      ext <;> exact add_comm _ _]
    exact hh

lemma det_flip : det P (dil (-1) Q) = -det P Q := by
  dsimp only [det,dil]; packed_ring

lemma flip (h : Good P Q) : Good P (dil (-1) Q) := by
  constructor
  · rw [det_flip, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    refine ⟨v.scale (-1), ?_⟩
    rw [(intCast_preserves ℝ).scale, e, Int.cast_neg, Int.cast_one, scale_polar]
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨m,-n,z,y,cp.neg_right,bad,?_⟩
    rw [Int.cast_neg, show dil (-(n:ℝ)) (dil (-1) Q) = dil n Q by
      ext <;> simp [dil]]
    exact hh

lemma det_shear (a : ℝ) : det P (add Q (dil a P)) = det P Q := by
  dsimp only [det,add,dil]; packed_ring

lemma shear (h : Good P Q) (a : ℤ) : Good P (add Q (dil a P)) := by
  constructor
  · rw [det_shear, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.shear a, by rw [(intCast_preserves ℝ).shear, e, shear_polar]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨m-n*a,n,z,y, by simpa using cp, bad, ?_⟩

    have e : add (dil ((m:ℝ)-n*a) P) (dil n (add Q (dil a P))) =
        add (dil m P) (dil n Q) := by
      ext <;> dsimp only [add,dil] <;> packed_ring
    rw [Int.cast_sub, Int.cast_mul, e]
    exact hh

lemma pos (h : Good P Q) : 0 < N P := by
  have d := det_sq_le P Q
  rw [h.det_sq] at d
  exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one d) (N_nonneg Q)

lemma center (h : Good P Q) : ∃ Q', Good P Q' ∧
    0 ≤ det P Q' * X P ∧ |dot P Q'| ≤ 0.5 * N P := by
  obtain ⟨R, hr, hx⟩ : ∃ R, Good P R ∧ 0 ≤ det P R * X P := by
    rcases le_total 0 (det P Q * X P) with hx|hx
    · exact ⟨Q,h,hx⟩
    · refine ⟨_, h.flip, ?_⟩
      rwa [det_flip, neg_mul, neg_nonneg]
  let a := round (dot P R / N P)
  refine ⟨_, hr.shear (-a), by rwa [det_shear], ?_⟩
  have e : dot P (add R (dil (-(a:ℝ)) P)) = (dot P R / N P - a) * N P := by
    rw [sub_mul, div_mul_cancel₀ _ h.pos.ne']
    dsimp only [add,dil,N,dot]
    packed_ring
  rw [Int.cast_neg, e, abs_mul, abs_of_pos h.pos]
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  rw [show (0.5:ℝ) = 1/2 by norm_num]
  exact abs_sub_round _

/-- Minimize up to a small additive tolerance. -/
lemma almost (hne : ∃ P Q, Good P Q) :
    ∃ P Q, Good P Q ∧ 0 ≤ det P Q * X P ∧
      |dot P Q| ≤ 0.5 * N P ∧ N P ≤ N Q + 0.0001 := by
  let S := {r | ∃ P Q, Good P Q ∧ r = N P}
  have ne : S.Nonempty := by
    obtain ⟨P,Q,h⟩ := hne
    exact ⟨_,P,Q,h,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P,Q,_,rfl⟩
    exact N_nonneg P
  obtain ⟨_, ⟨P,R,h,rfl⟩, hlo⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf S) (by norm_num : (0:ℝ) < 0.0001))
  obtain ⟨Q,hq,hx,hd⟩ := h.center
  exact ⟨P,Q,hq,hx,hd, hlo.le.trans (add_le_add
    (csInf_le bd ⟨Q,P,hq.swap,rfl⟩) le_rfl)⟩

lemma hit_nonneg (h : Good P Q) :
    ∃ m n z y : ℤ, 0 ≤ n ∧ IsCoprime m n ∧ Bad z y ∧
    Z (add (dil m P) (dil n Q)) = z ∧ Y (add (dil m P) (dil n Q)) = y := by
  obtain ⟨m,n,z,y,cp,bad,hZ,hY⟩ := h.hit
  rcases le_total 0 n with hn | hn
  · exact ⟨m,n,z,y,hn,cp,bad,hZ,hY⟩
  · refine ⟨-m,-n,z,y,neg_nonneg.mpr hn,cp.neg_left.neg_right,bad,?_⟩
    have e : add (dil (-(m:ℝ)) P) (dil (-(n:ℝ)) Q) =
        dil (-1) (add (dil m P) (dil n Q)) := by
      ext <;> dsimp only [add,dil] <;> packed_ring
    rw [Int.cast_neg, Int.cast_neg, e, Z_dil, Y_dil, hZ, hY]
    norm_num

lemma cast_height {z y : ℤ} (hZ : Z P = z) (hY : Y P = y) :
    (height (z,y) : ℝ) = size P := by
  simp only [height, size, hZ, hY, Nat.cast_max, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs]

set_option exponentiation.threshold 300 in
lemma last (h : Good P Q) (sh : ShortPair P Q)
    {v : Form ℤ} (hv : v.map Int.cast = polar P Q) :
    Last v := by
  have ev (m : ℤ) (n : ℕ) :
      Z (add (dil m P) (dil n Q)) = (v.eval m n).1 ∧
      Y (add (dil m P) (dil n Q)) = (v.eval m n).2 := by
    have e := (intCast_preserves ℝ).eval v m n
    rw [hv, eval_polar, h.det_sq, mul_one] at e
    exact Prod.mk.inj e.symm
  have cmp (m : ℤ) (n : ℕ) (r : ℤ) (s : ℕ)
      (hle : size (add (dil m P) (dil n Q)) ≤ 16 * size (add (dil r P) (dil s Q))) :
      height (v.eval m n) ≤ 16 * height (v.eval r s) := by
    have ch (a : ℤ) (b : ℕ) : (height (v.eval a b) : ℝ) =
        size (add (dil a P) (dil b Q)) :=
      cast_height (ev a b).1 (ev a b).2
    rw [← ch, ← ch] at hle
    exact_mod_cast hle
  have e1 (R : Point) : add R (dil 0 Q) = R := by ext <;> simp [add,dil]
  have e2 (R : Point) : add (dil 0 P) R = R := by ext <;> simp [add,dil]

  constructor
  · apply cmp
    rw [Int.cast_one, Nat.cast_zero, Int.cast_zero, Nat.cast_one, e1, e2, dil_one, dil_one]
    exact size_compare sh.ordered
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_one, e2, dil_one, dil_one]
    exact sh.size_plus
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_neg, Int.cast_one, e2, dil_one]
    exact sh.size_minus
  · obtain ⟨m,n,z,y,hn,cp,bad,hZ,hY⟩ := h.hit_nonneg
    obtain ⟨n,rfl⟩ : ∃ t : ℕ, n = t := ⟨n.toNat, by omega⟩
    rw [Int.cast_natCast] at hZ hY
    have hs : size (add (dil m P) (dil n Q)) ≤ 2^270 := by
      rw [← cast_height hZ hY]
      exact_mod_cast bad.height_le
    obtain ⟨bm,bn⟩ := sh.box hs
    have bm' : m.natAbs < 26 := by
      have : (m.natAbs : ℝ) < 26 := by rwa [Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast this
    have bn' : n < 16 := by exact_mod_cast (abs_lt.mp bn).2
    have ez : (v.eval m n).1 = z := Int.cast_injective ((ev m n).1.symm.trans hZ)
    have ey : (v.eval m n).2 = y := Int.cast_injective ((ev m n).2.symm.trans hY)
    exact ⟨m,n, by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp cp, by rwa [ez,ey]⟩

lemma integral_of_twice_and_square {r : ℝ} {s t : ℤ}
    (h2 : 2*r = s) (hsq : r^2 = t) : ∃ x : ℤ, r = x := by
  have e : s^2 = 4*t := by
    have : (s:ℝ)^2 = 4*(t:ℝ) := by rw [← h2, ← hsq]; packed_ring
    exact_mod_cast this
  have ev : Even (s^2) := ⟨2*t, by rw [e]; packed_ring⟩
  obtain ⟨x,hx⟩ := (Int.even_pow.mp ev).1
  exact ⟨x, by rw [hx, Int.cast_add] at h2; linarith only [h2]⟩

lemma form_inj {v w : Form ℤ}
    (h : v.map (Int.cast (R := ℝ)) = w.map Int.cast) : v = w := by
  refine Form.ext fun i => ?_
  have e := congrArg (·.get i) h
  simp only [Form.get_map] at e
  exact Int.cast_injective e

lemma obstruct (h : Good P Q) (hx : 0 ≤ det P Q * X P)
    (hd : |dot P Q| ≤ 0.5 * N P) (ho : N P ≤ N Q + 0.0001) :
    ∃ v x y z, Obstruction v x y z := by
  obtain ⟨v,hv⟩ := h.integral
  have hb : polarCoeff1 P Q = v.a1 := congrArg Form.a1 hv.symm
  have hc : polarCoeff2 P Q = v.a2 := congrArg Form.a2 hv.symm
  have hd' : polarCoeff3 P Q = v.a3 := congrArg Form.a3 hv.symm
  have he : polarCoeff4 P Q = v.a4 := congrArg Form.a4 hv.symm

  obtain ⟨z,hZ⟩ : ∃ z : ℤ, Z P = z := ⟨v.a0, congrArg Form.a0 hv.symm⟩
  have hess := hessian P Q
  rw [h.det_sq, mul_one, hZ, hc, hb] at hess
  obtain ⟨y,hY⟩ : ∃ y : ℤ, Y P = y := by
    exact ⟨z*v.a2 - v.a1^2, by rw [hess, Int.cast_sub, Int.cast_mul, Int.cast_pow]⟩
  rw [hY] at hess
  have syz : (z:ℝ)^5 + (y:ℝ)^3 + (det P Q * X P)^2 = 0 := by
    rw [← hZ, ← hY, mul_pow, h.det_sq, one_mul]
    exact syzygy P
  have jac := jacobian P Q
  rw [pow_succ (det P Q) 2, h.det_sq, one_mul, mul_one, hZ, hd', hb, hc, hY] at jac

  obtain ⟨x,hX⟩ : ∃ x : ℤ, det P Q * X P = x := by
    refine integral_of_twice_and_square
      (s := z*(z*v.a3 - v.a1*v.a2) - 2*v.a1*y) (t := -(z^5 + y^3)) ?_ ?_
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using jac
    · rw [Int.cast_neg, Int.cast_add, Int.cast_pow, Int.cast_pow]
      exact eq_neg_of_add_eq_zero_right syz
  rw [hX] at hx syz jac

  have sizePos : 0 < size P := by
    have pp := h.pos
    exact lt_of_lt_of_le (by positivity) (size_low P)
  have ht : 1 ≤ height (z,y) := by
    rw [← cast_height hZ hY] at sizePos
    exact Nat.succ_le_iff.mpr (by exact_mod_cast sizePos)
  have low : 0.36 ≤ N P := N_low (by rw [← cast_height hZ hY]; exact_mod_cast ht)
  have sh : ShortPair P Q := ⟨h.det_sq, low, by linarith only [low,ho], hd⟩

  refine ⟨v,x,y,z, ?_⟩
  constructor
  · by_contra! hz
    rw [hz.1,hz.2] at ht
    exact (by decide : ¬ 1 ≤ height (0,0)) ht
  · exact_mod_cast syz
  · exact_mod_cast hx

  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hZ]
    exact sh.boundZ
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hY]
    exact sh.boundY
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hb, ← hZ]
    exact sh.boundB
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hc, ← hb, ← hZ]
    exact sh.boundC
  · exact_mod_cast hess
  · exact_mod_cast jac
  · have rel := transvectant P Q
    rw [hZ, he, hb, hd', hc] at rel
    exact_mod_cast rel
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).map_chartZ, hv, ← hX, ← hY, ← hZ, ← hb]
    exact recoverZ P Q h.det_sq
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).scale, (intCast_preserves ℝ).map_chartY, hv]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ← hX, ← hY, ← hZ, ← hd', ← hb, ← hc]
    exact recoverY P Q h.det_sq
  · exact h.last sh hv

end Good

end

public theorem descent {z y : ℤ} (h : Bad z y) :
    ∃ v x y' z', Obstruction v x y' z' := by
  obtain ⟨_,_,hg,hx,hd,ho⟩ := Good.almost (exists_good h)
  exact hg.obstruct hx hd ho

end OAI.NumberTheory.Beal.Edwards
