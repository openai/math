module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Tight
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Germ

/-!
## Algebraic matching on any (possibly unclean) leg

Use closeness strengthened for all powers to force simple-root matching.
This is entirely in the test ring followed by specialization; there
is no need to take closures after quotienting out leg equations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {J : Type*} [CommRing J]

open Polynomial in
lemma unique_alg (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L]
    [IsAlgClosed L] (x y : L →+* J)
    (h : x.comp (algebraMap K L) = y.comp (algebraMap K L))
    (near : ∀ a b : L, IsUnit (1 - (y a - x a) * y b)) (a) :
    x a = y a := by
  have un (r : L) (ha : a ≠ r) : IsUnit (x a - y r) := by
    have w := near a (a - r)⁻¹
    apply isUnit_of_dvd_unit _ w
    refine ⟨y (a - r)⁻¹, ?_⟩
    nth_rw 1 [← y.map_one, ← mul_inv_cancel₀ (sub_ne_zero.mpr ha)]
    rw [map_mul, ← sub_mul, map_sub, sub_sub_sub_cancel_left]
  let f := (minpoly K a).map (algebraMap K L)
  have rt : f.eval a = 0 := by rw [show f = _ from rfl, eval_map]; exact minpoly.aeval K a
  have sep : (minpoly K a).Separable := Algebra.IsSeparable.isSeparable K a
  have mon : f.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _
  have nd : f.roots.Nodup := nodup_roots sep.map
  obtain ⟨s, e⟩ := Multiset.exists_cons_of_mem ((mem_roots mon.ne_zero).mpr rt)
  have ev : f.eval₂ y (x a) = 0 := by
    rw [show f = _ from rfl, eval₂_map, ← h, ← eval₂_map, eval₂_at_apply, rt, map_zero]
  rw [e, Multiset.nodup_cons] at nd
  rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic mon, e, Multiset.map_cons, Multiset.prod_cons,
      eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at ev
  refine sub_eq_zero.mp ((IsUnit.mul_left_eq_zero ?_).mp ev)
  have hs := nd.1
  clear nd e ev
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
    simp only [Multiset.mem_cons, not_or] at hs
    exact (un r hs.1).mul (ih hs.2)

variable {R : Type*} [CommRing R]
variable {p : ℕ} [Fact p.Prime] {S : Surface p}

lemma span_power (a b : R) (m n : ℕ) :
    Ideal.span {a, b} ^ (m + n) ≤ Ideal.span {a ^ m, b ^ n} := by
  rw [Ideal.span_insert, Ideal.span_insert, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow

namespace Test
variable (T : Test p R)

lemma cloud_leg (f : ℤ) (m n : ℕ) :
    T.cloud ^ ((1 + p ^ f.toNat) * (m + n)) ≤ Ideal.span {(p : R) ^ m, T.x (ξ p f) ^ n} := by
  rw [pow_mul]
  apply le_trans _ (span_power ..)
  refine Ideal.pow_right_mono ((span_power ..).trans ?_) _
  rw [pow_one, Ideal.span_le]
  rintro u (rfl|e)
  · exact Ideal.subset_span (by simp)
  · have : u = T.Z ^ p ^ f.toNat := e
    subst u
    obtain ⟨a, b, h⟩ := map_depth_div T.x (depth_ξ p f) (p ^ f.toNat) (by
      rw [Nat.cast_pow, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega))
    exact Ideal.mem_span_pair.mpr ⟨b, a, h.trans (by ring) |>.symm⟩

namespace Sound
variable {T} (h : T.Sound) (g : Gp p)
include h

lemma deep_fixed (x : AinfC p) (n : ℕ) :
    ∃ a, T.Token g a ∧ Tight (T.cloud ^ n) a (T.error g x) := by
  have hm : (p : R) ∈ T.cloud := Ideal.subset_span (by simp)
  obtain ⟨a, ha, t⟩ := h.deep (D := n) (I := fun _ => T.cloud ^ n) g (fun _ => Ideal.pow_mem_pow hm n)
    (fun _ => Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _))) x
  exact ⟨a, ha, by simpa only [Nat.cast_zero, phi_zero] using t 0⟩

end Sound
end Test

namespace Surface.Germ

variable {f : ℤ} {x y : AinfC p →+* J} {P Q : S.O →+* J}
    (hx : S.Germ f x P) (hy : S.Germ f y Q)
include hx

lemma clear_eq {v : S.O} {n k : ℕ} {a : AinfC p}
    (hv : S.uniform ^ k ∣ (p : S.O) ^ n * v - S.leg f a) (hz : P S.uniform ^ k = 0) :
    (p : J) ^ n * P v = x a := by
  have h := map_dvd P hv
  rwa [map_pow, hz, zero_dvd_iff, map_sub, map_mul, map_pow, map_natCast, hx.on, sub_eq_zero] at h

include hy in
lemma clear_both (v : S.O) : ∃ (n : ℕ) (a : AinfC p), (p : J) ^ n * P v = x a ∧ (p : J) ^ n * Q v = y a := by
  obtain ⟨k, e⟩ := hx.nil
  obtain ⟨l, d⟩ := hy.nil
  obtain ⟨m, a, h⟩ := S.clear_leg f (k + l) v
  exact ⟨m, a, hx.clear_eq h (by rw [pow_add, e, zero_mul]), hy.clear_eq h (by rw [pow_add, d, mul_zero])⟩

lemma clear (v : S.O) : ∃ (n : ℕ) (a : AinfC p), (p : J) ^ n * P v = x a :=
  (hx.clear_both hx v).imp fun _ => Exists.imp fun _ => And.left

lemma z_inv (L : ℕ) : ∃ (n : ℕ) (a : AinfC p), (p : J) ^ n = x (z p) ^ L * x a := by
  have unit := S.local_xi _ (show IsCoprime (S.leg f (z p)) S.uniform by
    rw [← S.leg_ξ f]; exact z_ξ_coprime _ S.punit f)
  obtain ⟨v, e⟩ := (unit.pow L).exists_right_inv
  obtain ⟨n, a, d⟩ := hx.clear v
  exact ⟨n, a, by rw [← d, mul_left_comm, ← hx.on, ← map_pow, ← map_mul, e, map_one, mul_one]⟩

end Surface.Germ

namespace Test.Sound

variable {T : Test p R} (h : T.Sound) {g : Gp p} {l : R →+* J}
    (hc : ∀ a, T.Token g a → ∃ L : ℕ, l a = l T.Z ^ L)
variable {f : ℤ} {P Q : S.O →+* J} (hx : S.Germ f (l.comp T.x) P)
    (hy : S.Germ f (l.comp T.y) Q)
include h hc hx

lemma near_zero (x : AinfC p) (H : ℕ) (v : J) (e : (p : J) ^ H * v = l (T.error g x)) (r : R) :
    IsUnit (1 - v * l r) := by
  obtain ⟨k, d⟩ := hx.nil_ξ
  obtain ⟨a, ha, ht⟩ := h.deep_fixed g x ((1 + p ^ f.toNat) * (H + 1 + k))
  obtain ⟨L, hL⟩ := hc a ha
  obtain ⟨n, y, en⟩ := hx.z_inv L
  have ey : (p : J) ^ n = l (T.x y) * l a := en.trans (by rw [hL, mul_comm]; rfl)
  have m := ht (n + 1)
  rw [← pow_mul, mul_assoc, add_mul (H + 1)] at m
  obtain ⟨b, c, t⟩ := Ideal.mem_span_pair.mp ((T.cloud_leg ..) m)
  have w := congrArg l t
  rw [map_add, map_mul, map_mul, map_pow, map_natCast, map_pow, pow_mul _ k] at w
  change l (T.x (ξ p f)) ^ k = 0 at d
  rw [d, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero, map_mul, map_pow, ← e, mul_pow] at w
  rw [add_mul, one_mul, pow_add, pow_mul] at w
  have pu : IsUnit (p : J) := by simpa using S.punit.map P
  have eq : v ^ (n + 1) = p * (l b * l (T.x y)) := by
    apply ((pu.pow n).mul ((pu.pow H).pow (n + 1))).mul_left_cancel
    nth_rw 1 [ey]
    rw [pow_succ (p : J)] at w
    linear_combination -l (T.x y) * w
  apply isUnit_of_dvd_unit
  · show 1 - v * l r ∣ 1 - (v * l r) ^ (n + 1)
    simpa using sub_dvd_pow_sub_pow 1 (v * l r) (n + 1)
  · rw [mul_pow, eq]
    simpa [sub_eq_add_neg, add_comm, mul_assoc] using
      (h.jac (-(b * (T.x y)) * r ^ (n + 1))).map l

include hy

lemma near (u v : S.O) : IsUnit (1 - (Q u - P (S.twist g u)) * Q v) := by
  obtain ⟨k, x, q, p'⟩ := hy.clear_both (hx.spin g) u
  obtain ⟨n, y, r⟩ := hy.clear v
  have un : IsUnit (p : J) := by simpa using S.punit.map Q
  obtain ⟨b, e⟩ := (un.pow n).exists_left_inv
  have v' : Q v = b * l (T.y y) := by
    rw [← one_mul (Q v), ← e, mul_assoc, r]
    rfl
  rw [v', ← mul_assoc, mul_comm _ b]
  refine h.near_zero hc hx x (k + n) _ ?_ _
  rw [pow_add, mul_assoc, ← mul_assoc (_ ^ n), mul_comm _ b, e, one_mul, mul_sub, q]
  rw [RingHom.comp_apply] at p'
  rw [p', error, map_sub]
  rfl

lemma algebraic (u : QpBar p) : P (S.alg (g u)) = Q (S.alg u) := by
  rw [← S.twist_alg]
  have hx' : S.Germ f (l.comp (T.x.comp (ga p g))) (P.comp (S.twist g)) := hx.spin g
  exact unique_alg ℚ_[p] ((P.comp (S.twist g)).comp S.alg) (Q.comp S.alg)
    (RingHom.ext (hx'.scalar rfl h.sep hy)) (fun _ _ => h.near hc hx hy _ _) u

end Test.Sound

lemma Test.Color.token {T : Test p R} {g : Gp p} {l : T.S →+* J} (hc : T.Color l g) (a) (ha : T.Token g a) :
    ∃ L : ℕ, l (T.loc a) = l (T.loc T.Z) ^ L := by
  obtain ⟨U, u, L, e⟩ := ha
  exact ⟨L, by rw [e, map_mul, hc U u, one_mul, map_pow, map_pow]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
