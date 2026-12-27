module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase.Scale

/-!
# Testing on a critical frequency

To isolate one frequency, `Plane.peel` multiplies by the inverse of the
chosen high-level cyclotomic monomial and projects to the low-level algebra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase

open Common Common.Hodge CY CY.S Band Filter Topology IsUltrametricDist

variable {p : Nat.Primes}
variable {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]

structure Plane (p : Nat.Primes) where
  D : Ray p
  s₀ : Step p
  a : ℕ
  c : Fine s₀ D.band a (11/10)

namespace Plane
variable (P : Plane p)

abbrev k := P.s₀.k (P.a+1)
abbrev sky := S p P.D.band
abbrev low := P.D.low P.k

lemma ready : Ready p P.D.band P.k := P.c.ready

def cut : P.sky →L[ℚ_[p]] P.low :=
  (P.c.G 0).codRestrict P.low.toSubmodule P.c.low

lemma val (x) : (P.cut x).val = x - P.c.P x := rfl

lemma cut_gal (g : Gp p) (x) :
    (P.cut (gal g x)).val = gal g (P.cut x).val :=
  P.c.G_gal 0 g x

lemma cut_mul (z : P.low) (x) :
    P.cut (z.val*x) = z * P.cut x := by
  apply Subtype.ext
  change _ = z.val * (P.cut x).val
  rw [val, val, P.c.P_mul z.property, mul_sub]

lemma cut_self (z : P.low) : P.cut z.val = z := by
  apply Subtype.ext
  rw [val, P.c.eq_zero z.property, sub_zero]

lemma cut_le (x) : ‖P.cut x‖ ≤ 11/10 * ‖x‖ :=
  P.c.G_le x

lemma offSlot (m i : ℕ) (h : tiny p ^ m < ‖(i : ℚ_[p])‖) :
    P.cut (ypow p P.D.band (P.k+m) i) = 0 := by
  induction m generalizing i with
  | zero => exact False.elim (h.not_ge (by rw [pow_zero]; exact norm_natCast_le_one ..))
  | succ m ih =>
    have r : Ready p P.D.band (P.k+m) := P.ready.mono (Nat.le_add_right ..)
    rw [← add_assoc]
    by_cases e : p.val ∣ i
    · obtain ⟨j, rfl⟩ := e
      rw [Nat.cast_mul, ypow_step r]
      rw [pow_succ', Nat.cast_mul, norm_mul] at h
      exact ih _ ((mul_lt_mul_iff_right₀ (tiny_pos p)).mp h)
    let b : Step.Slot p P.a :=
      ⟨P.a+1+m, i % p.val, by omega, Nat.mod_lt _ p.2.pos,
        fun he => (e (Nat.dvd_of_mod_eq_zero he)).elim⟩
    have n : P.a < b.n := show P.a < P.a+1+m by omega
    rw [show i = b.i + p.val * (i / p.val) from (Nat.mod_add_div _ _).symm,
      Nat.cast_add, Nat.cast_mul, ypow_add, ypow_step r]
    have ek : P.k + m = P.s₀.k b.n := by simp only [k, b, Step.k]; omega
    rw [ek] at r ⊢
    let z : P.s₀.L P.D.band b.n := ⟨_, ypow_mem r (i / p.val : ℕ)⟩
    change P.cut (P.c.inc b z) = 0
    apply Subtype.ext
    rw [val, P.c.P_inc, _root_.ite_eq_left n, sub_self]; rfl

variable (s : Step p)

def peel : P.sky →L[ℚ_[p]] P.low :=
  P.cut.comp (ContinuousLinearMap.mul ℚ_[p] _ (ypow _ _ (s.k P.k) (-1)))

def tune : P.sky := ypow _ _ (s.k P.k) 1

lemma peel_def (x) : P.peel s x = P.cut (ypow _ _ (s.k P.k) (-1)*x) := rfl

lemma peel_mul (z : P.low) (x) : P.peel s (z.val*x) = z * P.peel s x := by
  rw [peel_def, mul_left_comm, cut_mul, peel_def]

lemma peel_tune : P.peel s (P.tune s) = 1 := by
  rw [peel_def, tune, ← ypow_add, neg_add_cancel, ypow_zero]
  exact P.cut_self 1

lemma peel_le (x) : ‖P.peel s x‖ ≤ 11/10 * ‖x‖ := by
  rw [peel_def]
  exact (P.cut_le _).trans_eq (by rw [norm_ypow_mul (s.rk P.ready)])

lemma peel_far (g : Gp p) (h : tiny p ^ (s.b+1) < ‖chiQp p g - 1‖) :
    P.peel s (gal g (P.tune s)) = 0 := by
  revert h
  refine closure_minimal ?_ (isClosed_imp
    (isOpen_lt continuous_const (((continuous_chiQp p).sub continuous_const).norm))
    (isClosed_eq ((P.peel s).continuous.comp
      (continuous_gal.comp (continuous_id.prodMk (continuous_const (y:=P.tune s))))) continuous_const)) (chiNat_dense p g)
  · rintro g ⟨n, hn⟩ h
    cases n with
    | zero =>
      have := norm_chiQp_one p g
      simp [hn] at this
    | succ n =>
      simp only [Function.comp_apply, id_eq, Pi.sub_apply] at h ⊢
      rw [hn, Nat.cast_succ, add_sub_cancel_right] at h
      rw [peel_def, tune, gal_ypow (s.rk P.ready) _ _ _ hn,
        mul_one, ← ypow_add, Nat.cast_succ, neg_add_eq_sub, add_sub_cancel_right]
      exact P.offSlot _ _ h


lemma peel_gamma (j : ℕ) (hj : j < s.m) :
    P.peel s (gal (gamma p ^ j) (tr (P.tune s))) = if j = 0 then 1 else 0 := by
  have one : 1 ∈ tors p := mem_tors.mpr ⟨1, one_mem _, map_one _⟩
  rw [tr, map_sum, map_sum, Finset.sum_eq_single_of_mem 1 one]
  · rw [← S.gal_mul]
    split
    · subst j
      have h : chiQp p (gamma p ^ 0 * lift (1:ℚ_[p])) = 1 := by
        simpa using (lift_spec one).2
      rw [gal_eq _ 1 (h.trans (map_one _).symm),
        show gal 1 (P.tune s) = P.tune s from Subtype.ext (one_smul _ _), peel_tune]
    · exact P.peel_far s _ (lt_of_not_ge fun h =>
        ‹j ≠ 0› (separate s (lift_spec one).1 j hj h).1)
  · intro x hx ne
    rw [← S.gal_mul]
    exact P.peel_far s _ (lt_of_not_ge fun h =>
      ne ((lift_spec hx).2.symm.trans (separate s (lift_spec hx).1 j hj h).2))

def gust : P.low := (1 + lm p P.D.band P.k 1)^s.u

lemma gust_val : (P.gust s).val = ypow _ _ P.k s.u := by
  simp [gust, mon_one P.ready, ypow_nat P.ready]

lemma gust_norm : ‖P.gust s‖ = 1 := by
  change ‖(P.gust s).val‖ = 1
  rw [gust_val, norm_ypow P.ready]

lemma peel_act (x) :
    (P.peel s (gal s.σ x)).val =
      (P.gust s).val * gal s.σ (P.peel s x).val := by
  let y := ypow p P.D.band (s.k P.k) (-1)
  have e : (P.gust s).val * gal s.σ y = y := by
    unfold y
    rw [s.act P.ready, P.gust_val, mul_left_comm, mul_neg_one, ← ypow_add, add_neg_cancel,
      ypow_zero, mul_one]
  rw [peel_def, peel_def, ← cut_gal, ← Subalgebra.coe_mul, ← cut_mul, map_mul (gal _), ← mul_assoc, e]


end Plane

lemma far {Z : Type} [SeminormedAddCommGroup Z]
    (f : Gp p → Z) (cf : Continuous f)
    (z : ∀ g, chiQp p g = 1 → f g = 0)
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Step p, s.t = n → ‖f s.σ‖ ≤ ε := by
  have closed := (continuous_chiQp p).isClosedMap _
    (isClosed_le (continuous_const (y:=ε)) cf.norm)
  obtain ⟨r, hr, e⟩ := Metric.isOpen_iff.mp closed.isOpen_compl 1 (by
    rintro ⟨g, (hg : ε ≤ ‖f g‖), eg⟩
    rw [z g eg, norm_zero] at hg
    exact h.not_ge hg)
  filter_upwards [jump_small p (half_pos hr)] with n hn s hs
  apply le_of_not_gt
  intro no
  apply e (a := chiQp p s.σ) _ ⟨s.σ, no.le, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (hn _ hs).trans_lt (half_lt_self hr)

namespace Plane
variable (P : Plane p)

/-- On a fixed low level, `σ` tends to the identity in operator norm. -/
lemma still {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Step p, s.t = n → ∀ x : P.low,
      ‖gal s.σ x.val - x.val‖ ≤ ε * ‖x‖ := by
  let z := X p P.D.band P.k
  have hz : 0 < ‖z‖ := (norm_X P.ready).symm ▸ Ready.rad_pos ..
  have z0 (g : Gp p) (hg : chiQp p g = 1) : gal g z - z = 0 :=
    sub_eq_zero.mpr (Subtype.ext (z.property g hg))
  filter_upwards [far (fun g => gal g z - z)
    ((continuous_gal.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
    z0 (mul_pos h hz)] with n e s hs x
  let f := s.D.comp P.low.toSubmodule.subtypeL
  suffices ‖f‖ ≤ ε from f.le_of_opNorm_le this x
  rw [← mul_one ε]
  refine (level_frame P.ready).op_le f h.le (fun i => ?_)
  change ‖s.D (mon p P.D.band P.k i)‖ ≤ ε * ‖mon _ _ _ i‖
  have step (x) := s.mul_iff (x:=x) (e s hs) hz
  induction i using Int.induction_on with
  | zero => simp [Step.D_apply, h.le]
  | succ _ ih => rwa [mon_add, mon_one P.ready, step]
  | pred _ ih => rwa [← step, show z = _ from (mon_one P.ready).symm, ← mon_add, sub_add_cancel]
end Plane

/-! ## In gauge coordinates -/

open Matrix
open scoped Fast Matrix.Norms.Elementwise

variable {V : CRep ℚ_[p] (Gp p)}

structure Post (v : Coord V) extends Plane p where
  u : Gauge v (core p)
  good : Stable u s₀ a (11/10)

namespace Post

variable {v : Coord V} (P : Post v) (s : Step p)

lemma exists_post [IsModuleTopology ℚ_[p] V] (h : v.Integral) :
    Nonempty (Post v) := by
  obtain ⟨D⟩ := ray_exists p
  obtain ⟨u, s, h⟩ := stable_eventually h (core p) (11/10) (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ := h.exists
  exact ⟨⟨⟨D, s, a, (ha.res D.inside).toFine⟩, u, ha⟩⟩

def gauge := P.u.res P.D.inside

def read (i : v.ι) : v.D (core p) →L[ℚ_[p]] P.sky :=
  (ContinuousLinearMap.proj i).comp (P.gauge.read.comp (v.res P.D.inside))

def test (i : v.ι) : v.D (core p) →L[ℚ_[p]] P.low :=
  (P.peel s).comp (P.read i)

lemma res (i x) : P.read i x = S.res P.D.inside (P.u.read x i) :=
  (P.u.res_read ..).symm

lemma read_le (i x) : ‖P.read i x‖ ≤ 11/10 * ‖x‖ := by
  rw [res]
  exact (norm_res ..).trans ((norm_le_pi_norm ..).trans
    (P.u.read_bound P.good.gauge (by norm_num) _))

lemma law (g i x) :
    P.read i (v.gal g x) = ∑ j, P.gauge.A g i j * gal g (P.read j x) := by
  change P.gauge.read (v.res _ _) i = _
  rw [v.res_gal, P.gauge.law]; rfl

lemma move_le (g i x) :
    ‖P.read i (v.gal g x) - gal g (P.read i x)‖ ≤
      ‖P.gauge.A g - 1‖ * (11/10 * ‖x‖) := by
  let y j := gal g (P.read j x)
  have hy : ‖y‖ ≤ 11/10 * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    fun j => (norm_gal ..).trans_le (P.read_le ..)
  rw [law]
  change ‖(P.gauge.A g *ᵥ y - y) i‖ ≤ _
  refine (norm_le_pi_norm ..).trans ?_
  rw [show P.gauge.A g *ᵥ y - y = (P.gauge.A g - 1) *ᵥ y from by rw [sub_mulVec, one_mulVec]]
  exact (vec_bound ..).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

lemma test_almost [IsModuleTopology ℚ_[p] V] {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Step p, s.t = n →
      ∀ i x, ‖P.test s i (v.gal s.σ x) - P.gust s * P.test s i x‖ ≤ ε * ‖x‖ := by
  have z0 (g : Gp p) (hg : chiQp p g = 1) : P.gauge.A g - 1 = 0 :=
    sub_eq_zero.mpr (P.gauge.A_H ((mem_H' g).mpr (by rw [hg, one_pow])))
  filter_upwards [P.still (half_pos h), far _ ((P.gauge.continuous_A).sub continuous_const) z0
    (half_pos h)] with n h₁ h₂ s hs i x
  change ‖P.peel s (P.read i (v.gal s.σ x)) - P.gust s * P.peel s (P.read i x)‖ ≤ _
  rw [← sub_add_sub_cancel _ (P.peel s (gal s.σ (P.read i x))) _]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [← map_sub]
    refine (P.peel_le ..).trans ((mul_le_mul_of_nonneg_left ((P.move_le ..).trans
      (mul_le_mul_of_nonneg_right (h₂ s hs) (by positivity))) (by norm_num)).trans ?_)
    linarith [mul_nonneg h.le (norm_nonneg x)]
  · rw [show ∀ z : P.low, ‖z‖ = ‖z.val‖ from fun _ => rfl]
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, P.peel_act, ← mul_sub, norm_mul]
    rw [show ‖(P.gust s).val‖ = 1 from P.gust_norm s, one_mul]
    refine (h₁ s hs _).trans ((mul_le_mul_of_nonneg_left ((P.peel_le ..).trans
      (mul_le_mul_of_nonneg_left (P.read_le ..) (by norm_num))) (by positivity)).trans ?_)
    linarith [mul_nonneg h.le (norm_nonneg x)]

def anchor (j : v.ι) : v.D (core p) :=
  P.u.write fun i => if i = j then tr (ypow _ _ (s.k P.k) 1) else 0

lemma anchor_core (i j) :
    P.u.read (P.anchor s j) i =
      if i = j then tr (ypow _ _ (s.k P.k) 1) else 0 := by
  rw [anchor, P.u.read_write]
  split
  · exact av_eq (fixed_tr _)
  · exact map_zero _

lemma anchor_le (i) : ‖P.anchor s i‖ ≤ 11/10 := by
  refine (P.u.of_read_bound P.good.gauge (by norm_num) _).trans
    (mul_le_of_le_one_right (by norm_num) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)))
  rw [anchor_core]
  split
  · exact norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun _ _ =>
      ((norm_gal ..).trans (norm_ypow (s.rk P.good.ready) _)).le)
  · simp

lemma anchor_read (i j) :
    P.read i (P.anchor s j) = if i = j then tr (P.tune s) else 0 := by
  rw [res, anchor_core]
  split
  · simp only [Plane.tune, tr, map_sum, res_gal, res_ypow (s.rk P.good.ready)]
  · exact map_zero _

abbrev T := P.D.T P.k

def Echo (j : v.ι) (t : ℕ) (x : v.D (core p)) : Prop :=
  x.val = B.t p (core p)^t • (P.anchor s j).val

lemma echo (j) : P.Echo s j 0 (P.anchor s j) := by rw [Echo, pow_zero, one_smul]

lemma read_echo {j t x} (h : P.Echo s j t x) (i) :
    P.read i x = (P.T ^ t).val * (if i = j then tr (P.tune s) else 0) := by
  rw [← P.anchor_read, res, res]
  apply Subtype.ext
  rw [coe_res, Subalgebra.coe_mul, coe_res, Gauge.coe_read, Gauge.coe_read,
    h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    map_pow, B.res_t, Subalgebra.coe_pow, Subalgebra.coe_pow]
  rw [show P.T.val.val = _ from Ray.T_val P.ready]

lemma test_zero {j t x} (h : P.Echo s j t x) (i) :
    P.test s i x = if i=j then P.T^t else 0 := by
  change P.peel s (P.read i x) = _
  rw [P.read_echo s h, P.peel_mul]
  split
  · have H := P.peel_gamma s 0 (pow_pos p.2.pos _)
    rw [pow_zero, show gal 1 _ = _ from Subtype.ext (one_smul _ _), _root_.ite_eq_left rfl] at H
    rw [H, mul_one]
  · simp

lemma test_off {j t x} (h : P.Echo s j t x) (i l)
    (hl : l < s.m) (ne : l ≠ 0) :
    P.test s i (v.gal (gamma p ^ l) x) = 0 := by
  let g := gamma p ^ l
  change P.peel s (P.read i (v.gal g x)) = _
  rw [law, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  let a : P.low := ⟨_, (P.good.res P.D.inside).level g i k⟩
  rw [P.read_echo s h]
  split
  · rw [map_mul (gal _)]
    let b : P.low := ⟨_, gal_mem P.ready g (P.T ^ t).property⟩
    change P.peel s (a.val * (b.val * _)) = _
    rw [P.peel_mul, P.peel_mul, P.peel_gamma s l hl, _root_.ite_eq_right ne, mul_zero, mul_zero]
  · simp

def cap (p : Nat.Primes) (t : ℕ) := max 1 ‖B.t p (core p) ^ t‖ * (11/10)

lemma echo_le {j t x} (h : P.Echo s j t x) : ‖x‖ ≤ cap p t := by
  change ‖x.val‖ ≤ _
  rw [h]
  exact (norm_smul_le ..).trans (mul_le_mul (le_max_right ..) (P.anchor_le ..)
    (norm_nonneg _) (zero_le_one.trans (le_max_left ..)))

end Post

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase
