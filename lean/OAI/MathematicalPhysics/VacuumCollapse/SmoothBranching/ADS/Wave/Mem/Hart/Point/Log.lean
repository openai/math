module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircleMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Basis

/-!
# Angular estimates for the rotating oscillator

First, the matrix of the logarithm.

The point source puts the multiplication operator `log |y|` on the
rotating quadratures. We need the diagonal and adjacent diagonals
in the circular oscillator system. Also estimates for all entries,
used for the higher harmonic costs and angular averaging.

Method: `∂z log |y|` is the commutator of the annihilator with the
logarithm; multiplying that derivative by `z` gives a constant.
Consequently its matrix, from sector `m+1` to sector `m` for `m ≥ 0`,
is upper triangular and given recursively by scalar contractions.
This in turn determines the desired log matrix. We use it to realize
the angular bands and get a square summable estimate on the nonconstant
bands, proving `Kernel`.

The other result in this file is an L4 bound for oscillator evolution,
`L4`. Use relative coordinates on the pair, a characteristic function
calculation, and a sharp trace estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped OClear

section
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

def conjugateLin : KC →ₗ[K] KC where
  toFun z := conj z
  map_add' := map_add _
  map_smul' a z := by rw [KC.smul_def, map_mul, KC.conj_ofK, RingHom.id_apply, KC.smul_def]

def cross (u v : Orbital) : Orbital := fun y => conj (u y) * v y

theorem soft_cross {u v} (hu : SoftZ u) (hv : SoftZ v) : SoftZ (cross u v) :=
  hu.conj.mul hv

section
variable (u v w : Orbital)

theorem cross_symm : (fun y => conj (cross u v y)) = cross v u := by
  funext y
  rw [cross, map_mul, starRingEnd_self_apply, mul_comm]
  rfl

theorem cross_sub : cross u (v-w) = cross u v - cross u w :=
  funext fun _ => mul_sub ..

theorem cross_smul (a : KC) : cross u (a • v) = a • cross u v :=
  funext fun _ => mul_left_comm ..

theorem real_smul (a : K) : a • v = (a : KC) • v :=
  funext fun _ => KC.smul_def ..

theorem LP_smul (c : KC) : logPair (c • u) = c * logPair u :=
  (map_logPair (LinearMap.mulLeft K c) u).symm

theorem LP_conj : conj (logPair u) = logPair fun y => conj (u y) :=
  map_logPair conjugateLin u

theorem logB_eq : logB u v = logPair (cross u v) := rfl

theorem logB_symm : conj (logB u v) = logB v u := by
  rw [logB_eq, logB_eq, LP_conj, cross_symm]

theorem logB_smul (a : KC) : logB u (a • v) = a * logB u v := by
  rw [logB_eq, cross_smul, LP_smul, logB_eq]

theorem logB_smul_left (a : KC) : logB (a • u) v = conj a * logB u v := by
  rw [← logB_symm, logB_smul, map_mul, logB_symm]

theorem logB_real (a : K) : logB u (a • v) = ↑a * logB u v := by
  rw [real_smul, logB_smul]

theorem logB_real_left (a : K) : logB (a • u) v = ↑a * logB u v := by
  rw [real_smul, logB_smul_left, KC.conj_ofK]

theorem logB_sub : logB u (v-w) = logB u v - logB u w := by
  rw [logB_eq, cross_sub, logPair_sub, logB_eq, logB_eq]

theorem logB_sub_left : logB (u-v) w = logB u w - logB v w := by
  rw [← logB_symm, logB_sub, map_sub, logB_symm, logB_symm]

theorem logB_Z : logB u (Zop v) = logB (Zbar u) v := by
  refine congrArg logPair <| funext fun y => ?_
  change conj _ * (z y * v y) = conj (conj _ * _) * _
  rw [map_mul, starRingEnd_self_apply, ← mul_assoc, mul_comm _ (z y)]

theorem logB_zero : logB u 0 = 0 := by
  rw [← sub_self u, logB_sub, sub_self]

theorem logB_zero_left : logB 0 u = 0 := by
  rw [← logB_symm, logB_zero, map_zero]

end

variable {u v w : Orbital}

section
variable [IntegrationTheory] [PolarTheory]

theorem logB_pull {e : Y → Y} (he : KOrth e) (hu : SoftZ u) (hv : SoftZ v) :
    logB (oPull e u) (oPull e v) = logB u v := by
  rw [logB_eq, logB_eq]
  exact logPair_orth (soft_cross hu hv).integrableZ he

theorem logB_lightConj (hu : SoftZ u) (hv : SoftZ v) :
    logB (lightConj u) (lightConj v) = conj (logB u v) := by
  rw [← logB_pull orth_reflect hu hv, logB_eq, logB_eq, LP_conj]
  refine congrArg logPair (funext fun y => ?_)
  rw [cross, cross, map_mul]
  rfl

end

/-! ## Weak derivative -/

def dzTest (f : Orbital) : KC :=
  (gradPair (yAxis 1) f - KC.I * gradPair (yAxis 0) f) / 2

def force (u v : Orbital) : KC := dzTest (cross u v)

theorem soft_y [ModeTheory] (hu : SoftZ u) (i) : SoftZ (yOp i u) := by
  rw [yOp_ladder]
  exact ((softZ_kCreate _ _ hu).add (softZ_kAnnih _ _ hu)).const_mul _

theorem soft_smul (a : KC) (hu : SoftZ u) : SoftZ (a • u) := hu.const_mul _

theorem soft_real (a : K) (hu : SoftZ u) : SoftZ (a • u) := hu.const_smul a

theorem soft_sub (hu : SoftZ u) (hv : SoftZ v) : SoftZ (u-v) := hu.sub hv

theorem soft_add (hu : SoftZ u) (hv : SoftZ v) : SoftZ (u+v) := hu.add hv

section
variable [ArcTheory]

theorem gp_sub (hu : SoftZ u) (hv : SoftZ v) (d) :
    gradPair d (u-v) = gradPair d u - gradPair d v := by
  simp only [gradPair]
  rw [neg_sub_neg, ← neg_sub (logPair _) _, neg_inj, ← logPair_sub]
  exact congrArg logPair <| funext fun y => ((hu.hasDifZ y d).sub (hv.hasDifZ y d)).difZ

theorem gp_smul (hu : SoftZ u) (a : KC) (d) :
    gradPair d (a • u) = a * gradPair d u := by
  rw [gradPair, gradPair, mul_neg, neg_inj, ← LP_smul]
  exact congrArg logPair <| funext fun y => ((hu.hasDifZ y d).linear (LinearMap.mulLeft K a)).difZ

theorem gp_conj (hu : SoftZ u) (d) :
    conj (gradPair d u) = gradPair d (fun y => conj (u y)) := by
  rw [gradPair, gradPair, map_neg, LP_conj, neg_inj]
  exact congrArg logPair <| funext fun y => ((hu.hasDifZ y d).linear conjugateLin).difZ.symm

theorem dzTest_sub (hu : SoftZ u) (hv : SoftZ v) :
    dzTest (u-v) = dzTest u - dzTest v := by
  rw [dzTest, gp_sub hu hv, gp_sub hu hv, dzTest, dzTest,
    mul_sub, sub_sub_sub_comm, sub_div]

theorem dzTest_smul (hu : SoftZ u) (a : KC) :
    dzTest (a • u) = a * dzTest u := by
  rw [dzTest, gp_smul hu, gp_smul hu, dzTest,
    mul_left_comm _ a, ← mul_sub, mul_div_assoc]

theorem force_sub (hu : SoftZ u) (hv : SoftZ v) (hw : SoftZ w) :
    force u (v-w) = force u v - force u w := by
  rw [force, cross_sub, dzTest_sub (soft_cross hu hv) (soft_cross hu hw)]
  rfl

theorem force_real (hu : SoftZ u) (hv : SoftZ v) (a : K) :
    force u (a • v) = ↑a * force u v := by
  rw [force, real_smul, cross_smul, dzTest_smul (soft_cross hu hv)]
  rfl

theorem dzTest_Z [ModeTheory] [PolarTheory] (hu : SoftZ u) :
    dzTest (Zop u) = (∫ᶻ y, u y) / 2 := by
  have e : Zop u = yOp 1 u - (-KC.I) • yOp 0 u := by
    funext y
    rw [Zop, z, Pi.sub_apply, Pi.smul_apply, yOp, yOp, smul_eq_mul, KC.smul_def, KC.smul_def,
      neg_mul, sub_neg_eq_add, add_mul, mul_assoc]
  have r : gradPair (yAxis 0) (yOp 1 u) = gradPair (yAxis 1) (yOp 0 u) :=
    gradPair_rotate hu 0 1
  have h := gradPair_dot hu
  rw [Fin.sum_univ_two] at h
  change gradPair _ (yOp 0 u) + gradPair _ (yOp 1 u) = _ at h
  rw [e, dzTest,
    gp_sub (soft_y hu 1) (soft_smul _ (soft_y hu 0)),
    gp_sub (soft_y hu 1) (soft_smul _ (soft_y hu 0)),
    gp_smul (soft_y hu 0), gp_smul (soft_y hu 0), ← h, r,
    mul_sub, ← mul_assoc _ (-KC.I), mul_neg, KC.I_mul_I, neg_neg, one_mul]
  ring

theorem force_Z [ModeTheory] [PolarTheory] (hu : SoftZ u) (hv : SoftZ v) :
    force u (Zop v) = kip2 u v / 2 := by
  have e : cross u (Zop v) = Zop (cross u v) := funext fun _ => mul_left_comm ..
  rw [force, e, dzTest_Z (soft_cross hu hv), kip2_kc]
  rfl

theorem force_comm (hu : SoftZ u) (hv : SoftZ v) :
    force u v = logB (kCreate U 0 u) v - logB u (kAnnih U 0 v) := by
  have d (i) (y) :
      difZ (cross u v) y (yAxis i) = conj (Dy i u y) * v y + conj (u y) * Dy i v y :=
    (((hu.hasDifZ _ _).linear conjugateLin).mul (hv.hasDifZ _ _)).difZ
  rw [force, dzTest, gradPair, gradPair, mul_neg, neg_sub_neg,
    div_eq_iff two_ne_zero, ← LP_smul,
    logB_eq, logB_eq, ← logPair_sub, ← logPair_sub, mul_comm _ 2, ← LP_smul]
  refine congrArg logPair <| funext fun y => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d]
  rw [cross, cross, create0, annih0, dzb, dz]
  simp only [map_sub, map_div₀, map_ofNat, map_mul, map_add, KC.conj_I]
  ring

end

theorem lifts_logB [PolarTheory] {α R} [Reps α R] {a b : α → Orbital} {S : Set α} {p : ℝ}
    (ha : ClearOn p a S) (hb : ClearOn p b S) :
    LiftsOn (fun x => logB (a x) (b x)) S := by
  unfold logB
  exact liftsOn_logPair (φ := fun x y => conj (a x y) * b x y)
    (ha.lifts.conj.mul hb.lifts) fun x hx y ne =>
      (hb.band x hx).support _ (right_ne_zero_of_mul ne)

/-! ## Log entries -/

def cell (p q r s : K) : K := (logB (Lag p q) (Lag r s)).re

theorem cell_symm (p q r s) : cell p q r s = cell r s p q := by
  rw [cell, cell, ← logB_symm, KC.conj_re]

theorem cell_valid {p q r s} (h : cell p q r s ≠ 0) :
    (Occ p ∧ Occ q) ∧ (Occ r ∧ Occ s) :=
  ⟨valid_Lag fun e => h (by rw [cell, e, logB_zero_left, KC.zero_re]),
    valid_Lag fun e => h (by rw [cell, e, logB_zero, KC.zero_re])⟩

section

variable [ModeTheory] [PolarTheory] [IntegrationTheory] [KIPTheory] [RotateTheory] [QuadTheory]

theorem logLag (p q r s) : logB (Lag p q) (Lag r s) = cell p q r s := by
  have e (j k) : lightConj (Lag j k) = Lag j k :=
    funext fun y => by rw [lightConj, Lag_reflect, starRingEnd_self_apply]
  have h := logB_lightConj (soft_Lag p q) (soft_Lag r s)
  rw [e, e] at h
  rw [cell]
  apply KC.ext
  · rw [KC.ofK_re]
  · rw [KC.ofK_im, ← neg_eq_self, ← KC.conj_im, ← h]

theorem cell_flip (p q r s) : cell q p s r = cell p q r s := by
  have e (j k) : oPull mirror (Lag j k) = Lag k j := funext (Lag_mirror _ _)
  rw [cell, cell, ← e p q, ← e r s, logB_pull orth_mirror (soft_Lag ..) (soft_Lag ..)]

theorem logLag_vanish {p q r s} (h : p-q ≠ r-s) :
    logB (Lag p q) (Lag r s) = 0 :=
  cancel_phase _ (sub_ne_zero.mpr h.symm) _ fun θ => by
    have k := logB_pull (orth_turn θ) (soft_Lag p q) (soft_Lag r s)
    have e (j k) : oPull (turn θ) (Lag j k) = KC.phase (θ*(j-k)) • Lag j k :=
      funext (Lag_turn _ _ _)
    rw [e, e, logB_smul, logB_smul_left, KC.conj_phase,
      ← mul_assoc, ← KC.phase_add, ← sub_eq_add_neg, ← mul_sub] at k
    exact k

end

/-!
### Scalar recursion

Index sector `m ≥ 0` by `n ≥ 0`, occupations `(m+n,n)`.
`halfStep m n k` is the real force entry from the next sector, row `n`,
column `k`. We get a triangular recursion from `force_Z`.
-/

def slab (m n k : K) := cell (m+n) n (m+k) k

theorem slab_symm (m n k) : slab m n k = slab m k n := cell_symm ..

def halfStep (m n k : K) : K :=
  K.sqrt (m+n+1) * slab (m+1) n k - K.sqrt (m+k+1) * slab m n k

def skew (m n k : K) : K := K.sqrt (m+k+1) * halfStep m n k

section
variable [ModeTheory] [PolarTheory] [ArcTheory]

omit [PolarTheory] in
theorem halfStep_formula (m n k : K) :
    (force (Lag (m+n) n) (Lag (m+k+1) k)).re = halfStep m n k := by
  rw [force_comm (soft_Lag ..) (soft_Lag ..), create0_Lag, annih0_Lag,
    logB_real_left, logB_real, add_sub_cancel_right,
    KC.sub_re, halfStep]
  simp only [KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero, slab, cell,
    add_right_comm m 1]

variable {m n : K}

theorem halfStep_rec (hm : Occ m) (hn : Occ n) (k : K) :
    skew m n k - K.sqrt k * halfStep m n (k-1) = if k = n then 1/2 else 0 := by
  have h := force_Z (soft_Lag (m+n) n) (soft_Lag (m+k) k)
  rw [Zop_Lag, force_sub (soft_Lag ..)
    (soft_real _ (soft_Lag ..)) (soft_real _ (soft_Lag ..)),
    force_real (soft_Lag ..) (soft_Lag ..), force_real (soft_Lag ..) (soft_Lag ..),
    ← cf, cf_Lag (hm.add hn) hn] at h
  have r := congrArg KC.re h
  simp only [KC.sub_re, KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero] at r
  rw [skew, ← halfStep_formula, ← halfStep_formula, ← add_sub_assoc, sub_add_cancel, r]
  by_cases e : k = n
  · rw [ite_eq_left e, e, ite_eq_left ⟨rfl,rfl⟩, ← KC.ofK_re (1/2)]
    simp
  · rw [ite_eq_right e, ite_eq_right (fun h => e h.2.symm), zero_div, KC.zero_re]

end

variable {m n k : K}

/-- ratio for step from radial n to n+1. -/
def ratio (m n : K) : K := K.sqrt (n+1) / K.sqrt (m+n+1)

theorem ratio_mem (hm : Occ m) (hn : Occ n) : ratio m n ∈ Set.Ioc 0 1 :=
  ⟨div_pos hn.sqrt_up (hm.add hn).sqrt_up,
    (div_le_one (hm.add hn).sqrt_up).mpr (K.sqrt_mono <|
      by rw [add_assoc]; exact le_add_of_nonneg_left hm.nn)⟩

theorem ratio_rad (hn : Occ n) : ratio 0 n = 1 := by
  rw [ratio, zero_add, div_self hn.sqrt_up.ne']

theorem ratio_cancel (hm : Occ m) (hn : Occ n) :
    ratio m n * K.sqrt (m+n+1) = K.sqrt (n+1) :=
  div_mul_cancel₀ _ (hm.add hn).sqrt_up.ne'

section
variable [IntegrationTheory] [GenericTheory]

theorem walk_down (hn : Occ n) (hk : Occ k) (h : n ≤ k) (f : K → K)
    (l : LiftsOn f (row k).set)
    (step : ∀ j, Occ j → n ≤ j → j < k → f (j+1) ≤ f j) :
    f k ≤ f n := by
  have sub : (gridBoxZ n k).set ⊆ (row k).set := fun _ hx =>
    let ⟨i,a,b⟩ := mem_gridBoxZ_set_k.mp hx
    mem_row.mpr ⟨⟨i,hn.nn.trans a⟩,b⟩
  rw [← sub_nonpos, ← gridBoxZ_telescope hn.int hk.int h (l.mono sub)]
  have lift {j} (hj : j ∈ (gridBoxZ n (k-1)).set) :
      j ∈ (row k).set ∧ j+1 ∈ (row k).set ∧ Occ j ∧ n ≤ j ∧ j < k :=
    let ⟨i,a,b⟩ := mem_gridBoxZ_set_k.mp hj
    have o : Occ j := ⟨i,hn.nn.trans a⟩
    have b' := b.trans_lt (sub_one_lt k)
    ⟨mem_row.mpr ⟨o,b'.le⟩,mem_row.mpr ⟨o.up,le_sub_iff_add_le.mp b⟩,o,a,b'⟩
  rw [← neg_nonneg, ← integralZ_neg]
  refine integralZ_nonneg ?_ (fun _ hj =>
    let ⟨_,_,o,a,b⟩ := lift hj
    neg_nonneg.mpr (sub_nonpos.mpr (step _ o a b)))
  exact ((l.comp (.add .id (.const 1)) (fun _ hj => (lift hj).2.1)).sub
    (l.mono (fun _ hj => (lift hj).1))).neg.integrableZ

theorem walk (hn : Occ n) (hk : Occ k) (h : n ≤ k) (f : K → K)
    (l : LiftsOn f (row k).set)
    (step : ∀ j, Occ j → n ≤ j → j < k → f (j+1) = f j) :
    f k = f n :=
  le_antisymm (walk_down hn hk h f l (fun j a b c => (step j a b c).le))
    (neg_le_neg_iff.mp <| walk_down hn hk h (fun x => -f x) l.neg
      (fun j a b c => neg_le_neg (step j a b c).ge))

end

variable [ModeTheory] [PolarTheory]

theorem lifts_skew (hm : Occ m) (hn : Occ n) (B : K) :
    LiftsOn (skew m n) (row B).set := by
  have l {a} (ha : Occ a) : LiftsOn (slab a n) (row B).set := by
    obtain ⟨w, hw, da, dn, b⟩ :=
      ((Filter.eventually_ge_atTop 0).and (ha.dial.and (hn.dial.and (budget B)))).exists
    exact (lifts_logB (S := (row B).set)
      (clear_Lag (.const _) (.const _) hw (fun _ _ => da.add dn) (fun _ _ => dn))
      (clear_Lag ((LiftsOn.const _).add .id) .id hw
        (fun _ hx => da.add (dial_row b hx)) (fun _ => dial_row b))).re
  have r : LiftsOn (fun k => K.sqrt (m+k+1)) (row B).set :=
    .sqrt (.add (.add (.const _) .id) (.const _))
  exact r.mul (((LiftsOn.const _).mul (l hm.up)).sub (r.mul (l hm)))

variable [ArcTheory]

theorem skew_succ (hm : Occ m) (hn : Occ n) (hk : Occ k) (ne : k+1 ≠ n) :
    skew m n (k+1) = ratio m k * skew m n k := by
  have h := halfStep_rec hm hn (k+1)
  rw [add_sub_cancel_right, ite_eq_right ne, sub_eq_zero] at h
  rw [h, skew, ← mul_assoc, ratio_cancel hm hk]

variable [IntegrationTheory] [GenericTheory]

theorem skew_decay (hm : Occ m) (hn : Occ n) (hk : Occ k) {j} (hj : Occ j)
    (h : j ≤ k) (ne : k < n ∨ n ≤ j) :
    |skew m n k| ≤ |skew m n j| := by
  refine walk_down hj hk h _ (lifts_skew hm hn k).abs fun i hi ji ik => ?_
  have ne' : i+1 ≠ n :=
    ne.elim (fun kn => ((hi.step hk ik).trans_lt kn).ne)
      (fun nj => ((nj.trans ji).trans_lt (lt_add_one i)).ne')
  rw [skew_succ hm hn hi ne', abs_mul, abs_of_pos (ratio_mem hm hi).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (ratio_mem hm hi).2

theorem skew_zero (hm : Occ m) (hn : Occ n) (hk : Occ k) (lt : k < n) :
    skew m n k = 0 := by
  have h := skew_decay hm hn hk .zero hk.nn (.inl lt)
  have z := halfStep_rec hm hn 0
  rw [K.sqrt_zero, zero_mul, sub_zero, ite_eq_right (hk.nn.trans_lt lt).ne] at z
  rw [z, abs_zero] at h
  exact abs_nonpos_iff.mp h

theorem halfStep_zero (hm : Occ m) (hn : Occ n) (hk : Occ k) (lt : k < n) :
    halfStep m n k = 0 :=
  (mul_eq_zero.mp (skew_zero hm hn hk lt)).resolve_left (hm.add hk).sqrt_up.ne'

theorem skew_diag (hm : Occ m) (hn : Occ n) :
    skew m n n = 1/2 := by
  have z : K.sqrt n * halfStep m n (n-1) = 0 := by
    by_cases e : n = 0
    · rw [e, K.sqrt_zero, zero_mul]
    rw [halfStep_zero hm hn (hn.down e) (sub_one_lt _), mul_zero]
  have h := halfStep_rec hm hn n
  rwa [z, sub_zero, ite_eq_left rfl] at h

theorem skew_le (hm : Occ m) (hn : Occ n) (hk : Occ k) (h : n ≤ k) :
    |skew m n k| ≤ 1/2 :=
  (skew_decay hm hn hk hn h (.inr le_rfl)).trans_eq (by
    rw [skew_diag hm hn, abs_of_pos (one_half_pos : (0:K) < 1/2)])

theorem skew_rad (hn : Occ n) (hk : Occ k) (h : n ≤ k) : skew 0 n k = 1/2 := by
  refine (walk hn hk h _ (lifts_skew .zero hn k) (fun i hi l _ => ?_)).trans (skew_diag .zero hn)
  rw [skew_succ .zero hn hi (l.trans_lt (lt_add_one i)).ne', ratio_rad hi, one_mul]

/-- Off-diagonal log matrix from the commutator applied in both orders. -/
theorem slab_lower (hm : Occ m) (hn : Occ n) (hk : Occ k) (lt : n < k) :
    (n-k) * slab m k n = skew m n k := by
  have h := halfStep_zero hm hk hn lt
  rw [halfStep, sub_eq_zero] at h
  rw [skew, halfStep, slab_symm m n, slab_symm (m+1) n, mul_sub,
    mul_left_comm, h, ← mul_assoc, ← sq, K.sq_sqrt (hm.add hn).up.nn,
    ← mul_assoc, ← sq, K.sq_sqrt (hm.add hk).up.nn, ← sub_mul]
  congr 1
  abel

theorem slab_next (hm : Occ m) (hn : Occ n) :
    slab m (n+1) n = -ratio m n / 2 := by
  have h := slab_lower hm hn hn.up (lt_add_one n)
  rw [skew_succ hm hn hn (lt_add_one n).ne', skew_diag hm hn, sub_add_eq_sub_sub,
    sub_self, zero_sub, neg_one_mul, neg_eq_iff_eq_neg, ← neg_mul, mul_one_div] at h
  exact h

theorem slab_bound (hm : Occ m) (hn : Occ n) (hk : Occ k) (lt : n < k) :
    |(k-n) * slab m k n| ≤ 1/2 := by
  rw [← neg_sub n, neg_mul, abs_neg, slab_lower hm hn hk lt]
  exact skew_le hm hn hk lt.le

theorem slab_diag_up (hm : Occ m) (hn : Occ n) :
    (m+n+1) * (slab (m+1) n n - slab m n n) = 1/2 := by
  have h := skew_diag hm hn
  rwa [skew, halfStep, ← mul_sub, ← mul_assoc, ← sq, K.sq_sqrt (hm.add hn).up.nn] at h

theorem slab_diag_step (hm : Occ m) (hn : Occ n) :
    slab m (n+1) (n+1) = slab (m+1) n n := by
  have h := logB_Z (Lag (m+n+1) n) (Lag (m+n+1) (n+1))
  rw [Zop_Lag, Zbar_Lag, add_sub_cancel_right, add_sub_cancel_right,
    logB_sub, logB_sub_left, logB_real, logB_real, logB_real_left, logB_real_left] at h
  have e := congrArg KC.re h
  simp only [KC.sub_re, KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero] at e
  have k : K.sqrt (m+1+n+1) * slab (m+1) n (n+1) - K.sqrt (n+1) * slab (m+1) n n =
      K.sqrt (m+n+1) * slab m n (n+1) - K.sqrt (n+1) * slab m (n+1) (n+1) := by
    unfold slab
    rw [← add_assoc _ n 1, add_right_comm m 1 n, ← add_assoc m n 1]
    exact e
  have a (j) (hj : Occ j) : K.sqrt (j+n+1) * slab j n (n+1) = -K.sqrt (n+1) / 2 := by
    rw [slab_symm, slab_next hj hn, mul_comm, div_mul_eq_mul_div, neg_mul, ratio_cancel hj hn]
  rw [a _ hm.up, a _ hm, sub_right_inj] at k
  exact mul_left_cancel₀ hn.sqrt_up.ne' k.symm

/-! ## Formulas on the plane of coefficients -/

def offset : K := cell 0 0 0 0

def diag (n : K) : K := cell n 0 n 0 - offset

variable {p q r s : K}

theorem cell_diag_lt (hp : Occ p) (hq : Occ q) (h : q ≤ p) :
    cell p q p q = diag p + offset := by
  obtain ⟨w,hw,dp,dq⟩ := ((Filter.eventually_ge_atTop 0).and (hp.dial.and hq.dial)).exists
  have l := clear_Lag (S := (row q).set) (.const p) .id hw (fun _ _ => dp) (fun _ => dq.box)
  rw [diag, sub_add_cancel]
  refine walk .zero hq hq.nn _ (lifts_logB l l).re (fun j hj _ lt => ?_)
  have k := slab_diag_step (hp.sub hj.up ((hj.step hq lt).trans h)) hj
  rwa [slab, slab, add_right_comm _ 1 j, add_assoc _ j 1, sub_add_cancel] at k

theorem diag_step (hp : Occ p) :
    (p+1) * (diag (p+1) - diag p) = 1/2 := by
  rw [diag, diag, sub_sub_sub_cancel_right]
  simpa only [slab, add_zero] using slab_diag_up hp .zero

variable [RotateTheory] [KIPTheory] [QuadTheory]

theorem cell_diag (hp : Occ p) (hq : Occ q) :
    cell p q p q = diag (max p q) + offset := by
  rcases le_total q p with h|h
  · rw [max_eq_left h, cell_diag_lt hp hq h]
  rw [cell_flip, max_eq_right h, cell_diag_lt hq hp h]

omit [RotateTheory] [KIPTheory] [QuadTheory] in
theorem cell_gap_left (hp : Occ p) (hq : Occ q) (h : q ≤ p)
    (hk : Occ k) (pos : 0 < k) :
    |k * cell (p+k) (q+k) p q| ≤ 1/2 := by
  simpa only [add_sub_cancel_left, slab, ← add_assoc, sub_add_cancel] using
    slab_bound (hp.sub hq h) hq (hq.add hk) (lt_add_of_pos_right q pos)

theorem cell_gap_pos (p q) (pos : 0 < k) :
    |k * cell (p+k) (q+k) p q| ≤ 1/2 := by
  by_cases e : cell (p+k) (q+k) p q = 0
  · rw [e, mul_zero, abs_zero]; exact one_half_pos.le
  obtain ⟨⟨h, _⟩, hp, hq⟩ := cell_valid e
  have hk : Occ k := by
    simpa only [add_sub_cancel_left] using h.sub hp (le_add_of_nonneg_right pos.le)
  rcases le_total q p with a|a
  · exact cell_gap_left hp hq a hk pos
  rw [cell_flip]
  exact cell_gap_left hq hp a hk pos

theorem cell_gap (p q k) :
    |k * cell p q (p-k) (q-k)| ≤ 1/2 := by
  rcases lt_trichotomy 0 k with h|h|h
  · simpa only [sub_add_cancel] using cell_gap_pos (p-k) (q-k) h
  · rw [← h, zero_mul, abs_zero]; exact one_half_pos.le
  have l := cell_gap_pos p q (neg_pos.mpr h)
  rwa [neg_mul, abs_neg, cell_symm, ← sub_eq_add_neg, ← sub_eq_add_neg] at l

omit [RotateTheory] [KIPTheory] [QuadTheory] in
theorem cell_rad (hn : Occ n) (hk : Occ k) (ne : k ≠ n) :
    |k-n| * cell k k n n = -(1/2) := by
  have h {n k} (hn : Occ n) (hk : Occ k) (lt : n < k) :
      |k-n| * cell k k n n = -(1/2) := by
    have a := slab_lower .zero hn hk lt
    rw [skew_rad hn hk lt.le, slab, zero_add, zero_add] at a
    rw [abs_of_pos (sub_pos.mpr lt), ← neg_sub n, neg_mul, a]
  rcases ne.symm.lt_or_gt with l|l
  · exact h hn hk l
  rw [abs_sub_comm, cell_symm]
  exact h hk hn l

end

section
open Pack ZoomCalc
open scoped ComplexConjugate

/-! ## Angular extraction -/

variable [Zoom]
variable {u v : Orbital} {B k p q r s : K}

def ray (k θ : K) (u v : Orbital) : KC := KC.phase (2*k*θ) * rotB θ u v

def screen (k : K) (u v : Orbital) : KC :=
  ∫ᶻ θ, ray k θ u v ∂circleZ

theorem screen_symm (k u v) : conj (screen k u v) = screen (-k) v u := by
  rw [screen, conj_integralZ, screen]
  refine integralZ_congr fun θ _ => ?_
  rw [ray, ray, map_mul, KC.conj_phase, mul_neg, neg_mul, rotB, logB_symm, rotB]

theorem screen_smul (k u v) (c : KC) :
    screen k u (c • v) = c * screen k u v := by
  rw [screen, screen, ← integralZ_const_mul_c]
  refine integralZ_congr fun θ _ => ?_
  rw [ray, rotB, qRot_smul, logB_smul, ray, rotB, mul_left_comm]

variable [IntegrationTheory] [GenericTheory]

section
variable {α R} [Reps α R] {μ : MeasureZ α} [μ.Finite] {a : α → Orbital} {w : ℝ}

theorem logB_oint [PolarTheory] (hu : SoftZ u) (h : ClearOn w a μ.set) :
    logB u (oint μ a) = ∫ᶻ x, logB u (a x) ∂μ := by
  unfold logB
  rw [integralZ_logPair]
  · refine congrArg logPair <| funext fun y => (integralZ_const_mul_c ..).symm
  · oclear [hu.lifts, h.lifts]
  · obtain ⟨t,c,s,g⟩ :=
      (supportFamilyZ_of_phaseBand h.band).uncurry_of_compact MeasureZ.Finite.compact_set
    exact ⟨t,c,s,fun x hx ne => g x hx (right_ne_zero_of_mul ne)⟩

variable [KIPTheory] [QuadTheory]

theorem rot_oint (h : ClearOn w a μ.set) (hw : 0 ≤ w) (t) :
    qRot t (oint μ a) = oint μ (fun x => qRot t (a x)) := by
  have g := h.rot (.const t) hw
  have l := h.band_oint.softZ
  refine (soft_qRot l t).kip2_ext g.band_oint.softZ fun b hb => ?_
  rw [kip2_qRot_right hb l, h.kip2_oint (soft_qRot hb _).lifts, g.kip2_oint hb.lifts]
  exact integralZ_congr fun x hx => (kip2_qRot_right hb (h.band x hx).softZ t).symm

theorem screen_oint [PolarTheory] (hu : Band w u) (h : ClearOn w a μ.set)
    (hw : 0 ≤ w) (k) :
    screen k u (oint μ a) = ∫ᶻ x, screen k u (a x) ∂μ := by
  unfold screen
  rw [integralZ_swap_finite]
  · refine integralZ_congr fun θ _ => ?_
    unfold ray rotB
    rw [rot_oint h hw, logB_oint (soft_qRot hu.softZ _) (h.rot (.const _) hw),
      integralZ_const_mul_c]
  · unfold ray rotB Function.uncurry
    apply LiftsOn.mul
    · oclear
    · apply lifts_logB (p := w) <;> oclear

end

variable [PolarTheory] [KIPTheory] [QuadTheory] [ModeTheory]

theorem screen_square (hu : SoftZ u) (hv : SoftZ v) (f : Fits B v) (k) :
    screen k u v = ∫ᶻ x, cf v x.1 x.2 * screen k u (Lag x.1 x.2) ∂square B := by
  obtain ⟨w,hw,bu,b⟩ := ((Filter.eventually_ge_atTop 0).and (hu.bands.and (budget B))).exists
  exact (congrArg (screen k u) (expansion hv f).symm).trans <|
    (screen_oint bu ((clear_square hw b).csmul (lifts_square hv B)) hw k).trans
      (integralZ_congr fun _ _ => screen_smul ..)

/-- To identify the form against every soft vector it suffices to
identify it against the modes. -/
theorem screen_ext (hv : SoftZ v) {a : Orbital} (ha : SoftZ a)
    (e : ∀ p q, Occ p → Occ q → cf a p q = screen k (Lag p q) v)
    (u) (hu : SoftZ u) : kip2 u a = screen k u v := by
  obtain ⟨B,f⟩ := (eventually_fits hu).exists
  suffices kip2 a u = screen (-k) v u by
    rw [← kip2_conj_symm, this, screen_symm, neg_neg]
  rw [parseval ha hu f, screen_square hv hu f]
  refine integralZ_congr fun x hx => ?_
  obtain ⟨i,j⟩ := mem_square.mp hx
  rw [e _ _ (mem_row.mp i).1 (mem_row.mp j).1, screen_symm, mul_comm]

variable [RotateTheory]

omit [GenericTheory] [PolarTheory] [KIPTheory] [QuadTheory] [ModeTheory] [RotateTheory] in
theorem circle_phase (hk : IntK k) :
    (∫ᶻ θ, KC.phase (k*θ) ∂circleZ) = if 0 = k then 1 else 0 := by
  rw [← modeZ_at_zero, modeZ_phase hk IntK.zero]

omit [GenericTheory] in
theorem screen_Lag_Lag (hk : IntK (2*k))
    (hp : Occ p) (hq : Occ q) (hr : Occ r) (hs : Occ s) :
    screen k (Lag p q) (Lag r s) =
      if r=p-k ∧ s=q-k then ↑(cell p q r s) else 0 := by
  have e : screen k (Lag p q) (Lag r s) =
      (∫ᶻ θ, KC.phase ((2*k-(p+q)+(r+s))*θ) ∂circleZ) * logB (Lag p q) (Lag r s) := by
    rw [screen, ← integralZ_mul_const_c]
    refine integralZ_congr fun θ _ => ?_
    rw [ray, rotB, rot_Lag, rot_Lag, neg_neg, logB_smul_left, logB_smul, KC.conj_phase,
      add_mul, sub_mul, mul_comm θ, mul_comm θ, sub_eq_add_neg, KC.phase_add,
      KC.phase_add, mul_assoc, mul_assoc, mul_assoc]
  rw [e, circle_phase ((hk.sub (hp.int.add hq.int)).add (hr.int.add hs.int))]
  by_cases h : r=p-k ∧ s=q-k
  · rw [ite_eq_left h, ite_eq_left (by rw [h.1,h.2]; ring), one_mul, logLag]
  rw [ite_eq_right h]
  split
  · rw [logLag_vanish, mul_zero]
    intro he
    apply h
    constructor <;> linarith
  · exact zero_mul _

theorem screen_Lag (hk : IntK (2*k)) (hp : Occ p) (hq : Occ q) (hv : SoftZ v) :
    screen k (Lag p q) v =
      ↑(cell p q (p-k) (q-k)) * cf v (p-k) (q-k) := by
  obtain ⟨B,f⟩ := (eventually_fits hv).exists
  rw [screen_square (soft_Lag ..) hv f]
  have z (x) (hx : x ∈ (square B).set) (ne : x ≠ (p-k,q-k)) :
      cf v x.1 x.2 * screen k (Lag p q) (Lag x.1 x.2) = 0 := by
    obtain ⟨i,j⟩ := mem_square.mp hx
    rw [screen_Lag_Lag hk hp hq (mem_row.mp i).1 (mem_row.mp j).1,
      ite_eq_right (fun h => ne (Prod.ext h.1 h.2)), mul_zero]
  by_cases h : (p-k,q-k) ∈ (square B).set
  · refine (gridBoxZ_eq_single h z).trans ?_
    obtain ⟨i,j⟩ := mem_square.mp h
    rw [screen_Lag_Lag hk hp hq (mem_row.mp i).1 (mem_row.mp j).1,
      ite_eq_left ⟨rfl,rfl⟩, mul_comm]
  rw [show cf v (p-k) (q-k) = 0 from of_not_not (fun ne => h (f.mem ne)), mul_zero]
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  exact fun x hx => z x hx (ne_of_mem_of_not_mem hx h)

theorem band_spec (hk : IntK (2*k)) (hv : SoftZ v) :
    SoftZ (band k v) ∧ ∀ u : Orbital, SoftZ u → kip2 u (band k v) = screen k u v := by
  obtain ⟨B,f⟩ := (eventually_fits hv).exists
  let c := fun p q => screen k (Lag p q) v
  have l : LiftsOn (Function.uncurry c) (square (B+k)).set := by
    obtain ⟨w,hw,b,vv⟩ :=
      ((Filter.eventually_ge_atTop 0).and ((budget (B+k)).and hv.bands)).exists
    apply LiftsOn.integralZ_finite
    apply LiftsOn.mul
    · oclear
    · apply lifts_logB (p := w)
      · exact ((clear_square hw b).comp (.fst .id) (fun _ h => h.1)).rot (by oclear) hw
      · oclear
  refine Classical.epsilon_spec (p := fun a : Orbital => SoftZ a ∧
    ∀ u : Orbital, SoftZ u → kip2 u a = screen k u v) ?_
  refine ⟨synth (B+k) c, soft_synth l, screen_ext hv (soft_synth l)
    (fun _ _ => cf_synth l ?_)⟩
  intro p q hp hq ne
  have n : cf v (p-k) (q-k) ≠ 0 := by
    intro e; apply ne
    rw [show c p q = _ from screen_Lag hk hp hq hv, e, mul_zero]
  exact ⟨sub_le_iff_le_add.mp (f _ _ n).1, sub_le_iff_le_add.mp (f _ _ n).2⟩

theorem cf_band (hk : IntK (2*k)) (hv : SoftZ v) (p q) :
    cf (band k v) p q = ↑(cell p q (p-k) (q-k)) * cf v (p-k) (q-k) := by
  by_cases h : Occ p ∧ Occ q
  · rw [cf, (band_spec hk hv).2 _ (soft_Lag ..), screen_Lag hk h.1 h.2 hv]
  rw [cf_invalid h, show cell p q (p-k) (q-k) = 0 from
    of_not_not (fun ne => h (cell_valid ne).1), KC.ofK_zero, zero_mul]

theorem adj_band (hk : IntK (2*k)) (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (band k u) v = kip2 u (band (-k) v) := by
  have h : IntK (2 * -k) := by rw [mul_neg]; exact hk.neg
  rw [← kip2_conj_symm, (band_spec hk hu).2 _ hv,
    screen_symm, (band_spec h hv).2 _ hu]

omit [PolarTheory] [QuadTheory] [RotateTheory] in
theorem form_le {a b : Orbital} (hu : SoftZ u) (hv : SoftZ v) (ha : SoftZ a) (hb : SoftZ b)
    (e : ∀ p q, Occ p → Occ q →
      (conj (cf u p q) * cf v p q).re ≤ (conj (cf a p q) * cf b p q).re) :
    (kip2 u v).re ≤ (kip2 a b).re := by
  obtain ⟨B,f,g⟩ := ((eventually_fits hv).and (eventually_fits hb)).exists
  rw [parseval hu hv f, parseval ha hb g, re_integralZ, re_integralZ]
  refine integralZ_mono
    ((lifts_square hu B).conj.mul (lifts_square hv B)).re.integrableZ
    ((lifts_square ha B).conj.mul (lifts_square hb B)).re.integrableZ ?_
  intro x hx
  obtain ⟨i,j⟩ := mem_square.mp hx
  exact e _ _ (mem_row.mp i).1 (mem_row.mp j).1

omit [PolarTheory] [QuadTheory] [RotateTheory] [ModeTheory] [GenericTheory] in
theorem kip_re (hu : SoftZ u) : (kip2 u u).re = knorm2 u ^ 2 := by
  rw [hu.integrableZ.kip2_self, KC.ofK_re]

variable [ArcTheory]

theorem band_est (hk : IntK (2*k)) (hu : SoftZ u) :
    |2*k| * knorm2 (band k u) ≤ knorm2 u := by
  have v := (band_spec hk hu).1
  apply le_of_sq_le_sq _ (knorm2_nonneg _)
  rw [mul_pow, sq_abs, ← kip_re v, adj_band hk hu v, ← kip_re hu]
  have hk' : IntK (2 * -k) := by rw [mul_neg]; exact hk.neg
  have a := (band_spec hk' v).1
  have l : (kip2 u ((2*k)^2 • band (-k) (band k u))).re ≤ (kip2 u u).re := by
    refine form_le hu (soft_real _ a) hu hu (fun p q _ _ => ?_)
    rw [cf_real, cf_band hk' v, sub_neg_eq_add, sub_neg_eq_add, cf_band hk hu,
      add_sub_cancel_right, add_sub_cancel_right, cell_symm (p+k), KC.smul_def]
    let d := cell p q (p+k) (q+k)
    have h := cell_gap p q (-k)
    rw [sub_neg_eq_add, sub_neg_eq_add, neg_mul, abs_neg] at h
    have h' : |2*k*d| ≤ 1 := by
      rw [mul_assoc, abs_mul, abs_of_pos (zero_lt_two' K)]
      exact (le_div_iff₀' (zero_lt_two' K)).mp h
    rw [← mul_assoc _ _ (cf u p q), ← mul_assoc _ _ (cf u p q),
      ← KC.ofK_mul, ← KC.ofK_mul, ← sq, ← mul_pow,
      mul_comm _ (cf u p q), ← mul_assoc, mul_comm _ (cf u p q),
      KC.mul_conj, ← KC.ofK_mul, KC.ofK_re, KC.ofK_re]
    exact mul_le_of_le_one_right (KC.normSq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h')
  rwa [kip2_real_right, KC.smul_re] at l

end

section
open Pack ZoomCalc
open scoped ComplexConjugate

/-! ## Centered averages -/

variable [Zoom]

/-- A bounded function with discrete derivative at least 1/k². -/
def ladder (k : K) : K := (2*k-1) / (1 + |2*k-1|) * 4

theorem ladder_lifts : Lifts ladder := by
  have l : Lifts (fun k : K => 2*k-1) := .sub (.mul (.const _) .id) (.const _)
  exact (l.div (.add (.const 1) l.abs) (fun _ _ =>
    (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)).ne')).mul (.const _)

theorem ladder_bound (k : K) : |ladder k| ≤ 4 := by
  have h : (0:K) < 4 := by norm_num
  have p := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (2*k-1))
  rw [ladder, abs_mul, abs_div, abs_of_pos p, abs_of_pos h]
  exact mul_le_of_le_one_left h.le ((div_le_one p).mpr (le_add_of_nonneg_left zero_le_one))

theorem ladder_flip (k : K) : ladder (1-k) = -ladder k := by
  rw [ladder, ladder, show 2*(1-k)-1 = -(2*k-1) by ring,
    abs_neg, neg_div, neg_mul]

theorem ladder_pos {k} (hk : 1 ≤ k) : ladder k * k = 4*k-2 := by
  have p : (0:K) < k := zero_lt_one.trans_le hk
  rw [ladder, abs_of_nonneg (by linarith), add_sub_cancel _ _]
  field_simp; ring

theorem ladder_pos_step {k} (hk : 1 ≤ k) : 1 / k^2 ≤ ladder (k+1) - ladder k := by
  have p : (0:K) < k := zero_lt_one.trans_le hk
  rw [div_le_iff₀ (sq_pos_of_pos p), ← mul_le_mul_iff_right₀ (add_pos p zero_lt_one)]
  linear_combination - k^2 * ladder_pos (hk.trans (le_add_of_nonneg_right zero_le_one)) +
    k*(k+1) * ladder_pos hk + hk

theorem ladder_step {k} (hk : IntK k) : 1 / k^2 ≤ ladder (k+1) - ladder k := by
  rcases lt_trichotomy 0 k with h|h|h
  · exact ladder_pos_step (Occ.one_le ⟨hk,h.le⟩ h.ne')
  · rw [← h]; norm_num [ladder]
  · have l := neg_pos.mpr h
    have e := ladder_pos_step (Occ.one_le ⟨hk.neg,l.le⟩ l.ne')
    rwa [neg_sq, add_comm (-k), ← sub_eq_add_neg, ladder_flip,
      show -k = 1-(k+1) by abel, ladder_flip, neg_sub_neg] at e

variable [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem circle_l2 {g : K → KC} {B C : K}
    (l : Lifts g) (p : PeriodicAngle g) (hb : Occ B)
    (supp : ∀ k, IntK k → modeZ g k ≠ 0 → |k| ≤ B)
    (zero : modeZ g 0 = 0)
    (bd : ∀ k, IntK k → |k| * (modeZ g k).abs ≤ C) :
    (∫ᶻ θ, (g θ).abs ^ 2 ∂circleZ) ≤ (3*C)^2 := by
  have gs : GridSupportZ (modeZ g) :=
    let ⟨t,h⟩ := exists_price B
    ⟨t,fun _ hk ne => price_abs_iff.mp (h.of_le (abs_nonneg _) (supp _ (cartInt_k.mp hk) ne))⟩
  have m : Lifts (fun k => (modeZ g k).abs ^ 2) := (lifts_modeZ l).norm.pow 2
  calc
    _ = ∫ᶻ k, (modeZ g k).abs ^ 2 ∂gridZ := by
      simpa only [KC.sq_abs] using parseval_modeZ_normSq l p gs
    _ = ∫ᶻ k, (modeZ g k).abs ^ 2 ∂gridBoxZ (-B) B := by
      refine gridZ_eq_gridBoxZ (m.restrict _) fun k hk ne => ?_
      have e := cartInt_k.mp hk
      have h : modeZ g k ≠ 0 := by
        intro h; apply ne; rw [h, KC.abs_zero, zero_pow two_ne_zero]
      exact mem_gridBoxZ_set_k.mpr ⟨e, abs_le.mp (supp k e h)⟩
    _ ≤ ∫ᶻ k, (ladder (k+1) - ladder k) * C^2 ∂gridBoxZ (-B) B := by
      refine integralZ_mono (m.restrict _).integrableZ ?_ ?_
      · exact (((ladder_lifts.comp (.add .id (.const _)) (fun _ _ => trivial)).sub
          (ladder_lifts.restrict _)).mul (.const _)).integrableZ
      · intro k hk
        have i := (mem_gridBoxZ_set_k.mp hk).1
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (ladder_step i) (sq_nonneg C))
        by_cases e : k = 0
        · rw [e, zero, KC.abs_zero]; simp
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (sq_pos_of_ne_zero e),
          ← sq_abs k, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (KC.abs_nonneg _)) (bd _ i) 2
    _ ≤ _ := by
      have h := gridBoxZ_telescope hb.int.neg hb.up.int (by linarith only [hb.nn])
        (ladder_lifts.restrict _)
      rw [add_sub_cancel_right] at h
      rw [integralZ_mul_const, h, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [(abs_le.mp (ladder_bound (B+1))).2, (abs_le.mp (ladder_bound (-B))).1]

variable [PolarTheory] [KIPTheory] [QuadTheory] [ModeTheory] [RotateTheory]
variable {u v : Orbital} {B k : K}

omit [FourierTheory] in
theorem screen_hi (hu : SoftZ u) (hv : SoftZ v) (f : Fits B u) (hk : IntK (2*k))
    (lt : B < k) :
    screen k u v = 0 := by
  have h := band_spec hk hv
  rw [← h.2 _ hu, ← kip2_conj_symm, parseval h.1 hu f]
  suffices (∫ᶻ x, conj (cf (band k v) x.1 x.2) * cf u x.1 x.2 ∂square B) = 0 by
    rw [this, map_zero]
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro x hx
  have l := (mem_row.mp (mem_square.mp hx).1).2.trans_lt lt
  dsimp only
  rw [cf_band hk hv, cf_invalid (p := x.1-k) (q := x.2-k)
    (fun h => (sub_neg.mpr l).not_ge h.1.nn), mul_zero, map_zero, zero_mul]

omit [FourierTheory] in
theorem screen_support (hu : SoftZ u) (hv : SoftZ v) (f : Fits B u) (g : Fits B v)
    (hk : IntK (2*k)) (ne : screen k u v ≠ 0) : |2*k| ≤ B+B := by
  have r : k ≤ B := le_of_not_gt (mt (screen_hi hu hv f hk) ne)
  have l : -k ≤ B := by
    by_contra! lt
    have e := screen_hi hv hu g (by rw [mul_neg]; exact hk.neg) lt
    apply ne
    rw [← neg_neg k, ← screen_symm, e, map_zero]
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add
    (abs_le.mpr ⟨neg_le.mp l,r⟩) (abs_le.mpr ⟨neg_le.mp l,r⟩))

variable [ArcTheory]

omit [FourierTheory] in
theorem screen_bound (hu : SoftZ u) (hv : SoftZ v) (hk : IntK (2*k)) :
    |2*k| * (screen k u v).abs ≤ knorm2 u * knorm2 v := by
  have b := band_spec hk hv
  rw [← b.2 _ hu]
  calc
    _ ≤ |2*k| * (knorm2 u * knorm2 (band k v)) :=
      mul_le_mul_of_nonneg_left
        (hu.integrableZ.kip2_abs_le b.1.integrableZ) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (band_est hk hv) (knorm2_nonneg _)

def centeredB (u v : Orbital) (θ : K) := rotB θ u v - ∫ᶻ x, rotB x u v ∂circleZ

omit [GenericTheory] [IntegrationTheory] [FourierTheory] [ArcTheory]
  [KIPTheory] [ModeTheory] [RotateTheory] in
theorem lifts_center (hu : SoftZ u) (hv : SoftZ v) : Lifts (centeredB u v) := by
  obtain ⟨w,hw,h,k⟩ := ((Filter.eventually_ge_atTop 0).and (hu.bands.and hv.bands)).exists
  apply LiftsOn.sub _ (.const _)
  unfold rotB
  apply lifts_logB (p := w) <;> oclear

theorem variance (hu : SoftZ u) (hv : SoftZ v) :
    (∫ᶻ θ, (centeredB u v θ).abs ^ 2 ∂circleZ) ≤ (3*(knorm2 u * knorm2 v))^2 := by
  obtain ⟨b,b0,i,j⟩ := ((Filter.eventually_ge_atTop 0).and
    ((eventually_fits hu).and (eventually_fits hv))).exists
  have z : modeZ (centeredB u v) 0 = 0 := by
    rw [modeZ_at_zero]
    unfold centeredB
    rw [integralZ_sub, circleZ_const, sub_self]
  have aux (k) (hk : IntK k) :
      (modeZ (centeredB u v) k ≠ 0 → |k| ≤ b+b) ∧
      |k| * (modeZ (centeredB u v) k).abs ≤ knorm2 u * knorm2 v := by
    by_cases e : k = 0
    · rw [e,z,KC.abs_zero,mul_zero]
      exact ⟨fun ne => (ne rfl).elim, mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _)⟩
    let r := -k/2
    have h : 2*r = -k := mul_div_cancel₀ _ two_ne_zero
    have ir : IntK (2*r) := by rw [h]; exact hk.neg
    have m : modeZ (centeredB u v) k = screen r u v := by
      have e' : centeredB u v =
          ((fun θ => rotB θ u v) - (fun _ => ∫ᶻ x, rotB x u v ∂circleZ)) := by
        funext θ
        rw [centeredB, Pi.sub_apply]
      rw [e', modeZ_sub, modeZ_const_of_ne hk e, sub_zero, modeZ, screen]
      exact integralZ_congr fun _ _ => by rw [ray, h, neg_mul, smul_eq_mul]
    rw [m, ← abs_neg k, ← h]
    exact ⟨screen_support hu hv i j ir, screen_bound hu hv ir⟩
  have l := (K.lt_floor_add_one (b+b)).le
  refine circle_l2 (lifts_center hu hv) ?_
    ⟨(IntK.floor _).add .one, (add_nonneg b0 b0).trans l⟩
    (fun k hk ne => ((aux k hk).1 ne).trans l) z (fun k hk => (aux k hk).2)
  intro θ k hk
  unfold centeredB rotB
  have e (a) : qRot (-(θ + 2*K.pi*k)) a = qRot (-θ) a := (periodic_qRot a).comp_neg θ hk
  rw [e, e]

theorem centered_bound {f : K → KC} (hf : IntegrableZ f circleZ)
    (z : integralZ circleZ f = 0) (hu : SoftZ u) (hv : SoftZ v) :
    (∫ᶻ θ, f θ * rotB θ u v ∂circleZ).abs ≤
      3 * K.sqrt (∫ᶻ θ, (f θ).abs ^ 2 ∂circleZ) * knorm2 u * knorm2 v := by
  let N := ∫ᶻ θ, (f θ).abs ^ 2 ∂circleZ
  have nn : 0 ≤ N := integralZ_nonneg (hf.lifts.norm.pow 2).integrableZ (fun _ _ => sq_nonneg _)
  have h := (norm_integralZ_mul_sq_le hf
    ((lifts_center hu hv).restrict _).integrableZ).trans
    (mul_le_mul_of_nonneg_left (variance hu hv) nn)
  have e : (∫ᶻ θ, f θ * centeredB u v θ ∂circleZ) = ∫ᶻ θ, f θ * rotB θ u v ∂circleZ := by
    simp only [centeredB, mul_sub, integralZ_sub]
    rw [integralZ_mul_const_c, z, zero_mul, sub_zero]
  rw [e] at h
  rw [mul_comm 3, mul_assoc _ 3, mul_assoc, mul_assoc 3]
  apply le_of_sq_le_sq _ (mul_nonneg (K.sqrt_nonneg _) (mul_nonneg (by norm_num)
    (mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _))))
  rw [mul_pow, K.sq_sqrt nn]
  exact h

end

section
open Pack ZoomCalc
open scoped ComplexConjugate

/-! ## Weighted bands -/

variable [Zoom] {u v : Orbital} {k : K}

theorem dbl (h : IntK k) : IntK (2*k) := by rw [two_mul]; exact h.add h

theorem wt_ray (k θ u v) :
    wt θ • ray k θ u v =
    ray k θ u v - (2:K)⁻¹ • (ray (k-1) θ u v + ray (k+1) θ u v) := by
  have e : KC.phase (-(2*θ)) + KC.phase (2*θ) = ↑(2*K.cos (2*θ)) := by
    rw [two_mul (K.cos _)]
    apply KC.ext <;> simp
  unfold ray
  rw [show 2*(k-1)*θ = -(2*θ) + 2*k*θ by ring, show 2*(k+1)*θ = (2*θ) + 2*k*θ by ring,
    KC.phase_add, KC.phase_add, mul_assoc (KC.phase _), mul_assoc (KC.phase (2*θ)),
    ← add_mul, e, ← KC.smul_def, ← mul_smul, inv_mul_cancel_left₀ two_ne_zero,
    wt, sub_smul, one_smul]

variable [IntegrationTheory] [KIPTheory]

theorem triangle (hu : SoftZ u) (hv : SoftZ v) :
    knorm2 (u+v) ≤ knorm2 u + knorm2 v :=
  hu.integrableZ.knorm2_add_le hv.integrableZ

theorem triangle_sub (hu : SoftZ u) (hv : SoftZ v) :
    knorm2 (u-v) ≤ knorm2 u + knorm2 v := by
  simpa only [sub_eq_add_neg, knorm2_neg] using triangle hu (v := -v) hv.neg

variable [GenericTheory] [PolarTheory] [QuadTheory] [ModeTheory] [RotateTheory]

theorem soft_band (hk : IntK k) (hu : SoftZ u) : SoftZ (band k u) :=
  (band_spec (dbl hk) hu).1

theorem soft_hband (hk : IntK k) (hu : SoftZ u) : SoftZ (hband k u) :=
  soft_sub (soft_band hk hu) (soft_real _
    (soft_add (soft_band (hk.sub .one) hu) (soft_band (hk.add .one) hu)))

theorem kip_hband (hk : IntK k) (hu : SoftZ u) (hv : SoftZ v) :
    kip2 u (hband k v) = ∫ᶻ θ, wt θ • ray k θ u v ∂circleZ := by
  rw [hband, kip2_sub_right, kip2_real_right, kip2_add_right,
    (band_spec (dbl hk) hv).2 _ hu, (band_spec (dbl (hk.sub .one)) hv).2 _ hu,
    (band_spec (dbl (hk.add .one)) hv).2 _ hu]
  simp only [wt_ray, integralZ_sub, integralZ_smul, integralZ_add, screen]

theorem adj_hband (hk : IntK k) (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (hband k u) v = kip2 u (hband (-k) v) := by
  rw [← kip2_conj_symm, kip_hband hk hv hu, kip_hband hk.neg hu hv, conj_integralZ]
  refine integralZ_congr fun θ _ => ?_
  rw [KC.smul_def, KC.smul_def, ray, ray, rotB, rotB,
    map_mul, KC.conj_ofK, map_mul, logB_symm, KC.conj_phase, mul_neg, neg_mul]

variable [ArcTheory]

theorem bound_band (hk : IntK k) (hu : SoftZ u) :
    2 * |k| * knorm2 (band k u) ≤ knorm2 u := by
  simpa using band_est (dbl hk) hu

theorem bound_hband (hk : IntK k) (l : 2 ≤ |k|) (hu : SoftZ u) :
    |k| * knorm2 (hband k u) ≤ 2 * knorm2 u := by
  have hm := hk.sub IntK.one
  have hp := hk.add IntK.one
  have B (r : K) (i : IntK r) (g : |k-r| ≤ 1) : |k| * knorm2 (band r u) ≤ knorm2 u := by
    have e := abs_add_le (k-r) r
    rw [sub_add_cancel] at e
    have t : |k| ≤ 2 * |r| := by linarith only [e, l, g]
    exact (mul_le_mul_of_nonneg_right t (knorm2_nonneg _)).trans (bound_band i hu)
  have m := soft_band hm hu
  have p := soft_band hp hu
  refine (mul_le_mul_of_nonneg_left (triangle_sub (soft_band hk hu)
    (soft_real _ (soft_add m p))) (abs_nonneg _)).trans ?_
  rw [knorm2_smulK, abs_of_pos (inv_pos.mpr (zero_lt_two' K)),
    mul_add, two_mul]
  apply add_le_add (B k hk (by simp))
  rw [mul_left_comm, inv_mul_le_iff₀ zero_lt_two]
  refine (mul_le_mul_of_nonneg_left (triangle m p) (abs_nonneg _)).trans ?_
  rw [mul_add, two_mul]
  exact add_le_add (B _ hm (by simp)) (B _ hp (by rw [sub_add_eq_sub_sub]; simp))

end

section
open Pack ZoomCalc

theorem kernel [IntegrationTheory] [GenericTheory] [PolarTheory] [KIPTheory] [QuadTheory]
    [ModeTheory] [RotateTheory] [ArcTheory] [FourierTheory] : Kernel where
  mean_zero := centered_bound
  soft_band := soft_band
  soft_hband := soft_hband
  kip_band hk hu hv := (band_spec (dbl hk) hv).2 _ hu
  kip_hband := kip_hband
  adj_hband := adj_hband
  bound_band := bound_band
  bound_hband := bound_hband
  soft_H := soft_hband .zero
  kip_H hu hv := by rw [H, kip_hband .zero hu hv]; simp [ray]
  adj_H hu hv := by rw [H, adj_hband .zero hu hv, neg_zero, H]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Point.kernel

/-!
# Oscillator Strichartz in two dimensions

First, a sharp trace estimate at the origin for oscillator evolution.
Then apply it to a pair, in relative coordinates, giving the quartic
estimate `Point.L4`.
-/

section
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable {u v : Orbital}

section
variable {B k : K}

def peak (u : Orbital) (θ : K) : KC := (amp : KC)⁻¹ * qRot (-θ) u 0

theorem amp_ne : (amp : KC) ≠ 0 := by exact_mod_cast amp_pos.ne'

theorem origin_peak (u) (θ) : qRot (-θ) u 0 = ↑amp * peak u θ :=
  (mul_inv_cancel_left₀ amp_ne _).symm

theorem periodic_peak [QuadTheory] (u) : PeriodicAngle (peak u) :=
  (periodic_qRot u).comp_neg.post fun x => (amp : KC)⁻¹ * x 0

theorem lifts_peak [QuadTheory] (hu : SoftZ u) : Lifts (peak u) := by
  obtain ⟨p,hp,b⟩ := ((Filter.eventually_ge_atTop 0).and hu.bands).exists
  unfold peak
  oclear (width := p)

variable [ModeTheory] [RotateTheory]

theorem Fits.rot (f : Fits B u) (hu : SoftZ u) (θ) : Fits B (qRot θ u) :=
  fun p q ne => f p q (right_ne_zero_of_mul ((cf_rot hu ..).symm ▸ ne))

variable [IntegrationTheory] [GenericTheory] [QuadTheory] [KIPTheory]

theorem peak_row (hu : SoftZ u) (f : Fits B u) (θ) :
    peak u θ = ∫ᶻ n, KC.phase (2*n*θ) * cf u n n ∂row B := by
  rw [peak, eval_zero (soft_qRot hu _) (f.rot hu _), inv_mul_cancel_left₀ amp_ne]
  exact integralZ_congr fun _ _ => by rw [cf_rot hu, neg_neg, two_mul, mul_comm θ]

theorem pair_peak (hu : SoftZ u) (f : Fits B u) {g : K → KC} (l : LiftsOn g circleZ.set) :
    (∫ᶻ θ, conj (peak u θ) * g θ ∂circleZ) =
      ∫ᶻ n, conj (cf u n n) * modeZ g (2*n) ∂row B := by
  simp_rw [peak_row hu f, conj_integralZ, ← integralZ_mul_const_c]
  rw [integralZ_swap_finite]
  · refine integralZ_congr fun n _ => ?_
    rw [modeZ, ← integralZ_const_mul_c]
    exact integralZ_congr fun θ _ => by rw [map_mul, KC.conj_phase, mul_comm _ (conj (cf ..)),
      mul_assoc, smul_eq_mul]
  · unfold Function.uncurry
    oclear [lifts_diag hu B]

theorem peak_mode (hu : SoftZ u) (hk : IntK (2*k)) :
    modeZ (peak u) (2*k) = cf u k k := by
  obtain ⟨B,f⟩ := (eventually_fits hu).exists
  have z n (hn : n ∈ (row B).set) (ne : n ≠ k) :
      conj (cf u n n) * modeZ (fun θ => KC.phase (2*k*θ)) (2*n) = 0 := by
    rw [modeZ_phase hk (dbl (mem_row.mp hn).1.int),
      ite_eq_right (fun h => ne (mul_left_cancel₀ two_ne_zero h)), mul_zero]
  apply (starRingEnd KC).injective
  suffices (∫ᶻ θ, conj (peak u θ) * KC.phase (2*k*θ) ∂circleZ) = conj (cf u k k) by
    rw [modeZ, conj_integralZ, ← this]
    exact integralZ_congr fun _ _ => by rw [smul_eq_mul, map_mul, KC.conj_phase, neg_neg, mul_comm]
  rw [pair_peak hu f (by oclear)]
  by_cases h : k ∈ (row B).set
  · rw [gridBoxZ_eq_single h z, modeZ_phase hk hk, ite_eq_left rfl, mul_one]
  · rw [show cf u k k = 0 from of_not_not (fun ne => h (mem_square.mp (f.mem ne)).1), map_zero]
    exact (integralZ_congr fun n hn => z n hn (ne_of_mem_of_not_mem hn h)).trans (integralZ_zero _)

theorem energy_peak (hu : SoftZ u) (f : Fits B u) :
    (∫ᶻ θ, (peak u θ).abs ^ 2 ∂circleZ) = ∫ᶻ n, (cf u n n).abs ^ 2 ∂row B := by
  apply KC.ofK_injective
  simp_rw [coe_integralZ, KC.sq_abs, ← KC.mul_conj, mul_comm _ (conj _)]
  rw [pair_peak hu f ((lifts_peak hu).mono (Set.subset_univ _))]
  exact integralZ_congr fun _ hn => by rw [peak_mode hu (dbl (mem_row.mp hn).1.int)]

theorem bound_peak (hu : SoftZ u) :
    (∫ᶻ θ, (peak u θ).abs ^ 2 ∂circleZ) ≤ knorm2 u ^ 2 := by
  obtain ⟨B,f⟩ := (eventually_fits hu).exists
  have l : LiftsOn (fun x : K × K => cf u x.1 x.2) (square B).set := lifts_square hu B
  rw [energy_peak hu f, norm_parseval hu f, gridBoxZ_prod (l.norm.pow 2)]
  refine integralZ_mono_finite ?_ ((lifts_diag hu _).norm.pow 2) ?_ fun n hn =>
    le_gridBoxZ (f := fun y => (cf u n y).abs ^ 2) ?_ (fun _ _ => sq_nonneg _) hn
  · exact gridBoxZ_mass_nonneg ..
  · apply LiftsOn.integralZ_finite
    exact (l.norm.pow 2).mono fun _ => mem_square.mpr
  · exact (l.norm.pow 2).comp (f := fun x : K => (n,x)) (U := (row B).set)
       ((LiftsOn.const n).pair .id) fun _ hx => mem_square.mpr ⟨hn,hx⟩

theorem bound_origin (hu : SoftZ u) :
    (∫ᶻ θ, (qRot θ u 0).abs ^ 2 ∂circleZ) ≤ amp ^ 2 * knorm2 u ^ 2 := by
  calc
    _ = ∫ᶻ θ, amp ^ 2 * (peak u (-θ)).abs ^ 2 ∂circleZ := by
      refine integralZ_congr fun θ _ => ?_
      conv_lhs => rw [← neg_neg θ, origin_peak, KC.abs_mul, KC.abs_ofK, mul_pow, sq_abs]
    _ = amp ^ 2 * ∫ᶻ θ, (peak u θ).abs ^ 2 ∂circleZ := by
      rw [integralZ_const_mul,
        circleZ_neg ((periodic_peak u).post (fun z => z.abs ^ 2)) ((lifts_peak hu).norm.pow 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound_peak hu) (sq_nonneg _)

end

/-! ## Partial density and characteristic transform

After changing coordinates for a packet pair, we can compute the effect
of rotation using characteristic functions (expectations of Weyl
operators). We will trace in the second variable; the first disappears
in the norm. Accordingly it's enough to track a reduced density, i.e.
characteristic function integrated over the first variable. -/

namespace Trace

abbrev Tuple := Y → Orbital

/-- Joint lift with uniform bandwidth in second variable and compact
support in first. -/
def Ready (F : Tuple) : Prop :=
  (∃ p, 0 ≤ p ∧ Clear p F) ∧ SupportZ F Set.univ

variable {F G : Tuple}

theorem Ready.soft (h : Ready F) (x) : SoftZ (F x) :=
  let ⟨_,_,l⟩ := h.1
  (l.band x trivial).softZ

theorem ready [IntegrationTheory] [GenericTheory] (h : SoftZ (Function.uncurry F)) :
    Ready F := by
  obtain ⟨p,hp,b⟩ := ((Filter.eventually_ge_atTop 0).and h.bands).exists
  refine ⟨⟨p, hp, h.lifts.mono (Set.subset_univ _), fun x _ => b.fix_fst x⟩, ?_⟩
  obtain ⟨t,k,_,ht⟩ := h.integrableZ.support
  refine ⟨_, k.fst, Set.subset_univ _, fun x _ ne => ?_⟩
  by_contra out
  apply ne
  exact funext fun y => of_not_not fun hy => out ⟨(x,y), ht _ trivial hy, rfl⟩

theorem Ready.rotate [QuadTheory] (h : Ready F) (θ) : Ready (fun x => qRot θ (F x)) :=
  let ⟨_,hp,l⟩ := h.1
  let ⟨_,k,s,t⟩ := h.2
  ⟨⟨_, hp, l.rot (.const _) hp⟩, _, k, s, fun x hx ne =>
    t x hx (fun e => ne (by simp only [e, qRot_zero_state]))⟩

def dens (F : Tuple) (y : Y) : KC := ∫ᶻ x, conj (F x y) * F x y

def charFun (F : Tuple) (v : Y × Y) : KC := ∫ᶻ x, kwin (F x) (F x) v

theorem dens_eq (F) (y) : dens F y = ↑(∫ᶻ x, (F x y).abs ^ 2) := by
  rw [dens, coe_integralZ]
  exact integralZ_congr fun _ _ => by rw [mul_comm, KC.mul_conj, KC.sq_abs]

theorem supp_family (h : Ready F) :
    SupportFamilyZ (fun y x => F x y) Set.univ Set.univ :=
  let ⟨_,k,s,t⟩ := h.2
  ⟨_, k, s, fun y _ x hx ne => t x hx (fun e => ne (congrFun e y))⟩

section
variable [IntegrationTheory] [GenericTheory]

theorem soft_dens (h : Ready F) : SoftZ (dens F) := by
  obtain ⟨_, _, l⟩ := h.1
  have b := l.conjugate.mul l
  obtain ⟨_, k, s, t⟩ := supp_family h
  exact (phaseBand_integralZ (μ := volumeZ) b.band b.lifts
    ⟨_, k, s, fun y hy x hx ne => t y hy x hx (right_ne_zero_of_mul ne)⟩).softZ

theorem fourier_dens (h : Ready F) (ξ) :
    fourierZ (dens F) ξ = fourierScale Y • charFun F (0, ξ) := by
  simp only [charFun, kwin, kip2, weylShift_modulate, kip_kc, smul_eq_mul, map_mul,
    KC.conj_phase, mul_assoc]
  obtain ⟨_,_,l⟩ := h.1
  rw [integralZ_swap]
  · rw [fourierZ_apply]
    congr 1
    exact integralZ_congr fun _ _ => (integralZ_const_mul_c ..).symm
  · oclear [l.lifts]
  · obtain ⟨_, k, s, t⟩ :=
      (supportFamilyZ_of_phaseBand l.band).uncurry (supp_family h)
    exact ⟨_, k, s, fun z hz ne =>
      t z hz (right_ne_zero_of_mul (right_ne_zero_of_mul ne))⟩

theorem dens_ext [FourierTheory] (h : Ready F) (k : Ready G)
    (e : charFun F = charFun G) (y) :
    (∫ᶻ x, (F x y).abs ^ 2) = ∫ᶻ x, (G x y).abs ^ 2 := by
  have a : fourierZ (dens F) = fourierZ (dens G) :=
    funext fun ξ => by rw [fourier_dens h, e, fourier_dens k]
  have b := congrFun (congrArg fourierZ a) (-y)
  rw [(soft_dens h).fourierZ_fourierZ, (soft_dens k).fourierZ_fourierZ, neg_neg,
    dens_eq, dens_eq] at b
  exact KC.ofK_injective b

end

theorem Ready.integrable (h : Ready F) {g : Y → K}
    (l : Lifts g) (s : ∀ x, F x = 0 → g x = 0) :
    IntegrableZ g volumeZ :=
  let ⟨_,k,a,t⟩ := h.2
  ⟨l, _, k, a, fun x hx ne => t x hx (mt (s x) ne)⟩

theorem trace_bound [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory]
    [QuadTheory] [KIPTheory] (h : Ready F) :
    (∫ᶻ θ, (∫ᶻ x, (qRot θ (F x) 0).abs ^ 2) ∂circleZ) ∈
      Set.Icc 0 (amp ^ 2 * ∫ᶻ x, knorm2 (F x) ^ 2) := by
  obtain ⟨p,hp,l⟩ := h.1
  rw [integralZ_swap, ← integralZ_const_mul]
  · have g : IntegrableZ (fun x => ∫ᶻ θ, (qRot θ (F x) 0).abs ^ 2 ∂circleZ) volumeZ :=
      h.integrable (by oclear (width := p)) (fun x e => by simp [e])
    refine ⟨volumeZ_nonneg g (fun _ =>
      integralZ_nonneg (LiftsOn.integrableZ ?_) (fun _ _ => sq_nonneg _)),
      integralZ_mono g (h.integrable ?_ ?_) (fun x _ => bound_origin (h.soft x))⟩
    · oclear (width := p)
    · oclear (width := p)
    · intro x e; simp [e]
  · oclear (width := p)
  · apply SupportFamilyZ.uncurry_of_compact _ MeasureZ.Finite.compact_set
    obtain ⟨_,k,s,t⟩ := h.2
    exact ⟨_, k, s, fun _ _ x hx ne => t x hx (fun e => ne (by simp [e]))⟩

/-! ## Packet pair -/

def mix (c s : K) (z : Y × Y) : Y × Y :=
  (c • z.1 + s • z.2, s • z.1 - c • z.2)

theorem orth_mix {c s : K} (h : c^2 + s^2 = 1) : KOrth (mix c s) := by
  intro x y
  simp only [mix, pairZ_prod, pairZ_add_left, pairZ_add_right, pairZ_sub_left,
    pairZ_sub_right, pairZ_smul_left, pairZ_smul_right]
  linear_combination (pairZ x.1 y.1 + pairZ x.2 y.2) * h

def r : K := K.sqrt (1/2)

theorem r_pos : 0 < r := K.sqrt_pos.mpr (by norm_num)

theorem r_sq : r ^ 2 = 1/2 := K.sq_sqrt (by norm_num)

theorem orth : KOrth (mix r r) :=
  orth_mix (by rw [r_sq]; norm_num)

def tensor (u v : Orbital) (z : Y × Y) : KC := u z.1 * v z.2

theorem soft_tensor (hu : SoftZ u) (hv : SoftZ v) : SoftZ (tensor u v) :=
  hu.tensor hv (LinearMap.mul K KC)

def duo (u v : Orbital) : Tuple :=
  fun x y => tensor u v (mix r r (x,y))

theorem soft_duo (hu : SoftZ u) (hv : SoftZ v) :
    SoftZ (Function.uncurry (duo u v)) :=
  (soft_tensor hu hv).precomp orth.equiv.toLinearMap orth.equiv.injective

/-- Weyl operator acting on the second variable. -/
theorem weyl_duo (u v) (x : Y) (w : Y × Y) :
    weylShift w (duo u v x) =
      duo (weylShift (r • w) u) (weylShift (-r • w) v) x := by
  funext y
  simp only [duo, tensor, mix, weylShift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_mul_mul_comm (KC.phase _) (u _) (KC.phase _), ← KC.phase_add]
  refine congrArg₂ _ (congrArg KC.phase ?_) (congrArg₂ _ (congrArg u ?_) (congrArg v ?_))
  · simp only [pairZ_sub_right, pairZ_smul_left, pairZ_add_right, pairZ_smul_right]
    linear_combination (pairZ w.2 w.1 - 2 * pairZ w.2 y) * r_sq
  · rw [smul_sub, add_sub_assoc]
  · rw [smul_sub, neg_smul, sub_neg_eq_add, sub_sub_eq_add_sub, add_sub_right_comm]

section
variable [IntegrationTheory] [LinChangeTheory]

theorem total_duo (hu : SoftZ u) (hv : SoftZ v) :
    (∫ᶻ x, ∫ᶻ y, duo u v x y) = (∫ᶻ x, u x) * ∫ᶻ y, v y := by
  have h := (soft_tensor hu hv).integrableZ
  exact (volumeZ_prod (soft_duo hu hv).integrableZ).symm.trans <|
    (orth.integralZ_comp h).trans <| (volumeZ_prod h).trans <| by
      simp only [tensor, integralZ_const_mul_c, integralZ_mul_const_c]

theorem inner_duo {a b} (hu : SoftZ u) (hv : SoftZ v) (ha : SoftZ a) (hb : SoftZ b) :
    (∫ᶻ x, kip2 (duo u v x) (duo a b x)) = kip2 u a * kip2 v b := by
  simp only [kip2, kip_kc]
  refine Eq.trans ?_ (total_duo (soft_cross hu ha) (soft_cross hv hb))
  refine integralZ_congr fun x _ => integralZ_congr fun y _ => ?_
  simp only [duo, tensor, map_mul]
  exact mul_mul_mul_comm ..

theorem char_duo [ElemTheory] (hu : SoftZ u) (hv : SoftZ v) (w) :
    charFun (duo u v) w = kwin u u (r • w) * kwin v v (-r • w) := by
  simp_rw [charFun, kwin, weyl_duo]
  exact inner_duo (hu.weylShift _) (hv.weylShift _) hu hv

theorem norm_duo [KIPTheory] (hu : SoftZ u) (hv : SoftZ v) :
    (∫ᶻ x, knorm2 (duo u v x) ^ 2) = knorm2 u ^ 2 * knorm2 v ^ 2 := by
  apply KC.ofK_injective
  rw [coe_integralZ, KC.ofK_mul, ← hu.integrableZ.kip2_self, ← hv.integrableZ.kip2_self,
    ← inner_duo hu hv hu hv]
  exact integralZ_congr fun x _ => ((soft_duo hu hv).fix_fst x).integrableZ.kip2_self.symm

variable [QuadTheory] [RotateTheory] [ElemTheory]

theorem char_duo_rot (hu : SoftZ u) (hv : SoftZ v) (θ) :
    charFun (duo (qRot θ u) (qRot θ v)) = charFun (fun x => qRot θ (duo u v x)) := by
  have U := kUnitary_phaseRot (A := Y) (-θ)
  funext w
  obtain ⟨w,rfl⟩ := U.orth.bijective.2 w
  have e c : c • phaseRot (-θ) w = phaseRot (-θ) ((c:K) • w) :=
    (map_smul U.orth.equiv c w).symm
  rw [char_duo (soft_qRot hu _) (soft_qRot hv _), e, e, qRot, qRot,
    hu.kwin_kRotate hu U, hv.kwin_kRotate hv U, ← char_duo hu hv]
  exact integralZ_congr fun x _ =>
    let h := (soft_duo hu hv).fix_fst x
    (h.kwin_kRotate h U w).symm

variable [GenericTheory] [FourierTheory]

theorem quartic (hu : SoftZ u) (θ) :
    (∫ᶻ y, (qRot θ u y).abs ^ 4) =
      1/2 * ∫ᶻ x, (qRot θ (duo u u x) 0).abs ^ 2 := by
  have g := soft_qRot hu θ
  have i : IntegrableZ (fun y => (qRot θ u y).abs ^ 4) volumeZ := by
    obtain ⟨_,k,s,t⟩ := g.integrableZ.support
    exact ⟨g.lifts.norm.pow 4, _, k, s, fun y hy ne =>
      t y hy (fun e => ne (by simp [e]))⟩
  rw [← volumeZ_scale i r_pos.ne', dim_Y, sq_abs, r_sq]
  refine congrArg ((1/2:K) * ·) (Eq.trans ?_ (dens_ext
    (ready (soft_duo g g)) ((ready (soft_duo hu hu)).rotate θ) (char_duo_rot hu hu θ) 0))
  exact integralZ_congr fun _ _ => by simp [duo,tensor,mix, KC.abs_mul]; ring

variable [ModeTheory] [KIPTheory]

theorem strichartz (hu : SoftZ u) :
    (∫ᶻ θ, (∫ᶻ y, (qRot θ u y).abs ^ 4) ∂circleZ) ≲ₖ knorm2 u ^ 4 := by
  obtain ⟨a,b⟩ := trace_bound (ready (soft_duo hu hu))
  rw [norm_duo hu hu, ← pow_add, amp_sq, K.pi, ← map_inv₀] at b
  simp_rw [quartic hu, integralZ_const_mul]
  exact (.of_le (by norm_num) (by norm_num) : (1/2:K) ≲ₖ 1).mul_left <|
    (KBound.of_le a b).trans ((KBound.real _).mul_left .rfl)
end

end Trace

omit [Zoom] in
theorem l4 [IntegrationTheory] [LinChangeTheory] [QuadTheory] [RotateTheory] [ElemTheory]
    [GenericTheory] [FourierTheory] [ModeTheory] [KIPTheory] : L4 where
  bound hu := Trace.strichartz hu

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Point.l4

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
